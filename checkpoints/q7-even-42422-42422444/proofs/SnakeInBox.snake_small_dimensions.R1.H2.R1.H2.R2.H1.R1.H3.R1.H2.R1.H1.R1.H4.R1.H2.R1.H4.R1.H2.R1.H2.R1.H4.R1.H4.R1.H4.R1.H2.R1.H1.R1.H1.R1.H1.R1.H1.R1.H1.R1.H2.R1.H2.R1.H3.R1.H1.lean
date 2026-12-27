import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s34387 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3375437) (lf 8560036932408750424090) (lf 286731)) (node (lf 89464347790445215167578120) (lf 1144031961552699427) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1679437) (lf 7527109346167288709164) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 1157555957258895398) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7527046286980976582794) (lf 3375481) (lf 129755928952906) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 8855364976076177129488) (lf 7583703085) (lf 7583703085)) (node (lf 14631469267) (lf 8043699252721969889338) (lf 14631469267) (lf 14631469267)) (node (lf 136356019486902) (lf 78074452492296) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 118209782210711) (lf 981868287690825752) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622839) (lf 7895918118056491204636) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 134151224172660) (lf 52232909905995) (lf 52232909905995)) (node (lf 115457138711704186634747966) (lf 108861046964236) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 17044242358287) (lf 1116987273641295907) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 8043564129339985739806) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 108862456250388) (lf 17114587343) (lf 17114587343)) (node (lf 3473689) (lf 9003074035555431710734) (lf 3473689) (lf 3473689)))) (node (node (node (lf 84122371432581) (lf 3539285) (lf 108862657576996) (lf 84122371432581)) (node (lf 8560118009301034123428) (lf 1135043453861691459) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 9298140892434703007788) (lf 1695823) (lf 1695823)) (node (lf 1144046262788145326) (lf 17248977012) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 113811198713999) (lf 3441021) (lf 134156257230956) (lf 113811198713999)) (node (lf 12483739828) (lf 6420178589958019465240) (lf 12483739828) (lf 12483739828)) (node (lf 48934106587159) (lf 9298276008120105762874) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456441) (lf 7453223270889304653832) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 972865490711134344) (lf 963856087935901724) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16845856923) (lf 6715398554930970476572) (lf 16845856923) (lf 16845856923)) (node (lf 122610245066907) (lf 1157554855733985288) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105597) (lf 8560235083095773691916) (lf 2105597) (lf 2105597))) (node (node (lf 7010483411371519295630) (lf 1135002771931029550) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445588753034933305504) (lf 8855355976573503766558) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810649) (lf 1157509776696098838) (lf 1810649) (lf 1810649)) (node (lf 3522847) (lf 13556596756) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033385995) (lf 3162467) (lf 9224281854147646013476) (lf 5033385995)) (node (lf 130303739076749) (lf 6420169578360718196752) (lf 130303739076749) (lf 130303739076749)) (node (lf 131406606491847) (lf 8855364992568851546158) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727597867093) (lf 945866981079924810) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82208726765350394861289480) (lf 783705504496336912) (lf 9224317901636362715206) (lf 82208726765350394861289480)) (node (lf 1499191) (lf 7600842268271616311320) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 8043744299713359953998) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 135249057988616) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404369013426366930954) (lf 927828389891694622) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685058221) (lf 9150422815860589019164) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 909815644810723340) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 8560027918612425900046) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 1080966172666970147) (lf 1351717) (lf 1351717)) (node (lf 1712327) (lf 9372026940224896368670) (lf 1712327) (lf 1712327)) (node (lf 197920146923560) (lf 1157516374034399258) (lf 197920146923560) (lf 197920146923560)) (node (lf 3522857) (lf 1107996566926999572) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112709673787531) (lf 3408241) (lf 8560199068592405823526) (lf 112709673787531)) (node (lf 105015105872015) (lf 7527046280379342618640) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 9372026952319524274228) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982617780) (lf 1157560359734657128) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1243022086335823893) (lf 756688304778575896) (lf 9003056054142271029322) (lf 1243022086335823893)) (node (lf 105015642742935) (lf 9298122867041077215256) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 9372081014206750490710) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 7453124193896525578252) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025429) (lf 1080956277062172707) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325111) (lf 9371927859933582409756) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 10805690382) (lf 6376087639) (lf 6376087639)) (node (lf 3490065) (lf 8707754993589701623822) (lf 3490065) (lf 3490065))) (node (node (lf 1324087979945549858) (lf 1117005965339246627) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 50033081294923) (lf 9371864816135868874792) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 747687708901818404) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473729) (lf 7453376400973216923670) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1130628) (lf 3490125) (lf 127553684439066) (lf 1130628)) (node (lf 92919941079177) (lf 1117012562409111587) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285802504266) (lf 8855355984270085161004) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1648386740367253582) (lf 17248600134) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 43431850270731) (lf 3473785) (lf 137452510462026) (lf 43431850270731)) (node (lf 11879702701) (lf 9372080975723843518480) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731860) (lf 8043708259921224646714) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 66528440393817) (lf 9076437670186895654920) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 963870386419859607) (lf 1116976278525206552) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416524441) (lf 9297870667660967264284) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 725157614459142152) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889967) (lf 129751768203276) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 52228882915343) (lf 1144008871808360492) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 8855256897381701435422) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 141301337702420) (lf 778329) (lf 778329)) (node (lf 3244315) (lf 9224470993237368012814) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10268778629) (lf 3211609) (lf 129753378816036) (lf 10268778629)) (node (lf 8560118009301034107016) (lf 5756068777307456864272) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61028197556239) (lf 9372026947921477763116) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722499121) (lf 909835981346619425) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 783713206245908618) (lf 3359103) (lf 135255903092846) (lf 783713206245908618)) (node (lf 1523894) (lf 8855148807692109463576) (lf 1523894) (lf 1523894)) (node (lf 65426781003799) (lf 9298086866831360507980) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302006923448) (lf 7453232278088559411208) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1269787) (lf 1116978477548199964) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 8043564128240474112028) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855771) (lf 1157562552315494408) (lf 138003407855771) (lf 138003407855771)) (node (lf 3187075) (lf 9224317869750525509644) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843072142) (lf 1135006070465912884) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1745101) (lf 8855364983772758523934) (lf 1745101) (lf 1745101)) (node (lf 1777873) (lf 909815645481811990) (lf 1777873) (lf 1777873)) (node (lf 3260709) (lf 15972810772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10403045515) (lf 3309923) (lf 108862791794726) (lf 10403045515)) (node (lf 1062952877965025420) (lf 7600761199080276983824) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8191291231262545068174) (lf 9150666020136072118318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675407239156768820) (lf 1157560357721391178) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 79724190736521) (lf 1080943082922598416) (lf 8781713137456840015942) (lf 79724190736521)) (node (lf 11437512784544570728470) (lf 7896026202248525037592) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 122609976533143) (lf 8855419053356566134862) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114816699) (lf 7748542312855034740744) (lf 17114816699) (lf 17114816699))) (node (node (lf 120407060603019) (lf 1080950779503992862) (lf 120407060603019) (lf 120407060603019)) (node (lf 16980091053) (lf 8043699236229295472668) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1157554856002420748) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 7748380186566983991310) (lf 3383707) (lf 3383707))) (node (node (lf 1315079681447600162) (lf 981896874993221667) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 15638077639) (lf 7822194198753371848744) (lf 15638077639) (lf 15638077639)) (node (lf 16712016041) (lf 1157533966220705818) (lf 16712016041) (lf 16712016041)) (node (lf 3506477) (lf 7453223278585886048278) (lf 3506477) (lf 3506477)))) (node (node (node (lf 86321394720901) (lf 3506545) (lf 8781596026274342125606) (lf 86321394720901)) (node (lf 1071961176731410598) (lf 9371720687753653223440) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1974481) (lf 7896134305132256542774) (lf 1974481) (lf 1974481)) (node (lf 66528440148023) (lf 1126029660020228204) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 783709902542848024) (lf 9224416987425234813010) (lf 1237015)) (node (lf 1515577) (lf 9372026936926361485336) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 9372063002007264231514) (lf 14564384981) (lf 14564384981)) (node (lf 139104664527069) (lf 909804095509004300) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569877) (lf 1134999473396146216) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819292335) (lf 6346436652957855711262) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 909815644944941070) (lf 8523604055) (lf 8523604055)) (node (lf 3227925) (lf 9224263827654508593166) (lf 3227925) (lf 3227925))) (node (node (lf 11678318759) (lf 1144027563506122787) (lf 11678318759) (lf 11678318759)) (node (lf 12175202411205714526218) (lf 9150666016837537234984) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1639371844329504812) (lf 17248321572) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3162439) (lf 8781559988681230073878) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 11074117765) (lf 3162451) (lf 135250265948186) (lf 11074117765)) (node (lf 101716168335497) (lf 1144034160575987779) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432139) (lf 8855364991469339918380) (lf 14027432139) (lf 14027432139)) (node (lf 17114734831) (lf 17248698450) (lf 17114734831) (lf 17114734831))) (node (node (lf 25840603750411) (lf 3195259) (lf 134154512400466) (lf 25840603750411)) (node (lf 11879686313) (lf 6420169582758764707864) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771155) (lf 8043735281518988918842) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528306077753) (lf 909801896485748744) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759301653) (lf 1143997876692082712) (lf 31337759301653) (lf 31337759301653)) (node (lf 67624059232283) (lf 8043537106642709839900) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357961290) (lf 725164211529007112) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099197104318) (lf 137448349712396) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 52231030431767) (lf 927837185984978990) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548449) (lf 7896044219945569435678) (lf 1548449) (lf 1548449)) (node (lf 1056857) (lf 141303082745876) (lf 1056857) (lf 1056857)) (node (lf 3391773) (lf 10334978068) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11342651529) (lf 3318163) (lf 137449960325156) (lf 11342651529)) (node (lf 11068316686594672459788) (lf 7526956208386795044880) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300559) (lf 9371765740242601426990) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074417) (lf 945864784204152902) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 927837191354310794) (lf 3473791) (lf 137455463252086) (lf 927837191354310794)) (node (lf 93091568025198314593222676) (lf 6715371531134182948888) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 9371927886321861476428) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979451) (lf 9076545756577952743432) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50029725442059) (lf 1144000075715338268) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107765) (lf 8043600157037493141532) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029609626) (lf 141296639574028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 6051207674188580175886) (lf 3252619) (lf 3252619))) (node (node (lf 270361) (lf 954863182198259747) (lf 270361) (lf 270361)) (node (lf 14228750468) (lf 8043744273325080887326) (lf 14228750468) (lf 14228750468)) (node (lf 1712289) (lf 1062938032812687382) (lf 1712289) (lf 1712289)) (node (lf 3227943) (lf 909835981346619412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155085) (lf 3260777) (lf 129753513033766) (lf 1155085)) (node (lf 61026049777679) (lf 6198817656675055681552) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 9372062977818008420398) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028021) (lf 1157555960211685458) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674566190327676371080) (lf 1134986279256612880) (lf 9224444002425929318470) (lf 7674566190327676371080)) (node (lf 101717107859607) (lf 8043618169236979400728) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 9298239990318203011150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 8560235080896750436360) (lf 2072701) (lf 2072701))) (node (node (lf 120409073868939) (lf 1134993975838007326) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341807) (lf 7896134290838605381660) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 1157560353560641548) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 127552879132686) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 1117004865827602499) (lf 99517413499013) (lf 99517413499013)) (node (lf 1908945) (lf 7600842277067709333544) (lf 1908945) (lf 1908945)) (node (lf 1941707) (lf 1157552657918656538) (lf 1941707) (lf 1941707)) (node (lf 3391797) (lf 111060741341206) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112711552868493) (lf 3277173) (lf 127556637229126) (lf 112711552868493)) (node (lf 1071961176664227982) (lf 7527091316375616405520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470404365078758056002) (lf 8043744286519220420662) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1684412239320891446) (lf 1157560360137310318) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 47832447049751) (lf 819738699561877528) (lf 9003083080138081812562) (lf 47832447049751)) (node (lf 3825639449) (lf 6346391615862070296604) (lf 3825639449) (lf 3825639449)) (node (lf 1777877) (lf 9372081028500401651824) (lf 1777877) (lf 1777877)) (node (lf 9445872513900345000124) (lf 84671790792716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386186381) (lf 837764093187670060) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325167) (lf 9371702681051725103134) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 1071945231530573838) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 8707809036785230168078) (lf 3162391) (lf 3162391))) (node (node (lf 22542605918217) (lf 1135023662652096579) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 9372080988917983051816) (lf 13893214411) (lf 13893214411)) (node (lf 16980484269) (lf 1157562554194542628) (lf 16980484269) (lf 16980484269)) (node (lf 3293511) (lf 9076861016248450646038) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 22541666230281) (lf 3293523) (lf 9224263834251578359834) (lf 22541666230281)) (node (lf 128104984289445) (lf 1135039055815114819) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906611405) (lf 9371900847131911159852) (lf 15906611405) (lf 15906611405)) (node (lf 17114718415) (lf 17248911468) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593105864873598986) (lf 3309947) (lf 130857453863016) (lf 9961593105864873598986)) (node (lf 16174686377) (lf 8043483061248158040088) (lf 16174686377) (lf 16174686377)) (node (lf 16443449557) (lf 9298140900131284402234) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445145505848) (lf 6125012661583527231496) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210772) (lf 783712101566103580) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107355) (lf 8043555121041219354652) (lf 12685107355) (lf 12685107355)) (node (lf 121510733439131) (lf 909815644542287880) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056893) (lf 8781541968785162420236) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550798350) (lf 1080959575597105187) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105529) (lf 9297996769550045495326) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 141303619682324) (lf 1827033) (lf 1827033)) (node (lf 3522845) (lf 891803990382395412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1812045835) (lf 3473761) (lf 8560199067492894195748) (lf 1812045835)) (node (lf 97318390243469) (lf 9297843639466133225488) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 9371783754641110941742) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818464107209818288) (lf 1157555959406379078) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 44531361898509) (lf 684626312694005776) (lf 8781560015069509140550) (lf 44531361898509)) (node (lf 16443220149) (lf 7895981166252251250712) (lf 16443220149) (lf 16443220149)) (node (lf 119311441649815) (lf 9298276018015710412876) (lf 119311441649815) (lf 119311441649815)) (node (lf 1702429936701104186) (lf 127552476479496) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 50031738740763) (lf 783713201077731358) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 7822257242551085383708) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 1157515273583230988) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 84671925010446) (lf 3318163) (lf 3318163))) (node (node (lf 1319065) (lf 1144014369366392867) (lf 1319065) (lf 1319065)) (node (lf 179226167271490) (lf 9150566932148176764958) (lf 179226167271490) (lf 179226167271490)) (node (lf 66528037642281) (lf 1157559254720086038) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375401) (lf 945866977925742612) (lf 3375401) (lf 3375401)))) (node (node (node (lf 42334217805837) (lf 3244397) (lf 137450094542886) (lf 42334217805837)) (node (lf 11142328850567594819598) (lf 8043492064049366286352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436448785) (lf 8855355988668131672116) (lf 5436448785) (lf 5436448785)) (node (lf 138555110105268) (lf 1071984265468428392) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 29139004497941) (lf 702645109250031640) (lf 9002956974950468698186) (lf 29139004497941)) (node (lf 16577454263) (lf 8043708241229526974488) (lf 16577454263) (lf 16577454263)) (node (lf 1777753) (lf 9371927890719907987540) (lf 1777753) (lf 1777753)) (node (lf 68727732019261) (lf 9224317867551502254088) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 981886983818403978) (lf 783718698635870248) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309023) (lf 8043744272225569259548) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 725162012908371982) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 135249460641806) (lf 3244303) (lf 3244303))) (node (node (lf 98967590576260) (lf 963883575726948387) (lf 98967590576260) (lf 98967590576260)) (node (lf 1908873) (lf 9371765736944066543656) (lf 1908873) (lf 1908873)) (node (lf 137454927315146) (lf 1157559254988521498) (lf 137454927315146) (lf 137454927315146)) (node (lf 3350935) (lf 130851950936086) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552966797) (lf 3252619) (lf 135253218738246) (lf 112711552966797)) (node (lf 3288719377) (lf 7896125277042280857616) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 9150666024534118629430) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 1126035157578367094) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252047979033116695) (lf 954846689523687448) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639513) (lf 6862900449926877265948) (lf 8120639513) (lf 8120639513)) (node (lf 1777817) (lf 10805583892) (lf 1777817) (lf 1777817)) (node (lf 69827243729007) (lf 7748371178268217606156) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 990895282853224602) (lf 927836086473351212) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1056831) (lf 9371720695450234617886) (lf 1056831) (lf 1056831)) (node (lf 14967070879) (lf 1157562552718147598) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 8707908115977032499214) (lf 3293463) (lf 3293463))) (node (node (lf 57727649128457) (lf 1080981565829988387) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698537163) (lf 8855247897879028072492) (lf 14698537163) (lf 14698537163)) (node (lf 132507057627309) (lf 17248337958) (lf 132507057627309) (lf 132507057627309)) (node (lf 3244363) (lf 7453223280784909303834) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548875) (lf 3391821) (lf 108861986488346) (lf 548875)) (node (lf 89464347826477860678565896) (lf 1144031961552699459) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928820162635) (lf 8043618180232095678508) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826572574767) (lf 1157559255793827878) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 130855440597066) (lf 7527046286980775231620)) (node (lf 3288670225) (lf 8043744265628499492880) (lf 3288670225) (lf 3288670225)) (node (lf 14631485651) (lf 8855355991966666555450) (lf 14631485651) (lf 14631485651)) (node (lf 139654554370230) (lf 7453124191697502322696) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 100066162573463) (lf 1080947480969109528) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416622761) (lf 8043492070646436053020) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905947) (lf 137449759055994) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186634616894) (lf 111060070252556) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 34636696870935) (lf 1116987273641484332) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564861) (lf 8043591150937750011934) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 141300532297748) (lf 14966972575) (lf 14966972575)) (node (lf 3490073) (lf 9076861011850404134926) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92918464454789) (lf 3359063) (lf 111061680865316) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 1144050653250650147) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028197556295) (lf 9371927868729675431980) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 16510099574) (lf 1974385) (lf 1974385))) (node (node (lf 96217938911371) (lf 3473789) (lf 135255768875116) (lf 96217938911371)) (node (lf 12483739828) (lf 6862900447727854010392) (lf 12483739828) (lf 12483739828)) (node (lf 52232641470487) (lf 9372062984415078187066) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812360920) (lf 7748371176069194350600) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972878685320454294) (lf 963856087936163868) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1126004373065261210) (lf 6862972507520915324956) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245001371) (lf 1157555955245629448) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105593) (lf 8707809035685718540300) (lf 2105593) (lf 2105593))) (node (node (lf 8191075032088930599054) (lf 1144009971319816227) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 581699) (lf 9298077834343338311710) (lf 581699) (lf 581699)) (node (lf 1810641) (lf 10805755926) (lf 1810641) (lf 1810641)) (node (lf 3178789) (lf 14093533204) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597722763) (lf 3195235) (lf 8560235096289913225252) (lf 9597722763)) (node (lf 846773498580074636) (lf 6715317483540607893520) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 9150512897748741242926) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867061) (lf 1071967772794011722) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072140) (lf 918813493921603600) (lf 8781695123058330501190) (lf 82209907429036952849072140)) (node (lf 65424633159703) (lf 7895990173451506008088) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 9150548944137946316878) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 137448081276936) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404369013426501148682) (lf 927828389891956766) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685058205) (lf 9297996768450533867548) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 945844441829752844) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 9002749776382260445198) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 1080966172667043898) (lf 29140078370853) (lf 29140078370853)) (node (lf 1777863) (lf 9298275992726942973982) (lf 1777863) (lf 1777863)) (node (lf 16712081641) (lf 10805788698) (lf 16712081641) (lf 16712081641)) (node (lf 3375405) (lf 1062964968028782612) (lf 3375405) (lf 3375405)))) (node (node (node (lf 95118293049483) (lf 3441009) (lf 9002920926362240368678) (lf 95118293049483)) (node (lf 131404458746023) (lf 7600833256674315042832) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712333) (lf 9372080995515052818484) (lf 1712333) (lf 1712333)) (node (lf 2023543) (lf 1126027460996972648) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678521868309) (lf 774702701744513048) (lf 9076897073632771997770) (lf 1243039678521868309)) (node (lf 135802505322663) (lf 9371909843336049639448) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 9298239996915272777818) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672121417788) (lf 9002650696090946486284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069845) (lf 1080956277062393896) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 9150666010240467468316) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 17248141326) (lf 6376087631) (lf 6376087631)) (node (lf 3522833) (lf 8781541969884674048014) (lf 3522833) (lf 3522833))) (node (node (lf 1324087980348203042) (lf 1117005965339246659) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 50033081278475) (lf 8855364989270316662824) (lf 50033081278475) (lf 50033081278475)) (node (lf 68726792233005) (lf 11006148641) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506497) (lf 9224263832052555104278) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 9463472261) (lf 3359055) (lf 129752707727386) (lf 9463472261)) (node (lf 128104447402149) (lf 1117012562409111619) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249052440094493458444) (lf 9150503889449974857772) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1648386740367253550) (lf 13557309514) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 25840603766799) (lf 3506553) (lf 127557442535506) (lf 25840603766799)) (node (lf 11879702697) (lf 5829873772398985314328) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 8855364999165921312826) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393785) (lf 738665108095533064) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 117659959279767) (lf 1134990677302861848) (lf 117659959279767) (lf 117659959279767)) (node (lf 16711622825) (lf 9371657643955939688476) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 88519813005320) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099734106334) (lf 130851279847436) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 52231030431771) (lf 810743594935025710) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 9150404802561591132190) (lf 2105535) (lf 2105535)) (node (lf 778321) (lf 127554154201108) (lf 778321) (lf 778321)) (node (lf 3277083) (lf 9224480000436622770190) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11342520453) (lf 3359067) (lf 130852890460196) (lf 11342520453)) (node (lf 1417261) (lf 6198790635077291409424) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 9298276000423524368428) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991998988336) (lf 909835987185123398) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 927828394321764490) (lf 3383707) (lf 137454926381166) (lf 927828394321764490)) (node (lf 1482805) (lf 9371657641756916432920) (lf 1482805) (lf 1482805)) (node (lf 65427317907479) (lf 9371873843126332932172) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854496202495295672) (lf 7748380183268449107976) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 32437673631771) (lf 1116978477548462108) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124061) (lf 6862999529118679597084) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 725157614727577612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 9529622542) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1144013269854748707) (lf 1318945) (lf 1318945)) (node (lf 1679493) (lf 9371873817837565493278) (lf 1679493) (lf 1679493)) (node (lf 2105561) (lf 945844442500841494) (lf 2105561) (lf 2105561)) (node (lf 3309861) (lf 16375513108) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624270987) (lf 3342691) (lf 111061815083046) (lf 13624270987)) (node (lf 1062952877763625100) (lf 7895909104260166680592) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8781650092566125297806) (lf 9298239972726016966702) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1675405039931916340) (lf 1157562556744679498) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 97316511015053) (lf 1080943082922860560) (lf 9224434995226674561094) (lf 97316511015053)) (node (lf 12416639143) (lf 8855256894083166552088) (lf 12416639143) (lf 12416639143)) (node (lf 135804116066455) (lf 9298140911126400680014) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578660539) (lf 8560199052099731406856) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 102815008776331) (lf 1080950779504255006) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091037) (lf 8855355975473992138780) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 1071945231396356108) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 108861181181966) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 1080976068271767587) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638143175) (lf 8855211866882985787432) (lf 15638143175) (lf 15638143175)) (node (lf 136355549880488) (lf 909815645750247450) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359023) (lf 91269531746326) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112709673787525) (lf 3539313) (lf 9224317884044176670758) (lf 112709673787525)) (node (lf 1071953480082833550) (lf 7527055287578597376016) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1712273) (lf 9150512902146787754038) (lf 1712273) (lf 1712273)) (node (lf 69826975031351) (lf 1157562559026380908) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650343447) (lf 810731499300347928) (lf 8781713144053909782610) (lf 30238650343447)) (node (lf 3825655849) (lf 9298275989428408090648) (lf 3825655849) (lf 3825655849)) (node (lf 1777879) (lf 9372081016405773746266) (lf 1777879) (lf 1777879)) (node (lf 139104664527037) (lf 82472767504396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280084) (lf 1144006672784883747) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292319) (lf 6420223629252828135454) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 945844441963970574) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 7748542316153569624078) (lf 3277077) (lf 3277077))) (node (node (lf 12215189671) (lf 1144027563506122819) (lf 12215189671) (lf 12215189671)) (node (lf 12175256454401242972170) (lf 9298239969427482083368) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1639378441399271468) (lf 1044925284308811812) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3211591) (lf 9002920917566147346454) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1155205) (lf 3195219) (lf 137449289236506) (lf 1155205)) (node (lf 128105521160359) (lf 1117024657037197347) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832738507) (lf 9371873825534146887724) (lf 14832738507) (lf 14832738507)) (node (lf 140203907735759) (lf 15570575464) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43433863536651) (lf 3219847) (lf 135254024044626) (lf 43433863536651)) (node (lf 11879686289) (lf 6862891440528599253016) (lf 11879686289) (lf 11879686289)) (node (lf 14832804051) (lf 8043744288718243676218) (lf 14832804051) (lf 14832804051)) (node (lf 66528305946681) (lf 1044909887320129544) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 31337759301641) (lf 711654505380560924) (lf 31337759301641) (lf 31337759301641)) (node (lf 67624193450011) (lf 6862963500321660567580) (lf 67624193450011) (lf 67624193450011)) (node (lf 104575551798932480008470554) (lf 10805641224) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445881518900173848766) (lf 7453376395475658784780) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 86440483642843358226989070) (lf 954858784151855150) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105533) (lf 8043618172535514284062) (lf 2105533) (lf 2105533)) (node (lf 729121) (lf 130852689133588) (lf 729121) (lf 729121)) (node (lf 3440925) (lf 11006148628) (lf 3440925) (lf 3440925)))) (node (node (node (lf 756688309946753156) (lf 3375457) (lf 7453376408669798318116) (lf 756688309946753156)) (node (lf 11068532865974057410596) (lf 7895891089861657165840) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 131405666967751) (lf 7600896323561772761134) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191877809) (lf 1157552660871446598) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 3506559) (lf 7748542346939895201862) (lf 1187857)) (node (lf 12416622757) (lf 9297915701458217795608) (lf 12416622757) (lf 12416622757)) (node (lf 135804250415315) (lf 9150666036628746534988) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727731871803) (lf 108860778528776) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738724379) (lf 756691601501478942) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 9371765730346996776988) (lf 4094009373) (lf 4094009373)) (node (lf 9224362949183415074970) (lf 1157507577001721868) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 82472901722126) (lf 3260675) (lf 3260675))) (node (node (lf 270353) (lf 963870381587218467) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 8855401012569777553438) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 1157554856673509398) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260711) (lf 1062958370958917652) (lf 3260711) (lf 3260711)))) (node (node (node (lf 24740957921293) (lf 3309929) (lf 130853024677926) (lf 24740957921293)) (node (lf 11142112670088899641358) (lf 6346391609265000529936) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965263) (lf 9372080992216517935150) (lf 7583965263) (lf 7583965263)) (node (lf 136905641074869) (lf 1108000967859552338) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850316) (lf 1143993478645309456) (lf 8560235117180634153034) (lf 7674638256168252850316)) (node (lf 135802102669479) (lf 9150503878454858579992) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 9372026966613175435342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084845) (lf 8707809033486695284744) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 837756402579759242) (lf 1144001175226703902) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228341791) (lf 8043708243428550230044) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1157562552583929868) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 129751902421006) (lf 3244301) (lf 3244301))) (node (node (lf 98967590600869) (lf 1135019264605519907) (lf 98967590600869) (lf 98967590600869)) (node (lf 1712265) (lf 9150368779262130241576) (lf 1712265) (lf 1712265)) (node (lf 2056431) (lf 1157554856941944858) (lf 2056431) (lf 2056431)) (node (lf 3424565) (lf 115458787917846) (lf 3424565) (lf 3424565)))) (node (node (node (lf 95118293049477) (lf 3309941) (lf 129755660517446) (lf 95118293049477)) (node (lf 1450033) (lf 9371765723749927010320) (lf 1450033) (lf 1450033)) (node (lf 1522263958689046594) (lf 8855401025763917086774) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1684415537855774774) (lf 1126030759531855982) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1252030385236410391) (lf 837753097467224088) (lf 9076870056433054236754) (lf 1252030385236410391)) (node (lf 8120639541) (lf 6420178592157042720796) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 9372081032898448162936) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513899808129212) (lf 7305604284502109274124) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572230797) (lf 918828887084204067) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 6862963501421172195358) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 1157555955648282638) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 8781596013080202592270) (lf 3211543) (lf 3211543))) (node (node (lf 57727112241189) (lf 1144030862041055267) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813212455051) (lf 7527055302971760164908) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906480301) (lf 11140382753) (lf 15906480301) (lf 15906480301)) (node (lf 3342663) (lf 9003083047152732979222) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 145137145610249) (lf 3342675) (lf 8707809043382299934746) (lf 145137145610249)) (node (lf 101716168319113) (lf 1144046255204073507) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738445) (lf 8043744281021662281772) (lf 14832738445) (lf 14832738445)) (node (lf 17114718383) (lf 15973228654) (lf 17114718383) (lf 17114718383))) (node (node (lf 87420906365067) (lf 3375485) (lf 134155988795496) (lf 87420906365067)) (node (lf 16174686353) (lf 9371648634557661675544) (lf 16174686353) (lf 16174686353)) (node (lf 16443482325) (lf 9371927876426256826426) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955257345633878072) (lf 84671522357256) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107210760) (lf 819740897712562204) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845873339) (lf 8855211860285916020764) (lf 16845873339) (lf 16845873339)) (node (lf 121510733373595) (lf 945844441561317384) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 9224263826554996965388) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550765582) (lf 1080959575597277230) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 9371783745845017919518) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 135250735710228) (lf 1827025) (lf 1827025)) (node (lf 3359007) (lf 909818389160312852) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033271307) (lf 3490145) (lf 8707773020082839044132) (lf 5033271307)) (node (lf 130304007577765) (lf 9371630615761105649680) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405532717255) (lf 7600977388355065577518) (lf 131405532717255) (lf 131405532717255)) (node (lf 9445818464106941382832) (lf 1107994370789785670) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 26939175854089) (lf 702640711203520528) (lf 9002920943954426413126) (lf 26939175854089)) (node (lf 16443154597) (lf 8043555118842196099096) (lf 16443154597) (lf 16443154597)) (node (lf 122609976631495) (lf 9372062994310682837068) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702428837122097210) (lf 129751499767816) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 50031738707979) (lf 819741997224189982) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107373) (lf 7896044218846057807900) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 10805673996) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 7305604285601620901902) (lf 3326211) (lf 3326211))) (node (node (lf 1319057) (lf 1144014369366499382) (lf 1319057) (lf 1319057)) (node (lf 1468220762757849154) (lf 9298140884738121613342) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 197920146980969) (lf 1107974029086474262) (lf 197920146980969) (lf 197920146980969)) (node (lf 3424553) (lf 1044946171204288532) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9887797121270329483274) (lf 3211631) (lf 7453376409769309945894) (lf 9887797121270329483274)) (node (lf 97318524477583) (lf 7527028265980833103888) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965201) (lf 9371864822732938641460) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982617780) (lf 1157555961688080488) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 46731190542357) (lf 711652306357305368) (lf 9076743951245441122378) (lf 46731190542357)) (node (lf 12282290327) (lf 8043744270026546003992) (lf 12282290327) (lf 12282290327)) (node (lf 5973401685) (lf 9372026969911710318676) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366109) (lf 8781695088973470040072) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 981886983952621706) (lf 918826688061136936) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228243487) (lf 8855419025868775440412) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 725164211931660302) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 137448483930126) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 981897974504865859) (lf 1368103) (lf 1368103)) (node (lf 15638077577) (lf 8043618178033072422952) (lf 15638077577) (lf 15638077577)) (node (lf 1941613) (lf 1107974029354909722) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 134150485868566) (lf 3375425) (lf 3375425)))) (node (node (node (lf 6346382602072256233604) (lf 3277175) (lf 137452242026566) (lf 6346382602072256233604)) (node (lf 7583703087) (lf 9150503874056812068880) (lf 7583703087) (lf 7583703087)) (node (lf 119861130461395) (lf 9372026953419035902006) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204310192311) (lf 1157562559697469558) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985504407) (lf 954846689523949592) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 7526983236581629083676) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 2105377) (lf 16711884953) (lf 16711884953)) (node (lf 69827243663455) (lf 91268860657676) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 8117414157133615939724) (lf 981879282807103532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499761) (lf 6715398556030482104350) (lf 499761) (lf 499761)) (node (lf 14967038159) (lf 141297579147284) (lf 14967038159) (lf 14967038159)) (node (lf 3326231) (lf 8781695092272004923406) (lf 3326231) (lf 3326231))) (node (node (lf 57728185999369) (lf 1117010363385823267) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 9150395803058917769260) (lf 13893197963) (lf 13893197963)) (node (lf 139104127393965) (lf 891803996489564198) (lf 139104127393965) (lf 139104127393965)) (node (lf 3260747) (lf 7748371185964799000602) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 141841429446666) (lf 3440973) (lf 111061009776666) (lf 141841429446666)) (node (lf 97318121824421) (lf 1080983764853276707) (lf 97318121824421) (lf 97318121824421)) (node (lf 59929625469003) (lf 7600977387255553949740) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856700463) (lf 1157562554328760358) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7527046286980976582788) (lf 3424633) (lf 134153975529546) (lf 7527046286980976582788)) (node (lf 7583703081) (lf 9372026932528314974224) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 9298077849736501100602) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7748272096877392019464) (lf 2039929) (lf 2039929))) (node (node (lf 117658348617879) (lf 1080947480969371672) (lf 117658348617879) (lf 117658348617879)) (node (lf 12416622745) (lf 8855148809891132719132) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 725156514947497992) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186097745982) (lf 115458116829196) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 52228882915351) (lf 1135001672419213347) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 6863008537417445982238) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 111061479538708) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 9003083042754686468110) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9731907717) (lf 3424599) (lf 115459727441956) (lf 9731907717)) (node (lf 8560118005452542083208) (lf 1144050653250650179) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 43435743043599) (lf 9150666019036560490540) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 17248993398) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113810124955787) (lf 3506557) (lf 137454792163436) (lf 113810124955787)) (node (lf 1491124) (lf 7895918115857467949080) (lf 1491124) (lf 1491124)) (node (lf 65426781003847) (lf 8855365009061525962828) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360888) (lf 91268592222216) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7969822190145161576584) (lf 981870486714081308) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548349) (lf 7527055294175667142684) (lf 1548349) (lf 1548349)) (node (lf 138003407855819) (lf 1157559253780561928) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 8781596011980690964492) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843104918) (lf 1144009971319988270) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 614467) (lf 9371864810638310735902) (lf 614467) (lf 614467)) (node (lf 2105565) (lf 17248206870) (lf 2105565) (lf 2105565)) (node (lf 3195173) (lf 15570108436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10403029131) (lf 3228003) (lf 8781596025174830497828) (lf 10403029131)) (node (lf 1062952877965025444) (lf 6862891436130552741904) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 131405532684431) (lf 9298086850338686091310) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528305913909) (lf 1157555959674814538) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849072136) (lf 927820693310562320) (lf 9003056051943247773766) (lf 82209907429036952849072136)) (node (lf 11437260579666835849238) (lf 8043564126041450856472) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 135804116164759) (lf 9298122896727891165262) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067032763) (lf 7453376393276635529224) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120407194837147) (lf 963857187447529502) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091061) (lf 9371783744745506291740) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1157540562351046668) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 9076536752677232869390) (lf 3514795) (lf 3514795))) (node (node (lf 1315075283132653602) (lf 1116994970222805027) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1908935) (lf 9372080983420424912926) (lf 1908935) (lf 1908935)) (node (lf 136905372803241) (lf 17248239642) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391789) (lf 84672461881366) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112710479093899) (lf 3457393) (lf 8560235097389424853030) (lf 112710479093899)) (node (lf 131403384938639) (lf 7895981161854204739600) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 8043618185729653817398) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 1071986464491683948) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1243039680132481045) (lf 774702703288090648) (lf 8781695129655400267858) (lf 1243039680132481045)) (node (lf 135801968320663) (lf 9371927857734559154200) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901657) (lf 9372026973210245202010) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 9076437672385918910476) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537051025421) (lf 1116985074618007587) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325087) (lf 9372026939125384740892) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 891801246435426318) (lf 8523604059) (lf 8523604059)) (node (lf 3178773) (lf 9002902898769591320590) (lf 3178773) (lf 3178773))) (node (node (lf 100617059377319) (lf 1135020364117164067) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175256455500821782594) (lf 9298140890235679752232) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1639378441600868428) (lf 11007172644) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3522881) (lf 7748542320551616135190) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 11074084997) (lf 3457359) (lf 130852219371546) (lf 11074084997)) (node (lf 97318121824393) (lf 1135026961187029027) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114947084) (lf 9298077842039919706156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648379043718479918) (lf 17248632906) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 43432789811215) (lf 3539321) (lf 129756465823826) (lf 43432789811215)) (node (lf 11879702673) (lf 6198808653873847435288) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262711230484) (lf 9298086856935755857978) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 66528440295481) (lf 747672307484491784) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1253401) (lf 1134990677303123992) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 6346436651858344083484) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 141296371138568) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099734106302) (lf 134149814779916) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 34636696838159) (lf 918829986596020270) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548473) (lf 9371765731446508404766) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 141302814277652) (lf 761945) (lf 761945)) (node (lf 3293467) (lf 10066509844) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10268844169) (lf 3473755) (lf 134151425392676) (lf 10268844169)) (node (lf 33538124849165) (lf 6346364587667236257808) (lf 33538124849165) (lf 33538124849165)) (node (lf 61029271330831) (lf 9372080991117006307372) (lf 61029271330831) (lf 61029271330831)) (node (lf 111225898279995991730552880) (lf 909835985037639750) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 927837190414786698) (lf 3408255) (lf 135256305746036) (lf 927837190414786698)) (node (lf 64324987297813) (lf 6346436649659320827928) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 8855419052257054507084) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 8707610875103090622472) (lf 2056315) (lf 2056315))) (node (node (lf 50029859676187) (lf 1134992876326379548) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107771) (lf 8043591149838238384156) (lf 8389107771) (lf 8389107771)) (node (lf 8191345281055680184474) (lf 1157503178955145228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3219847) (lf 909805195020632078) (lf 3219847) (lf 3219847))) (node (node (lf 270367) (lf 1144013269854871604) (lf 270367) (lf 270367)) (node (lf 1745029) (lf 8043735266125826129950) (lf 1745029) (lf 1745029)) (node (lf 1777825) (lf 1044923634303172630) (lf 1777825) (lf 1777825)) (node (lf 3326245) (lf 16509747220) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13624369291) (lf 3178857) (lf 115459861659686) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 8043483056850111528976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 9372026949020989390894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1675407238955171892) (lf 1157552661676752978) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 114910844559503) (lf 1116971880478433296) (lf 9003083073541012045894) (lf 114910844559503)) (node (lf 12416639127) (lf 9150404799263056248856) (lf 12416639127) (lf 12416639127)) (node (lf 9076798002144061571270) (lf 9371927887421373104206) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 9002920909869565952008) (lf 16846119099) (lf 16846119099))) (node (node (lf 120407194820747) (lf 1116979577059827742) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564735) (lf 9298077833243826683932) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1157559254048997388) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 111060204470286) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 1080976068271767619) (lf 95119098552453) (lf 95119098552453)) (node (lf 14564253833) (lf 9297933724652820332584) (lf 14564253833) (lf 14564253833)) (node (lf 1958125) (lf 1157536165243994138) (lf 1958125) (lf 1958125)) (node (lf 3457327) (lf 7453232285785140805654) (lf 3457327) (lf 3457327)))) (node (node (node (lf 95118293082253) (lf 3178869) (lf 111063962566726) (lf 95118293082253)) (node (lf 1071961176731410574) (lf 7600842263873569800208) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948497) (lf 9371873831031705026614) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537923154006) (lf 1157559260625666158) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 47830836387863) (lf 810731500307120152) (lf 9076861049233799479378) (lf 47830836387863)) (node (lf 3825655833) (lf 9372080980121890029592) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 9298276037806919712880) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345131228) (lf 7305586270103599759372) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280076) (lf 1144006672785104936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 8043537107742221467678) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 1157552657113350158) (lf 8523604047) (lf 8523604047)) (node (lf 3293461) (lf 8560199055398266290190) (lf 3293461) (lf 3293461))) (node (node (lf 12215238823) (lf 1117009263874179107) (lf 12215238823) (lf 12215238823)) (node (lf 12175256455500754599946) (lf 9372026945722454507560) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177901) (lf 1157552658589745188) (lf 16175177901) (lf 16175177901)) (node (lf 3227975) (lf 9076707893861119770646) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1351813) (lf 3227987) (lf 7453376403172240179226) (lf 1351813)) (node (lf 128104447402121) (lf 1117024657037197379) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980237) (lf 9150539918246993887276) (lf 13758980237) (lf 13758980237)) (node (lf 140203907735727) (lf 17248878696) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 43433863667727) (lf 3244411) (lf 137453047332946) (lf 43433863667727)) (node (lf 16174686381) (lf 7526974227183351070744) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206611) (lf 8855419042361449857082) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950943288) (lf 82472499068936) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 48929945346057) (lf 711654507528044572) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414197357364871227) (lf 7527046286976412385308) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 121510733439179) (lf 17248092168) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 8560181039900245147660) (lf 2105473) (lf 2105473))) (node (node (lf 86441664234464075638292494) (lf 963865983540813870) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515697) (lf 8855274911780210950174) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 141303216979988) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473693) (lf 909817289648668692) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1138699) (lf 3408225) (lf 8781541981979301953572) (lf 1138699)) (node (lf 11068532865974057410572) (lf 8043465042451602014224) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912858267791) (lf 8043618181331607306286) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107210014928) (lf 1062958374515998790) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9346855575561) (lf 3539327) (lf 8560199086184591867974) (lf 9346855575561)) (node (lf 16443187381) (lf 6420241640352802766872) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748119) (lf 9298239989218691383372) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827243499579) (lf 111059801817096) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 32437673615371) (lf 774706001822973982) (lf 32437673615371) (lf 32437673615371)) (node (lf 8389107757) (lf 7527109337371195686940) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956382669815962) (lf 1157509776025010188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3285391) (lf 7453160223793056235534) (lf 3285391) (lf 3285391))) (node (node (lf 1319071) (lf 1116992771199516707) (lf 1319071) (lf 1319071)) (node (lf 1468220762757849154) (lf 9371909846634584522782) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 23757078562) (lf 1071945232067444758) (lf 23757078562) (lf 23757078562)) (node (lf 3309863) (lf 1098987168514752532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42333143965709) (lf 3342697) (lf 134151559610406) (lf 42333143965709)) (node (lf 11142328850567662002214) (lf 6862900443329807499280) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436465169) (lf 9371765743541136310324) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 1157562557281550418) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252850312) (lf 1143993478645571600) (lf 8707809069770579001418) (lf 7674638256168252850312)) (node (lf 12819292327) (lf 9371864807339775852568) (lf 12819292327) (lf 12819292327)) (node (lf 9076798002144061472918) (lf 9372062995410194464846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084797) (lf 8781596009781667708936) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 981871590655615114) (lf 1144001175226966046) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8523341883) (lf 8043735265026314502172) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 88520215658510) (lf 16980353237) (lf 16980353237)) (node (lf 3326221) (lf 130851414065166) (lf 3326221) (lf 3326221))) (node (node (lf 94569275629700) (lf 1135019264605519939) (lf 94569275629700) (lf 94569275629700)) (node (lf 1908953) (lf 9371729708147047514152) (lf 1908953) (lf 1908953)) (node (lf 1958091) (lf 1071945232335880218) (lf 1958091) (lf 1958091)) (node (lf 3359031) (lf 127553416003606) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112710479093893) (lf 3162487) (lf 130855172161606) (lf 112710479093893)) (node (lf 3288719405) (lf 8043618164838932889616) (lf 3288719405) (lf 3288719405)) (node (lf 1522266157712302146) (lf 9150548930943806783542) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 140204444672215) (lf 1126034058066739316) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252047977422454807) (lf 918817891968114712) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825541145) (lf 6641539521041959993372) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 88520082333708) (lf 14564368537) (lf 14564368537)) (node (lf 9445872510601273245884) (lf 8781343810401557757964) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 846764701413228684) (lf 918828887084392492) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 516153) (lf 7527046288075924013086) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 1157559254183215118) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 9076743918260092289038) (lf 3227927) (lf 3227927))) (node (node (lf 57727112241161) (lf 1144030862041055299) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698520779) (lf 7527082324569524437036) (lf 14698520779) (lf 14698520779)) (node (lf 139104396091597) (lf 11141390374) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162443) (lf 9224470997635414523926) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 145138219352073) (lf 3391829) (lf 91270471270436) (lf 145138219352073)) (node (lf 128104447385737) (lf 1144046255204073539) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480269) (lf 9371909854331165917228) (lf 15906480269) (lf 15906480269)) (node (lf 16040714415) (lf 17248927854) (lf 16040714415) (lf 16040714415))) (node (node (lf 96217938927759) (lf 3391869) (lf 135255500439656) (lf 96217938927759)) (node (lf 8855234388183685070992) (lf 6198817661073102192664) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098999269854716114) (lf 9298239979323086733370) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775554793) (lf 8559982879317617229832) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107194376) (lf 837755297094647836) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325083) (lf 9297933718055750565916) (lf 12819325083) (lf 12819325083)) (node (lf 122610245066955) (lf 1157540562082611208) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056881) (lf 7748542315054057996300) (lf 1056881) (lf 1056881))) (node (node (lf 87421577519247) (lf 1116988373152940067) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105521) (lf 7600977379558972555294) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 141303753916436) (lf 2105567) (lf 2105567)) (node (lf 3408159) (lf 1044926379994693652) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1812062219) (lf 3514795) (lf 9002920925262728740900) (lf 1812062219)) (node (lf 103915460010125) (lf 5829873768000938803216) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 9371864819434403758126) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818463007429755056) (lf 945866977925742625) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 44531361882121) (lf 756683906732064784) (lf 9076707920249398837318) (lf 44531361882121)) (node (lf 134702591025317) (lf 9297933715856727310360) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068499) (lf 9372081008709192351820) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702429936633724986) (lf 130851011411976) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10404224882845128286218) (lf 837756396606275614) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685107357) (lf 8043618171436002656284) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 17248124940) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 90169483231246) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 927843783054745658) (lf 303139) (lf 303139)) (node (lf 14430101703) (lf 9371927861033094037534) (lf 14430101703) (lf 14430101703)) (node (lf 1621361844068098088) (lf 1157560354231730198) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457321) (lf 1071967769371164692) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9887797121271134789642) (lf 3244399) (lf 8707755006783841157158) (lf 9887797121271134789642)) (node (lf 131403519221927) (lf 6420241635954756255760) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712335) (lf 8855364995867386429492) (lf 1712335) (lf 1712335)) (node (lf 136355885252788) (lf 1157559260223012968) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 46732801155093) (lf 711652308504789016) (lf 9224317903835385970762) (lf 46732801155093)) (node (lf 16577388711) (lf 8855401009271242670104) (lf 16577388711) (lf 16577388711)) (node (lf 8120901719) (lf 9372081013107238862932) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366077) (lf 78074720927756) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 954855485616971816) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 9150566931048665137180) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 1157509776159227918) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 7453376396575170412558) (lf 3440913) (lf 3440913))) (node (node (lf 30239724216359) (lf 1080977167783411747) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874766020744) (lf 9297996775047603634216) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 68727060930637) (lf 1157560354500165658) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408193) (lf 135249997512726) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7526974222789667537028) (lf 3309943) (lf 115462277578826) (lf 7526974222789667537028)) (node (lf 3288703017) (lf 9371864802941729341456) (lf 3288703017) (lf 3288703017)) (node (lf 119861130461395) (lf 9372062982216054931510) (lf 119861130461395) (lf 119861130461395)) (node (lf 139654621749462) (lf 6124949611188743929864) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 118208171548823) (lf 963853888912646168) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639145) (lf 7600770212876601507868) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 141302814277665) (lf 1794139) (lf 1794139)) (node (lf 69826975227999) (lf 7305658327697637818380) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 990895282853224588) (lf 1080958476085461027) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 466993) (lf 7600842271570151194654) (lf 466993) (lf 466993)) (node (lf 17114587351) (lf 1318932) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 9076842997451894620174) (lf 3408153) (lf 3408153))) (node (node (lf 89462576903014139050622984) (lf 1117010363385823299) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14698504331) (lf 9297969755648862617644) (lf 14698504331) (lf 14698504331)) (node (lf 1135039063399170220) (lf 1044926383820439590) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3293515) (lf 9224110711864247484442) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 1138821) (lf 3457357) (lf 115459056353306) (lf 1138821)) (node (lf 101716168335525) (lf 1080983764853276739) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710733) (lf 8043699245025388494892) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438094895) (lf 13288874054) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1171471) (lf 3449251) (lf 135253487173706) (lf 1171471)) (node (lf 7583703057) (lf 9298275985030361579536) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158293) (lf 9371864826031473524794) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 8559928836122088685576) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117659959230615) (lf 1116976278524944408) (lf 117659959230615) (lf 117659959230615)) (node (lf 16711622837) (lf 9150296715071022415900) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195803) (lf 1157502079175065608) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711701987074490430) (lf 127552744914956) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 34636696870927) (lf 1135001672419401772) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 8043600158137004769310) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 115459526115348) (lf 778333) (lf 778333)) (node (lf 3162395) (lf 9076897040647423164430) (lf 3162395) (lf 3162395)))) (node (node (node (lf 92919001325701) (lf 3539287) (lf 127554355527716) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 1144052852273938499) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 52232104534031) (lf 9298239971626505338924) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129722695761) (lf 17249026170) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113811198697611) (lf 3539325) (lf 134156391448686) (lf 113811198697611)) (node (lf 1523892) (lf 8043492068447412797464) (lf 1523892) (lf 1523892)) (node (lf 47834326425623) (lf 9150512914241415659596) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812229816) (lf 7305658325498614562824) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320454280) (lf 1080949679992627228) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124085) (lf 7600842270470639566876) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 1125988426656464904) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 9076743917160580661260) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843104910) (lf 1116991671687872547) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 680003) (lf 8043708244528061857822) (lf 680003) (lf 680003)) (node (lf 1810593) (lf 891801246972297238) (lf 1810593) (lf 1810593)) (node (lf 3227941) (lf 15838576660) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13624254603) (lf 3260771) (lf 9224317882944665042980) (lf 13624254603)) (node (lf 1062946280693858444) (lf 7526974222785304559632) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297862) (lf 9371873826633658515502) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329169461) (lf 1107996569813041226) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849055752) (lf 963849490866397200) (lf 9224416980828165046342) (lf 82209907429036952849055752)) (node (lf 11437512784544570728486) (lf 7896017195049270280216) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804653068487) (lf 9371909873022863589454) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114816731) (lf 8781541966586139164680) (lf 17114816731) (lf 17114816731))) (node (node (lf 102814874558603) (lf 981871586225709086) (lf 102814874558603) (lf 102814874558603)) (node (lf 12684992669) (lf 7600977378459460927516) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1157552656979132428) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 91268994875406) (lf 3547567) (lf 3547567))) (node (node (lf 1315079681179164706) (lf 1144016568389754938) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1630345) (lf 7527046293573482151976) (lf 1630345) (lf 1630345)) (node (lf 16175145129) (lf 891801247240732698) (lf 16175145129) (lf 16175145129)) (node (lf 3457325) (lf 90170020102166) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112711552835723) (lf 3482023) (lf 8707809049979369701414) (lf 112711552835723)) (node (lf 855780697969049742) (lf 9150359758868735950864) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432081) (lf 9371864823832450269238) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 1157559260491448428) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1243039680132513813) (lf 783709901133471768) (lf 9076843034835289964626) (lf 1243039680132513813)) (node (lf 9076653869361651826838) (lf 9150666008041444212760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495457816) (lf 9298276025712291807322) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 139105067180221) (lf 9395404812) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237069837) (lf 1116985074618228776) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 9372080982320913285148) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 1157533965415399438) (lf 6376087583) (lf 6376087583)) (node (lf 3195157) (lf 9076689875064563744782) (lf 3195157) (lf 3195157))) (node (node (lf 100067236446375) (lf 1135020364117164099) (lf 100067236446375) (lf 100067236446375)) (node (lf 99739700883462732043010058) (lf 9371927866530652176424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1639378441600868396) (lf 11006910500) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3547567) (lf 8560199059796312801302) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1122437) (lf 3539279) (lf 134150754304026) (lf 1122437)) (node (lf 128104984289447) (lf 1135026961187029059) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249124504285802504204) (lf 9371864818334892130348) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1648386740299874350) (lf 14094180434) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 43433863553039) (lf 3187075) (lf 130855977467986) (lf 43433863553039)) (node (lf 16174686383) (lf 6346382606463792283672) (lf 16174686383) (lf 16174686383)) (node (lf 14564368595) (lf 9371873833230728282170) (lf 14564368595) (lf 14564368595)) (node (lf 66528306077785) (lf 9126969352) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13745439023113) (lf 1143997876691820568) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 6862945485923151052828) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 725162012505718792) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099733975230) (lf 135249326424076) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52228882882575) (lf 927837185984806947) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548465) (lf 7600896314765679738910) (lf 1548465) (lf 1548465)) (node (lf 729169) (lf 129753177489428) (lf 729169) (lf 729169)) (node (lf 3375389) (lf 909809593067159572) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11342585993) (lf 3490139) (lf 135250937036836) (lf 11342585993)) (node (lf 59926403915789) (lf 6420151563962208682000) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 7896026214343152943150) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111225898279994892218925104) (lf 1157536168196784198) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 927837191354318991) (lf 3441023) (lf 137455329034356) (lf 927837191354318991)) (node (lf 11363716799950966136868) (lf 6420223625954293252120) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 103367511432038939215151126) (lf 9298140910026889052236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979483) (lf 8781397851398063046664) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 32437539397643) (lf 1144000075715076124) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094074909) (lf 6863008536317934354460) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029675162) (lf 88520081440780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 1107963581577723918) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 927841584031490102) (lf 270365) (lf 270365)) (node (lf 14295867525) (lf 9371900839435329765406) (lf 14295867525) (lf 14295867525)) (node (lf 2105553) (lf 1157552657650221078) (lf 2105553) (lf 2105553)) (node (lf 3211559) (lf 16778215444) (lf 3211559) (lf 3211559)))) (node (node (node (lf 909811796654784651) (lf 3211625) (lf 127554489745446) (lf 909811796654784651)) (node (lf 1433647) (lf 9371648630159615164432) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 9298276001523035996206) (lf 1712209) (lf 1712209)) (node (lf 139104933028053) (lf 1157554860700041298) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6493974569610265067656) (lf 1116971880478695440) (lf 9076870049835984470086) (lf 6493974569610265067656)) (node (lf 16577405111) (lf 9371765728147973521432) (lf 16577405111) (lf 16577405111)) (node (lf 8191327264458147414166) (lf 9150666037728258162766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052860663316666) (lf 9076707886164538376200) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 120409073901723) (lf 1116979577060089886) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 9371864809538799108124) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 1107974028415385612) (lf 16980353243) (lf 16980353243)) (node (lf 3293449) (lf 115458251046926) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 1117004865827602467) (lf 99517145063557) (lf 99517145063557)) (node (lf 15637995657) (lf 6715398561528040243240) (lf 15637995657) (lf 15637995657)) (node (lf 2056429) (lf 1157540563290570778) (lf 2056429) (lf 2056429)) (node (lf 3506479) (lf 108861718052886) (lf 3506479) (lf 3506479)))) (node (node (node (lf 112710479126669) (lf 3195253) (lf 115462009143366) (lf 112710479126669)) (node (lf 8781505959783715618958) (lf 8043564121643404345360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 9371900852629469298742) (lf 1728595) (lf 1728595)) (node (lf 1684415537923153974) (lf 1108016361022341230) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 47832447000599) (lf 819738698689306648) (lf 9224435001823744327762) (lf 47832447000599)) (node (lf 8120639543) (lf 6198817663272125448220) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 9372063014101892137072) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131196) (lf 6125012663782550487052) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736230924) (lf 783720897659125804) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819226783) (lf 8855193846986918133790) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 1062938032275816462) (lf 6375989279) (lf 6375989279)) (node (lf 3326229) (lf 8560235084195285319694) (lf 3326229) (lf 3326229))) (node (node (lf 1384489) (lf 1117009263874179139) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 9372062974519473537064) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980484301) (lf 1107975679092113444) (lf 16980484301) (lf 16980484301)) (node (lf 3260743) (lf 9003074039953478221846) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1122313) (lf 3277139) (lf 7748524308352129875994) (lf 1122313)) (node (lf 97318121808009) (lf 1135039055815114787) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906513101) (lf 9298113870836938735660) (lf 15906513101) (lf 15906513101)) (node (lf 132507191861423) (lf 15839010924) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 9961593105863934074890) (lf 3277179) (lf 129757942218856) (lf 9961593105863934074890)) (node (lf 11879653521) (lf 7895909108658213191704) (lf 11879653521) (lf 11879653521)) (node (lf 16443416787) (lf 9150566947541339553850) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950812216) (lf 8559964864919107715080) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48929945329673) (lf 774704902311346204) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751533025091610) (lf 7600833263271384809500) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003542139091) (lf 891801246032773128) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056895) (lf 8707754992490189996044) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550798358) (lf 981880382318731310) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515681) (lf 9150422816960100646942) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 134151224066068) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 11140382740) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006739467) (lf 3440993) (lf 7748542328248197529636) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 8855121781696298680336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967695) (lf 9297996778346138517550) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464107210014896) (lf 1071965573770756166) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 26939175854093) (lf 684626310546522128) (lf 8707773038774536716358) (lf 26939175854093)) (node (lf 12685058213) (lf 7527046284777389129752) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415303) (lf 9372026965513663807564) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702429936701104218) (lf 115457848393736) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 50029859659787) (lf 783713199668355102) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107741) (lf 7600896313666168111132) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 738678858970333196) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 9076473702282449567758) (lf 3293443) (lf 3293443))) (node (node (lf 1319069) (lf 1116992771199623222) (lf 1319069) (lf 1319069)) (node (lf 179225630400578) (lf 8855419026968287068190) (lf 179225630400578) (lf 179225630400578)) (node (lf 1908841) (lf 1098966829831716886) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 1126008766681628692) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42334217707533) (lf 3178861) (lf 135251071254566) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 7526983229984559317008) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965261) (lf 8043618184630142189620) (lf 7583965261) (lf 7583965261)) (node (lf 138555110105300) (lf 1157554862176436328) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 7674638256168252833928) (lf 702645107102547992) (lf 8781596046065551425610) (lf 7674638256168252833928)) (node (lf 12819292311) (lf 7896134288639582126104) (lf 12819292311) (lf 12819292311)) (node (lf 9076798001593970114710) (lf 9372081009808703979598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 9076743914961557405704) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 981886983952629915) (lf 774711499381112872) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309039) (lf 9371900838335818137628) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 141296773791758) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 134149948997646) (lf 3162383) (lf 3162383))) (node (node (lf 98967322140804) (lf 1144026463994478659) (lf 98967322140804) (lf 98967322140804)) (node (lf 1777801) (lf 7896026211044618059816) (lf 1777801) (lf 1777801)) (node (lf 2056395) (lf 1157555956453589018) (lf 2056395) (lf 2056395)) (node (lf 3359035) (lf 129752439291926) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112711552835717) (lf 3211639) (lf 134153707094086) (lf 112711552835717)) (node (lf 3288719401) (lf 7600977371862391160848) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157846519874) (lf 9371909859828724056118) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204444672183) (lf 1157562559563251828) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1252047979033067543) (lf 927825091357073432) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639529) (lf 6715326497336932417564) (lf 8120639529) (lf 8120639529)) (node (lf 2040025) (lf 88520216551438) (lf 2040025) (lf 2040025)) (node (lf 2089087) (lf 90169349013516) (lf 2089087) (lf 2089087))) (node (node (lf 990879889489084556) (lf 927836086473162787) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516145) (lf 8043555122140730982430) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 1107974028549603342) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 9224317870850037137422) (lf 3277079) (lf 3277079))) (node (node (lf 57727112224777) (lf 981902372551442467) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 7822230229749414133804) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 11141128230) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195211) (lf 90170288537626) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 145138219417609) (lf 3424597) (lf 7305658340891777351716) (lf 145138219417609)) (node (lf 6789194545579406164104) (lf 1135043453861691427) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8707854109071898132620) (lf 8855419034664868462636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773255855) (lf 16375881844) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113810124972175) (lf 3416479) (lf 130857722298476) (lf 113810124972175)) (node (lf 12550856885) (lf 6346391613663047041048) (lf 12550856885) (lf 12550856885)) (node (lf 1761367) (lf 9372026955618059157562) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 90169080578056) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119307280507017) (lf 918820090991370268) (lf 119307280507017) (lf 119307280507017)) (node (lf 16845889723) (lf 9371720694350722990108) (lf 16845889723) (lf 16845889723)) (node (lf 138003676356819) (lf 1157552656710696968) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105599) (lf 9002920912068589207564) (lf 2105599) (lf 2105599))) (node (node (lf 122606218076303) (lf 1116988373153112110) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105505) (lf 8043699237328807100446) (lf 2105505) (lf 2105505)) (node (lf 1826977) (lf 141304022384660) (lf 1826977) (lf 1826977)) (node (lf 3490079) (lf 13288128532) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033287691) (lf 3539297) (lf 9076707901557701165092) (lf 5033287691)) (node (lf 130304812884133) (lf 6346382602065745772560) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439694991) (lf 8043708253324154880046) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007157) (lf 945866983227408458) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 774698305241579536) (lf 9224281872839343685702) (lf 44533509398537)) (node (lf 1098981675520925860) (lf 9371720692151699734552) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631447) (lf 8855392031758801862734) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114833147) (lf 134149546344456) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404368998033204142090) (lf 918821190502998046) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091067) (lf 8855274910680699322396) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 891801246301208588) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 7748371179367729233934) (lf 3416479) (lf 3416479))) (node (node (lf 319523) (lf 981886979388497978) (lf 319523) (lf 319523)) (node (lf 14362984647) (lf 9150666011339979096094) (lf 14362984647) (lf 14362984647)) (node (lf 197919610052648) (lf 1125988427595989014) (lf 197919610052648) (lf 197919610052648)) (node (lf 3506473) (lf 1098989367538040852) (lf 3506473) (lf 3506473)))) (node (node (node (lf 95117487743115) (lf 3285391) (lf 7748542329347709157414) (lf 95117487743115)) (node (lf 131403519221903) (lf 6715389541134645952528) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948559) (lf 8043744285419708792884) (lf 16174948559) (lf 16174948559)) (node (lf 138554908508340) (lf 1108013062487457896) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 46732801187861) (lf 756688302966595608) (lf 8781695125257353756746) (lf 46732801187861)) (node (lf 16577388695) (lf 9150548914451132366872) (lf 16577388695) (lf 16577388695)) (node (lf 5973401625) (lf 9372026971011221946454) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419772) (lf 7305550241306580729868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944730714125) (lf 963862685005709347) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341855) (lf 9298140883638609985564) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 1157516373229092878) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 8560181040999756775438) (lf 3457297) (lf 3457297))) (node (node (lf 1324083581899038754) (lf 1080977167783411779) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1663051) (lf 9371783751342576058408) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1157562553523453978) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440961) (lf 137449020801046) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7527046280383705464964) (lf 3342711) (lf 127556905664586) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 8043708236831480463376) (lf 3288702993) (lf 3288702993)) (node (lf 14363033811) (lf 9372080996614564446262) (lf 14363033811) (lf 14363033811)) (node (lf 139654621749430) (lf 76974940848136) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 118209782161559) (lf 981868287690563608) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 7822131141761518780444) (lf 12416639129) (lf 12416639129)) (node (lf 67626206978075) (lf 141303082745889) (lf 67626206978075) (lf 67626206978075)) (node (lf 69826975227967) (lf 7748380185467472363532) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1302559) (lf 1080958476085649452) (lf 1302559) (lf 1302559)) (node (lf 1056825) (lf 7895990176750040891422) (lf 1056825) (lf 1056825)) (node (lf 14967038111) (lf 2105364) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 9224416950041839468558) (lf 3424537) (lf 3424537))) (node (node (lf 89464347826477860678582308) (lf 1135024762163740707) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 981897982156300426) (lf 9371765739143089799212) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1957999) (lf 1071947981584711718) (lf 1957999) (lf 1957999)) (node (lf 3342667) (lf 91269800181786) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p34387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8463f8051018e1d6c3ae875f0e7e1d043a187910f8a1dfc3f0883902360644599807917fe177c19a8234832303a4390871f18fe1c542ce839f0716152419b859502da0e040c88129034a2e328e4d1d723c647228ebc71f0e4631f42d5839f0732475a8eec0670011472638f872318fa31bc270872118fe19043928c7b23c2177463385df17fe018c38a839d07261a6c44287410eba47ac68f91c91a4a29cc143866123ba09340e585caa3d71c7c3918c7d18de13843908c7f0c821c5434d88890e861ef444287410eba1c9463d91e10bba319c2ef8bff00c60e741c991e723ba09341ec81c11cba080c33081cb17b14776028807114e606cc8ee51e180c647828f4c2f705f22f640188acea3cf0a141438bd9005e29ca8f2c5ab073e0e6409351e380c61c7c3928c7b0e4231fc1d48c670bba478669083d91cad477e14391dd88b6031a8edc28708b618ba8ecc3310dc9475e17b82f917b22b3c8eac031024d474e19b85490d361b948e8c883239f227c44e51cd824e2b3a8e4c5af073e0e7403880d6a37f1e1462a4e5b8c56021c2ff826c98631c8438f8c7f0e4646fc63e478583960afa039c7470f09018e72d8c310e4201cc31f871f0bb61c9420e85fd00c6319a8e1c02b0011396e3918721186201cc32b8725073a0e4c12191ca98631c7c39185cf0ba2173463e872118fe0e4c1c591c923861904637801505520c8c8e791cd1cb646bc61851cd8e3e1c8463f872318fa470c3208c6f23921c9463d85b9239a2f626cecd9d0d0e36328e7c7250e461c842e591cd8396472e1d485fca387472c39287212385472e8e485db0e3e1c8c63e872518f61c8463f87150b4a0e7c1c9817d1666152419b86e5113a1cfc4308e210cae0ea42fe8c670396115c5ec82850b7218ba8e4c71f0e4631f43908c7f18aa19648e3c6431c4147163598dde98db31b42b78b8ca387090420e85fc80e70e641c982bf0549018e38f872518f6115c3908c7f00a2470c599806300e600228e1c5450e2a0cdc37288a30e86201c20751c1911e21028dfcc6f0c823882618c71f0e4a31ec2d7859d073a0e2c2ff826d089630c43028c6ca37b16941cf839302f946ee19082a8a3730e9401f83e8a36f01240ad51b58642054a8d9c19d02a91d2e447874a83c71ebc0f151b189860efa8d7c049001146b615681c8a3571c7c2c085b2a3530d940a581a6963b17143554b1396260cb41948b1c96272c4c19a8b42a30f16748c351a7871616740d351a5828e00228d1c1b702f146660db8551233146868bb856ca33f06dc19e83610741467623f852ca3370a2412451998aea16ca8cbc4f10939465622e8575232246242d983ef09e20ec231ec72508d218f28c9c7250c7946462a5854d0761463e3ee8380a31b1894306518988ba46242d95177a2ee0e028c5c1cb045146261e18448a30f11242ea844ca30b011403d51838e8e20fa8c0c741110945fe44f87c4a2fb227c40e483b8e8a20ec2ca517b866a45e62a285e3046e103c3e48809907a20228bbc7db115322ac454477391261dca8bad0470a1641028b9c4f70d511e2643c8788a2e30c7c8b7c2d5055145b62e486aa9a6f0a441a081cb1a7234dc1d0516b85220d040e58242a2d306e48b085ab0741459e0b782b10f261f4e44387d2a2cb0d0414883a0834306d40d04a9d836a06e454e51639bea37e41d047358e6a1dca6bfcd7d1afe0e82092c1b909f204928b0c1b90249457e0da836503411ec639488148f1b1e34418889889471ec443c87588943128c25085948faf1c24341470791561f5a2b6c7170ada1c1a8aec7170e0d456e44f8790a2b30e0443288670fc1455e40a915590f22252411c8ab1045202e455880a90af223c42b51538f5e077a421c8430b6945463d9877790be1dda8a7c7250e421c7c66b860319a145361288d62a2970e741c99149802a1fc6009824c8f6f20c43f8473d8e7a1eda8a3c7b707761cf43f95145874e1fe28a1c4c3021545061d181bf0e4a1c8c2e581ef076e077c423c7f110621ed2399c7330009205e00780088ff30eec23b87ad8fd61cd644988128e5321e43fc47278e4e001232dc73d0f5911d61d387230e4216d442088470e521cd43d18817038e11d415584850cb544fe0098415076144561d384748283001488a81c881cf00e40af814101ce1e1e3c38765911e1d9289ec03902be050289ac1bf226920664188818a27344e42da513b8b6a11d489cc847226f217c40b47af8b6a1ebc4498842a26b09440f1513380260022898c4230c4a3292897c15f01cd44b642385b4a257223c3d15129874a06fc3985127874a1cc2397c8790e5d44963348cd4a2471c8c39082bb0cb12fbe88f83ec8ffb20c43fe4be9802644425e9c7250e461c7c5f78be90c062f4a398c3eb0ff21cc4890c72f0009447e88387f8a23b44243fb511b8e461c7c260867ca2330e942da472d8e5a1eba88bc5d71c1a445c6e247398b6a212439bc7390e6e001288bc041074a06fc2da88490e721cdc0df8004a22b1e8c447872680bb0104117840702be0172889c00b2223010c004510f877644363f5872d8e5a1cae3958004a217210c884c8930fd5441e3989105908a16d2881c67d05be133a880c4c3090543fe2f085e319c543f644987aea1f70e8c1d28e2ea1f306fc6fc50f79c2a07cc6f450f5837e078a238c3a708e1) (ReplayFast.packedGroup 6 0x1c9439182150b9501b656a8b4f00da163c2d2839f07260024633804502f2020a5d2c7470ec52d3e0098ad5873a01b438f858f0e4232f43928cb70726093460785df1c311f1600c8d1e8f8701b43e1858f18cd1f0e036858f0e3e1c8c65d8721197a1c9465b839d0732303c2ef8e570b722f841148017005e00ac53e8c55169e46f4392871f196e29f422d858f0e4232f460785df19fe0cd4140806d0e2a014403f8e5b018e011c022875b18de1cfc44e86de876b0ed411bd10b0b6901b6391871f19761c9465b806d17c216e470a87230e4a172c036cc3d00a2070438f8721197a1c9465b806d002e00bc53e81b3050e116c063875b0e7e1f143e18c5b0396303c2ef8335046d1f0e38f806d00622b540178a7d0e4632ec3908cbd0c86321a036cc3d00221c7c3918cbb0e4232f42d2839f072601b43218c5b0396471c041c5af073e0e74042808300860352036cc3d002201440e087230e3e32ec3908cbd0b5e16ac1cf839d0732472453e80d5008601b45a780830a920cdc0e58c5b05e61f0c06c91be8f8706bc8b3406d8b5e0e741cf80d5010e30f402881c10b1e1c7c3908cbd0e4a32dc38a85ab0b4a0e641c9806d181e0a042ef833519fe348411b87c30f8e1d243a1879b1146049c6c881790dca2b5408781290b0e36cc0ca819d1749472661e80110b4a0e7c1c980b32392072c042807f23c701140bc51c98e3e16ac1cf839918b646fc643c71f187a00442d2839f0726321c06c8b4f238f05e43e8c04500110abe39f87d1055d321e391871f197613941798721197a0cc43928cb708b60a1c0d98c3d00a2070438a859d073e0e2c15887d10e7e1d6c3be87dd018604641c0808701d206340d48ba4987b163c1ce839304921c7c3918cbb0e4a32dc61e85b917c2399c53e858f0e4232f42d2839f0726303c2ef8d4900a6321a733c5af073e0e7401780d6990f05f45a74c3d990e1c7c39187250b4a0e7c1c9817d169e172c38f8c3d18b6321c2c78721197a1c9465b85af073e0e740e581cf043a303c06b8c5514f932ae39287230416172a61ec58f0e461c7c65d8721197a190c61e91231ccd30f638f8721197a163c3928cb7073a0e4c61e4c878726163c1ce871f0e4a32dc3908cbd1cae30f62ef8249181d210642085b48b1f1c8c38f8cbb0e4a32dc39085fd0b1e30f48b585cb17c216e470a4c3d8e421c7c3918cbb197a316c61e91c698db1c843928c6d0bf930f639187210cb1163e02887210e4a17f4120858f002e396c2ed871f196e1c542d7859d073a0e2c2e685cf0ba2321c5a7806d14fa06cc143845b018e444c3b0826d08961d1461e8cab10d218143154e5b8e461c7c65d8721197a0e641c9863f0c860afc62d4cb18f22227c3be458f8e461c7c65d8721197a163c3218e5b18b5163e39087250bfa090438f839d073232c4114858f17c132c639087250bfa01442ed871f196e1c542d7859d073a0e2c2db85cd0b9e17446438b4f00da29f40d9828708b618bc43487450ec2030c043826d089630f40478caa990f1c7c3908cbd0e2a16942ce8393071606bc2a483370dca22943a2879702da04a41918531190e04cc658458f8e421c942fe85db0e461c7c65d8cbd196e1c5417b82850b7247240368b4f0a920cdc8e986e50b1e228c31791d78e8621928e4c7230e3e32ec3928cb70b720a1417b85db0e2a16ac1cf839914fa116c31788630e82221434d84e5237f049c56a4c7d873231f272dc72107321c942fe824118fb0e4c63dc63f057d31be356871f0e4232f42d2859d07260e2c1918531190e1acc6584c6d873a0e4c1214c67873a0e4c1224c5582ba08ac2ef8053010a3522618c7250e4600c42e54bff845207aa5ecc00b00112cce00a800894e70054007822886f7070415f4191843a075204ec1cb0489018e2d78191002e16ac03183dd0b6e1c7c3928c7b1666319c22b872118fe17742a2872318fa1c541cc8393186201442078803100e1cfc3a18861114618bc1bd8281050a1b945ff8bd90c7e190c8df406380c61c7c3928c7b0e4231fc5998c670bba33fc22b85450322005c3918c7d0e2a0e741cc838b078a395c2dc8bd9044e07b46188051081e4724401873f0eb620d44308595013a29cc1438e5b0185027638f85af073e0e7406a80a1013a31b2618c71f1666319c0c880170b5e0e7c1ce80d7186229ca599c191002e018c38f85ab0b4a0e7c1cc839318aa0ea41d58c6f1b22049c56780db166605f40328008a39b1c8c3908656a393064400b871f0e4631f42d5839f073213948e64c558e421c7c63f83ab0e4a31ec2ef8bff00c60e741c991dd04910646031871f0e4631f43928c7b0e4231fc1ce8399239216dc2dc8bd90322348411485df0bba2ffc63381cb0752315433086431a49064638f872518f61c8c63e91c90b722f643908c7f23ce00c40178acf14e606c422d819118ce15142ee8c3100a2031c3ad873f1006103a618c71f0e4a31ec3908c7f0bba018c6a4805523c5064638f872518f61c8c63e91c90b722f640178a7300622b3c8f491e703220ea48eb8c3117fe014c8f1d1bd16654786026800898631c7c3928c7b0e4631f42dc8bd900c61c841ce8393049a30c40e58660a3af1c8438f8c7f0e4631f4637864100c61c9463d839d072635246a685df0cc22ffc0e5824c83231c7c3928c7b08b61c8c63e84e50362)) (q (ReplayFast.packedGroup 6 0x2a1401680d680531c7c391872519de00a417b819317d900a638f8725016e318405c8cdf0fba06bc390871f0e4a33c419b871501760e0441a85ab073e0e640938029073e0e642d5812700121c7c391872519de13743908cf10a9206bc0cb87150b5e167407d8bc10ad60d6c2ca8c4d08b2115456a8cd3014e0fcc1e3844881f71c9438f859d073e03ec031834f06ae327c62680a32351064e1cf83990b56475205cc71f0e4a1f743908cf1066e06bc3918cef0e2a03f407f8bc100c60bbc1ac83810b560e7c1cc80b9024d02ee0cb87250e3e0a0c13f8bed22d630a205cc7250e3e00b40188a8505062fb205bc7dd0f3a1df4390871f0e4a33c419b81af032e1c8c67787150b5e0e7c1ce82f3058a2ba405c858909ba337c8ec80fd01fe2f0403183590702066c04380d3150a02ec392871f0b560e641bb8283016e2fb40cd8031178203f48b040bb8e3e1c943918cef0172137466f85890efa0b1457482f30fba1e743908cf1066e06bc0cb87151a6603f407f8bc100c60d641c0819b050602ec5f680311a0d02e638f87250e4633bc3be82c515d21d6c0d785ab073e0e643a480df024e336c00b80b9005a2a146bc8193018d35e60cb8459032b0ea456a41938e4a1c7c141803117d902e61cf83990e3e1c943918cef0efa0b1457485ab0e92048c179872119e2190c38a88830d2e1f743ce8337035e065c2d7839d02be02e466f80fd01fe2f04031835903260e0404380b71af102e641a879d0e421c7c3928cf10a9206bc0cb872319de1c542d7839f073a19a403180fb178215ac2ca8195010e02e46bcc0d315091d2638f87230e4a33bc3908cf10c861df41628ae905561d246cc87210e4619841cf83990b56049c1d4871f0e4a01b402a802d15091d260cb8d30858b0bcc0d784e501b204620cbc7210e3e1c94678872319de01440cb8ae90362139417c82c518c21d248f18d5f8b4a0e7c1c98d5d82f2319e00987d08f8706c42a480d91b211d26392871f032e2ba48f38bc1058a318400985a5073e0e4c0048043008a35e406c8d7b0302355a162c0130e3e1c948f38bc11abe1c8c677819715d20be427280510e4233c42d585a50b3a0e7c1c9874923da1f0c8918009008601148f5817916ca152419b8c6701b6336c16280e901da03ac66f806309a211e414f8ce50d9e327c09691c4858b1c7c39283930b4a0e7c0098d5f0f860024022817916ca011c31f91e717820144162806305b60a7c6d0812b193d1f0e00987c300121c7c39291e7178216941cf8393008601140238d7502f237640c08b651b8236e23e1cd5f23da1d24009871f0e4a479c5e0819715d21c84678872319de16ac2d2839f0726190466d849d00122fa4022804702f22d946ae8ddd025604b464f8ce5053e11e403187c319bd37766e886871bb936766ce8d98a3db1c8c38f82dd0cfd47ae392871f0b5e0e7c1ce8399002e08a406a8bed00322a123a4cd5f07320e4c65582bf1abe32ac2db871f0e461c94677819715d20be427287210e2a18fc34d86570b1e220c39f8803078a0ea4390871f0e4a33c40368545002601442d785a5073e0e741c9800917d2011406a874902f2021420785db04891ef643387bc98cf06c463351e98e461c8424b86568eff221c3bf51e798aa44ca8f1cb650a9203646c88cb10231469e3ef83809a4b34940878d9898ab0e7c0218c549abf004c00487250e421c7c1cf839d0716010c0228d5f04ce469c6268bc101162a14030805f230f01b42fe8b4f1c3135e60bc8b649abf1c8438f872519e216942ce83930716010c02280471abe445c19185311af2327c3598ce49c071c9438f85af230e18823cdc1b1023a031c3c7c77f110e1d723a4c71f0e4a16bc1ce839f01aa2a142ce845508b2334c0368745882a11220cbd1e723b203a402887250e3e16942ce839f073a0e641c9838b0012010c022804723c6469c5b28bc11aba0b1403180ff19be15ac0cb812d19ca14c488b82db22c5065e390871f0e4a33c419b8549035e1c541c9838b02da1e3c3cb87490e8a1e6c45281970dc20d4c3568323193d0b16390871f0e4a33c419b8549035e1c542d2859d06b20b140b6878f0f2e1d243a2879b114a065c37085670d5a14c467242c586b21c7c391872519de0bbc3908cf1066e152438a85a50b3a04b467285310d5a445c37082c511361f5645587d49b831c8438f872519e20cdc2a4839f234e2f04074872319de1c542d2859d1bb235d4096818719ca14c435691170dc2380c44d82db0e92018c3ea82ef0589357638f8725073e469c5e0872119e21c8c67785ab0b4a167431f86410c86336c630849d1aba042c24182db053e14c464f9117025637026aec71f0e4a0e7c8d38bc10b5e167423c84c319ca11240968cd31aba37342128dc8a3cf16ac1cf83990016049a8f1c5a5073e0e4c8f151d9873e0e642d58122a393222c8dfc83d0f05459e13d862e9cb7012c0044db381fe45826c8c33702dd3486392871f08ae11446694cff8c86476265dc39d0732462a3e2c5b90f8932de3bf8887106d321e3a1875e98df22ac3cd4c67823a32c40b74877912621da62dc20903ad315602291a697c3319c5a7c7250e421c7c5a78be119e130f606b8a84981f1c8c390871f19e619a46704be18bc230b25a7c7250e3e17742f18c288f8703ac3348dbc80db1f0c1ec806c8b1f) (ReplayFast.packedGroup 6 0x116c2dc8e4d1c661e5c34a88850cae221c1d4875d197a015406347978e421c7c2d5859d0cc612942668ce08f271c8c39082ab0cb11d0e2a48d910e861b923c8c4c30209064e3928721032601b23bec0290e421c7c2ef805316cd0fde390871f181e0fdc670474783620be4272811923921a6a3a1c8a50e8320f43cb43f781de36f21f9c5d70b9e107a1abc35716c22d1409c8b0a86af0d5c5cd812d19350ebe6a38dd102be363204dd12301360fcc05cc009075e473204dc39d0726026c05c42ef8e8e1e8205cc2ef0b4a0e4c1cf80b902f61c9439187210cae472c02585af0b4a0e7c1ce841f032e0f1c06b42ef8b4a0e4c1cf80b902f616bc1ce80d305de013c1fb81978e4a1c8403685fd169e065a39fd1590c5d137601487230e3e328c2dc8bde86af04cc0958bbc85df02e41ce8393009e03ee2e88248817316bc2d2839f073a0e4c07d804901a605f405d806d0172065e38f839d072635241248195832a293c02c8a68832b015402b8b1e81770ea48e6409ba246090a014c7250e3e16941cf8393032e00a40be8b648053065c38f87250b5e0e7c1ce839907260e2c01480e90136035c8b48a8515d202ec03680551a0e043c69841938bfa2d3c6a440bb8e3e1c8c3928cef0e4233c41ab80bb0e3e1c941ce838b07260e6401480e9013645a46928ae8817716bc0cb82ef0b4a107c2ed871f0e461c94677839d07160e4c1cc802901d2026c8b48ae905f213941cf80d7150a1c8467883370a9206bc38a85ab0b3a18fc8f486e5113a1cfc41a88830d2e198c2688cdf095212ac6a28d1d017a165205cd12318d9026e0d787210e3e1c946788549066e1d0404d816d05de065c2d7859d073e0e7400780bb00da01541e380b9150a173406984470012334c0248dcd1b92108c6eb40bb8e3e1c9400b84dd0175026e38f8725002e137466d8197032a1c8438f872519e215243ee8ae90e4633bc272800f0f2a1d0c40387910e7e20d417781af032e1c542d7859d073e0e741e381930efa015405c8a850b9a034c223800919a6348404d85950ade2f023bec5af0b3a103c6a48d210b9a111a0c9c393032e0e742ed81928eb737342038d348e830bbc01480e90e4a1c7c2d2859d073e0e2c09481a5178204ac0968c9f19ca1b3429844dd85de00a407487210e3e1c9467883370a921c8c67787150b5616942ce839f07320e2c32084e109ba04a40d28bc1025a3394298852d0d5a11bc37088a10e82207c24580db0eb5137638f87230e4a33bc3908cf1005203a419b85490b560e7c1cc875b09c206bc17c80db023a32c40b542ef89ba0bbc026881689bb1c9438f82ef025213743be8cda89bb1c7c391872519de0e741c58393073200a4074916915d213943908cf1066e15240d7864101b605ac26e87928efb0bbc02683ad00110bbe01480e9032e1c9438f859d073e0e2c0d28bc105de339409685671a6a1f7457480eb00c61df406c8c61103a175c6ef481d8e421c7c3928cf10d660a7c64f477d8e3e1c8c3928cef05f213943908cf1066e15240d781970e2a16bc1cf839d02d61e4439f877d106a04742ca8017017a30f2177c02901d21c7c39285ab073e0e643ad82ef0e3e1c941c5859d005203a41cf81a5178216940768cdf103a336c23c85d70a5d207606d8d7a8fbb00a407491d885df1c7c392838b0b3a00a4074839f034a2f0409582ef193d1d6e0918ae88e930cdc2a486e123a21a5a26ec741103e12321f9c393073a090c3928721230d0bbe1c9838b016f175c19140298e421c7c3928cf1066e15243918cef0e2a0e641c980290e7e227405b82ef0bb633fc3728c7b18c10bbe0cb8d3d05de1c7c392819707260e7405b824d185208bc6f442ef8e3e1c9405b80290e7e22743908cf1066e15243918cef0e2a33fc3728c7d18c102de014873f113a200c390871f0e4a33c419b8549032e1c542d785a50b3a0e7c1ce80b7001a0bbc2ed86e30d5a0fcc03685cd0ba20f1c2238cd31a42102420783e100aa33945428531235e034a1f9c7250e3e1c84678872319de0cdc014873f113a152438a82ef0bb61b941abc64101750bbe05b800d00521cfc40e87210e3e1c946788549032e1c8c677839d07260bbc1d48cdb0c82138424680db15d200c412481d485df01b40cb839d072602e40c98d488173065c392871f073a0e4c02c80b8832709245a740fb8bb616bc2d2839d07260134124841f169e01b205cc249185102de38f87250e4233c4014873f01721c8c6778643016e318205dc3a919b502de392871f016e336c2d7839d073e065c06b8a8510061c8467885490b560e640938ae9075201b402a84590176103a05cc7250e3e00a439f80b719b616bc1ce839f032e035c542889d0f221c8467883370a921c542d583990dca02e40938ae901b231841d4806d00aa02ee5a78d07039600645f640b98e3e1c942d7839d073e065c06b8a850e4233c42a481af1b2201540ca40b78e3e1c9440e872119e215243918cef0c82138424687250e3e16ac1cf839901b6049c57440298e421c7c3928cf1066e06bc0cb872319de16bc1cf839d0efa220c05b8c6100522ba427282f90236046400b80db01ae336c542801917da02e40e081cb1852014c13f83a900da11648bc40b98e2a0e741cc8393057e08a431f85b70d3500a62d5839f0732048c0cb871f0e4a16bc1cf839d0052))) (q (q (ReplayFast.packedGroup 6 0x1240bd8b67024e05a457680db01b233740c98c6289570f1c04180150e421c7c1ce839909562fc41138d1f00561c8438f839f0b560e646c6812715da043c6d782db0012040c05181ec895700ac390871f0e4633cc014839f0b5e0e748f28aed0f8a2a245f480d681071c8438f872319e600a41ce839904522fc42dc82c4805700ac1e2808300561c8438f872319e600a41ce8399058a16e45f882f7878e08a2162c02d1cba37b4390871f07320e4c3a34193875232ec0cb417985ee080a041c02b0e421c7c1cf85af073a020c54483c701a9020e01583c700561c8438f839f0b560e640938aed02f200440418d0d00322fc41e28169805a1c8438f872319e60e741cc8d9d23da089a041c7210e3e0e7c1cc85ab024e2bb4059802b0e4633cc0148169078a1e0c04141798e3e1c841cf83990b56049c57681c10b4a0e4c0be84ab16ce036c06c8cdd18c605e402a83a9197905e6390871f07320e2c683801917e20ea469b819280571c8438f839f0b5e16ac2d2839d07320e4c01580d515120b14093817d15da2d9c25580db0e8a33741d483dd197a32ac02a81790326380c2e6919a895734c468680b51aad0b16390871f073e16741c584ab058a2f123b1c415008e01f2255c7210e3e357c2d7839d073e00ac06a8a890b560e640938aed00261d8c00c8bf10f06355c6c1808b011a12ac6298cd70c3a36523b1c02b0e3e1c842d7839d073e03546af85ab0e460e640938aed07ba004c3928d0d0f06172a162cc67034d05a61cf85a50726471a015c7210e3e1c8c6798029073e16941c98017058a16e45f88501006200bc0158aed151206c417c84e508b61df4063879b0ec21d8c3af883d0fce219c3f1883f0f02046c0b491c70f0700b4390871f07320e4c5b380db01b2337463183a9057e072c04241698e421c7c2ce838b073e03a40d48bc50e2a16941c98d2d02fa06340c78b67070205a42ca477d8e3e1c84014872319e60b142dc8bf1005e2a240188aed0a02005c1cf85a5072601443c9820902f217fc3be817d16ce014c06c8c2d0396318a3bec0510052116c390871f0e4633cc57684e505f206c40168715023a1e0c41e88690c5646f45b3877d00aa30b465e81cb0752318c66e86451b311e4e02880290e3e1c843918cf3058a16e45f8803115da16dc1ce839904421d1401687210e3e1c8c67991ed1b391d1601687210e3e0e7c2d28399072605f415f8b6701b2318a162c3d90a0200a4390871f0e2a0e7c2d7859d073a35b471984ab058a18b422d845308ae2a2466b8cbd0e8a034a162c02d1cba140400b87210e3e1c8c67983990726219443588670fce1f041628aed00622fc417b820303821d1e6c682bf055a318a162c781111233f471987210e3e1c8c67987150b56167417c84e50d32046c33184ad01d20b12280c0290e421c7c142828717e200bc54444ab8e421c7c2d7859d0bfe10ac2268cd682f316bc2ce839d071605e2205cc630c8a33720bcc44d04de1c8438f8cd70052314c30287210e3e335c3928c530c42023c6b940bb907a1d8205cc28708b6030a016c02d0b6e18fc390871f0e4633cc3928715073e16941c980b902f2102c0be8b6709562bb417c84e50d362214443875d10c602ec73385ca817706bc00b85b700521c8438f8715073a0e4c5448033050e116c8ed821d0176031a255c02d186202e2205c02d01721c8438f840b18622bb2205c0510172005c01685b70c7e1c8438f872319e600a438a81b105f2139434d8885110e1d7420591df1511102e39180b9005a1c9401785ca858b13546704179801e02e205dc0530bb6093461640b98e421c7c3918cf3073e0e642d5812715da139417c863f005a16dc38a869b111620f43c181b1017603a408d8885110e20dc441889f100616bc2d2839d072647a41fb80b9075232f40bc817d01ae2d9c54482c5003201546318bf122d6064a0bcc02908ae1c8438f8715073e16942ce839300a21f440bc8b670a8e165420583df0a5a33ac28085051b9d02e6390871f07ee1c5431f802d0b6e0e7c1cc85ab024e2bb43918cf3017603a43a385a5072633741d880db16ce05f403280b887ef0eb48e640bb805a0f14390871f0e4633cc31f839f073216ac0938aed05f200b42db871509ca1a6c442888710c600a4392859d071647a426791230cae0ea465e845701760fdc63f82e70b96079462991670bb62f8205dc7230e3e19f2016c39f072616940168d5d02f9020e3e28bf0805b1c7c390879318c62d9c3918cf300520e7c2d785ab073200b409383dd15da026c00980bb010632ec5f887c51512017c00444a18752195a016c7210e3e1c8c679802d05ee0be45f8803115d900b61e3801723d218fc390871f0e4633cc01487150b5616740168aed09ca12842dc8bf1005e2a24143845b0f421a5c33184cd19c212ac65e83a919ba036c6c487971b0512ae0d7854700aa031c3b1875f0fce219c41f87810b2a12ac08d47a18052116c14387210e3e1c8c67984e5035e22144458887107a1d743c180c7023a015406d8cbd0d2b0ea466e44a18e421c7c3918cf3005a2bb427283c7002e47a40d7863f00521c542d5859d1b1a393434d80db110a222c66e8887107a0ea441b8783197a046c22b854701d212842678ce0805b0f1c00b91e9035e18fc390871f0e4633cc0148715005a00c45448bf1050e) (ReplayFast.packedGroup 6 0x6c408c411b8362046a370c7190dc11b9638c86e48dc71c6437143e9874a0fa21f5c3a507d50f9e1d283e687cb0e941f243ed874a0fb2315c71d0c551e663f387988fb320f4417479f907a1e7a002c7d900091dee3ec877a8edf1f643b747558fb21d523a8c7d90ea11de641887788edb20c43b6474f90621d3a406c8671019201e43388068f9b219c3e647c790ce1f1a412c8871049207e443881e9007227c401482b915620aa424c85f10e11e2e42f878a8ed7217c3b5483f90f221623a9c8790ea5139e44984e69073224c427474d91261d3241bc88f10d920d6447884c8b6b21242da4595907e1652419c8390b2920a641b85948fc720d42ca47e190661652273c82909cd0e063f183808e771f841c040058e760012607c7190aca1abc29e8c0e88e70e9c2394477874e11da0ccc1ad033103160d980c483c306fc0f041df837e077a1ddc3a30775066e0d6819a8ebf1c7c3af45018e421402658c72322e51d1639087448ec306ec3b0476380261d8a016c1b9005932b619d919a817306cc05c4ca98e3a476a62dc00d18b532960de91ac994706d48d44c9f90ca453a06bc1bb01ad03460dd80d0819f06ec06740d583760352069c1bb01a505de0db817682eb06dc0ba417b836e05ea0d4c1b5035106960da81a48c771c9431d46398e4a18e231bc7250c6d18d63928634824f06e4093412183720482091c1b902451bd639086f48d571c8c35547138e3e1c4a354c7230d511a9e39186a68d4b1c8c35246a38e461a8a0d1c1b50345069e0da81a68e231c7c388470f8e3e1c3a386c71f0e191c2e38f870a8de71c8437946f18e421bc2377c7210ddd1bb639086ec81ff06e407f47df87021f7c3ddc8870f751f961c0859523061f923edc7db0701326e1c087e70fc9323e0ce80aa991b11141df4c8b833a46da544c04915111fe61d184a50ff109c6128904884d709ac1c382708f9722ac3e54c6ba2121e923fcc5090ff12ea6391871f0b5616746354a81801e0f72031c0630e461c7c5d441e3874606fc54081e307752a061d181bf046d225637c889483c721940f14a6f94de2a145404c7f80521c943908c7e95031c8438f8a8098ff322c3588cd098fb002c3e843b7a21a0eda63dc7230e3e19fc33e82c1093e2fc23d1c1bd0f4531b625683ba98d7440c33f4099807a0262031c7230e3e31ac892806298d719943358c6a98d31a1c3384c6387460eec630c6710fde21ee42f887a839306f40e4489790be225a5d4cba9198d310e6298e249883310c6208e3898ab37e41288e1c98a738442528e08989b1b4c0154c43885210ac7174c41884a39123f5c8930fd630f61d183b68f4707242da91c10f452f9e391871f005233a42dc8be698631be41ab4c2d8e4a1c840148ce30d623252306c3a3077618343f6c85d0fd9303e2888703105e20f44594bf18746451c87a4bed8e421c7c6628cc70d5e33025e2cbc50fd9217643c885c97c31be435e48958d7a441c44a4bdf874606fc0f14bc590f221743074bc18f3e20f43e74bab99aa310c3018cce975331a43338cc296cf0b6c0854b658d7a455c23b4b4f833a042a5a2c3a3221d2bb689c847695d31ebc0f04ad58df2183a544c19d0161216e449885a9097212c2da4a858d6a1acc0154a8194de33343588cca94df1c8438f8c89191e1abc646489d8e4201b464286af1901220e1ef889d0a1e220a535cc010d6a301a44ec75b1ba5221660186b11841220e6a984071cd52196303860500512116422911890c729ac53b809514ad20760df91528fbb1f0452c809514dd1f06046808f17011e86392871f17562ea43018b7c8f2f32bc65685df180d1e4e2da910b076d1e0e03687250e4232943acc601180a177c654472f98aa1c943908c41175233440458a8100c2017c65285e3182102660c08099000a1cbc3ac477d835e036c17a811c8ec30a4c069475f8aee1c4a3a3c2d705520d94081474586961bca34ac4630a9a16ca316c71d0c5909ee13d862a8a0319542aa86f089571c8418386510d4d05f60db817c88170cdc37140ff81fe0bfc01643af89d615ec22e85b2873f0e442d3839f0d8a1bca162c1b300aa151c0b74193835e0ccc029816e82d30be42728595196e0462041c04707fd00b62778122805700ac04387210e3e00a438a839f0b5e16ac2d2839d07320e4c04185b702d200240218049009605ec5b381af07b2035c54481930bb6476c434883d0ec202e402a8cbd005a049c57680db0d29064e2d785a5073a0e4c124841f032d00b601581690012010c698802d1b321c8438f85a500920e4c1cf817b16ce1c8c67985af0b560e741cc80d7024e34345448aed003201540298bf1197a30b41d4916b081505a601687210e3e1c8c679839f0b5616941cc8393001e004c00a817d057e049c5b38c6315da03646cc8645075a3372041c7210e3e1c8c67980290b5e16ac0418169032616e45f891c307b9064e0b48b33058905a6041802b010e1c8438f872319e600a41cf85af0b5616941c98043009205ec5b381af02d216e45f883dd005e005c280803115122bb422d82f909ca03143af88670f02047406d80d90e8a337463183a90396065a0b4c7210e3e1694015804307260e7c024817b075e2d9a041c3c707320e7438f87210e4633cc01484ab0b722fc40158083002a0e7c2d785ab0b4a0e4c5f4800901ae)) (q (ReplayFast.packedGroup 6 0x17348f682688137173c04d4be58e7a215204dc09b1c4d2f761608a8585560a9226ecbdd09ba2a145f34bcd8e4a1c845e685b9184d2f7639287230e422f9454286af193a32842dc8bdc97cb1c846168bed0b722f943588bda97db1c8c3908ce70d62325a04dc6ad0ba207741ce838b1c1a38948d48e210b9a09b470e91c101361ab42d785ab0b4a1674704844723d2108c29584cd18a62fb28d4d1c30df246a28e1c6870ba238341d281dd0e461c7c511912d108621ec41c866f0b820b040f785cd073a0e2c0f58268a20f470470e4e4999e20eea702c7b7187907762e881dc97a7225c35e4bcf84a2077a5d5c1d1054d2e268e787e294df01240a98069015111d61e28e1483bb29bc1e28e1508ea1c8c38f867f1c4a46a4537847503da173c1e2839d073207745d58b890df239dc70291231be208840f98bd30cce2f3a5d5c47523520774391871f0cfe29bc0f685cf229a4704710809b97d2026a0eec7230e3e19fc53781ed21f2173c3438e49230e077442191c1144907760f681dd23822e220eec83903ba1702432c8650e4a1c8c38f8baa88eb29bc2e787230e3e11d488d867d05ba127c7068e27074a43e489691371c22392e284847688eb173470e8a6f078a38542e78e27058239247068e250b9e16942ce86f91c4247a4891852b1c2237a42848be703de11d2724ca6f0b9e0f14391871f1c2a470c7248e4b0d0e1be45129106a387173c71383a5220e3892625c6011895441e391871f0d0e1be43378a2318a321ec8964bd5837e44125c4c3c50e461c7c6288029073a0e642dc910717a92b2e56580ed1711016e01b805a8ea700dc3a9514d873a0e641c9838b229a458a8e0ce270df238928dec7a5235b43f40f04c7f908620e42e04a6f8b9a29bc70e4c558e5a0782619cc4118a929be61985d121f631fc5378cab1c1245062118c468fef0fa43f5c7eb0fed311e6f481bd0f2529be2e88a6f18fe43ec87c8c471c1230f469e87f3007600126b3c4290846359a664c39d07320e4c1c58e091ac6458c62acc55228129be63f85cd0ba2107400983b10b9e38242d7859d088e108c6338a6e80c7018c7124a6f8b3a0e4c1c59173064629bc7134c7f8ba23832624c7510fe530ce2e88e0d0b9a38746198c4788463822619c5cf186616bc2d585cd0b3a174422383dd001e43ec7048e270e3e311c4f48792988f327c39283930716180c3578c7f18923322619c5af0b5617342ce85d1088e0f7400785cf1c4e1c84622871f188e0e4c1c586b10d5e30cc61f8c4986460544004486590ca1c94391871f1892180462851a98b9a38728c3c39d07320e4c1c59162a307187c389517986021aa28bbc557067a05ea8b9c54b0a612e8e1478638969b2e8c0958b4ca2db09ac136828b03d545ae1b781a6a2d300c418481269b7b18946de85e8a2cf14a42405165816202ac8acc28d01ad455e40c847699af093c66b515388460fa26d7c581088d36b66d78dad07411d563aa87fea29f040c8a3c4ef024d44e637091cf231d449616181e0a23b14a42415119834a02c26a2c34105120e826a1cd451a860e82887c6870c91442e2329192a20f0f1c1135103874a2072735c2b719d5397627a81229c8b0a5431c47b390f61eca71cc6dd0a7a1f92719c22b03a938be25283b89c07082c0f44df9a2ee1c126f6c2bb0549377e66988589bbb127c1df4dd9802a18f414c8dd7852a07526e9c0112221374620083b0810b1a1432b4081810a001c0404dcf86021a9a1e4c3c9079637042418481097612542d94dcd892e0ec26e4c4fd093e120a6e0c5170a3e16ca6dec857108136e624b847e9b431edc6ab4d9d8f6e0eea109c21305a207aa6ccc17102b121161f487291089364622f86389b1b1edc1dc4d219a421b3a2dfc6250b7d362610781e89b0705540db81730b6535ee2438472999b142c6664d798d0a172a6b6c3b1090a44526afc6f70d9d35760f881c49aaf108c1dd4d53858643d23cfc79f07013526210817f016134de3bb80f69a6b44741f6487990f221f2696c401090a0ec2692c4ed0d4d348627e84769a3f0b040f781ea9a3b1a1c3254d0d90f216d267fc42507d244741dd4cfd890a33ce1dc8cf18f5a11ca677c10f01ee1ddc3994ceb86360a9a15ec2bd040e075a674c55d069605f2672c25d19c708140f44ce188360ec202dc0b500b5337e2128b4499bb043c0704cdb83ee071266bc2c103d933560f781c499a7127c21083be999b0fb43d88858999701240ce8a890156096c06b4cc790321eaa662c26503d1330e1a486f48ea702d4890875300b5330616d81ec997b0b6c1544cb785b646ea5b2c8770ce12c7619d8248915720ec459489f8576221a3e6c7cd0e75224e00a83b0911f0e9c002488786420a9a43cc81908e521c600a81d890db44241dc4867880e0fa242fc2ab039121662858476909f10941dd4475837a11d23a4c3a716c91d0e38c874882d306c40b441af835e1d0a426c71923a51df6271877c84f71c7413d440b8e32102a41ec1af1b2120c63918b1c905f0c0c8b247e78e4645b234dc71b0d351a6638d869882db06bc0b6416b835e05aa0b7c1af02dd1c0e38b87028e0b1c5c38247018e2e1c02060c1b301811a5e38d86968dbf1c6436f41c5837a07121dcc3a30771071e0de81c6818f06cc06340c38366030a317c71d0c5d04760d8811c8233) (q (ReplayFast.packedGroup 6 0x107c014802b0bbe032439187210e3e019403c806f16f22afc53480ed183a0ef41d48657182602ac60c808d0c8235d211bc5a5072604a48d18c27005205ec33091e9046e11d434386251cee174c736447588ea032211bc0c9223611bc61383c5005205ec73d8e610c4a174c11b4661825200ac2d2859d0a5a1e5c3a186410cc23834613806d0e3e142c1d48cd88f2f383402080e9019216ac2ce866309a20efc2108661095233323a1c5a502521674296802b02f6383438f87430a1619823a1cb6115ca0be427287428cc3032461383c5005205ec72a8e4d0ba61894728458f83de170226ec83910ee170468f867082f703241e2817a80db304403643f78e4a1c841fb8c071842177460f43f784561c9439090ff0f2d070e0df8ae882f7018c70c81c319ce05ea1f2c01503a9070e064817b223638540318e0d074a1c8c390839d07261b4c7128687143e210c89688391092170488781ef0556070c0e9914903ad070e03187230e420e741c982451bd2070c615417b9c2a018c70c88830b1e1694356859d0a56383406487230e421c7c708850907ee1374616817b0da617742ef8e21113a0f1c1d4866119762214611417b819238343908a0d157a12146e883a5220a1ca4896913702f60f92441c0130b1f1694356859d0a56383403185af083e163c4418e1900c616bc2d2841f1c1a1c9439089c9080e29ac55e8a0d0bba281255ec3a5227529ae24291cd1a9a121c69849c980c60e741c982490f2d220e1d28063073a0e641c9838b1c9e350c01d840707d6272488f458f98a638321fbc39307161f44191417b884232741df40c9819238540bd8e0d0e4a1c8c2e581ef07ee093c88143f787ee018c2c785ff0bb1163e392871f0b1e10843108e1c8b1f38341fb858f1106065c7048e271b8a30f4020850f1a69163e0bd81db0e4a1c7c2d7859d073a0e2c22482670c4232e42c78cc89107032470a839d02f6076c39287230732172c1ec821e87ef174c44183f702f6445c02481db019216bc2ce839d0716111c13480ad1c2a1c94391839d0732172c017821e910705ec0ed85d3197238246198d628b1f38346b38c411ae50fde0bd9117032f0124599417b8b5e167462384470ba6389c66787250e4632e42e585af0b3a311c224844700c61c842d5839d07320e4c1c591870b1e32ac1328cb5048a2fa40bd8049001202a41fb819d024e35fc7108da51c323454369810f157905ee03185af0b4a107c3568e0d0e4216741c9838b064614c40bd819714d6220c4424ccf997216bc2ce8c4708920e741cc83930716458c0318cab17d2472265fc0631cae38342038be91a8d311e0648e15073a0e641c9838b22c61c9470683a50e3e32ac65f862104ca38246b18425188d32fe6558e0d074a38248a08e1c9973032470a4c8f8092323a65acbe91ccd32be64c812b16bd2276390806d195e1ac444e4c85825a2dd23cbc7250e421e5a63fc8570fe9317616d810298171c8c3908cb90bbe302a628c04107d9313669c81f71a0d312e8c088288cdb31443364c4592ca31fa576c3a715d9310e01587250e42312c6224c11805217740154be38c4a25fa5d4c04b01611ebe0df87af22691d2637c8748973712a45764a8197222e140778aa293cb1abc5cd406b80d6035a3fbce27220e313471047938bc2177c64247838b5e10042ce844b0e4a00fc3c1862523811e0e2008e15078a1fac70445eb80c616bc2d2839d0726092420f8d3d080e1e0c70e435d8852387211bce71223639420eec5d31c4d03262db90fb1c1a309c5d4835d03ba004c70487930ba617ac20080c91c4e1c843698d63084a30f44f282368bd717ac6b187eb884a1fac8dc45eb8e3e1c942e98621049e16dc13290f9073a0e641c9838b1c4e458c3699105103a20fc0f790f71c6617aa3c9ce0903ba383487d85b70b5e16742108449019210043fb80010f25032602180130b5e16ac2d2839307ba032403e91af234507761ae8ba9184e383487d80630b5e169420f81dd084238243488d3d00761fda0eec7250e3e188412785d303ba1a462038d3c83bb16dc2d785ab15020f740ee86d31c4d07761ce839300c6092439287230e420e641c58cb9181a32d42dc91c903ba20748b1435d8b5e16742238ba91c1a309c87d8c431c123874202840300c61c9439187210e2a0e741c98625084600a44ee8ccf19a21a4434785e30c861b746088c5d220a210c12281cb10ba44245f1918d1aae09dc1ae856919f61f92621c725188638248988e1c9887382439287230e4238743128423199e334432083a9197d2ea67108e090e461c848f48e111752195c6218cfc9a6734cc6988cef1a0d0ed633283b4a397018c1ce8393053e00240ec80430491472670c8de9045e34f28e3c5a50726010c024817aa38b16bc2ce861d014e112a8e1c035001147064ee8844a35300340ee4ce7a3d23882665c013083d328600791ae993b127c23b466d8df219b2629c5091c21309e0318e1894e70e741cc8a7297db130c6d241dd84120752031c5d100c6383204dc2ad038d018e04d83c50b9a018c70484231c39018e391871f0e4a026c2e581dd073a0f141c585cd04d2079433f85d10b5e1674223826d0b9e0f6403187230e3e19fc2d785ab0b3a0e4c1c584d517d2332c5f3c3230551026e70a809b03ba0e741c58be6950316bc2d58a8097cf) (ReplayFast.packedGroup 6 0xe641c9838b080e350c1e283c72296005418b8a6b1a8e313403385e30bc22faa033c3ad179101860338061184e032470680630b4a16741ce839907260e2c0048071008601241248079080e1d6c1e381150a5a350c28583f6822b03242d58399098646c40528127020901e6064800900e201241ce839300c6010c12491c7184e019c03080792362440405286cd066a371203cc00900e201241ce839300c6010c1248c2700ce38342d2807880e3174c004806700c2309c2d7859d073a0e2c225826d0292445c038811500da180c3008c3b0bba310a0a4c7d106b901c6030839d071609b488b8071022b33047004071809e0e2c2ce839d04da16bc2258c2702921cbc6b140678ba6019c6b18e0d184e18a470e40619b4a017e61380630e4a1c8c390839d072601841f0811519da17846158249048a00440048061022a1c8c3908071178611d41ce839300c6309c1f0872519da178461582490ba60e2c021805f0cc209b45438d730116313a038c0e90e421c8c0308115073a0e4c0318c2707c21c9467685e100e230aa08ac0c9078e03a403083e1184e16ac1cc91610d2234540d8872300c21c941f08c270bba0e741c980630bc630941248245002238342028407080630440bd8715021e04543498bbf0ae20d7c41d859511661e64382883d001219848e38b628d2703a439180610e4a0f8461385dd073a0e4c03185e3184a01c6038824888eb0f8403080e9184e05ec06485ab07320f1c8b08d2908ea1a4639287230e422b9c2ee8aea87c30f8470e85d302d50f862d785a500c60f8420f8be90cc317fc03085af0b3a0e741c5844b04da2192314c4290f050f860308c270e4a1c8c0368cb307c2329c300816b0ba60324391806101d216ac1cc83c722c22b4c691810f1b290f863918061184e1c946598c0b073a0e4c031816b07c209222f5c5d31c3911d60878d9e87c316bc2ce8be90ba6112a030c0e90192018c2d785ab0b4a0e741cc8061078a452c009800f002a0c5c091841f01ae0f848e48725156e298460487c5178d0f86030801307c10c5e1e28a7283bb0eb423f406180c200220b6c843107216fa0a3cb49173e04ac64040798b3a14b40ee83f680c3051c03c806101d205b40b5831708ea13f4190815688eb03a40308079028e05b40b58317073a0e4c03182490b5e169420f80351c1a309c1fb852907c20fac3fd91371ada38421aec5af0b3a112c6b18c271c1a0d742f543e1984e1a447064317873a0e4c03182490b5e169420f8c271c1a0c5c6e28691066b1c94390833507c21e4c64143e18e4a1c845a685df174204ac5a5433598022c540958b74862f174c0279117073a0e4c03182490b5e169420f8035184e0e2c36683f7062e127c3148269238a47b46e2839d0726018c12485af0b4a107c7068661066a0f844bb84748cc30e741c98063049216bc2d2841f184e383439287211c3a19842f185e107c23342330c7250e421d645d0812d169518a66e2839d0726018c1248c270b5e169420f83f71c1a0e641c58d3d22c6101c0f683352396472223acc27019238341d284071aa20f1c3338d32866b321458a4317873a0e4c0318249184e16bc2d2841f07ee383424181dd9c22142c6e2416d82f607740b6423795e22ddc0998b7282db3874021839d071609b42d7859d0896011403c81490f42358c0c08dc4829338342148d62828f16941c9816b0012051c0a491a2828f1c8438f85a507261b3c0a391a280f301e4074859d071606940d480490192018c1e2800917d2452c53980152392019c3908c0d179a32fa03cc0e90b3a0e2c0d281a90092309c031872500f20cd419b800902da019c8a58b150bba2c6a03cc0e90b3a0e2c0d281a9009203242d5839900f200240b6812300c61c942d7839d078a452c009800f14e6005406b91c9161a28fc58d87c5151d05b6074859d071606a42d2839317d205f2033c0630b5e1694033416b82f6389a03cc0e90b560e640918079002a03a42ce838b034a46bc0d4407981d216741c581a50352012403c80630b5e169420f854902520184613817b1c1a0e741c9824d046e1b8444d88a50e0e1d040b5816d080e002423a8321239230041aa831688eb3834613840702f637c41178ab7021e003c69442378e4a0e641c9863f0c860afc11b8bf90bc6316211bc5dd0bbe2fd203cc0e900e316741c581a5035201be024913280c303a42ce838b23b201840d480630b5e1694613806d00cf2fa420f406598ce107a030c0630b5e1694613806d083e0144014802b0bbe05ec38f8715046e01940308aab15362afc0d683370a9205b403887950e82456c51d8c87114a0a1c22d80b90dc206340c783810d261f8a030c065046e018c2d785a5184e01b420f8051005200ac2ef817b0e3e1c540d882f909ca0184033818d031e01bc03c83370a9205b43a0915b070218a43f14079963e01c4527406f831e0634706803f09ca0be40d88c2700da30440158029074a1c7c38a828708b602341f487ff00de1f9419b892f000901be2a4854107522d5a033c05116160cdc2a4816d0e8222941d486e10c822eba030c065046e16bc2d28063184e01b420f806100ce16bc2d28063184e01b4899841e80c316bc2d28063184e01b420f801300a200a401585df0e3e2c7c19b854902da1e5464380b914d2018400440658b5e16940318c2700da))))) (q (q (q (ReplayFast.packedGroup 6 0x30f267dc4f100f1339e0c08f3c868f15441a34ce186320a9a66cc789027d334618284f5024d333e27086410d2d33363878ccb8ba61c4a664c1010afe069265fc3070ca61aaa65dc29301ad32e601e8004996b126424d8078995706fc0024ca7808233325f7c03f17dd327e22e83be993b153420f4c85802601ea641c38f070e053c1914c7b90721e925f7c3a508522fba63bc007236531ce2c2870e98bb0aec32f4c598a4e120a629c01319c1313632b83070cbd311e20a83fe8fef0d840ec87f703ad30ee26083be8fe30d242aa85590dd20ec444987f0986f441442e918c98270e9c89d406f8b4e167c609846f186e14b461d806f181930ee60c8c37987630dc2108c1309fa31340da81b9188e0412627c22f038931368a284a71b45311e24f9144986f30dc6198035184e381a621c2bb03ad2ece0da81b918e62ecc0758adc976b06d40dc8c77176a03ac5714c41815e358261dcc37006a06ec0da80ab186730cc69d4c39894a129c6dd4c37837606dc3b14c33806e3582616c1bb036a02aa613c1bb036a309621e80aa98470ab43264c13982606ec0db8e0f0a4e370c610c039183f1d8c69d4c1398263066705803f1ac1304e5f48c0c8f2306d40dc87909823382c0208dc2981b34ec01d8e0a98171dfc8d341998ae20d7c0cc4c09853e040a603c0eb1b45300606d847297f3022c6954bed802634ea5a4c30316912fae008824103b12f962868476979b0c6402f4bc9809206746458153178f15440be424b806611ac3b04247848e0e3c1254bc385f6075a3c7c28708b618b226bc2f909ca046c3c780c489a7135c2cc84d2977f022c1ad819a975f0bf414581e5044d1f9e3f382a91743457c1b281a7097e2e823f3c36b0fce069c5d0c57909052e260f681eb054a0aa41b1828b060608fe15c805e847b165c2d1844a847708fc11d805e847308e411e805e96f30db42be867b0e2514061a2850096ef0efc31085d309f52dce1478a8696c7012c0564b57851e07a25a6c4ed0d452d2e253847296930bec0f54b1f88d60352170c2e103d92c6e22f8634962b07ac1b482fb0051277627584d093471f543dc48c98a9e1bca0e7c1cf03d120f6464883d12c12666105830103d5263e4d1898f1332181c4ee498f8c0618044c74b0d8da61a1c50f4b0b8aee1b2c38749a393d2286c30289a294d30dc45344aed8b022bae1b6870e95d30a3c8c94ae7877e21962b9886495cb18942f44ad78afe45aa569c33900bd2afe5c486e08ab7156c0be4abd8aae05f2015c02b1a39086e006821b03ad2a6e27484d4950f11a431d4a17801a08244e549d384ca07b24e5c1d50682075a4c2c20b03d525ce4c289cb12e6177c4e94985942e17842ee8984942f25f42f18a1694e713b43554a6b8b021c423abc097003a1d2c3ab4a698b02460a4dac9b513f619ac5114a4f8612040a506c687021e241a502c10f003d1ec628487b0939313e48b449778b9208a244ec29300bd22161a4805e8fbf149424147238e4603da0fec7df03f9220e10a81e890cb13ac18b47b187da1ec423b483d8032240a417c413078601e23fbc2fd0f311f9e1b581010afe06a23e2c58308ba112a3ccc2910676017a3c9c397037606d40db839107360e240dc81bd0f261e643c18d7f1bca368c3ad8d13021e22dc46b88db0f8a370c02480451ac202d469d47c582be060469d80431ac11e860c0815f12251e660df8df48f2f060446d4793837a2ccc6f2475b837606e4006875a8f0706d40dc8c5c8eb708240194759837606d40dc8ad714660234552474388be185c147863a8e5f11a431a47258afe068a391c77b0fe51c8636582a88e3f0d942bc814f03491c5628783ec8d2b0e945f7469385760a8a1a3c34723451a4633c8dce8cc313b4354462989d211e426845eb86820cec15345938b1a16442c986b106aa44e22d9c4c508fd16be18587e68b5745fc11a45a585e6190c34b44fb8afa13ea2cec0af015a15fc080836b0092069227dc36d0cf61c3a250c29b01ad11d60fa85c117ca07821fbc4eb09f2041a1f0c2b905450f2627d8122875f0e6431c43a189960efa1cec3450733174c37943938a9a154c2404029805235121c5c02907910d760148d82866b00a46e0431780521a520f1c029075d05ee014919482d700a48cc4149805220ba08ac029233d0326014918880f300a42d9405f874200a602f85d7005101c66578bba80db04b45a14063806e1cda014c06300523862033cc3718721abc61a402b903221ca014c0671c4e00a401586d30d5e01b4391872109423882015c5ff00be1c8c38f839d07320e4c1c5802b220e19f433f849f058201c464f91ed22c6453421e81e31c1101c62ff802b220e0e741c580c904d201c42108078819317fc01591ed220d01e638f87230cfa17fc1ce839907260e2c134916300e231ec1de8e0880e3327c621402980be17fc031871f073a0e4c03c87f7220e448c014802b00da09142ef807080f31c8c38f839d07320e4c1c5867d0cfe47b424f82c121f2458c0f18e0922362bb4708407187ea308a033c05f0baa3872030c20903d5017e0b580c900c201c4033805f17da0772038c0630b5e1694665406780c2004c031839d0726092403080671c1a34f401d807100c600548e44071984e1c94604897300da383442286010bd5019e61380c91c1a018c3928721073a) (ReplayFast.packedGroup 6 0x2742e540bf836a06dc5818353037629345cc85b10da20cb405f8b5d05f2139427f86cf076a16dc283827f04f20a1c58c8b2916b6185472245078da21b3c27282f90e32167c0d583891936223434c866319950ed617c8719036e06ec52681ab0b620e6c8c98b5b050e326c1c080bb237e229c0db8067036a0ed436f86e30c8215145aa83a9028d0ed60db839b0b62464c5ad88a70376293422d84e505f21c6449281b51606019c3c981ab0bba051c1da86e10b2a19043218189030a212c05c81190ede44ba1dac1b70a820ed227fc719036e06ec52681b51606019c2cf81ab0b620e6c1c48e6909fe1c3c1ab85710a0e16dc8c98b5b050e18946fc4507836a06dc58185710e3206ec52681ab0a0e2d6c143845b19361f9444686db0d35141e0da81b7160615c438c81bb149a06ac2d8839b0c7217fc38288af116622d48c08c9b0d3609e436d8b291076185c22a8b5289ff1c640db81bb149a019c0da81ab0b62198c27f85b70d32220444688a9193609fc13c828716322ca45ad8e450c2a17fc380835689ff198c0338e690e3206dc0dd8a4d036a06ac2d8839b23262d6c14385dd1936051c4468ccf076b0ea45aa4311855219ec24140bf865a1c6436881b5036e2c0c1a981bb149a2e6403385ad072e06ac2d8839b017e1b3c1ab8e690622464c35486ab1cc62d6c331863f0c4a0a1c38088ad116a473c64d86e105e21504596865316a90c4603381b7037629341ec8d270032172458840bf8b3e0e2405f8ccc8593174c38740bf836a06dc5818b99037219dc33a8b310212301a033c59f036a06dc1c481b90d5a019c38782c90cee19d408480bf06222e641da812b16b22cc40788da2876b06d40dc8109170e2ec40778da2862306d40dc81090b4e0e4435686f3037606ac0db85b107362e4c53a8c99167a2b446498c650e32152419b80f109be15ac17683591b621b4c6db869d23263254143845b0fc902fe356859f07121c3c33187110b4e0e4437981b5035606e427f850d0a0e0c441bc806d0e3202fc09683b515022e4426f84af9052209425740bf8e3206d40dc8109037606ac0db8af9148a2cbc59d80eb05da0d6426f84af1b62209c41186d900e61f6c3f080bf02350c460da81b70da90b2603385a707221ab437981b5036e0b2418886d5827204cc3598b0886231ab42cf83890e1e198c38881bb036e2a4c18886d5076a04b4522845b08aa2cfc3098b368dab0de427282f90b4e0e4435686f300da1c6428384ff037606ac0db85b1073626fc41d85b71116464c34b86d50fca22240968a45050e2cfa444c1bb036a29541438b948623169c1c886ad0de601b41bc859f07121c442ff870f0cc622241884a93836a06dc5cb812d168101b60da81b700d922260dd81b7076a04b41ad8a451646116c30a8b3e876b06ec0da8a5508b611545ca8613171d0de60da81b703722a4c0968aa286230ddc1ba83790a0e13fc0da81ab036e16c41cd84e5137e20ec2db888b10d2464c34b86d30c562e540968b3e85931ab42cf838900ce1c442ff870f0cc6169c1c886f3037606d40d585b1073606e4164919311120c445c98a7519322b4464b8c950e320cdc17c84e5050e116c1da8ba500e6326c0c381830daf02e40af8118862306ec0da81ab06220c4c5cc812b17722eec52c86d7176d22260dd81ab036e06e459e8b5f16ba293454c8b5b06220c4c36bc71905f21394143845b19360ed6446886b0d2e1b4c31542c98d5a167c1c480670e1e198c38885a707221bcc0da81b70b6e0ed418883130dae0b243eacb5d02562ee2164cb990cc606ec0d581b70e360be427286991102222444687d523ae326c69189bf1a5204ac2b7856b030a29345a98b59059209e430f867b164134a62ff81bb036a29643c78279176e18545c04d238bfe06ec0da8d23025629643c78455176e184c5d34d238bfe06ec0db8a4d0f1e11545ad861316a51b5e2d383910d5a1bcc0da81b718962d7c36b8e16989704ac2a48bba973306d40db81b9154e04ac54c49bf8e360be42728c4b0d310ed62ff81bb036a06ac0db81b9172629d464c8b3d15a2325c38c854905f2139434c88891116475c3c78c950c2632242b784551075019e2d383910d5a1bcc0dd81b5036e16c41cd83570d6a2e6453a8067076a0a1c1418c9517b6136e2e39192876b06dc59e85a707221ab43798c990a920cdc0da8b930ae20d7c38b81ab0b620e6c26d8381193622d4446915d0cc6348c64a91930b6e0ed42e18c96876b06dc59e85a707221ab43798c990a9206d45c9857103722b440dd8a75137e1c5c3c981ab0cca1394649883b0d36115436983b519120ef471a4d238356326c43581b915a206ec53a85ad072e116c3c787e50b6e13943548c9689b706d45c9857106be06e456881bb14ea1c5c2d6839703560bd417682f905e22f6c6328c9718ae1e7c64a845b0b921aa465f86630cf232448ae8c9309b622aa3cfc5b1073617148c940678b4e0e4435686f3036a06dc1ab86b517322cf464c8337172615c41af81bb14ea1c5c2d8839b0bfe18e464a8603050e116c03381b915a206ec53a81b5172606ac1cd838904d209b4043879f18ca07945ed801905ea03160628d1f990e1cea3cfc0eb05da1e7c0cd46b5836a06dc35a86b100e12e660da81b70d5e01b60368b989a2b0bec1734d07894a35ea67eccab0fe6)) (q (ReplayFast.packedGroup 6 0xde43c981ab09ca060c41d87e10f9e21a463782570c5a2efc2dc80eb18a9060e0db83910b4e14f42a08b42813b02fc09681b7018a167c1c4809c82c3031405f812d0b3e06dc1c4861b013b1c4c388866302c22a4c04e853d0d7e2d0a04ec0bf06f2139417c81bb036e04b4522845b050e1c74062856703560e442d3839b137e1f9441d85b911162c3c34b863f0dea01b45898331013a2caa0b0c59f07121c4c0dd81b7025a291422d82870e3a159c1bc8397036a06ac1c885a7073606e434c816f165e042459d80eb05da36c426f8db50c4a36b434e86f51b6e38e403640c5837606dc05f812d148a0de40da837706be061c0c1835b06b20d5c5918b2f09b61a6459f8a9308b6135c00c856b161d02fe0da81b7017e2e4c0b08c95018a0d7c1ad835709b630d2062c1b7017e2cf40da8b930b620e6c0b08c950c72061465783370a9217fc0dc8ad1018a325c27282f9040606ec53a8067035606241ab85710e0a22cc45a883b1936115413c8c890c2e30d20c4c5b1073618e40dd8a75036a2e4c0d584db0c2630d464482790ade11543f241858722169c1cc4161837202fc56880c5192e139417c8203036e2cf40dd8a75036a2e4c0d583910b4e0e6c143845b02d232bc379818502320cbc199816102ca315c601879b003202745ed4185836a2e4c0db835f0d7e0d5a08cc18508b60a1c3f2838102c6059c05d91bf0172060408c4185850e06120b4c28709ca0be419b8169030b062c0c48185070202ec8df86d682d30cdc2a4845b050e139417c87e50b2a061c0c18ba50172057c0b440c5840602fc0dc8ad1036e06ec53a81b51726019c2d686d5018a0bd417682f117b6319462b879f0d3232541ab845b0ae216bc0dc8ad1036e2cf40da8b93035618fc3298651192232bc2a184e3157d080e05f81b51726019c0db87170e32340c1ab86bf195d031605f86d90daa03140dc8ad1036e2cf40dd8a75036a2e4c03385ad072e06ac1c885a707360e048c791a7017646fc8e787bb0b222f6c00c877d19220ebc37a86ab195e16dc2e185490816080c64a81c108b6177c0638c0300a209322c8c0bf0db21b5406281bb14ea019c3cf859108b6325236cc1b5172606dc1af835906ae1a6463246d5836e02fc59e81b517260e442d3832f066e315c36a8cae8b2306e456881b7167a06d45c985ad03560e048c791bf239e16bc1d78c910a86138c06d87e5030a04621d7c63f0c9e32bc2a486e0818b06ec53a8283050e2f6c3cf8c94817f019c0dd81b5035606dc5cc80bf02560cac52c80c50b1216442c684e309be13945d68bb1177204bc0b78357076a141c64d8283050e0ebc5b645078b5a06d417a82f116da2e0c32985ae876b16b41cb81b5116a229c38186630d4e18fc32783b482df167c1c48675199904be0da81b7069e0d545c3869906ad03160da80bf025606ec52c832b1732019c1cb81ab036e0e440978b6d00320a0c17a816f06ae03145db871d08b60ac41a78b870d322ee42dc85070f36031c06c875d170646043dd869b02f218fc1bd450785ea0a0c00c81b5036e0e441cd805100a6057c11b811d049a1e040e087bd02f10ac617a828300320e0428380bb056103160dd81b514b206ac2d8839b0c72184c26d8ba7015e2e0422a87c106a233dc062416f97320bd40dd81b5025629641418019065606ac2d8839b0e2e0d542838c9b0702057c45a80bb018e162c22d8705176e17fc31c412f836a02fc09581bb14b22e6403381ab036e0e442d3816f025e0dd417682f905e22e1c5dc8b830f3e2edc22d869906ae12ac3318679176215a438188b31076312c36ac6510de912ae0da81b702561a641ab81bb14b2116c19585ad072e06ac25586a91b9e312c5dd86cf0b6e18fc73c86e1114622948eb883b0dfa1e3a34cc59f071219dc666412f817e04ac0da81b7025e0d441a7835517022e1c1ab856b83ca186c1cd838904d115161c885a70a831afc37944db8b620e6c30a8638825f02fc09581bb036a29640978287075f0d4c5db412f817e04ac0b781b50656019c2d681ab1936229c0978b83075e2ee42d7863f0ca2312c1dac6e117750ebe05f812b036a04bc5c18b99035605bc1958353176e326c41088a70722169c1d786f50c7e19545d68543076904be0d580bf025605bc19591a70efe2e6406c812f02390ed606d848c875f02fc195812b00ce06d40db83910736312c5dd840b0dc2190c2ef8b83013a08da1a9c5b10736136a162c11d0563057c063416f836a1c7438d8bb70f3e2ee2097c1b5017e04ac1c885b10b4e0e6c097871d0e322edc1d78bba825f02fc0da812b128e1e4c5cc81bb14b204bc002881b01b20cac0d581b71936469c1c088210efe1d0408c82c5028e05bc0c9c3a9175905be1628793037606d42d885a70a86064c0b780510ea6107c6aa804b184a12246c084a708ed02fe5cc8397037606d40d581b70722169c1cd8b03149a0d4c05f8b5f0dea18fc1da86510c9e2cb45aa832705e203742718cf90a0e2c443cf8b5b050e469c3bf87d3023a0ac400b81c112ed141e00c8283181604721dac1b7073616c405f8b5f17322d7417c84e5076a464c5ad85a707221bcc2e984ff9c36384c3128e16876b06dc5ae871b0b4e0e4437986f50c7e06d45818353037629340d585b1073616dc2e9869b0c7222345ad828719360ca41938b19165a) (q (ReplayFast.packedGroup 6 0x2b440da8b9300da019c2ed85ad072e06ac0b4845b04061aac36c85b7195221a443580bb02ca16bc5ed43798be2019a1bbc06706660cdc60185f119310d6e143845b0e7d0d4e22c80550fc6200c206432f836a06dc5ad812b176d0c9e193832c82cb006417a80c702ca326a196c5ad072e170c35443278b620e6c34e82c58b9a18ea13cc59f07121734388420380da080c64b407180da06d40db807084af44bc3b28726840706d40db87d4831701b40da81b718ca2e140968b2e83131a1c26e4185837606d45d38a7f011630fa0bcc4c109050426143862a818b1be433940bf90b6182a04ec09d0d661ac45de409d93ca2e4a036c1b5036e055c6e14067836a06dc0ab8dc30b5a0e5c0dd81b5035606dc1c885a70372019c05f806d027204cc5458a3d013a2c1438e828708b6031408485ff02f20d5c2e983550de61c1458488ad116222a429e832d239e475c3f086e10c5a139431f85b70d562c1a0bcc1090bfe03140db80bf00da04e40dd81b5026628f404e8b0508b61c740d583910b4e06140bc878f10d220ec29e8541161105e605f806d027204cc0c28109018a06dc0dd81b5147a0274582845b050e1c740dc8a8b00ce16b41cb81ab0722169c1cd85b702f2198c38486f31cd22c2429e832d0bbe1f8c414883b046e473c8c086e10c7e1aac58382f90b7216941c08aef15ea0d3c0e58af705ba08820bcc59f07120b22084c0c5036e02fc0368139037606d40998a3d013a2c1422d82870e3a06e454580670722169c08486f5161214f4196817906ae1b3c1aa8e690bba2bec0c484e307522bfa0c4c1b5037206dc54585ad03561f843f288a905da0be43818af7160e198c6e74179836e02fc0368139036a04cc0bc8af50b4e0e4437a8b09065a14f406281bb147a0274582845b050e1c740dc8a8b00ce167c0d585b107360e2438881850fc620cc2eb91cf190e1b8c2ee85df15f608dc20f824500a2072c063801915dd05e603681b5017e04e409981b70b4e0e4437a8b09065a14f406281bb147a0274582845b050e1c740dc8a8b0b3e06ac1c482f102f21c4c331818510521f948c0834f0b4a2bdc34c8b06830b06dc0da81b91516137c2728b0102de2c1a0bcc0bf00da04e40da81b9036e04cc54582f10b4e0e4437a8b09065a14f406281bb147a0274582845b050e1c7448a813b00ce1e4c0d583570d9e0d547348e731cea0e043f285dd0c02191c3ec84df1a1a21142884109818a06dc05f806d027206ec0da8133147a0274582845b050e1c740dc8a8b00ce06ac31f8109161214f419686e1114a20ec27184df09ca2bfc5808b070ca605bc57a835705e2164a084c63f018a06dc05f806d027206ec0da8133147a0274582845b0e3a06e454581ab0212194432a8b0715fe0be427285391052460434d85b709fd04262d383910de603140db80bf00da04e40dd81b5026628f404e8b05050e1c740dc8a8b00ce06ac2d8839b07122bd419382f10a8a0d5c1aa85d70702326c05d88b50e0a180c579826d010e02e4028841f04922bec02b8236818b02fc0368139036e06d4099859f071215842b285050a06158c580835715fa042403680bf027204cc0da81b70aca0d5c2b1861915f9027605f806d026604e40da81b70b620e6c31c809d0aca158c1ab861315f9027605f806d027204cc0c480c5036a06dc2d8839b0c720614584832d0a7a1c6403381ab107622943df86e10c7e06d40db85b1073618e48c98185161216dc0dd8a3d03722a2c1cb8391013a0d4c5838aef0c860064141817906f62bd20c4c1b5037206dc54584e5013a2c1a062c06d036a02fc09c8133036e16c41cd8639030a2c2419687190bfe06ec51e81b91516019c0d5858b08aa2bf40628617013a0d5c5798b0706aa09e417c8df880db06d403680bf036e2be40988183927a05863c9873880e701cc5d282c482131c4c38885d70b3e16c422384c11c7d03162d8839b0c2618e204ec5b10736170c8c9406d817e0de40dd81b5035606dc1c885a7025a159c522809d06ae1c5c0848b3f08b601b437986f50c7e175c0628a930c9e194459c8b2b0a72138c06e87e31b0a45f4285848a818b06dc05f812d02122cfc2b381b5013a0d5c38b85a7072201b437a863f06f20be427280c502c213fa062c1bb036e291459f845b035616dc34d888b107614ec29c8b3507522ce2036c161037606dc05f812d148a042459f845b050e06d404e83570e2e03142b3837900ce06ac03686cf0a7a39a473986251cc6060c54982f909ca1f9441d86dd11161a6a0c1c1bb036e29141ec8d27003217245874161837606dc05f812d148a042459f845b050e06d404e83570e2e03142b3837900ce16b41cb81ab0722169c2ff8705116222cc8eb862d0b6e174c379806d0a7a20ec2728a930d5618fc45691cf116606ac0db853d0dc220ec19884e31656194c59c4109836a06dc04e83570e2e031405f812d0ace0de403385b1073618e48c985ff0b6e0614382806d0d9e22bc45988b50a7a39a48c081090b862a4a084c1bb036e29140d582f909ca1a6c41d86dd08aa326c59b82790c2e2c8a04ec1b7017e04b42d8839b013a2cfc3088638813b03140db80bf025a0de4033859f036a0e240dc8161013a060c549869902de2cbc08480eb1b7e1c2466641838bfe06ec0db812d148a2c8c045845b050e1c7448e81370ace) (ReplayFast.packedGroup 6 0x212432645058e9e1eaa281c6d30d75137641f87a689b71fcc1dc44d7842a07aa255c36108b51286362833f0de1122e0878d3685a30b4452781ea88b70d8c0f64211842207aa22acf670d0e3d7a21dc2ff024510b61b88710884f2124325440f86161aaa205c2db05490f2616e82a4876b1eac0e343af86fe206c42c439988fe152c67d43818cb6026c797437f808200121bec43b077d0dee3a8885486f3142c020873086ef1ffc1f5437585da212a1aec50918250d6e342868086af259c622435383660d4a1aac3a71a190d3e1b08bcc865f00fc66f432d808a0d72195c1b1137d0c9e1e0882e862706f4896430d837a1cda178c03f19fd01c62ff807085db0e8c65542c585fa2f0a112c3a318d9088e112839504450ac60258c248507011c623427f8ae618a213cc0410e2901ce1b38072846f0dac664423589e632fa101c04b184d06be1b98c72832713dc2d7418b89da1a420c1c46d094105be18683c882cf0d9c58541658aba1d120b0ce2f094a33c20a3c46101a504ee1a481358aaa1bca097c2db025e04c65a482a4825f0b6c095c2a5023b0aa408dc339057d0466215825117e1042629a85970a65031e2438c12818712b41dc40c185be0a9205dc54f0de10276008824103a902667af8f7b08463db2039c6cb00db15dc388406780da019c0398133027204ec0da81b7122a0582039c06700da01cc0968131036a060a039c06700da06d40db8af9123a04dc0b0407183b606d40db839b0712021c128826f15e5019e0db8067167a01b40da8b030f2604d44928737036e019c49287930b69019e03680670bb61e4c0dd81b502322e640958a59128e051c0b2809d06ea0c4c1a8812f0406139405d80711896102c45088a3114e1dfc64380c3023a01cc08d815f08aa026406040c380da046409581b5037629645cc814702ca027403385db062602ec62580710816228c8eb835117020d3c5c3801700322db45d785b70b8e32a419740bb80da04645cc812b028e059404e812f040613940da81b706aa0d5c1a88b81069e2e1c0dd8a590656019c2ed859f035616c40b3832f08b6031c11b85fb173e01542a3810910d202ec404883b01861034213808707be2e9c30f844a821306ec0da8a5908b60e6c1c4862f021216e42ff8b6d02d3079413440c788b6014c11a87c922fe02ec43080c70c5e005c00c85b7175e2db20b3c1b5037629640db85f50bee2e7c04080551a7505960dd81b500da04640958a5900ce06dc38e8719065e2eec2fa85f7173e020402a8cf4828f06ec0da806d023204ac52c8067036e09fc14382370bda0cba04ec1b500da0464095832b173206ac0db83910b4e02742c4858d09be138c2728bb1175a080c0b7850706ae326c1da86ad0d6a193c378409d836a01b408c812b1732019c2ed81b7013a0bb417c82f1170e080c5c1869906ae051c0388c4b0d6a102c452889b115205942b48bb10cf20cb4255832e82cb06ec0da806d023204ac52c81ab1076116c381832f0cc60cb20a3c0670722169c3288282813b06ec0da806d023204ac52c832b173206ac0db873b1936463c40391d7114e05941588167013a1f942a385430326051a04ec06d023204ac0da8b6d0376296419580670bb616c41cd858702d218ac19785c70c76062c03886e3013a184c30a87c1174d062e0dd81b500da04640958a5900ce176c0db85f70bea08dc5cf8053081d05a604381b500da046409580670b3e16c42ff842d174e1744225416783560464195918f02ca326c453873b23ae321c0dd81b500da04ac52c80670bb6167c0db838902ce030c2c3805300aa08dc0a385fb0bf201c419786e302121ab404e85ff0e2105960dd81b500da04640958a590656019c2ed81b708b2116c0a3832f0bf208dc02985aa823301b403381bb036a06ac0db85b1073606e45c98ad114ea0ddc0b481650316080c38d84e50b9e09e41ab835f023232540d785b70589059e39d87e5190e059c06141af8e36176c426869b193222342fb8c9b04fe300a0c5c16502d20ddc0dd8a7500da019c2ed85ad072e06ac36c818b1a021aac2db835b0b8632520c5c06d0db205940b48377037629d40dc8ad1036a2e4c03385db035606dc2e7827906ae1c5c0c58c95050e046464d858d09c6229c64886e50c9e32620c5c32700cd05960b48377037629d40dc8ad1036a2e4c03680670bb606ac0db837f05da0be4178818b0406315c34c83570ae20594328865300e232442a484e301b61b940d788a500a6015441d8c03028e116c2fc8c9482cb06e456882f904060bd45ed837d00ce16b41cb83910b4e20c42e78c950de20594038416980ce0e442d3863f02d23264141c5cf0de105a60b482030c8232441d4828282d318fc0dd8a7502d2300c13f8165192a16b41cb8378850718fc0dd8a7502d2300c13f8165192a16b41cb8c810506080c1bcc5c30d550a0e0dd8a7508b205a4601805304fe18fc1cb83910c86315c15f81c122f505a631f81bb14ea16b41cb839106f201c40b48283050e2f6c64a88310406190c3c28c5682d30de40388549037629d40da8b9300ce176c2cf85b102ca32542fc8c8108b201540b48c87100e030c2068087011602341ef8c351912185c2254169837629d4033837900e2059464a85f9190201540dc8ad1072e0e443ca87c318ae0afc1208d3a82cb1c640dd8a750372)))) (q (q (ReplayFast.packedGroup 6 0x1842c981e8869706f481282bd1f460adc15d82b3037e41343c98eb706963f4c092810f0e620814105805f0d4a0b543a8894786e207b23a8c67f129213b429a47319d6e06f481282bd1f460d2c7e9810f0566049415b82bb037e41343c9875105aa0b7402f86a503d22bd439885931e9e004445b80b51e091d460df81eb20990d2e0df904d05b607ac0df904d05b606f481282bd056e0acc3c9820500be1d1c154812706ca13bc08542bd837a40940df904d0696081c104840b1fa63e8c15e8eb7024a043c47542e186c60b8215ec2bd055606f481281bf209a3e8c3a8820b040e082475b8b371fa60494087801503b21a9416e89468d4b422c84890930d4a1a1c4834b37837a40940df904d0ea2081c155879305b60a9c0f683630f3221c23a8c2ab069706f453f9024857b06f48128015037a40940df904d0556316c75b840b1fa63e8c08787930696075c15e871503b2081409288f90932251c16a82dd22f21d424a3c7930546116c3cc455d8f26251a1a5c1bf209a3e8c06e855d0c7e19141a58ad31392064c483455d9f462cdc06e80df090a0aac0de9025037e41348488c5d08160cfc59c855d234605f400891a4966f0aac153434b81ba037c59c8b3702de12140de90250c7e191c1a5890a966f121415581bd204a2cdc31f86450c8e287c1a5c55d0696224c37a841d02f92ce624282ab11ae05bc4948645166f19748484b3587ba003c1d84b2f852e035a596c4e90aaa01e2595c5cf0ba63642591c045008e14c2590c36916330d8c1544b1586d6041c0d14b13868a1bc2588c107034906868f08009009606823eacb11202a1f548594b119622430428790169623142c2849018961f0a341364b0b851a18823c3c0470011164e1b48592827f1e1c09f47f785761fda584c29300652c1e1a1817c960b31f40be4abd86862af2580c17d178e155c2404aff892a120255fc2ff157d2be617f8db295ef0e9c39b4af584b6338a579c23b19592b4e16d81ea95a30a9415381d703b20b3416b8798957f13bc6d9474199de1ccc160876b0e820a92551c54b0aee01e23c7c03d0f1d2a4e0a787e695032a047fe8ffb0a123fe2540d1750a1e143481b4953830224ec4a6866712a529fe00a81d694eb120c25f84bd05cd185e22f86171745296615982cf0549295615d81d29373131416f810a936b26d433286691371252616e86829283254c4a086011291293e1548d15054d21e643c80f8948b464429749e5853207a24dfc1530d230dac154433181521a4405642af837a0cc432182af231d07f60de81bf03f925de0d280ae928f0a943fbc7f7054d24f61b4828f00bd247627b86a2916b12e4459c127020522c62a584e90ae601e2457c3b110ca1202396c1bf006e1cb2414c011105122b61d2884a8d7700fc35d48a9874a16d2453c3a30e6d0dfe1d2837e914b0e8c67e48a190ca224a447c1bf111d150e01f8542913713f40ad488d853218f2445c29106920922444c03d1e9522062348e4490f31dcc409847690d7087400681d690c310f41df484d884630f2042c625010a16ea41dc6850b1d20ce2748680906340a4417c5d1204520a60eb81d9040e08e2413c03b1e0106b60d681b101e520960f6867f0d0210b62be842c90470a6431c4749894a1d22410c69d0cad201e30d81ec8fcb129c284842322891f862528423194d1f6621187f88fab143485f46b78df21ada3e9c50b18a11f3e01d8ef08f930a5c06a47c38afa1c2a3e0c50b10361ffc6ef8c508f7f06fc7e547bd8e9a28121b9c3730e251eee21c83be8e5b1cb489a47ad8a12031436a84768f4f043c07b479f9032392a3cdc20b03a91e56020803d1ed51e3e0c081428f0b0d8c56944dd89ba07122f2c3010cc1021604285e48f0315f4388477f807a06043be87328db300f40c086d90e651df63bb80f88edf44b443d80c48ebb00ec7774751910a19623a2c69d0cb91d0608782ab01c91cfe34e867c8e63413470787148e4f146c1ff47159c06082c0eb8b1503a91c265a480288da300fc7a740858da20212183c65f0cae0c1c3304615837e1852382c5d321051c0e242865c8e0320dc68e46fd86e2187c53546e3a256336a370c10f01c910d6221843500f11b7e22083be86a7151c1a946db837a3e4a308cc8d088a09944e98cc50db618442ce46db991a111413289d3198a00bc2ce46d98f16050a36bc87918d11b5640c887c8d970da413346c589520d5202ec40700ba1d541f546bf86021aaa35dc4251a6a213a1f1c4a7074616d43db88190b1611dc1f187388d6b0e8c886856a8d371edc2b5469980723bda34bcc6101851a462c181a484af00e40de82ad04ad194e1178ca48ca315ac3d68b4a8c9f121c5a5464da0a208bc77d462d83e218a68de81c68c2b00f439c4611852e17e2305c2dd00c117ee15581c68beb129c2fa856a8bf307a40f682fd045117a60f9809a89bb13742f445f58f5a11da1dac30d076917c632d809a875f129c1d183ae8b5f13bc09045ab8b2e168c22345a589f200ca282c505013516560f981f71d55164e146805e8b230b74340458d83ee28122c5c4a70775162618d83e08b0f0dbc0d244718a160dfc40d84708ad7129c1dc4549859607b227cc4f9024515162ba91728a87010479c454183e607c4743453d8682091229ac3070d5501ee0db81bb00f514ce19c82a88a0f) (ReplayFast.packedGroup 6 0x8040b1c9a3058d04c60df80651ffe06f480e82a51f2e0adc7a38131021e3a948898efb02ea057c48d80eb122504c60de81bf11be239c477827705d607fc12987cb0f7104560df8065037a407415282b714b21e4c10c805f06ce172433f4065857a1e4c0988065051e083c08a805f05aa0e641524115837a0a3c10581632042083c0fe8fc7042a3a7c09882e10a4a40bc256823104660a9c15281150db6043c47e88d711d613a406f88f8846706f41a282b90db640b408788fd121613b427489070c8223e2118c1bd051e082c0b19021041e07f47e38525205e12b410a8e9f05c21b6c08788fd09aa15cc2be88ff121e08cc0de82a719d60cfc81886af1215058e147820f041604c43c9823100be058c36d423185aa12ac1544163837a0a3c105820f03fa3f1c10a8e9f021e0f2c09882e1064a149411982a7054a33844758115067e0cec0f28ff711ae242c47188e702be058c13a82310f8e228c18d863f0cb21b942e285df12050c6e0de902d0d4e0c563218906846706f4292902f064a379c6f1813105c20ce41a2834105720e64479890b11c640b435381e5120e239c345827506a21cec3ed87c70e0e08cc3698314851f0f1423281bd20420a3c18d81e8851f06f423287930f0a04c4147805f0a4a07f47e38cc50ba60e2a292c2dd0a660f220fec1fd08150e2e0de902f20623cf42e69029204212b441881bd05e21aec20384fd0a1e3bdc7fb8319008a366218dc24f0f261e14098828f00be11940de902b03d60b0416d82dd1f8e40bc3af84ad071640c4675831b068a1b3c29290230d2e108c311860c871703146c6887c851f09e423281bd03d20974815828d051e1e1409882e105820b6c16e8fc70ebe06f481787930d2e172c81084f7079e1a9c74f838b20621be4487896b0032234a34bc4ad0b961a1434b478585aa0ca619482a888cb04c43c981e903d61c541b482dd0022119402f82b7054e2bcc0e94465851e0a242e58a5509ee373a032c46500c91a362bb848288cb1194102868d051207a237ac483090213a42bd84d48d1b119410283e48c6f27ec4d986671401183e48388cd003225922dec6ef0dea145c2aa84808a7b3aec84b90a31fae42845068fa688cb005423282a5054e1e4c098836100be0cec0ec44658f2604c415b805f05aa0e6222dc255079208d415d8a7308fd019615e813100ca095416e83c9047e0e62194c36303cd0956354866109e611fa11fc2dd04f10196098879300ca0b741e4867f05520ce41b38316822710ac3074065857a06f4813813105c21e4c8178065055608fc81481130a7a09540f7839905aa017c1a1834505721b6c8168687120e26044948a1f0bbe036c2de8d1d1092214212ac1bd0a7a40a481381310f260e640f482d500be0d1415c902d0d0e260450f85df0bc6284c4e7846515d107f616d8398822706f415e823f205201948138273070e06f48178de71bc604c4170879304f20b6c14f8fc7022607a412e8029051e0a34815875f0c4a270450d8a1312fa258441e86ff0d1a0ca40fe411384e606f46f38de3037e0a2c14c8291041a3a7c089868d0db6043c471890311ce09544794113837e241c4e2899d14262604089825586a2189419487cd04a908fe2e6823e873304c43c982a90f0a07b211fc065047e0aa422d82a9067204c41c9c793062f017c13cc1eb051607b211fc1bd204e019411f82d505b640bc098879304f2017c5438345068217f41c981e3090611fc2ba84f1062d09e622e81bd1f8e1e4c31b827904b63a7c0f481ef167640841de84430732120a31bc45d0f26174411e844b03c615d4241423f837a0b6c7e382d50ebe40ac817823f0df2173c818423f82620b843c981bd1446243c343902d13d21b6c417810f08523a7c79e823f04f3083412d81e880cb06f40988793054e0a9420583611f8e18dc810806508420efc13c888719d63fdc11b805f125e173c3fd492f84ba07a414c8b768ff706f4815875f0e5e263c4a0825b19cd09e60de90270ff606f48178279204d1e3e343894c84f306f481882a70b9a40a413c833f119109e60de8659161a40b2032c1bd0c6e40842058fc7054a0a9c1b0830f205e409c09887930f1e40c43fd85cd0baa40a481182791fee33841a7825d03d21e6414c8b77086623244b9839300c9232637788c915fe1bca3fdc1bd2062102c7e382a5054e0d8481782e120561d7c37c8a231356243c343902d0cba196424a833f0db60c8c08780d91d3e2c14497478f837a409c36185cf0ba61964814902b205a189434389e11636284a13cc1bd04f2143c3fd878b112e1e3c35e8f3d0df218448154637837a102c7e3902f204e12b459e81bd0c6e3cf42158425205620c62ea90228c6f108415282a706c2102c09887930c6e099466285d30b9a20c4310816709f6120a418c36105320d3c8c9859b08da25da31bc1bd205e409c815875f0846408c41788310bae189481886f9143618dc14c8b56967b0a9416081bd18c61a1c81684970cb91d7e389875f0afa120a59dc4ad07721fa43a58a050db504c6165813085c30b8459cc2cb06970c1415242e1966e049c59b812305b60aa4205833906961e4c10682e100bd2cde27784f508fd1cc639183b8869707ac16d8e5d01fe11fa15ec1bd037e413481282bd05660d2c352806105b613e2352c00d04120adc15987930066)) (q (ReplayFast.packedGroup 6 0x12140df80650002413c08786e1120e23cc3b380a50e9a11a450285b9120504fe0df81bd00ca407405c81158f2604c4153411181460af205cc2bd0172044416b80a282230af405c8b3703f60e1c1a681bf00ca000482781bd203a0a9415482bb0a6a0c7c1b3836320aa028c093905901d226e4085800d0012415c0a684c3097e1a1c4ce8a230ae21be4088808703362f0412c4111837e3d1c0458095119a27842308147008e112205cc06501721d1c3df40b9870606fc0de8065203a07fc0fc82a9063a3e5c05c81111d4a444c0068efb022a04fa0fcc1ff070606fc0328001209e06f480e82bd06c20b64153905704aa0aec7cb9055017204443438ea52226241c0068efb235e045608a817503f107fe0fd81bf037a019480e81ff06c20b64153814d057641520ffc1fb070606fc03282a9063a3e5c05c81111d4a444c77d8175022a244a0fdc3650d2107e60df80650002413c0de901d0f2603ac076891b12420b643fb866120ae4154343892882230e1c1c181bf00ca000482781bd203a0af47a3811102ce0c7415382a905760da416c836b20aa415c12a814d0d0e26740458095119a051c4f04167837e019477d8f47057a3ffc3f381750f41044603281bf1e8e06f480e80b91d4a003415e879302221f440048fff0fce011c0c0904b02ce0b643fb814d20a9059e0c081bf037a019480e82bd054a0aa449d82bb063e03bc82a9059128a053428784c10d7641220a6c1bf00ca000482782bd20ae09543c741118fa201940df8f47057a3ffc3f3879681730e1c1c181bf00ca000482781bd203a0af400b810f044e044445b80b91e8e02d477d8011013a310c82885bd0c7a4154485883d0da6189482c85d320a502e646f8111116e06fc0328001209e07e40fd838707060d346f981bd203a37dc15e8087027e0144008809d188641442de863d20aa242c41e86dd1a3e02e209fc38300ca0af40df8efb022a2c0446b411580ca06fc0ae815f1ffe0c7402489be822306fc0328017070e06f480e8b1f1ba611ac06b40bb8eca1b82000c3d90001028e59b8122800306fc0de8065203a028c15382b3000204947cb87bf1d4a043c47983c520920aa416083d507a2029424f8730814b019415e8793037e120c23f8aa3066a243c82c85010d62242a000c065037e06f480e8015000206fc0de8065203a0af405182a705660adc15482d722c6086416f82bb03aa0a540528d250b95029623f810507b23342000c1bf037a019480e82bd01460a9c15982b705520b5c8b182191f2e0aac3c9800102fe0404241847f09fa1214052800903aa053411c8fff1df644bc0af813e814b06fc0de8065002a4072051c1bf037a019480e82bd01761efc08881ff022a12fc0b382a505660adc107836522c6086400a81bf037a019480e800903aa328c05180a5052a18844c79052841f06fc03281bd203a0af40b382a51f2e07fc15580bb0f7e130c824849f041e00340818201021a03944368766841f06fc03281bd203a0af40b382a5056602ec3df81ff096a22ca100c2bd0f261214457416780ca06fc05d87bf037a40743c982cd05ae059a0ffc1bf00ca06f480e879301761efc073801515a1039e15e847f090a120c27e830f037e0194155829f1f2e042c2bc8a93029e3ffc0738efb22260d946688b108223019405d87bf037e06f480e82bd14b203044dc84c5056e0d9424186cd1906458a05dc1bf037a019480e87930176127c0888a59040207fc3404201857a044405d849f08fe120c3c9869f04021a0c1e88aa2840304440df81bd00ca407452c879303ff0b640b3c29f0263005453f879903b1044615e80bb093e11fc24181bf037a019480e905702ce044415982bb053e07fc4da40bb837e06f4032901d057a02ec331811105660aec14f8131090611fc0b3863703ff13cc3534131837e01940de901d02223e5c14f82b705760acc33180e90b6e0af43c98d25005a04540fe810f1d4a07fc10e805f069a0c741b283631ffe254c09841ff837e06f480e800d0322086458441fd91de241c333890e822b0d9c3af857d0591044633180e9037e06f4032901d1be637dc15e82a510d60d8475282e7072a0e34174830105fe0bf40eb81d31f2e0044124810f0b9a23ac48388df0ebe414c134890f0dfe239c13b8603055e240c2fb890a817706fc0de8065203a0af482b80bb05820a7c4358ea50222130482483b90fde1ddc08a80f682c7043c47c411180ca06fc0de901d01760a7c4358ea520ae296407481110cfa1a7c8b088fd022b043c7cb411181d20af4241871f128a01940df90570d9a416427e80bb05820c3c2db80010dee19dc03986bd13f617342ea861911222264828904b13b21dcc3fe83eb080615bc07b8405065502ee0df81bd00ca407415e9057054a0aec15b90550222120c34186cd017601cc82c89ff0b9a1b4c8284111837e06f4032901d057a0a9415b905714b203a42db802d097a0454088916302c619fc2e586c90c621c420b1c065037e0af40de901d20ae296415285b701d200b408a81110982412415d905505561a1433a81630e3e1204242864b10da21ba0b1c065037e06f480e905714b20a9415b916304e63e5c2db83d91d4a043c46f890f11b623bc17581ff06be058a088c1bf00ca06f47cb834d063a0d941b18fff0262060446d893b126e24cc087811104ee) (q (ReplayFast.packedGroup 6 0x7ac0a584a9205e1a044a4830b06e2187c02f858914d5052e09f81bd01c2408404281eb139223f408783c71d3d03860748029027e00040de84a701c20ad40a58e9f021e23f40b78121093219720a5c0850422038600084a701d2038427c88fc81c303840078085136603a40758945010a00040de800905521c7c1b2814b13ee06847fb850b20450386074813f037a3a7c09280e0825713d409040298052021409580b99692073a014c0850176073c15b802907ee02e40308126817302143c98065020500a604280bb039e005415b87930e2a02e40148085128d02e604280bb027e083409280010172059c0e78201090e1d440fe420d810a0182100c08500c20adc04280bb0f2608040328085229e2d9a100c9ed010a02ec09288f9041a08044a3867e841b021405d82b70725080604289b10402199c4a389f2840304fc7ee810f1d8107f609f90ad1fb63afc08781fc839f02141524167810a05760c981ea8173021407380b909e6261435540b989e20574000846f002a1214042849d0b2e168c0b381cf0412182c0f384cd06e20dbc5b380b91fba194483c41cf8f261c541ee416782ba0e0c0b385530aaa0e1c042879303da0f141e3806503d60dc41318cd103961d4454385fd12e6428c29e88b50171059e04284ab05450576042879302ba04c4151415d802a02143c982b70053017c10281d50052079a0a3c5a307b9021609f800108de1e4c16082cb05aa0b6c16e8147010a059c7ee820d02ba3f6c7ea848704021a1c24f84a513da3f3c1df83c7002a465c0928557120e24a406c81cf134d0836042814705aa0b2c3c9820c82cf02140a382d505961e4c0b3820d8576196400a8a7f03b208144424167810a051c16e82db05aa0b2c09f800108de1e4c0b3849f0952129c8569079090e0efc1e381251d82043c48388f9232e00542aa890b0c8623ac0e7c2b700be00246728af507f608f20b3c08505aa0b2c160813f00021e4c0b38209001a073c243847310261dcc07b810d0066285c44e91a8839f059c0ae909b010a003416a82cb0f26285c0e7805e82cf0574042814705ba0b6c16582c1027e1e4c092816721363afc087890701ee1dc43a58015140a006c0f785b9016607a44e5893d1079059e09f8001090e11cc409877301ee043c76082011d71057604281470416172c0b38a7e810b06f4042902705ba40bc00082db1f8e12a4165813f08de0f541ec83c5024e3a7c26980e1821e23f2042c1bd05820b74817800105b63f1c2548201205a051c165813f010a001c10684850cba0aac14f800f1d3e049408788f301ee1dc43b987651026038423b815d026613f40ac8ff6841b04fc00081bd08e6204c3b980f7021e003c74f4201827e000424386d6810b0b740de902f00020b6c7e384a9058204fc042848508e6204c3b980f7021e3a7c1e38651204102163c982d50596051c32e82b900be195c16e81bd205e000416d8fc709520b0409f846f076210042ac81cf1d3e049408788fd01ee134c0f187750ee224bc41f88350bde40ac0429028839f051c16e82db05960004237820d078e0f5c269812313f6257c01985b9053627e20a3c2dd05b60b2c160813f000206f43428147205e3f1c254867110fa1de407b810f1d3e0f64658414785ba0b541658793039e0aec0a3820b040a1aa402f84f30cbe07e619f82a6828f1e4c16a81cf057620a41658c4314aa051c5d541cf85ba0b2c0ff416785aa0b2c3c982b702cd04fe0df86db1f2e04fc15982bb039e07e416e81ff89ee1a9a0fcc1f9037e3e5c0e786db027e0aec0ff84f70a6907fe1058328839f06fc7cb81cf095604fc0e7829f03f31b6c0df8f970f2604fc15b82b3062d073e0e78fa505521b6c09f82bb1f560adc15981bf1f2e00043c982d505b60b7402f8f8d1f5a0814254868713f603fc0f486a5051a183c74741cf8db604fc15b82b3037e3e5c3c9820b0b960aa416a8167927a017c0e78dd6829b07b41b18130827f04fc00a86da828f2bcc0f4413f8aba1b6a073c2cb0177081c0f540b9936a18da032c27903da0dbc02f4001837e01940de901d00020acc15280a585fa29fa000c1bf00ca0af405d8001092e4152000c0bb090a029405c81bf00ca000482781bd203a0af43c9863f027e0aac11a80e720ae1a1c68e886f1072005424985c10b760ea40f789cf03aa08ec66190510bba287a073c2bd05be131407382a8817706fc03281bd203a0af43c98481114211fa052c0b9057a029405181bf00ca06f480e82bd054a3e5c15b82ab05521efc00a8147090611fc38f9191090a123c0a681bf07820f4c8248ea50176043c47780f111b505363c98079066a14841914147837e06f4032901d002a3e5c15d90550556000482782bd0f26127c10088af046a124c24781471d4a0f1c1e9904900f20ee425e87e90e02415a0a3c49f037e0194000904f057a043c37089070ece1a1c88490570772130482440a580ca1efc05c81bf057a1e4c1738f97014a120c2408a75093e12cc26084852092124c09f8079055602ee0df83d307723a9405d87e8814b06fc03281bd203a0af43c980a508f22282088c2bb0cb902960df8065017204447cb87bf000206f480e82bd0f2611fc2a580151b72123c355813f056e0a7c8b180a51d4a0f4c10b807903aa14842ba8579052608e401480af02cd029615582bd08fe) (ReplayFast.packedGroup 6 0x17342e9824916460292031c49f05820dbc0038351064a167c0dd83910b620e6c1c4844704d2167403187d1049217cc7038df506ea07bc0eb829f00ce0ede23c83b086eb07843da87b7077635842128e0a80c706ec1b7839b071209a42cf85b106a2111c2ce849f000e0c940278063076e0dd470543b780ce11e4449437585820a7c0eb81ef1ac237d40f087b50f6e213c703436f86ea0dbc0dd81b50152187405543af81de03c45504399836a06dc593808b15f90e2e39481be86eb0d441c48c19072e0e441cd8e0b22c63584703842511490dbe1a883250b3e0e5c0dd81b7072216c41cd8389088e09a4616836f0482382c70d91631c0e358469d832f04a22c9c53680550fd50dbe1cd832507220924008800886a30dbc1b583510ba6386a1b5c59f0722169c1c4836a86df0d441c8839b06ea0dbc1c583938b9a09221c5c325002244446b0437586ea37d21bfc5cd1c350dd61a883751c350de624e83b086eb021c60c83250b5a167c0dd81b5036e0e442d8839b0b9a0924008804500fa0cb420084fd2252382a1b8c1bb036a1114055436f837606d41cd838904d235c402480a886bb167c2d3852b01490d462cf83910b4e0e6c1c4835d06a2010c02482490b9e0dae191853100cd0d461a88d6086bb0d441cd83890bfe09a40dd81b5015235821aac5cf04910d461cb839b02960f1c195434d8b3e169c29683210a55074619281bb037207440e5803306550cee1cb839107360e241a6432b8b3e16c42ff808708960e6c1c48269072e0e447058d1322c610a4128833a864b06ec0db839107360914121832500260cac03e434d84a2458a19dc1bb03722b04536801917a10cae02285cf065506160dd81b50fba0612197c42308523592195c59f0b4e14c40524329874e0e9471f432587220e6c122841d04850c7e1d183a51c5501de05c87aa80c701dc8ee40018002018a18dc00115ed0c5e0008740862b00041db42f780021dba175c00106e90ba6000835c85c3000436242d7800222b2166c00117350b26000877e858f000445442bd80020f8a157c0011971050600081408527000435a428f8002229a13bc00106f109d6000847084c700041bf425980020eba063c001018d0956000873884a70004197423380022fba118c001182508760008c368433000434a416d800205b210ac00106a90846000866c841f00046de420d80022252100c001108907f60008cee839f000439541bf800244820dec0010e650686000884a82df00048964163800221020b0c001220904fe00085b4822b0004421400580020012088c00116890436000912681cb000436c40e183ee07d46f040bb80021d4a052c0670b5a167c0da83910b620e2405240b980021cda052c32d064502162cf81bb036a16c405480ab04ca111a014c4fd061e019a000c1bf037a00a480e808500020acc0524001837e00a400080b920ae038424280bb02c2412205dc0b901760f1465840bb837e06f4014901d002a039415d80bb188503960df80290172415c82a80e50d0e0f1482740e5805206fc82a80e1090a06f480e80150172415c04282c1027e000423784f1232e0f141e381272322155c2aa904f120e28244948a1f01b2269c68e829f10de271443b86b30cde357c82c40e1805206fc05c9057037a407409f800101ca41241e2904f1962044482a848701c1039604282c1037e06f4014901d027e000425283b90fde44dc43d8d070ce241543428110817302e4014808505b206fc0de8115203902ee0d081d8817300a404282df0f7e0b040df81bd203a04fc00082ab05760a7c82a8487017641241e38ea5024a02e4370810f0ece1d944798773102203cc88a817f09fa04e47ff815702b6011455e40bb800204fc01481bf037a407415d9055090e19443df40b980521efc09f81bf1d4a04940b14085837e00a409f800101761a140e79049010a415424382a5055605bc439876d10320394239864f021a127c05c41cf837e06f4014901d1bda02ec0df81bd0052407427b8193078a14d453f41a18522052a0b7c1bf037a00a480e82ab0576192c82a40bb817602140b786810cfe132c25b81a1061e000409f8029037e4154243849f08e620443b2881522aa1efc37b83c70d923a940909059021e1b8418a86b88343000409f8029037e021482a8487017605bc340849f08e620443b284cb0f7e0a8c15586e1078e3a920b7c029037e4124000813f005206fc0429055090e02ec340849f19e5053633f86c906ce0c8a070c68713d902ee0df81bd0052407482b813f00020a9415d90550176412425280e081770f1405d414b878e0f1411340e19a0e21b440940bb805206fc82b813f0002413c0429055090e0a941558d1d10e61db440c80e508e6043424f84a90173041c3df4085837e06f40148ded203900a63c98085005202e405d82bb029a1a4a05cc08501c209e40f580b90296172417b414b8172021413c81ed0f26052c58c805e829700a404283e105720cfc32c402d861200b2070c1bd029603a4070800108de134c014808502de15f433f869d204e1a14810856b0fd207ac41a858e82df052c07480e1000211bc0b3c4eb099d052e01481bd1f8e102c15a82b9010a1e4c13c81ed1642017a070c029010a1e4c0de80e11f8e102c5b382b9056a0192070c029010a00043c981bd01c240840f683bf04f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x362c6cb86871b351a5633c86568d270e5c1c8839b0712458a0c8c5d503210fce2d885a707e51a462b88e0e8d1700e469d438b87160f9a33bcb7f01d62b0a33ac13d0cda0154338c059145919b60dd81b7037204f45478057145100a62a981bd0f1600a2330c407045e2fd21fdc1bb036e0fea31fc94905ba1c8231ec4a70221187e31e861e827b06dc0dc8a95037606e455b8053146100a60c0813d0052182a31ec1bb036a06dc31e8afb00a6295a31ec1bb036a06dc02c805714790dde28483768c6f0e441c4839986460e62318c04b037606d4054462389520eda30fc1bb036a06dc5ba8af100aa294a307c1bb036e29dc6028053168d18360db81b9151e015455b460b830233640df452f9a7635843968e1a8733019c2cf81b5036e169c29783990a550f8621083e08bef129c1db45f38646019a2dac06307360e242e9826d008616d22e2c1bb036a010c05545b5802601ea2cec65b034115c60da81b70ae116260da81b70b11163e29381508b1301240a945718a4e01340aa455d80c646122a9c0331b4514f628582308a672b340768c748a4b00ec4334471807202e20efc1f1038d02de87a88470771014621487d2806702dc705803308e2010c2d8859f03be16b40da832d0372041424f803500a21e4470382531ac101466e180511c1d00ce0198d3a88e300cc05b806308e201ec69d447180662fb2028c50b076d00ce3c18051102e1e0c02881b908e20e5c0dd839b000e00cc1ec822082a306d40db815080a306d40dc80b702060b040288c0d08e20e5c1c8839b0712382c8b18d131bca0e940f883d480e301c427ccdc709ef36040af8d3e88e302dc031801503b2077c03381b503723022070c4f701c237f205bc47103be019c1c48391009a02da27bc1f103ea37aa238c1df00ce0e241c881b5036e055405b41df83be11c43c88e0700de0f8a0efc1b50372077a251c0b90f6911c60dc81b503be11c219dc33b1c3512661db8d6a88e3383c037846589fa0ede1d383b6832f292c532805914f1023e0dd81b5036e065c431808f17e6014c592408f8116023c5ce4445a26e05ba040c1bb036e10040cb80811a75102e8848114876f0edc23b4405a27a1e240df4403893e0f8a1fdc06301010f8e1d1837483bf127c0824097812e128c0ef43dd83e20ed21ead1ad039d01c66fd8e370b3e06ec0db85b107360e246b2844d04de09440388a41011a2c9a1dbc00510350e66026815286eb001426d419180c60f940c885cd0ba600540da859f0b4e06dc1b581550a56054c2d880630376321464e81d905760a7c1db837486ef00141bb437583261a020c8c063000e07640ea82bb06ea064410582dd100e1d421bac1b503720dd20c8c5d306d6012403180070b6217340ea859f03221124192c3970736052a0c8c063000e07541cb839b02960e6c1c4836b0092099c031800703b20aec2d385b1037606dc8c2841f0b5a167c1cb8d3b1ac20c941ea849f073214ac033829f0d021aac0c88d171a1e129c68d43d580c6065c70382f11c150e6603181bb036e001c1b59185009200d424184fd1a760e6c1c4826700c60e640cb8e070fd6382a1cccd691ade0d56203810c864b06ec0da8197016a218a0cbc1bb036a065c192835500b2294c04a8a5c86ab06ec0da81b71482025451e4325836a06dc02b808d00aa2bc20cbc0a500aa0e62052c1bb036e298c02c8a4880c7018c052832505ba07ac0e583c8814b0c940528355032e0daa1aac35501490d7602491b486ab0c941c8839b1ba60d520e6c59f036a06dc2d3836b0a5605460248154814b018c2d6859f072216c41cd878307aa029426883bf06ba112a05dcd691a3202ec6a040a580c60c941c8839b071205440f4826d0b9a092400880a5001105461ee8063064a1d6c1cb839107360e240e6800902a2120c240849f090a35fc60c8e0b074a0c5e18b8d1287ab018c3c18c1907aa0f8c6ac8da91b4e36ac2128c3902210f8e19280630f060f542d6859f09aa16c4224875b036e0f8c1fb83fb1a32342468d8d0b084a1d645a880db1c910fee1fb8c1907f636146aa842502210fee1fb810f0eb235821fbc4a7095a394a1f1cd171aca38ec6c08e31021e12a43ac43d59c0e0f541ee84ad1c450f861c583ec87bb018c3c18da287ab018c3c18da3064a16b403187830b3e135423f848318320c7c2d8844909fa12143ad83d50eb21aec1ebcd19021e36121eacd09062e35520a8c3250396054415341199ab2046468443cb895a04421c9cacd15921994567411983fa3552031c06302320e441cd835d8ba60d741c9437585be040a1b7cc6906a321ec0b741d1864214a4033411986de0d440e88375023237d21bac03506ea0742197c3cb1c560cbc71b43cb884a10ac721437587360e24134859f0b62111c0da81b91c16386c7038da3084a0cec5608b7d065703b40884119836a06e408181050582127c70d81191c0d07460dd81b50b3e16c4223839b071209a46204063864a0dbc00383510b3e06ec0da85b107360e240dc80a5088e09a40578063054a072c0198d610656386a0a8c1510d9a0daa031c1bb036a167c2d8835106de0294223839b071209a4057806309060dd402781511ac20744153437586de167c2d38b230d9a0a9c0dd81b50b3e16c41a8844707360e2413480af1ac207460e88e1a814b167c1c885a70736) (ReplayFast.packedGroup 6 0x1b2c594808b0231019e2cf85a70a5606e456d8553036a2ec40758c71036e2d640dd8a8300ce00a42d6859f0b6201c203dc0670052154c01985ad0b3e06ec0da81b70b6206e42688a8315b62ec45ac80eb18e201c614f832d18be018c06c8c1b00a634ba014c02906d601c471180a71c0e154c6e184ad07c606dc0dd8c208053370c03885ad0066167c05384d500f600a43ef804b0aa606dc0dd8763029606d412283f70222108405540e5801e396a014c1b7037601ec3b1814b014e154c0da80f1030200a407280ef09ee2452077c07b036e06ec3b1814b005203940774029836e06ec03d8763029601c40538e3b074600a2078c1b7037601ec3b1814b00e2029c6b28d7701cb0e8c0e7910904ad01ee053831f01ca0fec200807b01e209d46b4804104a909d607880a7063e01c415787ff04ea391c71d8425237109d6053831f01e200f415787ff0fe6167c03885ad0066135412b8e2b04ee0fac71884fd0905095e061855281e3029c03885531bb6371c6e58d5b095a0bc203dc0130086018c03d40e5814e0c7c0388553037606d40a580e51bb6371c6e584ad0222073c2108425084644246ad8dd504ea099405740299a9e35dc6cd815f0051039607880e5092e34ec70f8071048a018c053831f0296154c0de876b039e442407284850186366c12b912f1bde0aac43842758aa606ec0da839b0712089421080af0ba609a2122c0a71c0d03c60a580e5090a029c18f80710aa603c471d8e311b8e38ac254827482971a2c6e140f180e2154c1fb80a7063e06f489b84731c1d039603885ad0066167c05384d501ca11ec7038c110aa6029c18f807107ee0dd2077c0a71b8e13e40148d6481cb01c42d680330b3e029c26a85a72339029e07280a700ce13f403780ef112610041fa810d1c1503be03880e5002a029c0338033078a01bc27e83c70b3e169c1cd848504fe0efc1d4842107f20fec298852d0ba6173c5958db9054e018c15581d503de03bc6c58d931b1e189407840ef8aa603bc3b387690e9a1ca450283ed1a3103c62d683970d521a5c6978d8f1b0a101c65940a781ca00541cb839b048a07540a583970b5a01c4072824510e20aec353801503aa07bc1c4829f0556029c1e383910b62169c1cd81ed130a0c8c2e985d70b9e16d431d841f1126121427f80f10d2e31e2053c0a7072e039416082a9002a0e6c122814b03a909161c883890646175c03140a78582167c01985ad00e2029c26882a9054a0aac1e38391071207b40f581ef0646175c36685b5090212146be80f18aa603bc3b3874d140a344a077c5530dc234448978d04814f0b040728391071203bc1df81ed05520c8c00a83890ba645b4053800881df0e5c1e3839b05820f1411380e5002a310c0ea85ad0b4e0efc0788893093a0aa4077848281e30fc403140ef87220e24366832281cb167c01985ad00e2039426883c7072e0e6c31b8245043e174c07740e181c2344a077c397071200cc173859f07361c4c13483af078a0cec1c980ef01e2180c19243938b5a0e5c35483890b3e1c4c2a98393176a30bc63a8bd70c0616e472c43938b5a0e5c35483890b3e1c4c0da839316f62e345c586030cca39ba1c9c5ad072e1aa42a981b901da14cc1c98ab10b72397a19dc553036a06e419d8acb17650ebe2d8839b0b9e18e2192c553036a06e4192867681e3154c1d78dfe81df154c0da81b9176a03c40778aaa875f0b0c737433b8aa606d40dc8bb301e203bc55443258aa606d40dc83ae848b167c01985ad00e2039426883c70b4e0e6c1c483c50bf20914033852d04060df4136424581ca0f1c1cd83c5072e08a40f58637053e0e5c2d68071078a1aa43618659048903961e3807100660e441cd838901ca0c8c1b58a4f0406175413683c50bf103960388033072e0e441c480e50902125c15f82a505ce09161e3839b0b9e175c1e285f90b6a169c2d8841f07360e441228397057e0e247058de51c3e34ec6bf8e17055a1982072c0710b5a0e5c1c886cd0d820a9c15f84970cae0f143544071872e0e4403880e5067613042418db9064a0afc36682a6864b1304241863f0bae0054031832503a90cee03880e50bae0e5c1c8831f1822018c19d858b057e00541f981d50d9a07bc15482c105ba0f54349458b9b72125c24086cd0d821a54154433b8b3e01c42eb85b10ba6111c608831f037606d41cd8389054a0f2416082690d2602e405787b51ac20cec87a43f381ca120424b807100ce1b242eb8063002a21c40ea829f032619fa1ccc22f19b50de6211811081cb370c70780710bae01c42cf85a70a5a30442e98e0b074e142c1f08067006616b42cf8397037606d42d3839b0712039461680af0b8a001c13482dd03d60a941cc84cf078e0f1411482bb07e60de21ccc6c9129103961d3855300ce0c3c28580e51ac101c61c8838900e20e62297c40b0b1501c61c883890be60e441c4807105ba2f9a038c0710712167c2d385310baa1c440db81bb0ec60e441cd832304d20aa41608df50d4a1ad427c86310a5d1ad615384c108fe19f41e282348d4b154c0da81b703721a941d188d9122a03b449184c11a2e043c6c046a587120e4419182a7055601bc0de876b1a2635f466e855280e3167c2d385310baa06dc0dd876307220e241e3800f1cb60c8c15482c100e237d4297c3a30a5d1a7e26081dc8d2f)) (q (ReplayFast.packedGroup 6 0x11fa014c0290fed06e601488ae836f00a438441b58052164a0d5c0291659065e014893c832b00a45514191805222c20c7c02915e504c60148130831b00a467d4065805201920c2c0290e2905ee014843482a300a465a414b80522b9a0a4c029047104f6014834e823300a411d40fb80522192078c029114103be0148b8881c300a43cc40d980520c9a064c029066902ee01481e2814b00a40bd408f805246aa042c0290291020601480c880f300a403c405f8052017a03dc03f000901c616f82a880df01240cf916480cf142c0864063820a00ce17f8126805300a40db81bb00e200a4031804d1c1600a403180491ac201bc1d280050ffe169c01985b1009a107c20083e908520dfa031c03300c6019c03783a3000a1ffc200807b09fa0fac7054063805215c470780670aa6129c0314067805206d40db806709fa0552031c06f08ca01ea019c0811ac234ec05d8081005200cc2d6859f07220e6c0318571010a133c27e80fb00ce01bc2a9861f01de023419580d880c7154c01985ad0b3e06ec0d581b70b620e6c1c480630892187c052808f031e0634197808d04ce17fc07080eb01de135433180f114c228fc52f84510a8e19e433d8a67032a1c6c27288ab0ad903c633180ef0c3e154c07080eb037606ac0db80f1148e29c419981e50cf219ec52d8a7b14fa0bd413e871b234103c60dd81b700b20b7452140ef8aa6187c07080ed037606dc0cb40bb9a760f1c68983b300ce13f404280630176154c05a80e1021e35f2070c1bb037204f4338866c817702046b040858052013403d4081805201240da81b702aa020427e81bb036a02ec21080af049e34ec03181bb0372187c33a855300ce0e8c03780b90f6a00a402483b3010a03ac87a8df48177018c0dd81b91a76187c05d867481b304f402b860c8177019c2a9806f065502960db860f014a015c02a8b168103154c014804900f613f40338c2d0842163c04084a71c1d0206033806f022101ee01481b5036e0552033c06700df01bc01481b5036e00d40aa40718ec6004c2ae406780ce381c24f80290aa60f1c0388045009a018c1df842100f603b469d861f08020f5c1d2838a80f7127c1df8421005201c40268063008a06e40dd83c7036e01ec45c8a29145a00140e787ff0e9a34ec00d805907ce346203dc59f0b6200a4024804d077e112c2108063008a34ec1e385b10b4e01ec33685cd083d01ee0dc805500a623941c580ba80e3127c2a9808101da01c406c807103760f1c0148397036a06dc1cd8063078a089c07781d5230a03845288aef00f62da206cc49f06fa080c0db81bb0ec6154c07683c707360e2413780f1078a0e6c1cb8227036e06ec3b18029036a0e440aa815300e6036407d81d481b316c41cd863b072e089c0dd81b5036e0e44070824301b103c60dd83c700520e5c0da81b7072216c41cd8015078a05540a9822901c2090c31d807301b329445b58b7115de2dbc0a58b6880e30f14038837d04060f1c1cd838904da0462038c3bf0b3e16c406c8071089503661df83c502a1020624f859f0b62020406c8ddd08960f1407881518c3a0f1c1cd8119966617e2078c06307360e2413381b903760f1c0148397036e0e6c11380ef230a07540708a8d14562ab45578a9d00a62fe2077c029036a06dc0aa8153075a11fc1a640d9893e00a40da81b706fa054c0db81bb010206e40da839b071209b406c80ef151628a40788a9081df1744039839b071209b40db81bb0ec606d41c885b103720e7c1248639023203bc5548a9f15422aac0a5c0530c06352a08cc5b1073618e40dd81b9146e28b451d8a2f1472180c2ef8e6481df0e440db81bb0ec60e6c124838904da06e40778053156a03c60458d6081df06dc0dd8c1e81b306dc0dd8763036a0e441cd81b90ba228d45538a99158a092404580ef1575020624f820300e101ee0298d3a80e300a42cf81b5036e169c8da91af02aa077429540679c0e019c0db81bb0ec6080c61983b70d2200a2033c067005206d40db835d00ce01c403d8c19076e361a03dc1d1005101c60318067005201c41d2831f06520f1c294855307ae01ea038c5531832019c01481d123760b040fe8e07078e0edc68d406780e2381c6be80671c1501ee01485ad0b3e06ec0da81b70b6206e41968a99146a2aec0298d4080cf154c60c83c700ce0e9403d8481090a0c5a03dc55318320e9400287ff00c6019c1cd838900f607f41608d6107da0fac21084010102036413340ef80a634aa06cc3c700660e5c1cd8c3b077e07ac1e2827f014f224c114407b878e344a038c0290aa606ec0da804902a201bc0388e07078e0f5c05583a507c101c6703802900ce16240a88049010e04a42d68397037606d40d581b70722169c0dc8371015602a403980711b722a5c5528a33078a2b8c37886ab235e1d0c38b835f03322b8456f801515ba31bc19b82bf050e2b1c17987da80e300a402481bb036a0ef40554067839a01c4019859f0b5a019c26785a70a5601ec60c849880f706ec0dc8a35036a2a9c04683bd15b101c6194859f0b4e14ac03d80330b5a019c26783c70b6206d4014832d181a01c40a880051036029c1e280d9030a35ac6008d5481b30e5c1cd838904da099c0c882dd17fd029e019859f0b5a0ef42674071836a06dc01481510aa600cc0dd839b160629340758b3105ba) (q (ReplayFast.packedGroup 6 0x236238dc4eb082e153426e4715a1b612ec85e402b89520ab4243802b1af51c26249851709011c1e255842b1c090d0e0ce80491916054c1508343178d1c0623b87350f4d171e2e3888c8dff0aa419c82a48de308bc78244578a3a115a372c93512a2178c49f46dd858644943d986728b8b3b742e28f3c866f0efc2648336840b0814103805e8c230f1430842f3806e02d417946db8e3a1c6438d8cec8db300340ea46d7807a15ba05fc6f9017d1b362bd80aa8d972f740e346c98b0a31ac1dc46bda1ea108435e46c58d420afa279c3a509e51b0e01f842506291b061c8867c8d7b093c54446bb8b0e19da35ac2a90d9e174c5bc46a78b7a0d1467546a5894a12ac40c8be48d2f13ec57683be8d2b12041538abd02b110166dc84dd093e1012349c4a701f1002e005878680ef01dc6ae4691845e3c2a345c4ef0a991a0618281268cf70124058421f85fa087a120c2130d421a040b3c24102cd191e1c386468cdf3a8c79f86251df2034405a88cb04a90d4634383510cdd19de67582a50596017a33ac4230449124621f807888f71244259847a8ce32ce4092466d83d607bc0b646618f7a1e92323c2970661190e3308643182a191c61546438c8a190c60b466197fa2fec3208bf68cab026c6638d7a83471c940d18583077d01ee03d82d68c7f0e2c2fc457983ee15e231dc3a720dd18de20380668c63121c10a462f808209ba131c2630f81151e0de876b0dc113ce01f80b8888b142422244578a2a01e2036c69d0e7e1a041b6806c881b196432f84f322f10cd622b85470bc2016419a8869101210341ef804e843f0a2c0f2821e8c570a9c07082a48b0b07dc0e3445f8746117a173c2fd05cd09fe2c0827e80df166c03743fb870a0fea2adc31d137d116e073845a831f0d8c0c743038606156a035c46300d512862a784a086e716141b942eb87460baa309c69d0cae0d143a242418d0215f433f40d3883a09045f585cf0c2500be235802f0f9102564bc8935011a025445f80d312dd187e5b981e88c270f9400a83b10a0217f42e6835c8c1f0b6c083460d89da01e2305c46b01a1119e23391588be708bc6ae4377874e101c01d8376888b111423b45c5845e3d4a2dac4eb08d601e22d8c8b309a916b625b80788b4f0e3c134459f9d8e3c6405a8f62850b0a14317455b8522462a14ac2950c7515362a6857300f10b361d382cc850f0a1c2ad8f928b273634255458f899e148403c407385be01c426280730d0513d61e482dd09e9162e2b984d50b4214c22c4c50b0465161e15a82b900bd0c462949167110e0c848dd86550d9e0db42e983110ebd083e1d28407041d15e6312872f12c605b2033c04100cd15de70284aa82d30a2c1b481688ae312b4087872301850fde1fb8ad48adf0e8c12a456d8156161c056455d800e073202dc22f080e016a2adc1f103ee3e72110c2990441154e06187b709550a1e74982871d15152e0f881f31d7115162ac85ef0de501ae012806a830b00540c2453585b613da299c3a500760952297c41100f114b60f986288a5713cc11a91790549140e00385750af202c227fc3a702c50876128821c89f30e9c29744f7854a13d624e82a889bb125c24044ab874604fa1b3c6810cfe0d9c3c0449d867212ac13c849c899f120c240839b89760d1e249807880ff0e6c68e407d80fa0d1c03f449d9692017a24cc89308c6107a239c2dd237511961e0807888c3117423580aa88bf04fc2158d9c88933344152434b88fe0a94340834b1b7214d218ac3a30629110600791c2867b0cec645833d02f910ee3bb87ef0ad510d65ee81e084ef110413b4433884a06ea205c74b0ee1101627e86ba880315cc29842e785ce081402f43fb870e0b5411343f78fda0eea11cc037047109f6252827c87eb00e41d1840486c31304121c48303b311fc1df8c9f0aea152c0c641b18362090a0ebc70b0aee15f423e40e186c207640eb82fd01c10d2e27988328147028c27a843b06950fce0b788970a050fa6240847f0a2a12cc03c43e78a4e10542088413009a123c03c815b0afe31620adc15b02aa0cf42ad40cf852e033a1f0c3bf0786132403c43d7a2d6042a1ead015008e3bca1a6c155069a05621d7cc7b0b810b1e2118e05058d0e7e325839b906e058a1cbc3931fda130c85e4393898213147f04391877e327c0474359851a2c7a0cdc3590ade066a1c5c383071e09b21c4d19b05120e0c13640d3851a034a1bfc57508950df6249848086eb010401c8f0286e30104287821886d70ffc00383b086cb13ac03c4029805237b21aec2990b8e2a1a14dc29b16150d3e1a281f8869b0d940d4433b98ee46ba19bc46300f10cd622b862a86674084839822f1e010cbe83890730c4a41d2196c2511eb50cae16d80ee865314240864327845e101c31284dc836f00540f481eb14fe07541b481b6864b123c03c431f8746102c717431788c22cba17acbd302dd0bce2158251012d0bc60ce8102850f07cc746427f8c26117c03c84b91b5d09f62538fdc84ef10cc03c4275883a0ec2137c3a504a9099e58a81a684af3fdc778822f2015091640f88048487137c3f1423b860a0492052c54b091e05ec052423982be182a101c105021613d401941e393721314038814f090507762bc857f090502fe31280bf0229074623f85450905073624b81b88377142410c41b98372) (ReplayFast.packedGroup 6 0x1e943a68839003a16fc070861121ad029e1d283a3074e42cc1e3814b21b6434c00f90d506f6437486c8b4d0da61a1c51086ed0aaa1bbc2ac838f071a029a181d0d70f86189437c8a1c82970e941d183a721660f1c1d283a70296434c0f78ec9074a0e9c1d190b309963f94263801f21aa0f040a8841918a63c741108893206e3ee43308c4e8443156432b86850b82214c3a78a051f71052e00f837b074a0e8c1d390b3099611d41e0814b08923764110414b874a0e8c1d390b30782106425b840f003e43541bd90dd21b21b4c0a58a151442156437789d1069217844c1414b874a0e8c1d390b30782106400f837b0996131c23a90d521ba43643698fe521a6390471e868f09420ef41e381251d92052c2428450829714dc0a585590dde224c271414b874e28644f889e7135224343138303021e261c24485e122fa27543f1814b0ac6283a271c38f045112861d283a7003e43541bd90dd0da619141d283a3074e42cc2658fe5098e0f1c0928ec908a3114447d81ab121911d61d283a721aa437486c86d31fca0e8c859838d06121bbc48683c71d9211460878fb88893464c57489e486f70e9c1d285d706f641f20c0c1810dc90dee22485170b460dec25884ce88930dec25d84b108c910764bf89830b72255a20cc4c70b59105e87690f30c4a439a1d7c0b5119d0e5e1d1906c827303ec1d8412d827204b44b89177122d0dee2eb827f87460e9483640fd8ada035c8ac8387223103d6209852e817b1be42db86870d46289200fc01f09d60e941d383a30ba203d420c841d082e153403c855f098e15ec2be857f0e2a12ec78e837b21b20f141e383a921a62474764868713c6282c512894f04fe27bc07e8539133e14448ac882d119e203405e808d085d0dee1d283a7003e13ac07a8417083201e425d85d109923f9426383a30e2a0f141e383a91d9209ec32b85ef01e909fe1d283a7144a1be42e690d684f70e941d390d30d0a32c48bc830b03d6417c161847481eb007c2e884eb0bb60f1c07a827f078a0f0413d84c30976130403c82450dd20c1a122c5370b5e0e941d3891d022e3efc7e08fbb0d0e278c4e889ef121211442718409048a122208bc91d0b5e0ec40098893074a045c1c9837b074a07dc8708fe7055a043c47d890911da1904250890c87270e947678ecd1d961a1c4f7890901b624ac142c5510901045e1d282851d423b3c76681171d950a161d2828506f740f481c8fc9207e1a1c0878908850b0e94142837b1fd63f9c08bc11701350dee1d2810f140a23d4470874d165e1e9445c81c50136015c78f4285874a0e8c1cb90e30a0a281213fc01f09d60f041cd827b8ba203fe1d283a720f903f61d283a70b9a181c86b40f5877a007a029c0f500a601544ba40f5923e015c48b40e1874a0e9c78e8ec9016a3daa00fc01f01470e8c31d401f8ba213ac1d283a3003e028c20b83d31d8a2be422483b11126048422e83d108d627240038013206603f485a80ab1e2607dc7ae80b51179028e00f84eb01c2124c03c84bf0145038600f80ff09d6038459a83d90d020a92070c01f0d16120200fc3a3074a3ec4070801f07460e9407a85cf092e42fc13d83d31d8a043c1cb8fe1072609fc27d81af020509fe1d183a5082e0ec400985a304fe1be42e690b884ff27d406e80db135a2c1c498427b87460e942e790bf092e13ac03c8c5308321ba47898b3509ba20842e685510a3242f485c81d7202a1be40af893081eb038400f83a3074a13ac85d80f504f601e4629870908322cd444983d920663b14156810f072e3f841c9827f058218b416d905a84ff0e941d183d91d8a043c7f090bf020606bc2e690b90df227d406d893109021bfc5e3427b87460e9420b83d311263b141e89033021e42d40fb82ad0b0a0e5c08bc687075d03d61d283a301c2007c275849308f201e4227841707a63b140878117072e3f841c983d1074a0e8c85d8e291c5a13ac2ed90b50d0e1a8c50589d10a761024404880310d21f8c2b285670ac628944a789e314d209fc1b9899f142a17fc13d40e1803e0e8c1d283a7093e12f42b9857d0afe1c5425f8fe10902125c85d8fb1021e3b1407080eb12aa199c1ec852b129d03861d183a5001e3ec424283d9216a14ac3438c69136e21d441b864b05560ab415380e12065007e1d183a51f6213ac00f84170a9a038e1d48480803f03d434283a3074a176c47a80e311f60ec4449853f001e40cc76284e711ee1144204880910d20a1485a81f70b820dec00f42858b6e17242e188e1050a2412273c0bb0b9a16aa071c8f501ea1a141d283a31c5238b4249868908a2176c1d283a70746127c2428479120214ec2b184091002200c405882b0fc610bc28980870e46038c273876681eb0e941d18e291c5a176c1d389090e3642ec38e849308f2240439088f50a7603d405d88f70ac611442048801101620ac2178513010e1c8e094812d0fce237207ac8f508f2240424984850bb6038c3b3877301ea1a2605d88f681eb14ec1d283a70746127c2b1845108122004401880b10561f8c21785130d120e5c0c080f48e43242438d83a90e3b0e941d190bb11f61904322890d11da12842ac841d16263c4c674916711b2057c80a44a1868a224c15f848105f61284154471b87460e942e784970cae1ba438d848111ea15cc2988c670b6a3c4c67488b900aa)))) (q (q (ReplayFast.packedGroup 6 0xcdc7f2827b019e442c1c780eb8de6195a067c01f073a0c0a04ac3a7074a436c00f90d506f6437486986ed21b22d3423a40538746091c199897b126a261c4c4812d0d5e4062018c3a520823f24750903d1f2a043c48686d3207500b6067802d00a600c427580bb08ae0df202cc4e9068d014e22e802d89d6033c01880530822153426e80cf0062014c07a84bf0afe15f42af84110a9a104c0d1837b003e0e941d186ed00b2175401680f1025e025404381cb13d625544888453014e10bc0b4880f13760bbc075819a83970e8c3018601039626444a188f71fc605a407589ae825f289c30089e681e30e8c83a4095803e0dec01880cf0346014c208854d01ea12f42be84130dda01642ea80f10afe10541d18181025e27ac30181cb1322432c7b483890bbe02520c0c18121a104be01880cf0346007c1d180a704d60e241058333085903c61d1840f01e204bc0c081cb13d6284405386b3051609b41b189c683971abc30089da8303432436990cc825f0e8c51389e71442180486790cd0d0e430a078d0cb21a218948634059803e0dec018805308261bb406780f50afa10442a681a30baa0e8c4118a0714322874357907a80a700c406781a306f6007c2ea80f109ba120404183ff0926012c02686ed005e05dc1ae89c900b201e42be857f097e014c097824680a7060402981cb119506061d283a31e2e3b7c1ea81811dd9072e45f88c3118a22ec46a82810c020cd202cc0cf09ba064c1ae803107fe012c01780830346007c22783d307a211e40e081cb08a2126414084b91186234445d805922f512e61d180530b3e3c5c3128f1489331b6c1d289df140e273450c88cb120a285449385630bc613941a941cb8062033c0d1808307fe012c23c801f025f072c09782a6814f180405344518746114223cc01f0746091c199845192f222fc4bf842d0b3d03c606780310baa068c00f83a30ae6149c23c851508ae03c489f8247066605dc2da805588d225d44bc8917117e25fc02a842d1e310d262ee897e83470ef41e084bb096203d41cd845706d5033e018818900620e9c05185d5019e0dec00f8349211a423c84a849902760f0441183bd096e422c3128a0708a21acc1158a1910e20d142a281a2896f0f140514499874e007c84680a30062091c81286f1074e1754847908d06ba0f145f1908a88a325fc503888b0d6628621a4c3a706f6425405183bd00620e9c2ea908f003e42341a48247204a1bc44bc842d06ba25fa216c37b0c0218144c48383885a25ba1a4c031074e028c2ea908f06f6007c1e0882306920a44124812f0706270c4de87810c02271a1a4c03101460f0409d83a7019e3f4c2ea908f003e42340f7837b093e21c40d1841308321f0c84986f90dba271c826829f0939068e1d38fd307fe0dac025804d0a023d3c80381a3030104ee07883c1032104be1488b1c819f0e8c1d3906f025e033c018804b06f612e4264843d01ea0f141e383ff044600548d78a44825f033c018804b014612e426584c9087a03d41e283c107fe01e40c8854f060e224c09740cf814600c40c4801f06f600c425c84cb099203d41d385d5078a1f0c09c83091e4a00c42ea801f06f612e426584c901ea0d741e287c302720c242288499078e0e9c87580cf0a0a230c2f085dd117e2344148813b0692224c126430988a20e9c2ea835d06121be425b4499874e0f1c067849911961be4282cf73016a3b52228c3a70baa0d747ba841703123c9c1e384511dad12de1d390e90c4a06241e38499874e3ca47bb8ed908a3033c05a88ca861343b437c90ee82730e9c2ea835d13ae287409c8f71078e3b4c0c480cf1e4602d446a418980261e1a09cc5e10bba2624513829106921bbc3f886f2825700443c340a78c0a2692018c4eb0062029c24984b7014e00c4249812b09820f1425083bd07c2168c282830903de0e9424f8893022e09141118fbb1f2a3f047748fbf189e06243d2412b814e00c424985a30b2e141418481ef003e0e941d190b71d8a3f842448f13025640cc62787a50e9a0e941d18510825700540dc403189320e9428283a3014e0c2409584e31fc23b1400f90b706f642fc0188451002604e426e4499874a14141d180a7061204ac2718fe11d8a007c85b81ef1e2612648198c4f0f4a1d34288ca051f61138e25d84648257141418480a706f6007c24b84e3074a0e8c0958fe08a0b029c1d283a3098641b2184c3c704fd00c618484ef0062049a273d12b189d138e1e0839a896f03ec240440b8da6102a1d7c4a1074a045c7dd8fc11dd23a447968fbf0d0e0eba250c3070a9e137224dcfeb1d9a043c7df440b816a2342095c3a3074a3b1485b90bf21761b4c249812b0dda102c7d8448987c201e223ac6d30d0e2882228c6ed21763ec4369840b821e24321f0c49318a5052e3d3840b1409038643e87790f4d029e1d383a5074642cc1e283a507460e9c859801f21a6052c86d84eb077a0f041e385c71d92029c18180e1093605447dc89c907c215f47f2862104f6043c5d789091222199c47840e1874a0e9c869814b003e0e8c85985c70606029c1e38ec907820ef427590db01c20f847f2827b073b19741ce865681c30e941d390d518a60384224c8930ab2195c6268cb086070e9c1d290db003e43541bd830321b903861d383a51e3a3b2486983a3216607bc81b8223189e) (ReplayFast.packedGroup 6 0x26443c080a70301014e241802d0926125c3768ba100a629fc1f289cb04920e1c191405380fa0e8c12383330706014a06cc4930176120a052c33f0269028e05d8db8811f0254052808f0bbe178c4e6408f812a27542f08a18810f26344d085dd133501f6043807d074603d42e8907280fb025406c83b10146025406c8dcd0bb6021c07a85d7011e060c1d184930dda062c023c0470926064409680e308d601f2096c49302590646293812d890602ec14140d9810e028c07a85d7001e03642ed812d09261bb4009808f03060e8c0c5c24706660292096c00f01b2064400985db01460a9423f818b005a120404380f50bae03c43768183075e115c1e8812c81b303d4051808701b217fc12784970751064600985db011e028c04381830746064419980a5032b0d3c2de419186820afc1ca824c81eb021c13f408f810e0e941d1906d0ba2023a067c4310921023e0518095002a37344498493010e175c37684f1030603642ff83a320ee41cc83d86d314321814301832f13ce289c1e8808e814b02544c3834912e9028e0518087810e17441ce80fe810f021c1e2824f078e0f041ab847f075a120c04383c3030603640528195044227ac30189de817b0e948308fbb20723b2c7f381f10649021e04383c7019d021e1e280d90bfe093c04a83a70346066c1bd8189010e10f40258ba9078e03d41ff857f078216d40c880d70a36153c1c380fd0e220e848458307078602f2043c1a3010d066e4308087810e093c0f480d9074e102a07ac24f010e07a406c83a716c6102a067c183010e0f1406c83a5074e03d48698ec9019e258a09ccf491d0a07d47b740f5874a0e9c869862521a9021e04385d101b217fc138824f03da00b41df808701ea0f1404a88610346175c4a483090271061e1d38f231ee23f0c0c3901a81eb0db42eb8a6a810f00b4138824f03da0efc06c85ff010e110c07a836d05ba1c4a07ac3a5074e0f1c0458ec904e2093c0c180d913923ee40cd810f19823f92045c02d0485021e127802d077e327c1e18087078e060c06c85ff074a0e9c1bf823d08963dac741808f08fa272407a8f2d0336043c79a408781b217fc04387c5005e08f404782ef0c062354045895485df060c465808b129509c601680d9074e09c443081a3081509c607f8271012a00b41e383c504460f0c1e088930306036412783a50926272403c80f505de3aa47cd8fcd021e0e440cd42ef81b209441d28f4d1d6a3e847e880490086043c802817705de3c0a138c3c7001200541e2822283070f541f780070026003c0c18469075a10442078271014603c420980bb0a3a11f2209c3d507de001c007801303061044234840f01e20ebc03c440f81b217fc12783a50746416c1288f5d015a103c054441187de0eb406c85ff078a1cbc00f85d108fe03fa207c583088d09c606c824f074602b413843ef81b217fc04a8469076213c41f783c50e5e007c2e880ff092601e41df8575099d102e82682511e9d0fbe1d283a320da03641ea83a30012012c138c2711e9504ce199813287ab093c0f480d90bfe0d721d7c4f109d611fa1d4c09501e2224c6dc84dd0aba44fc2758573017616d422b80ad08d211e2078c51506f9036606c80f10baa09fc06cc0d9073b093c1e283c1078e0d5c12143939b720f0c48e86ab0d3e0c041d8868309260e4207ac2030b0646c2018c121006203d414381f707250d5e04a83c303460e9401684bb0982130c02c81e900f2224c2508117169a3eec7e08fbf050e1a1c1ab41a3834611fc247849307821eec03c406380c6042a1a3cc53075d0cde249847e81b3036407f433580ae3c1206cc3a70baa423a04ac33501b209fc19b8463078a025219bc3a908fd0cd606c80fe864b043c4704303890611fc290832485df057c46c41fb83f60692110c6070c0a2872071c48f08ad036607180d9077e0882140cf731eee1be47ba427b9f663edc3698fb482670e8c4bd891712e2261c09986b3203109261a082488443038c05184110442115c2414221891e11fa0c3c15f074a0e9c48a8931124a24b40c38c0e83970e8c7b48f611dbe3cec7b2815f0da624b20cdc9051222180c47440d981b20e9c1d180e307de120c83741659e36057c80c40fb8df203ec50186691375036621c80d8825f0e9c8758ed521e23c942058f72812f108400183a7163604bc7b78f2121ca4194768904304a202d40f88096825f088c068819b074e0344111812f1da63dc483381651e45066e1d38ed520d23c947b98165816a07d445e412f80060e9c33786250b2a258a07dca2513fa19ac4db40e381f6038c097415b882a01340ad412f882212dc04ac3a70746025483780fb01c504b61d18a7f048e0ccc321841d218902561d480fb0902025207ac3a512ba25a44b388e10c82126a04ac3bd07520f1c275802d06f6007c1d283a7012a0e84263841901ea156476490d321ba43547f280cf12d2088436990d8819f07dc0fa9037036e417a04ac3a72116007c04a85d509d603d42bf857d082603ec1bd80cf025a02f61d3908f212a424c05e9090819f0e9c0b286f3067e055c067412d87520c1a067d08f212a424c6189006812b02541d4837b003e0e941d3841f21a6437486a90db0ab2033c1838b4c819f0e941d3865708ea436204ac3bd07520f1c275837b003e0e941d3841508363b2486990db012a)) (q (ReplayFast.packedGroup 6 0xc0f8811502c643f489581e117ba077a07ac20b01ce0aec0148a55054e00440c78e028033120c23f807305be26e43eb801881e3000c1cf40ed898212ec258849709421192071c003094644d206fc4c303b2440206dc2bb1bda10341fd82db03f20b9a06ccd5708462f1206ac51715fd0346001816e817b0f4c02c40b5898205e41e686c7003d028666983b6813307843da874f1409025e04c809721be10948614097885610a485a40958ae61832047c57306c90236001881c811716a409140878b021c2a02bcf39084a4012029c267020900ce00182548063000c0b6402f86c609a2016cb37024100660ee91728007000c1d28019072d007e33e86bf0d05006600c801f0d3e13041e2809507860ec41c9802e803f02540018019005a0f1c1e183a5006200cc0298057003e12ec1e0839b00f2224c1e284a1048a045c7de8e911f2a15e47dd4057877e014e00c83bd066e0ef400c83c302f6000c0188c9f06fe120a019c019078e0f0c261807d2362160c0198c9f00f100ce00c84c3066d00c61e1803104ee0efc00c83c309c600c604a8003003200b41e383c30926224c0198053191a0f1400f837b0986128448e8121017a00c42a7848080a700cc00c84930b460f0c029837d02d6187402b407d8986018a032c12702420bfc8a14057812a224c01683c7078601f41e289591326246414380df01b6262c34088e880a700cc04a80190926224c01683c7078601f48d8812100a60f144ac88e913260a1c06d82851231014e1df80192362124c2d1809500060f1c1e284a1123a0d641a340338032124c2d18095000600b41e383c3198a07a40f5825d01aa00cc1e283bf236245e41a34033877a0cdc00c402f89261b02016c08b003303fc001c05307460e9c83781890782000c21e804b003202b404a886107fe007c2ea805317460f1409d80868033000c430802d003e1754029846b03120f141e386351976023a001c08d0006006401683be80330f1c00c83a70baa014c03e81eb014209ac460895903120f1406c4003878e00642ea83c5005e00cc0f6827900060156114838522d9000e04a83c108720ef401983c300f2175c00c81ed0dfa0f142ea8b7304f20f1c01781890006014c44983f9040e17440a885550aae0e2c1368065032604bc02a836302ae03ec0c34033877a0f141e3802f031210e404a83c10baa01f41d2822311260fe4135835d031a05442aa8997131a23044ca85d10a6e27240c986db00aa158422c840911d2200c0d8402f803207ac05083c5078e0f042ea80530312174404b400380a60e9c2eb8f7700320f042ea807d00063b640c48f2901a202d4460826b03d607bc01683bf08421d5a00cc189078e175c1d3805300323b647bb83c100fa3ca406880b5118200bc0f28056805f0f1c2eb83a700a6006476c8f771e5202d41e080d1117a0f1487481f503ee41ac0db9046803300bc2eb85d500a600cc1e081890d2e034400c81e5036e03c400f8ba3078a03b42f280e281db0e9c07688cb11aa22f420b86f921ca07dc82240f183ca06dc34b83a7077e0f141e1874322f2038c07688c7119e232c46a88bd0b72199487340e3874e038c768896d143a16e451240ed874e03c405a8f6f050203b479f40f1874e3c9c7928f211df21be4076c1f712d9006601983c10312034401785d70d2e0e9c2ea805300fa152400c89a511820f144ca828101c602d46588f270cca267a06cc13901b202d477f81f51e41006601785d7074e1754029807d005a062427d8abf12b2269447480e30032182c46040e39daa1be476b402f805e00ce2ea826b011a01f4460805712b202841e383a700a60f1406c801911d20f0c01940d99d563b440f98ea281430f1c1d385d500a601f404a889307ca0f0453f83c504d60a5411a8cd112b223044cd899f11d216e400c8ed080af175c2ea807d012a05a417e83c7131a230422c83c5044e088c13982910382224c438896f0a02015c8bd89a0811b0624046408f87ca021a046c3c70c1500be2ea82e3011a00bc58781e8811b0f0c0c482d305ca0b8c33185d7074e1754029807d012a0234047802d02d20f1c1df8c9f131a26544608125087229ac0d9845911d206a403c89a509be24e429b856901da1c5c257408f812a0e9c0f4895b117a09b4144833512ad02360c482d30baa014c0f781b703d20e2c0cb83c50ba2021e12383a7211e4234812908b0de22f8a029c1a300a5015603e8095011e0e24043405380a60154293848080ab1754029913f011a014c04a836b0a3a224c07885d1074605dc1238333012a0e8c23f84eb0b6a015403c408d80a617442eb8095074603c444980a10baa0ec404680131f6e05dc123833302ca245a050c0bb08f902362eb809500a6117404681d70ba203c405186ed112601f41d283a30a3a115c22684d90762004c0bb8247066625bc4ba8917130e262430b80a10e32060437d808f06a622fa046c3e90a3a1202029c05307f202341d68e5a814f0d8c2d38322811b014c1fe8b3300a6038c293851d092e124c2e885d7012a0234023c013008d0236376807d074605dc123833312de25e44c3916b04f624d40e5808d117e11b4047907280a7175c2e88493092e1bb404a83a30baa03641ff8283000e013402581770906014c05382470265029e016807d074629fc1f2888104920e241c389a11336) (q (ReplayFast.packedGroup 6 0x173475d429380a23ada096c03917d23c0a071c0e30bae00ac096804105da1ffc15785d3049b0f640288ebc825b0f1409640e381c6175c7d085d71fa20bfc2eb800900560a4c01c8f0322263ad40f8824d0ad50bfe1e2906c825b03ec17f40e38012175c0158341066e00242eb802b025a0d24071412d8bae00ac285804103060d3c096835197d23c3a1a7c50b0082060c31b83f5061e01c42e790a28693010444787c081c700245f48f0107b2038c0828eb2866f00242eb802b17d204b4781908700720cdc83683cf068f03ec75a43419f422fa477386370b9e3e9a19cc03f20f90c4601b8f0285f700dc78942f782fe226a071c5cf20e5002607185d7001200ac44382ab05ee175c004802b110e0aac8dd82c10a5a01ec83f42f79ea207cc17ac27f038d038e07185d30bae0024015807b03b20bdc19082f51e9d0bde03d85d7001200ac7a58165079e3a0217acf55084613e408a8f33221201c46ab84a51eb1076688e85290622221c8dd83210d6a0bec15f86e70d4d038e2eb8f4d0bae1c142eb8009005646ec16080e303b200d47818bd905df059475a42af88461f4a101c423043101460f880b905ee05ea004c5d700a200241018f4d008209542e98f54840700242eb82af04063d32157c3c51e95080e02082fd1ea1066e101847e801300f40cd90fd055e002417781f1086a05ea177c03d05fa3ae2157c2f500a20bbc212803d055d0bbe00485d3007a175c19c82ef21050ce62eb8eb485eb0f142e98009007a41d41778eb28193127c1214009801201442eb83d905ea094c24f847f09060f4c24780c885eb00f405ac2fd20fd00261ec80510672003c004855d016a00f409487e705fa0d048a185d305820bd21a0cfd5213a0b0c2e982f486730f6401e82fd20e10c960f9808c80a301442eb83251e9a01041754337894a0f8a192c6d700a10bf605c82fc80a3175c02887950bae0c6e137907c85fb1ed419240518bae01443178f4c80a3014417e803d06361ed419283c7066b03ec75c40518bae0f1401e8050864b07cc192432983e641fa192c1e104732f7411c4051a0da00143ff80510ba641d203ad1af00ea0cea0b2c88702ca46ea189c5d520550c3601c8032834f0e140d3421d88560872185c6531f490bd617a9098861300e401e8edc85ff0f6475942fd911241c40f9831b04720bde3da843485eb00f4071423d847a0782177c1f1047a2f3a173c03b04310b9613f809a85230aac160852c8513003c0e6425d84a22b5212ac423055d057616e815c82f31a74412414d878a0532015c17909ea00aa02bd157095500ae808802b02f214d402b41a1895a068202bd00500ae00cc5f487ce80574044015825d200a05e42ec861104a90976015900504ba0a24809900f0a12031c7c842898056097480281790656404c1648fc484bb00ac0bc90070486173414442298d0e07dc2e0402ba00a0a440bc853504ba05e41488229202214d47fb8fc5201e3e4401583c5201108a6148901102f214d41e38f911f8a3fdc17282c103d609e41e2822905c22d24185870285cb12a474d848b037d0a460bc9005052214d480885d3201a12ac3db86751f890a468018179200e090c27b849f078a0b04076829120210b8e12d8d8885af00fc050c0a1043106a60d4813e82df06ec09f8421103205bc1df42c98a120b32119c50904650abe08882ad9b920862151c277125d0a56155800285234024108900e844b0c3c42f82a680af400c7e284ab00ae1edc112428989ee127c160900d03ae404a143cb6502290a1621181ba85070ab40a0417982f23ffa140c035006505e60bc8ff7022e402213fc65b032109ee04d865b05ad09c62d085990a6211ea046c251011905961608164845708ac0a0426b884613e2133cda1095509767e282bd200509562a1803282f305e47fb424d98922812124c367055104b6060807105be0ce40964245807e10ca11fc07105be0d9a11ec0b90f6901fe11781408007000c03f4077800601da05fc003017d08e600183b4846b000c1a8421d80060872113c0030cd90886001854680f7000c03d421180060dba106c00307e507f600182f483f3000c3d741e5800608e20efc00308e10006001800083b3000c39641d780060bda0e7c0030591072e00186148387000c1574141800605020dfc003062506f60018bd48367000c10841b1800608320d4c0030619068600181fc8337000c0e74197800606fa0c9c0030379064600181a082c7000c0b141618006058209fc003027d04560018114800b000c002418f80061e8a00cc4c500310636001844483170ca469682e882d70a940b582a8822f07cc08b41878da6308a0bcc0fb02f1060e25283b68303125c6dc84dd094210020bdc00307b905e61ec8e9a81db03b46dc4177894a1e7c255416f893e392a0b6c03b051d02e600180b882d71bfc1918385057d05a60f980fe82cf07c407f4165855618b2083c10315ae041a0abc0e7023229520a6c2dd03d608fc1e38229071a2d24185814d054504ee34e82dd0656059c2c840e181c2031209cd1710d7504d634d84aa8267161c153412f800607c40d080ff0cb60b045428584825b053434e86c4822f000c08b4123890e0ab404d86550c521ea43348426824312a416187a722a2449208bc0ff03420b0432d85fb05490416001859d0be503fe00181c281f7) (ReplayFast.packedGroup 6 0x18c4816869d07b2092474f82c108761e9a038c23f018201c4350869d02350bf681581df205e175c80e8f932062409437c84a50c6240b417e8f3d01ca3a7c19280ed1f8d0c9619282c10ce621f443f87b70e7a1af41dd4325833a0a945a78103056a451a17ec42b04a20fda0efc2fd008e077c7fb425d8856097218cc30d1fed0bf602685270902120c24983e701760ffa14ac4a508bd05f614a817d063e409214ac4f5205d05f6096817d0bae40c20bec5d1205213d47fb902b204e40bc31286f902c22174304842b1e7a2fa40ef412d809a149c10b80470a6a12042418695025a0f9c18c817d07fe15ec1a642918a1a00e40c141938072064a145c5cd20510a0615586850c910876418821c84ef0a0440b421da046409c8159021203a09dc072821c84ef3a7c0fa803104ed087679e821d04ef174481442178a4e120424184e9009a124c1f38216808f1054023913e84871a64019423183ea02320efcef703be12aa10bc0cf07fd01ce2628073090507fe01d8ee6839f33a41b986ce838700ec73f41bba25613fa07ec03b0375037e0248005191e0efc055819f13b9001606f83c7000a2fa412183c3078212ec14884cf06ae15341d88007077a03f20d3d087034700ec78740ff80763bea079c77d032503b616180e0813b096c14581e881230b0c0eb4087845e4072040c7c3010e0efa029c2170db100a67ea8fdd1fbe02fc7eb40058346001200fc0371de100160e1801f005200147e8401f800a07fc1e2801f002a06e431583c7056e014c24282ab039a0014040906300064182040c2c31d6a064409f8fa10ef61cf405c810f01e602446a9404f806e00ca00fc1a30386068c0d381a3013a001400f804f01f60f1c767404f878a027400280ed0102013c07f8fe71fd607cc0c885f11f1d03fe161832901fd0206002809d01be02047f483251fcd02060409082813b068c04e83c3000a11bc1d982fd0462073c01541ff803e421a0e1c0051e9906de2ea9088834f001481140c983fe172a04ec0052095020616181f880fb070c0c8405584f201540f5405389ee06dc16a8204803f13041e28db90786327c1df8365003d00a60278052800b0014019807d00520044151407d80f600141b08015078a06e43158f51090a3d6414a8f56800b0d8400283c501d9001606f807b000a0f1403e8f451e863cc47a082c30192084203ec07b000a0f1403e8f871efa07cc1c0819080fb01ec1e280df022a43f47998005224a0f1c2a0406581f63a02029c4c3193e46c422585990b060f1c03e404f89861b7c8d884c3078e0f0c040805300ca069c0934005878a03b4027834109ee0b540028e6b040a06da027c00506820d741ef802b09ee0b04121849f01be0d84027809d1fb608447ee409d89ee0b04121849f06c2073c7ab82111eb1013e1a0800504860d741ef802b09ee0b0424f80df078a0d22002c34109ee0b541ef836d0676001404e804f1665027604e8beb056e0812002c33b000a0d0427b82c10486127c06f836107be0d3c0158277039e0daa13bc2771eb10dae1b58fdc86db00141ef85d886d708447f981d71fe90cfe1c7863e854700ec01f8edc84ef08447c281d71f1100161a08243096213dc1e2800504ee04e406a82a284ef17341b084f7048612c48bc82cb05aa09dc15c82a7067e103213bc8c900be195c497849504ed00162e6834109ee0b2c16a800519ca017c15b85eb10e100161a083df069e0cec015836b0a86090c06f836d096200141e087ff099e0d5c27e854d07d6101c1d880131dd50db61a084f70582090c258849f06c2073c1e084cf06ae13f42a680050ffe0fac1d8840700263b941088ee286d713dc1608243093e037c1b0836b039e3fc41088fee86d73e0c1088f8086cf0b2c16a8ce5027a017c15b82a686bb076488e85cf06b90d962c0861908950d7644f852906421a9c35a4359802200a20e7c24309ee127c16081ce81b7082c06d412d8b2e04b2169c49709410906169824085170a2c32341ab8b2e06aa1abc48f0735056e293815a86a745c433b41e380821f3a00cc1e3003100260e08008869f0f1482783df0a6a090c27b849f09620b041a482fd00550d267a881cf1fa90d0603d8f46825b146409684808357153c0d584808677090c25882fd87820a462c78519099d02061e383c300fa160c040412d8aae0d3205ac51915fd0206040851906f90146317907c8013175c02881d90056002405a82fd052204b205ac33b00a302d402885d720fa0a44845433b8bae076401580510c5e41fa118d07d20da037c7e8410d8a1608c4696810c82f700ec78341659e0e444c75c406780ce34b429e40b5816a0a4402880090bae2fa4783803b067600ac0248887102e0aac0bd8eb8816b014400485d7016a00d440b8eb502ca04b401542918bae0bf4020829080af129402b42918056221c14891ba8677173c31b9096866f108c285804104310bbe19d855706790a4e01d824d97d23c12071c03b1dd501460048be90012014402488170526093402880090092205c071803b05d5093602880090092205c0718be9052600ec126429382ca39fa126c24d02f60aac443424d878a3aca071c5d705dd01462eb802b0526038c00480510082174c12a824c80a30f6475a812d00a10a4e2eb83c5005618bc83640e38bae00ac07183d920fa010414942ff9d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x32c014825905b63f72050c0a10197421c3529088814300a419b90a88053142c02081828043012440b84f50196274c16082650092008400d8241005241f48498fd305260282014c9d305aa0b041328cc50092036407080eb0a1200a40fd40eb85823ebc85885711d85038616090871f4215c475a40d993a60b541208cc503de09942a480491fa23f747ef8f8d094a1fe432a84211fb60a0405682f715d60a6a065c4f500360904065907d2126423c7d190951d6e3f4c25686f901c2335c06c40cb819603ac07985090fca17dc01d8be91e1503ce85584230c7a00ec5f48f1081d7032c2539083210e42247d08eb501060382065cfd11fba3f7c3ec8fd8814312b41e58d4901e500a60bf867b01520c5c06580288137012412082db023e46ba014c2cb027a017c0b8815902a613f40bf81fa804340940598cc504ca012400d9031204600845f48ca11dee17e401d8297062a108405640218a123e4c4e982c104ca220c74f802104263f1a010c4a70e01006e27a801b004241bc2ea907520f6400c83c86f90a1a07f4166830f197a3f3a010c02100362fa4803830d1e0900862e885d5016600845f4824701ca14d4269827c804300845f480e50a6a00a2010c09b20de174404d85350baa2fa4192833320f2396c7e78163059a12a489584fd038a07bc010409b803614d404d80a12125030e378908c8143045488480c31fa5026e2e8809b026a3f7204dcbe91cb6175405984a5026a058c068912b226e11dc27e802103de071412b86a51fbd00860f581e9058208dc30b8d79050d006e2ea801b064a13d401084d317d232847e7906f20f2174425482470666058c170912b1f3e07240e280dd03de2ae40f582cb0249006e2e885d50142423c01085d50166006c65080a11fa613d40758fa301a204fc0c887770e9e196c1188151058207ac0f7809b212108c6873858d1dad054625682b08143175401080a1026a3f62050cca117d2006c010802989ea034489b87770052129c27c8477084213f427b80a1058205fc349402981a221ec7ef80290582090a014c1ed049e00a2075c4f5009613dc16a82cb05ee0e3c12d81e9052e02b421f843107e2054459a85a1196203aa010c4f50096396c16d819d0042090200dc5d109ea08c4269801a85ef04f409942b18f4e075c76c401b8462175405984f517d23284123801b211e09f63388fa92152427c75e8fd9094a1a440878ab8803709f47d18ca104622fa412385d5016613d402590931fa63adc84a908d09561be4256810f0de21edc3a783bb183a006c130870c84fb04fc40c823109ea0ac427e827d08ed0ac611884f51cb613dc08a8877058208dc21084f91fbe090e0ef8fdc846f012c1d583fe84630b6c26b824083f7129c43c40a1809602c4055846707fd018e2cb85a1099a018a017c02f000a17fc192402f805e02841a09022829b11cc0a640a1a04a17fc192802f014200ac1319022814300bc8d78013013b08fc8114091895203cc17b8622805f17fc2eb802e80d312a40348be4805f409404e901d005e3cf419283c71d3e0f141189026805f0c94017809107be00ac54080410141024601790231fee0624121402f864a46bc01790310a12028401d80131ded00be19291af00920274818901d204610f40178fc7012240bc0fd8860812312a404841fb87820eac3938418805f10f401781fa813b027411b84f501be40c479e902f1f8e00fc21484a90f6108de04e83df064a08dc131802a846f027427a802720623f1c164902e833f0efc03789dc804f46bc12082db033a009c0f5409d833e027427a80df206240bc7fb8fc70a1a0b320cfc09d1e7a0556633832881bf0b6c6608b2122d9031616d80551981027619280c5204601ae27a8e5b10c210f402584f709d60b6c11b84d1013a0ac42b9806b07fd0316012902280d31b54062402589ea01248d78861087a037c27b84eb004a0b6c2688523033e01bc0348154868301ec79e42998c3e0a64543433ba27a1e345f04329809e3bda192c0b320410bf63698ab285df12b422f4059802606e42478059090614841e8848880b312f402c42ad807e0ab412942d1895a0242146c03d021505ce211837080eb396c03a817284df0ae45e4426989022a6c24141738a4e033e177848080eb149c03a8c7681070b0427b407580ea05cc62c8083096a033a08fc19d0041042e21581108043040c085811f00421b342664027804e040a0fdc19d1752323c1468269063a0da41a1402fa35e06740268ba9191e01a4065802f02a503b6003850303f602c202cc3d100b1030625680ec8167030481180b304dd0a06633806e84830b6c0ce8b4f05a2453a059c03f00763cf45f48ef68037108405680b3003508fe2998ef6847700ec77b41df894a031208ec52709b9046e1528281049103061d981df0182046c16e811d0bae04ec0bec15d104904760be80c08237046c06081df0766175c0be823b05ba0f2412081790239084e10982db033a453c5a7423b876603042eb804d102e077c8158f93205e40948188e9f0df21294318902d0656134c7e380e1021e0b0415282a904760c743868ae28183077c1ef80c1047e175c1d9821d00e23fdc81290311f8e14342fa423f8182046e0ef8ff7205e40942eb84a520622f9440991091c5d03061ef81df0bae0bf41d9821d00e23e4c8128fc7094e) (ReplayFast.packedGroup 6 0x1141298553210d00de022806b0baa009e00e8045006e013404080910126127c129802681270b6c1548483029e2d9a048c0371fb200dc022801d009a020422f849f090613f47e8803f0405020629384830a6a05647ec406b8dae00aa026c037003a1f9c026849f16ce01f47e2404d808a00dc22f85351fb100de27a8045003a00dc026815f210d013601b8045003a0134293848302b242a2026c01d009a127c24184fd006e40440238f0f03ca3eb2026c045006e42a41469010806f011401b84ad04a500de022803705de420a01bc045095a03a400e804d00d600f401b804708be3bd2026c005009901ae2b7804480ab0014836404f885241d2022c07b008a007400285351f9d0116022801d000a13d483c4045803a0014836866301d20014022804d8a4e013413486f507fe07740ad4045800a067a013c45f21050076013804f003a3d3c049800f23c2015200ec04f004e01ac0408f4f0766011475b801d2115020603585cd009e3d3c013804f01020244049c6c320f902467e9819105b6196c0c481eb01863352040c027009e026a035c04f1e9e009c02785770856423a02ac1830065013e27a8027009e175402a8f4d1eb2174c0bb8f5a80ab009c02785d50ba60c7c84382452161013e27a8027009e3d6438390a8809f0c7c013c0271e96009c02785d503523d341518c670a85013e1e28027009e00cc1e38f4f01be3ccc02a82d505960cfc02f8273058213d404085d11eb212a408a80d101fa0a1c3b991370e2e06b407c80f708ee04dc1af819905f200ac0358c6f0fb6319c11682a31dc1020616084f5010206242ec40818b8a0c247ac806b8952058c08a80d1042a03f4143912b0ee644dc27081c901f203dc23b86450332037429c879d22fa1232027c3c51e9e05342e785351eaa3d447a98f591e6612a408a82270ee60b041e381711e55009e035906f09ea009a022c13b05ba07b430d815d0cfd009e0358027008a14d42ea808118ce013a040c7d500563f3c01e862320f101ae013806b0baa0312035c06b01d6009c2ea8033007a0202035c027008a01ec0db4027804e41bc013804501260244035804505ba05e40be406b804e41bc01380bf00d63f3a05fc2db03da09e40f5826d03de0d8c15082ab0376071a035c04f227e121403540918122009c022906f09fe20d483882dd03d620ec41240918122009c022906f012741ec83a823320d90246013804520f241ec2e8811510b600cc83a832f20e241cc37c8609012602fa013c0270121031619c8032812300cc01e803f010300ac6338310804f0f1402284f501020a642e88189004e425484782472116423484980c30df21894614402789ea17440c4802701220f1c06240919dd60f1c7ea8fd709fe08bc3718e94804f0f1c02a82c1006600dc7888f0b004e3c3a02dc2db020d01162e985d7021214d41ec85cf078a41bc7e78eb320da41cc83a8589007e10a4015805b08e60c848dd8f0120f20b0402280908213175c09285cf00fa00ac63383c700f604220cfc07d2005060e01e900682eb0c2479c401d803a00ca0b8c7a71d01057e21282ac82171a7432b86131191022601b810a803b04fc3db874f03ee00740448c3c82b3127c22f403183ee00c2083c1ed020e2ce4093859909de0f5a03fc03b00fd016e292875500b5049603d906c823f02e427982fa809f013c78040eb8a120b5a070c01304e9032e00981cc80ab01540f640c7805e0c4a028c3d108ad006e00d85cf00a203ac06580c70c220f1c1e2908b211e423475b81f7064e0932065c0510036175c83e40c7a04a014600d80eb029a006c0758611078a175c0288be9078e14d4084816104c61ca40158321033e031c21084fd01c20b3406541098322196c8408f0320fe0e6475a405180a203ae00d85d301d6423c8378109058e41f207ec67310ee0452075c0eb0ba6006a075c01b0b9e13d409280fd003641d483c81bf02c644dc43d912b0bae41b429a8fcf0952047c42c9071005603ac4438c7d0556161475941258036174c0924151a0fe1b2475a412589ea006c084831f2152421c09f826b0ffa3f741578cb70055047e8b882e309ee0d4c16082cb053e19cc02f86f7068a3482084c5d7003503f6810801b0ba602ca079cae518fe454a077c4230a4903ae8398333041e3c02070cfd70a4a3baa06cc03b06f1031e0248159039e46da050c02f2069026e2a9909280df019c015406b85c241e2034d079036241d2013c4a903ad00862ba806e8037006c013802120fa0a4c010831a804f006c01080270056184413184f52106421c84484f705820b6c0348fd0804f006c01084f5004e01ac7d68fa11f5e0b247c6406b8036009c27a861100d6026c0508509004e13d45f48ca1033e108406584a9018e1ec401d8f0a81970b9c1a840c78a1212a43d687b1018e0b0401d80ef1e1902865f48ca1033e3bac21080fc81372fa42998f1080d7009c27a808100423f448419087211212a437c8be91942067c3388eb5021e0ef457140518c220096017902a80430094035401b89ea0084837801b004241ec83690790a12014401581090082026c4e982db0c463f3a04dd07b0a1241e47cf90750df2031c83b8be91e02057c19d830f054e0aa415c82d502ea1c345b04051a0f2026c1648fce804313d4010801b0142014401540a18042006c01580a113a6)) (q (ReplayFast.packedGroup 6 0x5fc0a7802b0b2600e40a18789032d016e05d849708fe01f42408573000a135415a8289024e1d1c2c38ccd006e1ab402880cb05722f1c15581cd093e03f42ae829f0202054c29883ab00ca170c02d80d50bb202fc096813b0842044403f9020825b127c002804d07c601fe8398f0100fe41b201cc04100723c4a06ac2ab000a17342fe8325017e08aa05dc497090211fc32f865d054a016c2768095060219e41e886a880fb1a740324037892e001401b807d09ba11fc2b984f5014b0ebc26a407d865600de0969059025a01f4052807b006d01f605280370bae125c8b3807d2009029606585d70b9e125c8b3855d000a073400a84dd08fe035401584fd0a3e02ec2da80ad0272412c052840320ba3bf47cc805d203d04e612d8138825b00140ad812d00120682096c1db000a02e424b847f093e136c144810f1d861cf432d81f10d96078207ac10920a9006603985d5003103c609f85d72096057c7a38be902da3bea052c0410eb9025e00290488123005431581830371023e07381b503d1022e1048ad280c30aec1058e0303a60d6465682a6805b00b41ec8010805b01840168f4680cb125c6dc84dd07a2195c02d808e80c300440c28024805b056c032804c802300447a3815b009a02447a88f2b005a3d5a008c4f5004a005431582b7055606e424280911eae039c00280f100c20b6c16a82050022022c04b4061804a018404bc025002a18ac0dc8cd1090a0aac00280911eae00dc096810902c6045488480a51ef217342e880971879029641b87651a3a3a2479785930dc2127c3078f36812300dc0488f4702b6013414480648123009407a80911bda0aec22d82d5054e196432e83230dd60292048cded0576338407a82dd05aa05dc04881568117039c104808b2351066e18782a705520aac160910f0d6208d201bc0370ba63d5416385d71e9906560ad8009009902e605c904882f70904012408b8b4a092c0458760826f006c80e410f82b640c202ec04100b903ce284803b076d02e60ad9021001241ea04dc03b045e03ca016c1f305c9005e01680170baa01660c880fb0cb63ad40b483d920fd00b6016801700b20f642ff809b002602e401f80fb17d23a0205cc0090316066c0f88ec281370f64004809b03e2043a04dcec305fe0ddc73f4059813600b400b83d901720f7c0ad8041005601645f486d08173066c0f882eb1d65026e01680170bfe0f6404d8009033602e40f887ab1d6e0bfc7478e7f0ca6067c75f402d802e00b413b8335025f13fc8958168821f066c04dc0fb038500b600b802d0136043c84581f322261b440cd410f8512444c09790711f3e07cc087412f826e043c0f9815f1ea1043e0cd803f04f63d5a04dc09b018f03ec759409b8026031c8458eb70136444436840c78a96032c07d8e8f04f63afa016c02d07be003c0838032805b005c2a5819b02f604bc0e1401782b620c400b802d02b62fa4026402d82b63bdc01685d3206100b61bb828a802f005c0ad8830802f056c0d58017204a0f7c0ad80590056031c0194017835606b40ad902502b60f7c00c81db002e088c81381f502b63f1c00b85cd0352032c0168f93205240c48168195021e0bf20d6c1ab02b601348898e9e8357056c11f419b847208f20b4c1f30d9605a20aac12702a900866508049019e06740108519033612d42308078835300240ad81a18ba60c920cfc4dd1b72125c085882107a21ba4047419985520a9c33c82b91192195a0c1c2ab0305064e12f8633019a0a720c3c49f10d9060e2428108813707d4176823d0fe6215404d417d9e0200e480140df85660b1415240118022037a079c40701e505e63438115107216ea0bbc2bb054e37b420680a508921bca0bacf01061a400a0b8c01523c10576159821a82b700540acd1c3006505565e4819d1811053675e90a91f523f6416181a082930adc67040eb81d6064a029c05f0232014a09dc25f053602ba05ec4bf017904de0af8f2a825b3e2c0018f7e824b0b6425e834a81e3115407841098da6141c0684107817e46bc05040e381c63f4207ec015039903e605f803280db01b424140eb8ed644ba074ceeb02da3f4206fc14903a9036e20384230401031e0209022818b00e417540c383e20bca05fc37503c64012050c2a306223d3204dc2c103ea0ee42e0849f06b5024e01d83548123082406d401f803e05d2040c00504d101ae07f904a807b001437a401f807a007a02dc5a3035500760e0801c8037006c012404d9e7a031c019803f2045011600285cd0141009e2e680b2804b007479e802709ea0092013c01d000a0c94002801d09ea408429a8fc70baa40bc256825320450096012801d1e79009600e9025004a00748174025804a007418f9020804b00942ea80c5003a40bc00e8155004a0f1c00e805b1f8e1754015803d0c46174c5404025804a007627a801d004e14d4799401d804e00740028045009a3d2c255806b18ce0a8a035c005051e3d2a026c045004e00740028f4b0a8615ba022c0271e9a1754013801d008a00dc09f87b71eb219d47aa4045804e3d3400e8027008e04b40ba8027003a15bc01bc0051e95009e27a801d004e14d402285d5006e057c7e84037804e00dc00e85d503b20114026849f095a11fc2419087216213f401f842507da1fd441b84850b9a36e485190ad030e3eb2026c0270baa) (q (ReplayFast.packedGroup 6 0x14c824815b02c640847cf912b0bd1014e008800520ee13d40bc9078806300c4059804f827e03dc1474031809e014c0e0811900aa000c0b1912b0062427c78586531f5100c60b18835225604fc3db81c1023213d401280310bae0d7405f807f011a026c1018f0f09fa020a046c5d71e06194c7d040838906127c041821080ff000c85190810452080c33a8ebb09fa3f5c24080bd090500c60b18837000600c485190a50d0e066c0d98dc9036100c60b0885d02c6215c89586250062017403f8f111e063c3c37c84230c1101fe312809b045e02ec844405d81ca39fc3298e8e80ab070401280110006429c85081191e1a026c84280e5006201fa029c053022e0172029c05500a602343838f46811b07cc04680fc80ab414c0f982e51f51014e0018be900aa030c828809b2096039402940c383e6030600182e502c6139c7d340559df607cc1728ee680a700c4752404fa132013c02980b302c644ac5f480112136000c84b830b1e0d014e0019097002a46bc5f48e5b017e3c1c06d907e809f42643838f50803b00747a340278006414200cc0cd03a1000e02a85cf0022013c00c85cd016617440818003215e429c8428173201d000e008801909ea013c02a85cd0166039c00a80530372121431582ab0ba2000c013405384161e6c2f680c88007000c85482c7210d009e02780550032173405980d30ba2040c05f907f04aa426200cc04f0022009c2e890551f2e407406980150c5601ac77d81b905561214249848f00a63a9411080eb1f963ffc00c80d520ae01e400183d1209d014e013804f203a00540dc848f0926121431582b70556037c008905500a60f641e9904f00f2000c0929056809f04fc06085d109ea013c02a828f003a2fa40e080bf034e05ec2a980e88183013c008802700aa173c82c85d120aa3e5c8258ea505ca07dc82785cd20a60954133817301fe127c7ff83e107a20c0a027c5d1001e013c8d7911301f1013e0138055003a03740164027809e058c895816900aa056c013404f809e03040ad902700aa03ec75c80c302023c1a061c04f0182015406180c520110306160805517be01540ad85cd016603ec2e880c107b23af2060c055022a442407d8251005a0304889884d1d69030602a819101f6030402a8e7f1d6a00ec12a40c1801e041c176404f82b601542e780c100220f840b5804f07a20c0c24f859282030594016815f001641fa060c0c1009f030c15486ff054a173c19183850022013a061c15b204e01542e8907f02be03ec0168ca11d7103060ad85cf018200440b540c182b601542e680b30ba20f64060802d0142030c0808ebd1f5200440f882e5214d030e0ad80b31e06420c0618eb481830f642e885cd0dfe0a9402a85cf0022013c18280b705e2047484490831f42421c75a80c11fa104762e880550b9e04740d181c303fe00ec0718f1101823c2a08ec055029a040612a8055800a015404bc15b2042004404b810103e60f64838409782b60014810801120ee0b947cf405580aa034c04b4069800a01a483d4097812e015408ccbe900490156002805100a904460ee871f0101040e081831d22dd040e0a480e7023208141f240558ba20152080c0051d663e7c83b81f105c903f61728f2a81ef00d459940ed84b6098402f40dd82be412a06ac4bf0a42120a066c0050b1600f2065c1dd034902ee36985e6816f0b3c3508248816b11a431c40398072082c44080c88073220401c40ab84fe329201cc2070071029e0ca832c814b056c7fb40a38036412204ac0dd01ed01fe0088ebe80fb006c826406582b60024059405d8022415202dc05d0b9a4232028c8270065013e0ad82be808b1b0c7a340399332172a01bc2c302cd004601c8497090202ec15c847f0ae603f414480370d5a001400884f5060e0b4c37985d1008a05ec0524011807202ec155849708fe127c07e8289000a004402785d100a2054410e4051809e1744022801101760ad415c80cb0512125c23f8405005a014425a815480a300440278405005a02ec24b848101960ae45e3855d0ba201142ad8587016a11fc2b9805b096601e406680a300a1016e24b848108fe15cc00280a480a3120423f849f00a202b4055824f029e0aa416080b700d60f8a028c47f093e02841f1404f807203f41448223092e120406580bb05722f1c155847f006e1ab42ae80051192091c32b8307009e01142ec80b50ab602542c38193009a028400b864d0281013e24b803908fe02ec15c80370d5a232418385b30902066400881cd093e032c08e85d507f2029c076801f07c5004601c80bb055603f4065800500220f7c2e8811d043a0ccc0be8140802300e407e82890446125c24080cb01760ae45e382ab08fe15cc01b86ad0aba001402280b50ab6013c00885870966091c19980790bb2064c02680a10281011601c8497090211fc2b98289006e1ab400281810a6209c40a34011800a41b401c84970902032c05d82ab09fa11fc2b980fd0aba02d402784b30b9a011403c805105820aa40a7801080a30014838852d2091013e24b8481019602ec15c8bc70aba156c23f804f0552293c0808152809f125c23f80bb056a12042b98289000a0a7c0a783af0b61004623080110142013c10c4039875e01f405d82b5092e120427e847f0ae6127c07e80cb0512001426a812700a2016c1548103061e) (ReplayFast.packedGroup 6 0xddc82c818f0c5e0aac4438ffe8023003c1e2904f0382176c123864d20a618941e38ea5044607dc5e583c10c69003e00991111e8e04fc0c484f32095002e001800f0036412400880510015004600a8019002200d440b80c68023000c8378011001e006c05c8013031500660079020802b000c00780a28023000c007801b00164122007c00f20da00445f4807b1e950046001800f20da41bc00a813f00ce400c8d7811f1e95003e0b89003025604a40ba400b80163acc0ad80fb2041002e836813f001603947a5400b80160004780400d85820262002c021003e008400c800d2226003c0028011209603fc65083d9021a400200cc003000a006c824800300420044002801b2096003c650802b0a16015c00c4021800a0084001801b1d490086007800500220084758904b1d4e2ccc5f480491cfa3a6428587e101263abc2e68eac8043003c0088eb30042008c0c28edb13a60b6c15e8e9680433b0401187e10042090416d89851d39008e0c28eca804309ac74a400f800600140078eb6803f000c00d800d0041003e001800f003e4134010c15d0412022c50b85a501da023c0f3401f800601f2002c0030022056c003906f1d6e409483e9113001242547828ca1000a00ac287817300b6423a003c011000e2fa40ad81db003e1ab400480b91d3e408c65080290149007e00f8eb31d863ad4252850903860eda00fc15b003e41b48448f0319420a44015401f82b63284007806e800f056c0088ec1102e001c01a8049210e043401540198006006c82b40118006012c00888171d660c7c75b401181ca3b02002c0050c5e3e82002c15b0055000e00880310baa008c002802102be000c7d080ab2109000e00f8021004600640e08003039600aa001c01f0046006401081c1000603ec0e5825700163a6a00fc033004600640108031007e007c63e85d5068d007e00f80310baa0282011c01f0059001600280970033006401880052092008c012c5d52095008e00c801f0089008600f815b0099007e5f4815b003e3bdc0108217063100860ad8be9013a007e013801f05d600e200fcbe9004202fc013801f00710086013815b17d200c40028217194200dc011803b002e0084012403781f639fa011c0271942004401b8023045e01dc75f4023806e08bc0138ca10506008a01cc00317d200140ad8333002241dc0558f9e806f056c0019029004e0014001907317d23c2400890a1018207c417584411d75009e5f480190006009c80e864d002200f482a4027802a18ac01885d3002a06e40088019090a009c00c9059055603d2012d08720463ad401b8fd0804703ec7474019806213dc00c8367006200641ae84f7059613d40128cc504ca01248d78039035e01040568621004611b45f48b2e8083006401884f50a6a13dc1658025198a09948d7803903ba02040a284fd05aa04441538085055607bc02485d50842027c64282f5008208ec81140418432408a01cc0490cf602a421b8023052e2cbc09e8a6e803313dc16a80310a6a13d400180cb008217540128cc504ca011c00c80af052e00e402188832326188427d868d0e1d011e2e98030808313dc16582d5008204c4153404189ee0b5401882cb056e339402f40398b46166c2988080806300e415482a5093a00e40298031008e46ec032904b00aa3ffc020825480ab014c023806520a5011e00185d900630044029804702b602cc2eb805d0062015485880fb1d860394029811510b6064439e802d014e117c89a866b022501562eb815b00d100c62eb815b00721bfc152803100c2015402985d700ba056c059803905520c3c85680fb022a0b440d88ebf10b63f6c27e825d001600b4067816a80ab014c2eb805d0006056c01c8055022a216c03490a305a209747eb802d00ea05aa034c0390dfe0a940188061816e0afa02ec003213e42ac853805580720a9415582a9061e0424106848509fa1202023c047000641442eb905900a63bec00890550122021c7cb80ab016500e6029815b0166000c01c80090bb2014c0ad80b3007204540238055003f000c008816301f60bac8958035003e205c75f805d1d750156029818718b100e6029803900aa03c482c405580a6056c05980110072415400186ad0bb2011c326803d84fe32947cb4039802213d416580310072009417182d50a6a000c00283d917d2015410f806101ae01a406583310086012c01e8575088d01a6001821706ba1762030c3d10061010e05780b100862cba02ac0b5019100e601880030416018401c83e480a7014c27a84f70582015400285d720da0d74317900280ab001483d800320e6014c01882d500aa0184048907680ab001483c907b20ea000c83980530062408401281bf05c6075c44b849f090613f403486b7061e1b4c099907680a7000c002907501724124356815b2042014c83c8163225603ec75980550582075c0fc849f1e96120c88984fd06660894034405580a6001482480b920f241d40de9155000641cc37c82a9061e1ae4369801120ed014e002904901721ab4018800300e63f3c029869d00da042c7cf8249093e12f42748495058201e4002815b20420f6c75981f10295014e002904902b6408405c86ad20ea000c839907701a21b4c0b1811501f6212489590fd1d66046c16091351e96444c78086531f3d00c6001800500620044197907120ee)))) (q (q (ReplayFast.packedGroup 4 0x840f8810505e6428c7a982910242402c7eb819d00c6048c19e802309fa1d24187826f054d0086005801f00423b0414a8e808023004c0088e8e8047000c0e0801b001e42840828ebe801b000c00081c10036003c00f80090ba201c41ec800d01a203ec89b8ebf1d1e193c74a400d8006070400d800f00020f640048071003e003408281351d29003600181c10036003c00083d9001201c47d38fd7001a3aea000c0030046070400d800f00263c1c09f80011ea203ec75c80e50006007c0e0801b001e04bc019803b20fd007e0128003003e3ada012c00300460f6484540238006070400d8117001d007e00181c1003603ec007400d8006070400d800f03e2002434e800d0491004e0098158803b038c1428fd88033000c0e0801b001e00247ef80712161005600181c10036016400740118006070400d800f1dce04147d3400f8066004400790510b9e416400a904b00d60ba424280e0802b003c2e890508023000c826400f802a412c0089053001e002c09f86c30ffa00740778be91df500560c480030022414c007800b209a176c32685d720b23e5c13f813f01a207243bc887b05560a9416081df20ae0b7c7e58651094e0252008c5d320b20094001904d001e002c361801d17d20ddc77d400f800600442ea904b209a003c77d85db0c9a) (ReplayFast.packedGroup 3 0x2c0e0801b001e007c00980091e223c0c78787d90b9a3c2a003c0030382006c00780090016007c009800d094a001c788818d1e05001e001801f0016070400d800f001a12940048013000e42940799080800f000c00581c10036003c08282eb000e0282006c003003e004c0e0801b001e00248588f0f21460ddc84340058baa000c00081c10036003c00980051e16174484f83d9020a3af2002c0050006004c0e0801b001e00041ec8036800b002c008800d0006070400d800f001600042db801f001242c425285d1011242947ad810500090046005800d0ba200041ec8003003e070400d800f001600042db80130022)) (q (ReplayFast.packedGroup 2 0x41e280030002070400d800f003e004c004800b000a001c00b8071001a3c447818f0b0fca3baa006c0030382006c0078009000e005c0008071000a002c0068015003e004c15e801c801b000c0e0801b001e007c00380170cc6001400580010012006484490ab094e0362003c005002a14cc0018005000e) (q (ReplayFast.packedGroup 1 0x40ad9024800b0014005804f000600140058001026e0c9400b831f205d0016000815b009a00141898be92056408c11d816f0ba6043a002c02f0003) (ReplayFast.packedGroup 0 0x3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34387 : (runProg 6 (evenMask 217) (s34387,get4 s34387 0) p34387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h73 h74 h85 h89 h98 h100 h114 h115 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have u53 := (R u117 Z2681 117)
  have good : Claims4 f s34387 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3671,Z7417,(R u1 Z13 1)⟩,⟨Z1012,Z4689,Z1012,Z1012⟩,⟨Z1924,Z5455,Z1924,Z1924⟩,⟨Z2795,Z6436,Z2795,Z2795⟩⟩,⟨⟨Z297,Z3858,(R (R Z7662 u21 21) u85 85),Z297⟩,⟨(R u32 Z1216 32),Z4879,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5720,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z6736 u21 21) u85 85),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z557,Z4103,Z557,Z557⟩,⟨(R u96 Z1446 96),Z5067,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2306,Z5943,Z2306,Z2306⟩,⟨Z3233,(R (R Z6973 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z735,Z4357,Z735,Z735⟩,⟨(R u32 Z1642 32),Z5230,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),(R Z6198 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3436,Z7164,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z178,Z3715,(R (R Z7503 u21 21) u85 85),Z178⟩,⟨Z1037,Z4723,Z1037,Z1037⟩,⟨Z1977,Z5501,Z1977,Z1977⟩,⟨(R Z2838 u115 115),(R (R Z6484 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z336,Z3876,(R (R Z7679 u21 21) u85 85),Z336⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4923,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2193,Z5750,Z2193,Z2193⟩,⟨Z3087,Z6798,Z3087,Z3087⟩⟩,⟨⟨(R Z613 u74 74),Z4165,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u89 Z1511 89),Z5103,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2334,Z6012,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7016,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z771,Z4415,Z771,Z771⟩,⟨(R u96 Z1658 96),Z5281,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2477 112),Z6236,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3467,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3765,Z7545,(R u1 Z212 1)⟩,⟨Z1140,Z4754,Z1140,Z1140⟩,⟨Z2020,Z5562,Z2020,Z2020⟩,⟨Z2958,Z6603,Z2958,Z2958⟩⟩,⟨⟨Z374,Z3995,Z7781,Z374⟩,⟨Z1360,Z4971,Z1360,Z1360⟩,⟨Z2229,Z5823,Z2229,Z2229⟩,⟨(R u117 Z3139 117),(R (R Z6827 u21 21) u85 85),(R u117 Z3139 117),(R u117 Z3139 117)⟩⟩,⟨⟨(R Z643 u9 9),Z4221,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1556 96),Z5145,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),Z6070,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,Z7089,Z3333,Z3333⟩⟩,⟨⟨Z883,Z4537,Z883,Z883⟩,⟨(R u100 (R u98 Z1845 98) 100),Z5309,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),Z6300,(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3515,(R Z7270 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z277,Z3827,Z7606,Z277⟩,⟨Z1191,Z4804,Z1191,Z1191⟩,⟨(R u112 Z2065 112),Z5649,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2998 u114 114),Z6668,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4059,Z7805,(R (R Z480 u2 2) u9 9)⟩,⟨Z1403,Z5045,Z1403,Z1403⟩,⟨(R u48 Z2254 48),Z5862,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,Z6893,Z3181,Z3181⟩⟩,⟨⟨Z677,Z4297,Z677,Z677⟩,⟨(R u96 Z1599 96),Z5186,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3397,Z7140,Z3397,Z3397⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4637,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1873,Z5389,Z1873,Z1873⟩,⟨Z2750,Z6350,Z2750,Z2750⟩,⟨Z3617,Z7362,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3677,(R (R Z7428 u21 21) u85 85),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1018,Z4697,Z1018,Z1018⟩,⟨(R Z1945 u34 34),Z5477,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z6460 u21 21) u85 85),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z304,Z3862,(R (R Z7666 u21 21) u85 85),Z304⟩,⟨(R u96 Z1229 96),Z4903,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2158 u34 34),Z5727,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3055,Z6746,Z3055,Z3055⟩⟩,⟨⟨(R Z563 u67 67),Z4111,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1456 96),Z5071,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,Z5958,Z2312,Z2312⟩,⟨Z3248,(R (R Z6977 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨Z739,Z4367,Z739,Z739⟩,⟨(R u96 Z1646 96),Z5254,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),(R Z6208 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3445,Z7171,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3726,(R (R Z7507 u21 21) u85 85),(R u100 Z182 100)⟩,⟨Z1041,Z4733,Z1041,Z1041⟩,⟨Z1993,Z5505,Z1993,Z1993⟩,⟨Z2856,Z6569,Z2856,Z2856⟩⟩,⟨⟨(R Z347 u67 67),Z3880,(R (R Z7683 u21 21) u85 85),(R Z347 u67 67)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4933,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2205,Z5794,Z2205,Z2205⟩,⟨Z3103,Z6810,Z3103,Z3103⟩⟩,⟨⟨Z618,Z4177,Z618,Z618⟩,⟨(R u32 Z1521 32),Z5110,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2340,Z6028,Z2340,Z2340⟩,⟨Z3318,Z7021,Z3318,Z3318⟩⟩,⟨⟨Z775,Z4463,Z775,Z775⟩,⟨(R u100 (R u98 Z1749 98) 100),Z5288,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨(R u112 Z2481 112),Z6262,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3493,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3773,(R (R Z7569 u21 21) u85 85),(R u65 Z231 65)⟩,⟨(R Z1145 u85 85),Z4760,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2025,Z5581,Z2025,Z2025⟩,⟨(R (R Z2968 u50 50) u57 57),Z6624,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z380,Z4033,Z7787,Z380⟩,⟨(R Z1383 u25 25),Z4996,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2233,Z5828,Z2233,Z2233⟩,⟨(R u117 Z3146 117),Z6856,(R u117 Z3146 117),(R u117 Z3146 117)⟩⟩,⟨⟨Z653,Z4237,Z653,Z653⟩,⟨(R u96 Z1560 96),Z5160,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z6084,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3341,Z7100,Z3341,Z3341⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4601,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u100 Z1850 100),Z5320,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2674 100),Z6316,(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3533,Z7312,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z284,Z3831,Z7614,Z284⟩,⟨(R Z1196 u85 85),Z4812,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z5681,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3009,Z6686,Z3009,Z3009⟩⟩,⟨⟨Z512,Z4067,Z7822,Z512⟩,⟨Z1413,Z5053,Z1413,Z1413⟩,⟨(R u112 Z2269 112),Z5867,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3201,(R Z6909 u74 74),Z3201,Z3201⟩⟩,⟨⟨Z690,Z4307,Z690,Z690⟩,⟨(R u96 Z1603 96),Z5193,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),Z6138,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3415,Z7144,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4645,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1894 u53 53),Z5412,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6356 u21 21) u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3642,Z7373,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3697,(R (R Z7432 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z1023,Z4707,Z1023,Z1023⟩,⟨(R u98 Z1951 98),Z5484,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u117 Z2815 117),(R (R Z6468 u21 21) u85 85),(R u117 Z2815 117),(R u117 Z2815 117)⟩⟩,⟨⟨Z314,Z3867,(R (R Z7670 u21 21) u85 85),Z314⟩,⟨(R u96 Z1238 96),Z4907,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2165,Z5733,Z2165,Z2165⟩,⟨Z3067,(R Z6756 u74 74),Z3067,Z3067⟩⟩,⟨⟨Z568,Z4119,Z568,Z568⟩,⟨Z1476,Z5083,Z1476,Z1476⟩,⟨Z2316,Z5970,Z2316,Z2316⟩,⟨Z3261,(R (R Z6981 u21 21) u85 85),Z3261,Z3261⟩⟩,⟨⟨Z743,Z4391,Z743,Z743⟩,⟨(R u96 Z1650 96),Z5262,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2466 48),(R Z6216 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3452,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3756,(R (R Z7511 u21 21) u85 85),(R u100 Z187 100)⟩,⟨(R Z1116 u21 21),Z4742,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2007,Z5531,Z2007,Z2007⟩,⟨Z2873,Z6574,Z2873,Z2873⟩⟩,⟨⟨(R Z352 u67 67),Z3884,(R (R Z7687 u21 21) u85 85),(R Z352 u67 67)⟩,⟨Z1333,Z4940,Z1333,Z1333⟩,⟨Z2217,Z5810,Z2217,Z2217⟩,⟨Z3109,Z6816,Z3109,Z3109⟩⟩,⟨⟨Z627,Z4187,Z627,Z627⟩,⟨(R u32 Z1532 32),Z5133,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2345,(R Z6036 u74 74),Z2345,Z2345⟩,⟨Z3322,Z7054,Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4485,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z5298,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u112 Z2485 112),Z6274,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3501,(R Z7257 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z247,Z3797,(R (R Z7573 u21 21) u85 85),Z247⟩,⟨Z1167,Z4768,Z1167,Z1167⟩,⟨(R u48 Z2032 48),Z5585,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2985,Z6640,Z2985,Z2985⟩⟩,⟨⟨Z401,Z4043,Z7793,Z401⟩,⟨Z1394,Z5007,Z1394,Z1394⟩,⟨Z2238,Z5833,Z2238,Z2238⟩,⟨Z3158,Z6863,Z3158,Z3158⟩⟩,⟨⟨Z664,Z4247,Z664,Z664⟩,⟨(R u32 Z1574 32),Z5166,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),Z6096,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3359,(R (R Z7112 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨Z926,Z4611,Z926,Z926⟩,⟨(R u100 (R u98 Z1856 98) 100),Z5332,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨(R u117 (R u113 Z2713 113) 117),Z6328,(R u117 (R u113 Z2713 113) 117),(R u117 (R u113 Z2713 113) 117)⟩,⟨Z3564,(R (R Z7335 u21 21) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z289,Z3847,(R (R Z7654 u21 21) u85 85),Z289⟩,⟨(R Z1200 u85 85),Z4840,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2105 u9 9),Z5693,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6696,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z531,Z4075,Z7827,Z531⟩,⟨(R u32 Z1425 32),Z5058,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 (R u100 Z2279 100) 112),Z5871,(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3207,(R (R Z6934 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z705,Z4327,Z705,Z705⟩,⟨(R u96 Z1607 96),Z5207,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),Z6154,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3422,Z7153,Z3422,Z3422⟩⟩,⟨⟨Z992,Z4667,Z992,Z992⟩,⟨(R u117 Z1900 117),Z5417,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2769 117),Z6400,(R u117 Z2769 117),(R u117 Z2769 117)⟩,⟨Z3649,Z7390,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3704,Z7460,Z158⟩,⟨Z1028,Z4715,Z1028,Z1028⟩,⟨(R u98 Z1967 98),Z5493,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u117 Z2827 117),(R (R Z6476 u21 21) u85 85),(R u117 Z2827 117),(R u117 Z2827 117)⟩⟩,⟨⟨(R Z326 u3 3),Z3871,(R (R Z7674 u21 21) u85 85),(R Z326 u3 3)⟩,⟨(R u96 Z1245 96),Z4916,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2176 98),Z5745,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3077,Z6780,Z3077,Z3077⟩⟩,⟨⟨Z588,Z4135,Z588,Z588⟩,⟨(R u89 Z1498 89),Z5097,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2328,Z5998,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7005,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z748,Z4405,Z748,Z748⟩,⟨(R u96 Z1654 96),Z5266,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),(R Z6224 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3458,(R Z7218 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3761,Z7540,(R u1 Z199 1)⟩,⟨Z1133,Z4749,Z1133,Z1133⟩,⟨Z2014,Z5541,Z2014,Z2014⟩,⟨Z2890,Z6588,Z2890,Z2890⟩⟩,⟨⟨Z357,Z3975,Z7772,Z357⟩,⟨(R u89 Z1340 89),Z4960,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2224,Z5814,Z2224,Z2224⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6823 u21 21) u85 85),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z634,Z4199,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5141,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),Z6048,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,(R (R Z7070 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4509,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z5304,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z2646,Z6284,Z2646,Z2646⟩,⟨Z3508,(R Z7265 u74 74),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z267,Z3813,(R (R Z7577 u21 21) u85 85),Z267⟩,⟨(R Z1174 u21 21),Z4779,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u48 Z2045 48),Z5621,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2994 u114 114) u121 121),Z6658,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z471,Z4051,Z7800,Z471⟩,⟨(R u89 Z1399 89),Z5031,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2242,Z5846,Z2242,Z2242⟩,⟨Z3167,Z6868,Z3167,Z3167⟩⟩,⟨⟨(R Z669 u73 73),Z4259,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1578 32),Z5178,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),Z6106,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,(R (R Z7116 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4625,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u100 (R u98 Z1860 98) 100),Z5362,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨(R u117 (R Z2731 u85 85) 117),Z6340,(R u117 (R Z2731 u85 85) 117),(R u117 (R Z2731 u85 85) 117)⟩,⟨Z3613,(R (R Z7339 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z293,Z3854,(R (R Z7658 u21 21) u85 85),Z293⟩,⟨(R u32 Z1209 32),Z4870,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,Z5702,Z2110,Z2110⟩,⟨Z3035,Z6710,Z3035,Z3035⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4093,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5062,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z5887 u74 74),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3222,Z6952,Z3222,Z3222⟩⟩,⟨⟨(R Z720 u74 74),Z4339,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1631 32),Z5221,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2431 112),Z6168,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3428,Z7158,Z3428,Z3428⟩⟩,⟨⟨Z1008,Z4677,Z1008,Z1008⟩,⟨(R u117 Z1911 117),Z5439,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2776,(R (R Z6404 u21 21) u85 85),Z2776,Z2776⟩,⟨Z3665,Z7403,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R (R Z7425 u21 21) u85 85),(R u1 Z14 1)⟩,⟨Z1015,Z4691,Z1015,Z1015⟩,⟨Z1927,Z5459,Z1927,Z1927⟩,⟨Z2796,Z6440,Z2796,Z2796⟩⟩,⟨⟨Z298,Z3859,(R (R Z7663 u21 21) u85 85),Z298⟩,⟨(R u32 Z1218 32),Z4889,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5721,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3051 u115 115) u121 121),Z6740,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4105,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1450 96),Z5068,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2308,Z5951,Z2308,Z2308⟩,⟨Z3234,(R (R Z6974 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z736,Z4359,Z736,Z736⟩,⟨(R u96 Z1643 96),Z5242,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),(R Z6200 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3437,Z7165,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z179,Z3716,(R (R Z7504 u21 21) u85 85),Z179⟩,⟨Z1038,Z4725,Z1038,Z1038⟩,⟨Z1989,Z5502,Z1989,Z1989⟩,⟨Z2840,(R (R Z6486 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z340,Z3877,(R (R Z7680 u21 21) u85 85),Z340⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z4926,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2202,Z5751,Z2202,Z2202⟩,⟨Z3099,Z6799,Z3099,Z3099⟩⟩,⟨⟨(R Z614 u74 74),Z4167,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1516 u85 85),Z5104,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2336,Z6016,Z2336,Z2336⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7017,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z772,Z4417,Z772,Z772⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5283,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2478 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3488,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3767,Z7546,(R u65 Z221 65)⟩,⟨(R Z1142 u85 85),Z4756,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2021,Z5563,Z2021,Z2021⟩,⟨Z2959,Z6614,Z2959,Z2959⟩⟩,⟨⟨Z377,Z4015,Z7783,Z377⟩,⟨Z1380,Z4973,Z1380,Z1380⟩,⟨Z2230,Z5825,Z2230,Z2230⟩,⟨(R u117 Z3140 117),(R (R Z6828 u21 21) u85 85),(R u117 Z3140 117),(R u117 Z3140 117)⟩⟩,⟨⟨(R Z644 u9 9),Z4223,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1557 96),Z5146,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),Z6074,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,Z7092,Z3335,Z3335⟩⟩,⟨⟨Z894,Z4539,Z894,Z894⟩,⟨(R u100 (R u98 Z1846 98) 100),Z5310,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨(R u100 Z2671 100),(R (R Z6302 u21 21) u85 85),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3527,(R Z7273 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z281,Z3828,Z7609,Z281⟩,⟨Z1192,Z4805,Z1192,Z1192⟩,⟨(R u112 (R u100 Z2067 100) 112),Z5652,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z2999,Z6670,Z2999,Z2999⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4061,Z7815,(R (R Z481 u2 2) u9 9)⟩,⟨Z1404,Z5046,Z1404,Z1404⟩,⟨(R u48 Z2255 48),Z5864,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3182,Z6898,Z3182,Z3182⟩⟩,⟨⟨Z678,Z4299,Z678,Z678⟩,⟨(R u96 Z1600 96),Z5187,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3399,Z7141,Z3399,Z3399⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4639,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1886,Z5393,Z1886,Z1886⟩,⟨Z2754,(R (R Z6353 u21 21) u85 85),Z2754,Z2754⟩,⟨Z3618,Z7369,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3680,(R (R Z7429 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z1019,Z4699,Z1019,Z1019⟩,⟨(R Z1946 u34 34),Z5478,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6462 u21 21) u85 85),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z308,Z3863,(R (R Z7667 u21 21) u85 85),Z308⟩,⟨(R u96 Z1232 96),Z4904,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2159,Z5728,Z2159,Z2159⟩,⟨Z3056,(R Z6750 u74 74),Z3056,Z3056⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4113,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1457 96),Z5072,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,(R Z5962 u74 74),Z2313,Z2313⟩,⟨Z3258,(R (R Z6978 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨Z740,Z4371,Z740,Z740⟩,⟨(R u96 Z1647 96),Z5255,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2458 48),(R Z6210 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3446,Z7172,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3733,(R (R Z7508 u21 21) u85 85),(R u100 Z183 100)⟩,⟨Z1095,Z4735,Z1095,Z1095⟩,⟨Z1996,Z5506,Z1996,Z1996⟩,⟨Z2864,Z6570,Z2864,Z2864⟩⟩,⟨⟨(R Z348 u67 67),Z3881,(R (R Z7684 u21 21) u85 85),(R Z348 u67 67)⟩,⟨Z1307,Z4936,Z1307,Z1307⟩,⟨Z2208,Z5795,Z2208,Z2208⟩,⟨Z3104,Z6811,Z3104,Z3104⟩⟩,⟨⟨Z621,Z4179,Z621,Z621⟩,⟨(R u32 Z1522 32),Z5116,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2342,Z6030,Z2342,Z2342⟩,⟨Z3319,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z777,Z4465,Z777,Z777⟩,⟨(R u100 (R u98 Z1751 98) 100),Z5291,(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨(R u112 Z2482 112),Z6266,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3495,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3774,(R (R Z7570 u21 21) u85 85),(R u65 Z233 65)⟩,⟨(R Z1146 u85 85),Z4762,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2027,Z5582,Z2027,Z2027⟩,⟨(R (R Z2970 u50 50) u57 57),Z6628,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z382,Z4035,Z7790,Z382⟩,⟨(R u89 Z1388 89),Z4998,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2235,Z5830,Z2235,Z2235⟩,⟨Z3147,Z6857,Z3147,Z3147⟩⟩,⟨⟨Z658,Z4239,Z658,Z658⟩,⟨(R u96 Z1561 96),Z5161,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),Z6086,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3351,(R (R Z7109 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z920,Z4605,Z920,Z920⟩,⟨(R u100 Z1852 100),Z5323,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6318,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3536,(R (R Z7320 u21 21) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z286,Z3832,Z7617,Z286⟩,⟨(R Z1197 u85 85),Z4817,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z5684,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3018,Z6688,Z3018,Z3018⟩⟩,⟨⟨Z518,Z4069,Z7823,Z518⟩,⟨(R u32 Z1418 32),Z5054,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 (R u100 Z2273 100) 112),Z5868,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3202,(R (R Z6920 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z694,Z4309,Z694,Z694⟩,⟨(R u96 Z1604 96),Z5194,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),Z6142,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3417,Z7145,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4647,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1896 u53 53),Z5413,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6378,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3644,Z7374,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3699,(R (R Z7433 u21 21) u85 85),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1024,Z4709,Z1024,Z1024⟩,⟨(R u98 Z1955 98),Z5487,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2821,(R (R Z6470 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z316,Z3868,(R (R Z7671 u21 21) u85 85),Z316⟩,⟨(R u96 Z1241 96),Z4910,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2167 98),Z5738,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3068,(R Z6758 u74 74),Z3068,Z3068⟩⟩,⟨⟨Z573,Z4121,Z573,Z573⟩,⟨Z1482,Z5091,Z1482,Z1482⟩,⟨Z2317,(R (R Z5982 u21 21) u85 85),Z2317,Z2317⟩,⟨Z3262,Z7001,Z3262,Z3262⟩⟩,⟨⟨Z745,Z4395,Z745,Z745⟩,⟨(R u96 Z1651 96),Z5263,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2467 48),(R Z6218 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3454,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3758,Z7531,(R Z188 u67 67)⟩,⟨(R Z1117 u21 21),Z4745,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z2009,Z5534,Z2009,Z2009⟩,⟨Z2876,Z6580,Z2876,Z2876⟩⟩,⟨⟨Z353,Z3885,Z7769,Z353⟩,⟨(R u89 Z1335 89),Z4950,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2218,Z5811,Z2218,Z2218⟩,⟨Z3115,(R (R Z6820 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z628,Z4189,Z628,Z628⟩,⟨(R u32 Z1533 32),Z5137,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2346,Z6040,Z2346,Z2346⟩,⟨Z3323,(R (R Z7056 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4489,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z5299,Z1765,Z1765⟩,⟨(R u112 Z2487 112),Z6276,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3503,(R Z7260 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z261,Z3799,(R (R Z7574 u21 21) u85 85),Z261⟩,⟨(R Z1169 u21 21),Z4769,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2038 48),Z5586,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2988,Z6646,Z2988,Z2988⟩⟩,⟨⟨Z403,Z4045,Z7797,Z403⟩,⟨Z1395,Z5026,Z1395,Z1395⟩,⟨Z2239,Z5834,Z2239,Z2239⟩,⟨Z3163,Z6864,Z3163,Z3163⟩⟩,⟨⟨(R Z665 u73 73),Z4249,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1575 32),Z5167,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),Z6100,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,(R (R Z7113 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4613,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u100 (R u98 Z1857 98) 100),Z5337,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R u117 (R u113 Z2718 113) 117),Z6332,(R u117 (R u113 Z2718 113) 117),(R u117 (R u113 Z2718 113) 117)⟩,⟨Z3566,(R (R Z7336 u21 21) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z290,Z3848,(R (R Z7655 u21 21) u85 85),Z290⟩,⟨Z1201,Z4848,Z1201,Z1201⟩,⟨(R (R Z2107 u9 9) u57 57),Z5694,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6698,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4077,Z7828,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5059,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),Z5872,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3208,Z6937,Z3208,Z3208⟩⟩,⟨⟨Z706,Z4333,Z706,Z706⟩,⟨(R u96 Z1608 96),Z5211,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),Z6156,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3424,Z7154,Z3424,Z3424⟩⟩,⟨⟨Z993,Z4669,Z993,Z993⟩,⟨Z1901,Z5422,Z1901,Z1901⟩,⟨(R u117 Z2770 117),(R (R Z6401 u21 21) u85 85),(R u117 Z2770 117),(R u117 Z2770 117)⟩,⟨Z3651,Z7392,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3706,Z7469,(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨Z1029,Z4717,Z1029,Z1029⟩,⟨(R u98 Z1968 98),Z5494,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u117 Z2828 117),(R (R Z6478 u21 21) u85 85),(R u117 Z2828 117),(R u117 Z2828 117)⟩⟩,⟨⟨Z328,Z3873,(R (R Z7675 u21 21) u85 85),Z328⟩,⟨(R u96 Z1247 96),Z4920,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2179 98),Z5746,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3078,(R (R Z6781 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z590,Z4141,Z590,Z590⟩,⟨(R u89 Z1499 89),Z5098,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2330,Z6002,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7008,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z749,Z4407,Z749,Z749⟩,⟨(R u96 Z1655 96),Z5267,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),(R Z6226 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3460,(R Z7219 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3762,Z7541,(R u1 Z201 1)⟩,⟨Z1134,Z4750,Z1134,Z1134⟩,⟨Z2015,Z5551,Z2015,Z2015⟩,⟨Z2891,Z6594,Z2891,Z2891⟩⟩,⟨⟨Z359,Z3979,Z7773,Z359⟩,⟨(R u89 Z1342 89),Z4961,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2226,Z5815,Z2226,Z2226⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6824 u21 21) u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z638,Z4205,Z638,Z638⟩,⟨(R u96 Z1547 96),Z5142,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3327,Z7073,Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4511,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5305,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),Z6286,(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,⟨Z3510,(R Z7266 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3820,Z7597,(R Z270 u2 2)⟩,⟨Z1180,Z4790,Z1180,Z1180⟩,⟨(R u48 Z2050 48),Z5624,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2995 u121 121),Z6660,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z472,Z4053,Z7801,Z472⟩,⟨(R u89 Z1400 89),Z5042,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2243 48),Z5849,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3175,Z6870,Z3175,Z3175⟩⟩,⟨⟨(R Z670 u73 73),Z4279,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1580 32),Z5183,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),Z6110,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3393,(R (R Z7117 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z936,Z4631,Z936,Z936⟩,⟨(R u100 Z1863 100),Z5368,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2734,Z6342,Z2734,Z2734⟩,⟨Z3614,(R (R Z7340 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z294,Z3855,(R (R Z7659 u21 21) u85 85),Z294⟩,⟨(R u32 Z1210 32),Z4873,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5704,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3044,Z6712,Z3044,Z3044⟩⟩,⟨⟨Z544,Z4095,Z544,Z544⟩,⟨(R u96 Z1440 96),Z5064,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),(R (R Z5906 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3225,(R (R Z6959 u21 21) u85 85),Z3225,Z3225⟩⟩,⟨⟨Z721,Z4351,Z721,Z721⟩,⟨(R u32 Z1633 32),Z5223,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2432 112),(R Z6176 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3430,Z7159,Z3430,Z3430⟩⟩,⟨⟨Z1009,Z4681,Z1009,Z1009⟩,⟨(R u117 Z1913 117),Z5440,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2780,Z6414,Z2780,Z2780⟩,⟨Z3666,Z7404,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3674,(R (R Z7426 u21 21) u85 85),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1016,Z4693,Z1016,Z1016⟩,⟨Z1932,Z5473,Z1932,Z1932⟩,⟨Z2797,Z6448,Z2797,Z2797⟩⟩,⟨⟨Z299,Z3860,(R (R Z7664 u21 21) u85 85),Z299⟩,⟨(R u32 Z1219 32),Z4900,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,Z5723,Z2136,Z2136⟩,⟨Z3052,Z6741,Z3052,Z3052⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4107,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z5069,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2310,Z5954,Z2310,Z2310⟩,⟨Z3235,(R (R Z6975 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z737,Z4361,Z737,Z737⟩,⟨(R u96 Z1644 96),Z5247,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),(R Z6202 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3439,Z7167,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3719,(R (R Z7505 u21 21) u85 85),(R u100 Z180 100)⟩,⟨Z1039,Z4727,Z1039,Z1039⟩,⟨Z1990,Z5503,Z1990,Z1990⟩,⟨Z2841,(R (R Z6488 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z341,Z3878,(R (R Z7681 u21 21) u85 85),Z341⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4931,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2203,Z5792,Z2203,Z2203⟩,⟨Z3100,(R (R Z6806 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z616,Z4171,Z616,Z616⟩,⟨Z1519,Z5106,Z1519,Z1519⟩,⟨Z2338,Z6020,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7018,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z773,Z4419,Z773,Z773⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5284,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2479 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3489,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3769,Z7548,(R u65 Z225 65)⟩,⟨(R Z1143 u85 85),Z4757,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2022,Z5564,Z2022,Z2022⟩,⟨Z2962,Z6616,Z2962,Z2962⟩⟩,⟨⟨Z378,Z4019,Z7784,Z378⟩,⟨(R Z1381 u25 25),Z4974,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2231,Z5826,Z2231,Z2231⟩,⟨Z3141,Z6848,Z3141,Z3141⟩⟩,⟨⟨Z648,Z4229,Z648,Z648⟩,⟨(R u96 Z1558 96),Z5147,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),Z6076,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,Z7093,Z3337,Z3337⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4541,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z5312,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2672,(R (R Z6304 u21 21) u85 85),Z2672,Z2672⟩,⟨Z3528,(R (R Z7295 u21 21) u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z282,Z3829,Z7612,Z282⟩,⟨Z1193,Z4807,Z1193,Z1193⟩,⟨(R u112 Z2070 112),Z5658,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,Z6674,Z3005,Z3005⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4063,Z7819,(R (R Z483 u2 2) u9 9)⟩,⟨Z1406,Z5050,Z1406,Z1406⟩,⟨(R u48 Z2261 48),Z5865,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3184,Z6899,Z3184,Z3184⟩⟩,⟨⟨Z679,Z4301,Z679,Z679⟩,⟨(R u96 Z1601 96),Z5189,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),Z6134,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3412,Z7142,Z3412,Z3412⟩⟩,⟨⟨Z967,Z4641,Z967,Z967⟩,⟨(R Z1892 u53 53),Z5410,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6354 u21 21) u85 85),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3619,Z7370,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3684,(R (R Z7430 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z1021,Z4701,Z1021,Z1021⟩,⟨Z1948,Z5479,Z1948,Z1948⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6464 u21 21) u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z309,Z3864,(R (R Z7668 u21 21) u85 85),Z309⟩,⟨(R u96 Z1235 96),Z4905,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2162 u34 34),Z5730,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3061,(R Z6751 u74 74),Z3061,Z3061⟩⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,⟨(R u96 Z1458 96),Z5073,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,(R Z5964 u74 74),Z2314,Z2314⟩,⟨Z3259,(R (R Z6979 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨Z741,Z4387,Z741,Z741⟩,⟨(R u96 Z1648 96),Z5257,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),(R Z6212 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3447,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3738,(R (R Z7509 u21 21) u85 85),(R u100 Z185 100)⟩,⟨Z1112,Z4736,Z1112,Z1112⟩,⟨Z1997,Z5508,Z1997,Z1997⟩,⟨Z2865,Z6571,Z2865,Z2865⟩⟩,⟨⟨(R Z349 u67 67),Z3882,(R (R Z7685 u21 21) u85 85),(R Z349 u67 67)⟩,⟨Z1327,Z4937,Z1327,Z1327⟩,⟨Z2209,Z5807,Z2209,Z2209⟩,⟨Z3105,Z6813,Z3105,Z3105⟩⟩,⟨⟨Z622,Z4183,Z622,Z622⟩,⟨(R u32 Z1523 32),Z5122,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2343,Z6032,Z2343,Z2343⟩,⟨Z3320,(R Z7045 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4467,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u100 (R u98 Z1753 98) 100),Z5293,(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨(R u112 Z2483 112),Z6270,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3496,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3793,(R (R Z7571 u21 21) u85 85),(R u65 Z238 65)⟩,⟨Z1147,Z4763,Z1147,Z1147⟩,⟨Z2028,Z5583,Z2028,Z2028⟩,⟨(R (R Z2971 u50 50) u57 57),Z6632,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z389,Z4037,Z7791,Z389⟩,⟨(R u89 Z1389 89),Z4999,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2236,Z5831,Z2236,Z2236⟩,⟨(R u117 Z3151 117),Z6860,(R u117 Z3151 117),(R u117 Z3151 117)⟩⟩,⟨⟨Z659,Z4241,Z659,Z659⟩,⟨Z1572,Z5163,Z1572,Z1572⟩,⟨(R u112 Z2376 112),Z6092,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3352,(R (R Z7110 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z921,Z4607,Z921,Z921⟩,⟨(R u100 Z1853 100),Z5325,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u117 (R u113 Z2708 113) 117),Z6320,(R u117 (R u113 Z2708 113) 117),(R u117 (R u113 Z2708 113) 117)⟩,⟨Z3540,Z7324,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z287,Z3842,(R (R Z7652 u21 21) u85 85),Z287⟩,⟨(R Z1198 u85 85),Z4818,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2076 112),Z5686,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6692,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z519,Z4071,Z7825,Z519⟩,⟨(R u32 Z1419 32),Z5056,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),Z5869,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3205,Z6923,Z3205,Z3205⟩⟩,⟨⟨Z695,Z4311,Z695,Z695⟩,⟨(R u96 Z1605 96),Z5203,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),Z6148,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3418,Z7146,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4661,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1897 u53 53),Z5414,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2764 117),Z6380,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3645,Z7375,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3701,Z7453,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1025,Z4711,Z1025,Z1025⟩,⟨(R u98 Z1957 98),Z5491,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2822,(R (R Z6472 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨Z320,Z3869,(R (R Z7672 u21 21) u85 85),Z320⟩,⟨(R u96 Z1242 96),Z4912,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2168,Z5743,Z2168,Z2168⟩,⟨Z3074,(R (R Z6767 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨Z574,Z4123,Z574,Z574⟩,⟨(R (R Z1488 u21 21) u25 25),Z5093,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2326,(R (R Z5984 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3264,Z7003,Z3264,Z3264⟩⟩,⟨⟨Z746,Z4399,Z746,Z746⟩,⟨(R u96 Z1652 96),Z5264,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),(R Z6220 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3455,(R Z7207 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z194,Z3759,Z7535,Z194⟩,⟨(R Z1119 u21 21),Z4746,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2010,Z5537,Z2010,Z2010⟩,⟨Z2887,Z6582,Z2887,Z2887⟩⟩,⟨⟨Z354,Z3886,Z7770,Z354⟩,⟨(R u89 Z1337 89),Z4952,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2219,Z5812,Z2219,Z2219⟩,⟨Z3121,(R (R Z6821 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z632,Z4195,Z632,Z632⟩,⟨(R u32 Z1534 32),Z5139,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2347,Z6044,Z2347,Z2347⟩,⟨Z3324,Z7060,Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4501,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1786 u36 36) u51 51),Z5302,(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z6278,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3505,(R Z7262 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z262,Z3800,(R (R Z7575 u21 21) u85 85),Z262⟩,⟨(R Z1170 u21 21),Z4773,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u48 Z2039 48),Z5597,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,Z6652,Z2991,Z2991⟩⟩,⟨⟨Z404,Z4047,Z7798,Z404⟩,⟨(R u89 Z1397 89),Z5028,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2240,Z5836,Z2240,Z2240⟩,⟨Z3165,Z6865,Z3165,Z3165⟩⟩,⟨⟨(R Z666 u73 73),Z4251,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1576 32),Z5173,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),(R Z6102 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3380,(R (R Z7114 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4615,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u100 (R u98 Z1858 98) 100),Z5339,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨(R u117 (R u113 Z2719 113) 117),Z6334,(R u117 (R u113 Z2719 113) 117),(R u117 (R u113 Z2719 113) 117)⟩,⟨Z3572,(R (R Z7337 u21 21) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z291,Z3850,(R (R Z7656 u21 21) u85 85),Z291⟩,⟨(R u32 Z1203 32),Z4854,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5695,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3031,Z6706,Z3031,Z3031⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4087,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5060,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),Z5879,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3210,Z6942,Z3210,Z3210⟩⟩,⟨⟨(R Z718 u74 74),Z4335,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1628 32),Z5213,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),Z6160,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3425,Z7156,Z3425,Z3425⟩⟩,⟨⟨Z999,Z4671,Z999,Z999⟩,⟨(R u117 Z1905 117),Z5434,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2774,(R (R Z6402 u21 21) u85 85),Z2774,Z2774⟩,⟨Z3661,Z7396,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3708,(R (R Z7489 u21 21) u85 85),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨Z1031,Z4719,Z1031,Z1031⟩,⟨(R u98 Z1969 98),Z5498,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u117 Z2829 117),(R (R Z6480 u21 21) u85 85),(R u117 Z2829 117),(R u117 Z2829 117)⟩⟩,⟨⟨Z334,Z3874,(R (R Z7676 u21 21) u85 85),Z334⟩,⟨Z1250,Z4921,Z1250,Z1250⟩,⟨(R Z2185 u74 74),Z5748,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3080,Z6787,Z3080,Z3080⟩⟩,⟨⟨Z591,Z4147,Z591,Z591⟩,⟨(R u89 Z1504 89),Z5100,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2332,Z6004,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7009,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z761,Z4409,Z761,Z761⟩,⟨(R u96 Z1656 96),Z5277,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),(R Z6228 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3462,(R Z7221 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3763,Z7543,(R u1 Z205 1)⟩,⟨Z1138,Z4751,Z1138,Z1138⟩,⟨Z2016,Z5558,Z2016,Z2016⟩,⟨Z2892,Z6601,Z2892,Z2892⟩⟩,⟨⟨Z366,Z3987,Z7774,Z366⟩,⟨Z1348,Z4964,Z1348,Z1348⟩,⟨Z2227,Z5816,Z2227,Z2227⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6825 u21 21) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4211,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1548 96),Z5143,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,(R (R Z7083 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4523,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1796 100),Z5306,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6288,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3512,(R Z7268 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3821,Z7600,(R Z272 u2 2)⟩,⟨Z1181,Z4799,Z1181,Z1181⟩,⟨(R u112 (R u100 Z2061 100) 112),Z5628,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R (R Z2996 u114 114) u121 121),Z6664,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z475,Z4055,Z7802,Z475⟩,⟨(R u89 Z1401 89),Z5043,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2248 48),Z5852,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3176,(R (R Z6889 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z671,Z4287,Z671,Z671⟩,⟨(R u32 Z1581 32),Z5184,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),Z6112,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,Z7137,Z3394,Z3394⟩⟩,⟨⟨Z941,Z4633,Z941,Z941⟩,⟨(R u100 Z1869 100),Z5371,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2748,Z6344,Z2748,Z2748⟩,⟨Z3615,(R (R Z7341 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z295,Z3856,(R (R Z7660 u21 21) u85 85),Z295⟩,⟨(R u32 Z1212 32),Z4875,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5706,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3046 u115 115) u121 121),Z6718,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z545,Z4097,Z545,Z545⟩,⟨(R u96 Z1444 96),Z5065,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,Z5930,Z2295,Z2295⟩,⟨Z3228,Z6962,Z3228,Z3228⟩⟩,⟨⟨(R Z723 u74 74),Z4353,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1636 32),Z5227,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,Z7161,Z3433,Z3433⟩⟩,⟨⟨Z1010,Z4683,Z1010,Z1010⟩,⟨(R u117 Z1917 117),Z5441,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2786 u114 114),Z6426,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3668,Z7410,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R (R Z7427 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z1017,Z4695,Z1017,Z1017⟩,⟨Z1934,Z5476,Z1934,Z1934⟩,⟨Z2807,(R (R Z6458 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z300,Z3861,(R (R Z7665 u21 21) u85 85),Z300⟩,⟨(R u32 Z1221 32),Z4901,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2146,Z5724,Z2146,Z2146⟩,⟨Z3054,Z6742,Z3054,Z3054⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4109,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z5070,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2311,Z5956,Z2311,Z2311⟩,⟨Z3236,(R (R Z6976 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨Z738,Z4363,Z738,Z738⟩,⟨(R u96 Z1645 96),Z5253,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),(R Z6206 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3441,Z7170,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z181,Z3724,(R (R Z7506 u21 21) u85 85),Z181⟩,⟨Z1040,Z4731,Z1040,Z1040⟩,⟨Z1992,Z5504,Z1992,Z1992⟩,⟨Z2852,(R (R Z6492 u21 21) u85 85),Z2852,Z2852⟩⟩,⟨⟨Z342,Z3879,(R (R Z7682 u21 21) u85 85),Z342⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4932,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2204,Z5793,Z2204,Z2204⟩,⟨Z3101,Z6809,Z3101,Z3101⟩⟩,⟨⟨(R Z617 u74 74),Z4175,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1520 32),Z5107,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2339,Z6026,Z2339,Z2339⟩,⟨Z3317,Z7020,Z3317,Z3317⟩⟩,⟨⟨Z774,Z4457,Z774,Z774⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5287,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2480 112),Z6258,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3491,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3771,Z7551,(R u65 Z227 65)⟩,⟨(R Z1144 u85 85),Z4759,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2024,Z5565,Z2024,Z2024⟩,⟨Z2965,Z6622,Z2965,Z2965⟩⟩,⟨⟨Z379,Z4027,Z7786,Z379⟩,⟨(R Z1382 u25 25),Z4985,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2232,Z5827,Z2232,Z2232⟩,⟨(R u117 Z3145 117),Z6852,(R u117 Z3145 117),(R u117 Z3145 117)⟩⟩,⟨⟨Z652,Z4235,Z652,Z652⟩,⟨(R u96 Z1559 96),Z5157,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),Z6080,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,(R (R Z7095 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4551,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u100 (R u98 Z1848 98) 100),Z5318,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R u100 Z2673 100),Z6314,(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3531,(R (R Z7308 u21 21) u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z283,Z3830,Z7613,Z283⟩,⟨(R Z1195 u85 85),Z4810,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2071 112),Z5679,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,Z6680,Z3006,Z3006⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4065,Z7821,(R (R Z484 u2 2) u9 9)⟩,⟨Z1411,Z5051,Z1411,Z1411⟩,⟨(R Z2266 u36 36),Z5866,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3193,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z680,Z4303,Z680,Z680⟩,⟨(R u96 Z1602 96),Z5192,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),Z6136,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3413,Z7143,Z3413,Z3413⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4643,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1893,Z5411,Z1893,Z1893⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6355 u21 21) u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3620,Z7371,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3688,(R (R Z7431 u21 21) u85 85),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1022,Z4703,Z1022,Z1022⟩,⟨(R Z1950 u34 34),Z5480,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6466 u21 21) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z310,Z3866,(R (R Z7669 u21 21) u85 85),Z310⟩,⟨(R u96 Z1236 96),Z4906,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2164 98),Z5731,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3066,(R (R (R Z6752 u21 21) u74 74) u85 85),Z3066,Z3066⟩⟩,⟨⟨Z567,Z4117,Z567,Z567⟩,⟨Z1466,Z5077,Z1466,Z1466⟩,⟨Z2315,Z5966,Z2315,Z2315⟩,⟨Z3260,(R (R Z6980 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z742,Z4389,Z742,Z742⟩,⟨(R u96 Z1649 96),Z5260,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2465 48),(R Z6214 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3451,(R Z7180 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3739,(R (R Z7510 u21 21) u85 85),(R u100 Z186 100)⟩,⟨Z1114,Z4737,Z1114,Z1114⟩,⟨Z1999,Z5526,Z1999,Z1999⟩,⟨Z2866,Z6572,Z2866,Z2866⟩⟩,⟨⟨(R Z351 u67 67),Z3883,(R (R Z7686 u21 21) u85 85),(R Z351 u67 67)⟩,⟨(R Z1329 u25 25),Z4938,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2212,Z5809,Z2212,Z2212⟩,⟨Z3108,Z6814,Z3108,Z3108⟩⟩,⟨⟨Z626,Z4185,Z626,Z626⟩,⟨(R u32 Z1531 32),Z5127,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2344,(R Z6034 u74 74),Z2344,Z2344⟩,⟨Z3321,(R Z7051 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4483,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1756 98),Z5297,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2484 112),Z6272,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3500,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3794,(R (R Z7572 u21 21) u85 85),(R Z244 u85 85)⟩,⟨Z1148,Z4767,Z1148,Z1148⟩,⟨Z2030,Z5584,Z2030,Z2030⟩,⟨Z2984,Z6636,Z2984,Z2984⟩⟩,⟨⟨Z400,Z4039,Z7792,Z400⟩,⟨(R u89 Z1390 89),Z5001,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2237,Z5832,Z2237,Z2237⟩,⟨(R Z3154 u121 121),Z6861,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z660,Z4243,Z660,Z660⟩,⟨(R u32 Z1573 32),Z5164,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),Z6094,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3357,(R (R Z7111 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z923,Z4609,Z923,Z923⟩,⟨(R u100 Z1854 100),Z5328,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u117 (R u113 Z2712 113) 117),Z6324,(R u117 (R u113 Z2712 113) 117),(R u117 (R u113 Z2712 113) 117)⟩,⟨Z3542,(R (R Z7334 u21 21) u85 85),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z288,Z3843,(R (R Z7653 u21 21) u85 85),Z288⟩,⟨Z1199,Z4821,Z1199,Z1199⟩,⟨Z2083,Z5692,Z2083,Z2083⟩,⟨(R (R Z3021 u51 51) u57 57),Z6694,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z522,Z4073,Z7826,Z522⟩,⟨(R u32 Z1420 32),Z5057,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),Z5870,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3206,Z6933,Z3206,Z3206⟩⟩,⟨⟨Z697,Z4315,Z697,Z697⟩,⟨(R u96 Z1606 96),Z5204,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),Z6150,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3420,Z7152,Z3420,Z3420⟩⟩,⟨⟨Z989,Z4663,Z989,Z989⟩,⟨Z1899,Z5416,Z1899,Z1899⟩,⟨(R u117 Z2768 117),Z6394,(R u117 Z2768 117),(R u117 Z2768 117)⟩,⟨Z3647,Z7389,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3703,Z7454,Z141⟩,⟨Z1027,Z4713,Z1027,Z1027⟩,⟨(R u98 Z1962 98),Z5492,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2823,(R (R Z6474 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨(R Z323 u3 3),Z3870,(R (R Z7673 u21 21) u85 85),(R Z323 u3 3)⟩,⟨(R u96 Z1244 96),Z4915,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2170 98),Z5744,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3075,Z6773,Z3075,Z3075⟩⟩,⟨⟨Z580,Z4131,Z580,Z580⟩,⟨(R Z1489 u25 25),Z5094,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2327,Z5994,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7004,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z747,Z4403,Z747,Z747⟩,⟨(R u96 Z1653 96),Z5265,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),(R Z6222 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3456,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3760,Z7539,(R u1 Z195 1)⟩,⟨Z1121,Z4747,Z1121,Z1121⟩,⟨Z2013,Z5540,Z2013,Z2013⟩,⟨Z2888,Z6586,Z2888,Z2888⟩⟩,⟨⟨Z356,Z3973,Z7771,Z356⟩,⟨(R u89 Z1338 89),Z4957,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2223,Z5813,Z2223,Z2223⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6822 u21 21) u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z633,Z4197,Z633,Z633⟩,⟨(R u32 Z1535 32),Z5140,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2348,Z6046,Z2348,Z2348⟩,⟨Z3325,Z7066,Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4503,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z5303,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨Z2628,Z6282,Z2628,Z2628⟩,⟨Z3506,(R Z7264 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z263,Z3810,(R (R Z7576 u21 21) u85 85),Z263⟩,⟨Z1173,Z4775,Z1173,Z1173⟩,⟨(R u48 Z2044 48),Z5603,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2993 u114 114) u121 121),Z6656,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z405,Z4049,Z7799,Z405⟩,⟨(R u89 Z1398 89),Z5030,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2241,Z5837,Z2241,Z2241⟩,⟨Z3166,Z6867,Z3166,Z3166⟩⟩,⟨⟨(R Z667 u73 73),Z4255,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1577 32),Z5177,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),(R Z6104 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3382,(R (R Z7115 u21 21) u85 85),Z3382,Z3382⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4619,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z5357,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨(R u117 (R u113 Z2724 113) 117),Z6336,(R u117 (R u113 Z2724 113) 117),(R u117 (R u113 Z2724 113) 117)⟩,⟨Z3589,(R (R Z7338 u21 21) u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z292,Z3852,(R (R Z7657 u21 21) u85 85),Z292⟩,⟨(R u32 Z1206 32),Z4868,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5697,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3032,Z6708,Z3032,Z3032⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4091,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5061,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 (R u100 Z2285 100) 112),Z5883,(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3211,(R (R Z6947 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z719 u74 74),Z4337,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1629 32),Z5217,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),Z6162,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3427,Z7157,Z3427,Z3427⟩⟩,⟨⟨Z1005,Z4673,Z1005,Z1005⟩,⟨(R u117 Z1907 117),Z5436,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2775,(R (R Z6403 u21 21) u85 85),Z2775,Z2775⟩,⟨Z3663,(R (R Z7399 u21 21) u85 85),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z3710,Z7492,(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨Z1036,Z4721,Z1036,Z1036⟩,⟨Z1974,Z5499,Z1974,Z1974⟩,⟨Z2833,(R (R Z6482 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨Z335,Z3875,(R (R Z7678 u21 21) u85 85),Z335⟩,⟨(R u89 Z1281 89),Z4922,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2189,Z5749,Z2189,Z2189⟩,⟨Z3086,(R (R Z6794 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨Z600,Z4155,Z600,Z600⟩,⟨(R u89 Z1505 89),Z5101,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2333,Z6008,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7013,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z765,Z4411,Z765,Z765⟩,⟨(R u96 Z1657 96),Z5280,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2476 112),(R Z6232 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3465,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3764,Z7544,(R u1 Z207 1)⟩,⟨Z1139,Z4753,Z1139,Z1139⟩,⟨Z2018,Z5561,Z2018,Z2018⟩,⟨Z2946,Z6602,Z2946,Z2946⟩⟩,⟨⟨Z372,Z3991,Z7775,Z372⟩,⟨(R Z1359 u74 74),Z4965,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2228,Z5819,Z2228,Z2228⟩,⟨(R u117 Z3133 117),(R (R Z6826 u21 21) u85 85),(R u117 Z3133 117),(R u117 Z3133 117)⟩⟩,⟨⟨(R Z640 u9 9),Z4219,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1549 96),Z5144,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),Z6066,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,Z7088,Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5307,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),Z6290,(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3514,(R Z7269 u74 74),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z276,Z3823,Z7605,Z276⟩,⟨Z1184,Z4801,Z1184,Z1184⟩,⟨(R u112 Z2064 112),Z5638,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2997 u114 114) u121 121),Z6666,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z478,Z4057,Z7804,Z478⟩,⟨(R u89 Z1402 89),Z5044,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u48 Z2249 48),Z5859,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3180,Z6892,Z3180,Z3180⟩⟩,⟨⟨Z676,Z4289,Z676,Z676⟩,⟨(R u32 Z1582 32),Z5185,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3395,Z7139,Z3395,Z3395⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4635,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1871,Z5372,Z1871,Z1871⟩,⟨Z2749,Z6348,Z2749,Z2749⟩,⟨Z3616,(R (R Z7342 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z296,Z3857,(R (R Z7661 u21 21) u85 85),Z296⟩,⟨(R u32 Z1215 32),Z4878,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5707,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z6719 u21 21) u85 85),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z548,Z4101,Z548,Z548⟩,⟨(R u96 Z1445 96),Z5066,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2305,Z5934,Z2305,Z2305⟩,⟨Z3229,Z6964,Z3229,Z3229⟩⟩,⟨⟨Z724,Z4355,Z724,Z724⟩,⟨(R u32 Z1638 32),Z5229,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,Z7162,Z3434,Z3434⟩⟩,⟨⟨Z1011,Z4685,Z1011,Z1011⟩,⟨(R Z1919 u97 97),Z5453,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2787,Z6434,Z2787,Z2787⟩,⟨Z3670,(R (R Z7411 u21 21) u85 85),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34387 ok34387)
