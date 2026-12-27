import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s40491 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 3309867) (lf 9002956954059747770404) (lf 17314136068)) (node (lf 31338833158153) (lf 954873083104755784) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 9372080998813587701818) (lf 44535120453641) (lf 44535120453641)) (node (lf 761945) (lf 7748380183268449107976) (lf 761945) (lf 761945))) (node (node (lf 5167751173) (lf 3244397) (lf 1098993765584617522) (lf 5167751173)) (node (lf 11879702701) (lf 9371765723749927010320) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 882794047180668942) (lf 14027448519) (lf 14027448519)) (node (lf 1639378441600868428) (lf 738668412401909774) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 30238650343447) (lf 878296495538143256) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416524441) (lf 9297996768450533867548) (lf 12416524441) (lf 12416524441)) (node (lf 16443416787) (lf 1098968479837356068) (lf 16443416787) (lf 16443416787)) (node (lf 66528440148023) (lf 7231871356900223533078) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915343) (lf 783720904101576748) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 7896125292435443646508) (lf 516153) (lf 516153)) (node (lf 104575551798932480008470554) (lf 1157554860163170378) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3326211) (lf 1098962979258777626) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1351813) (lf 3408193) (lf 91267652796454) (lf 1351813)) (node (lf 12416524425) (lf 1117005968225271886) (lf 12416524425) (lf 12416524425)) (node (lf 13490495625) (lf 9372081013107238862932) (lf 13490495625) (lf 13490495625)) (node (lf 1777873) (lf 9002893888271801679880) (lf 1777873) (lf 1777873))) (node (node (lf 43433863667727) (lf 3375481) (lf 8707773037675025088580) (lf 43433863667727)) (node (lf 31339638579237) (lf 6862963498122637312024) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465225) (lf 88520752775190) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007367613317292) (lf 78073513263118) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870386419859607) (lf 774708756574732316) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12752224443) (lf 6862945487022662680606) (lf 12752224443) (lf 12752224443)) (node (lf 103367511432038939215151126) (lf 1157559255793827878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727731871803) (lf 7453367393773962166294) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8191210140627843104918) (lf 837765199141748782) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515681) (lf 9372026947921477763116) (lf 1515681) (lf 1515681)) (node (lf 1810525) (lf 141303619698804) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 7748542322750639390746) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133315338247) (lf 3162443) (lf 9002920926362240368678) (lf 40133315338247)) (node (lf 130304007577765) (lf 1135026963804553306) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058123378647646346) (lf 725157614459142152) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007269) (lf 1062924287038291976) (lf 2007269) (lf 2007269))) (node (node (lf 927837190414786698) (lf 3441021) (lf 9002920943954426413126) (lf 927837190414786698)) (node (lf 34638307680295) (lf 6346391615862070296604) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948553) (lf 747686059164614682) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161132188794928) (lf 909805197973864462) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 50029859676187) (lf 756694358199435294) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 7600896314765679738910) (lf 12685107381) (lf 12685107381)) (node (lf 5973401685) (lf 17247944754) (lf 5973401685) (lf 5973401685)) (node (lf 139104664527069) (lf 945838393039405078) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 24741763391493) (lf 954862087988478004) (lf 24741763391493) (lf 24741763391493)) (node (lf 11953868503918762827780) (lf 8043618185729653817398) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16980353237) (lf 5682272789415183171592) (lf 16980353237) (lf 16980353237)) (node (lf 3195163) (lf 7231871364596804927524) (lf 3195163) (lf 3195163)))) (node (node (node (lf 756688309946753156) (lf 3539285) (lf 1062957271447273522) (lf 756688309946753156)) (node (lf 11879702671) (lf 9371648630159615164432) (lf 11879702671) (lf 11879702671)) (node (lf 8707854109071898132676) (lf 1157540562082611208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16174882985) (lf 693632411296284686) (lf 16174882985) (lf 16174882985))) (node (node (lf 12147990681) (lf 783715955024183312) (lf 1062960570653573194) (lf 12147990681)) (node (lf 3825655849) (lf 9297933718055750565916) (lf 3825655849) (lf 3825655849)) (node (lf 48933972369477) (lf 1157559254988521498) (lf 48933972369477) (lf 48933972369477)) (node (lf 134706483601589) (lf 7305604289999667413014) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 981871590655615114) (lf 1144003926154002462) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228309023) (lf 9372026940224896368670) (lf 4228309023) (lf 4228309023)) (node (lf 14564368537) (lf 141300398506052) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 738675009203240986) (lf 1056895) (lf 1056895))) (node (node (lf 30239321546759) (lf 1135007172595253302) (lf 30239321546759) (lf 30239321546759)) (node (lf 5839069255) (lf 8043699252721969889338) (lf 5839069255) (lf 5839069255)) (node (lf 8523603999) (lf 7748326140072920563720) (lf 8523603999) (lf 8523603999)) (node (lf 3178789) (lf 7453367401470543560740) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597579) (lf 3522863) (lf 1062939679932645412) (lf 1597579)) (node (lf 101716168335525) (lf 1135017068199903304) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101460473106039078920) (lf 9298113888429124780108) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1056857) (lf 747672313121783816) (lf 1056857) (lf 1056857))) (node (node (lf 1207006484530069508) (lf 3375473) (lf 129750291808306) (lf 1207006484530069508)) (node (lf 11879686313) (lf 8043618164838932889616) (lf 11879686313) (lf 11879686313)) (node (lf 13893198023) (lf 909815644944941070) (lf 13893198023) (lf 13893198023)) (node (lf 139104127639757) (lf 7453232281387094294542) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447049751) (lf 819744752580083736) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124059) (lf 8043699236229295472668) (lf 4094124059) (lf 4094124059)) (node (lf 134705007206597) (lf 90170759004196) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 8707610882799672016918) (lf 7986667575) (lf 7986667575))) (node (node (lf 86441664369572614550798358) (lf 900814494413422636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 466993) (lf 9298077842039919706156) (lf 466993) (lf 466993)) (node (lf 121510733439131) (lf 111061479931978) (lf 121510733439131) (lf 121510733439131)) (node (lf 3482023) (lf 7453367395972985421850) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 8707745999584586399782) (lf 1543577607)) (node (lf 19998818348) (lf 981901277938794580) (lf 19998818348) (lf 19998818348)) (node (lf 50033081294923) (lf 9372081014206750490710) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 7748524298456525225992) (lf 1712289) (lf 1712289))) (node (node (lf 9961593105864873598982) (lf 3473785) (lf 8707809066472044118084) (lf 9961593105864873598982)) (node (lf 64325524299813) (lf 7896026202248525037592) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965261) (lf 909809593067249686) (lf 7583965261) (lf 7583965261)) (node (lf 15772278959) (lf 8707745986390446866446) (lf 15772278959) (lf 15772278959))) (node (node (lf 10330573028833030774806) (lf 837759151358033948) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12752216218) (lf 7600833264370896437278) (lf 12752216218) (lf 12752216218)) (node (lf 119311441649815) (lf 141298385240102) (lf 119311441649815) (lf 119311441649815)) (node (lf 1702428837122097210) (lf 882787998256103446) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 270367) (lf 954858789453594670) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 8043618181331607306286) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 8658042998) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 909811795312066586) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133852274697) (lf 3342667) (lf 9002956955159259398182) (lf 40133852274697)) (node (lf 129754184655012) (lf 1144046259834699888) (lf 129754184655012) (lf 129754184655012)) (node (lf 5167996997) (lf 725164211529007112) (lf 5167996997) (lf 5167996997)) (node (lf 15906676933) (lf 5682272792713718054926) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140973577) (lf 3359103) (lf 9002956972751445442630) (lf 1140973577)) (node (lf 65424633159703) (lf 7379409283991684235292) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033618231379) (lf 141297579343898) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974449) (lf 945833994992893966) (lf 1974449) (lf 1974449))) (node (node (lf 1270064574955225115) (lf 810737553727979550) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685058221) (lf 9150422816960100646942) (lf 12685058221) (lf 12685058221)) (node (lf 5973385289) (lf 891820489163980868) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609204256988) (lf 1062931983619686422) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1315079681179164676) (lf 1116991674574110772) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 117111747322053) (lf 9298077847537477845046) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353181) (lf 7231799291609604079624) (lf 16980353181) (lf 16980353181)) (node (lf 3375389) (lf 8707610890496253411364) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900812294652559497) (lf 3391835) (lf 909835981346619442) (lf 900812294652559497)) (node (lf 855780697969049742) (lf 7895918111459421437968) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062970472097464516) (lf 141296371941384) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131956697792680) (lf 7748326143371455447054) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 14295670937) (lf 900809545336029200) (lf 111058862653514) (lf 14295670937)) (node (lf 3825639449) (lf 8043564128240474112028) (lf 3825639449) (lf 3825639449)) (node (lf 64327672045637) (lf 747687700647411745) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664330421) (lf 9002704744784033169430) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286173) (lf 810740302842593320) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 8043618178033072422952) (lf 8523341855) (lf 8523341855)) (node (lf 9150562459341049888920) (lf 1157540566243360838) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105599) (lf 7305658335394219212826) (lf 2105599) (lf 2105599))) (node (node (lf 3154436103) (lf 918836589504331834) (lf 3154436103) (lf 3154436103)) (node (lf 5302181895) (lf 9298086856935755857978) (lf 5302181895) (lf 5302181895)) (node (lf 17114587355) (lf 6125057697579801018376) (lf 17114587355) (lf 17114587355)) (node (lf 3326245) (lf 882795695105933348) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 2483101701) (lf 3309875) (lf 90168141725732) (lf 2483101701)) (node (lf 11879653543) (lf 963882481382768716) (lf 11879653543) (lf 11879653543)) (node (lf 110514274869385) (lf 9372026965513663807564) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827033) (lf 945830694041829384) (lf 1827033) (lf 1827033))) (node (node (lf 25839664226311) (lf 3482023) (lf 8188248114) (lf 25839664226311)) (node (lf 16174686377) (lf 9372062961325334003728) (lf 16174686377) (lf 16174686377)) (node (lf 13893197967) (lf 1157559254183215118) (lf 13893197967) (lf 13893197967)) (node (lf 132507057627309) (lf 747675611388231694) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256777044239291965446) (lf 918823944382414872) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341787) (lf 9298113862040845713436) (lf 4228341787) (lf 4228341787)) (node (lf 9003002018649834406084) (lf 1157532867514368038) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872528070710259286072) (lf 882787994900512790) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 105014032031895) (lf 963864889196724268) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564849) (lf 9371873825534146887724) (lf 1564849) (lf 1564849)) (node (lf 122610245001371) (lf 115459526410322) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 882790197279359002) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 7453376409769309945894) (lf 2617368583)) (node (lf 3288703013) (lf 981902377450422358) (lf 3288703013) (lf 3288703013)) (node (lf 120410416455883) (lf 9372081016405773746266) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876163) (lf 891787501197901832) (lf 1876163) (lf 1876163))) (node (node (lf 96217938927759) (lf 3219847) (lf 9003074065242245660740) (lf 96217938927759)) (node (lf 16443187381) (lf 7896044216647034552344) (lf 16443187381) (lf 16443187381)) (node (lf 7583965201) (lf 1157554856673509398) (lf 7583965201) (lf 7583965201)) (node (lf 131957100495022) (lf 7453376396575170412558) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 12416393367) (lf 927831143905607708) (lf 12416393367) (lf 12416393367)) (node (lf 4094124061) (lf 8043564129339985739806) (lf 4094124061) (lf 4094124061)) (node (lf 122609976533143) (lf 108862456250418) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727732084797) (lf 8707754997987748134934) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319071) (lf 1116988376039227438) (lf 1319071) (lf 1319071)) (node (lf 1663171) (lf 9372080992216517935150) (lf 1663171) (lf 1663171)) (node (lf 8389369933) (lf 6124958618387998687240) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 945840592331096090) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605864921497911300) (lf 3162451) (lf 1062940779444273190) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 1144052854756982908) (lf 1433647) (lf 1433647)) (node (lf 6241755205) (lf 1157516372826439688) (lf 6241755205) (lf 6241755205)) (node (lf 15369543845) (lf 7231799294908138962958) (lf 15369543845) (lf 15369543845))) (node (node (lf 82209907429036952849072136) (lf 3473791) (lf 1062958371630317638) (lf 82209907429036952849072136)) (node (lf 855785096552431766) (lf 8855148809891132719132) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 185823505596499) (lf 1157533966220705818) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727597867093) (lf 1062927585573175310) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102815008792731) (lf 918823944785068062) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091053) (lf 7896125284738862252062) (lf 16980091053) (lf 16980091053)) (node (lf 5973286937) (lf 1157540566109143108) (lf 5973286937) (lf 5973286937)) (node (lf 9445872510601273245884) (lf 6125057707475405668378) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 125906229502117) (lf 918834390481076278) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 9150566945342316298294) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087631) (lf 9002686722688942260232) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 882795691481907236) (lf 3490077) (lf 3490077)))) (node (node (node (lf 111061010333835) (lf 3375457) (lf 108859570569266) (lf 111061010333835)) (node (lf 3288719377) (lf 6862963493724590800912) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 1157507577135939598) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941739) (lf 6125057700878335901710) (lf 1941739) (lf 1941739))) (node (node (lf 14295670917) (lf 963859940119330832) (lf 115456909164626) (lf 14295670917)) (node (lf 8120639513) (lf 9371765730346996776988) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530437) (lf 882795697723179044) (lf 119311307530437) (lf 119311307530437)) (node (lf 9150688575524852891828) (lf 738672805616582678) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12684861595) (lf 918826693899681832) (lf 12684861595) (lf 12684861595)) (node (lf 17114325179) (lf 9371765739143089799212) (lf 17114325179) (lf 17114325179)) (node (lf 51133398212635) (lf 1157559257941311558) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 9002758790178584969242) (lf 3162371) (lf 3162371))) (node (node (lf 819750800968704162) (lf 981886984287633466) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 963883583378350274) (lf 8855419042361449857082) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967038111) (lf 7453223270889304653832) (lf 14967038111) (lf 14967038111)) (node (lf 3424553) (lf 891802894092255268) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 4630814725) (lf 3359031) (lf 945847186716246054) (lf 4630814725)) (node (lf 11879653541) (lf 1135019267223158860) (lf 11879653541) (lf 11879653541)) (node (lf 119310502125705) (lf 9372062995410194464846) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810649) (lf 74774978379784) (lf 1810649) (lf 1810649))) (node (node (lf 43433863553039) (lf 3277173) (lf 9002902928456405270596) (lf 43433863553039)) (node (lf 168228903354419) (lf 8043483061248158040088) (lf 168228903354419) (lf 168228903354419)) (node (lf 14966972559) (lf 141296774627342) (lf 14966972559) (lf 14966972559)) (node (lf 9298240007368016167084) (lf 909805195020877838) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782210711) (lf 981874339165716504) (lf 118209782210711) (lf 118209782210711)) (node (lf 67623924949019) (lf 9371927859933582409756) (lf 67623924949019) (lf 67623924949019)) (node (lf 47834326425623) (lf 1157536166049300518) (lf 47834326425623) (lf 47834326425623)) (node (lf 16711884985) (lf 1062931982679687190) (lf 16711884985) (lf 16711884985))) (node (node (lf 122608365592731) (lf 1135001675037114412) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548465) (lf 9298122878036193493036) (lf 1548465) (lf 1548465)) (node (lf 999920078253867162) (lf 1157559260491448428) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 8707755000186771390490) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3408201) (lf 891803993603883046) (lf 4765048839)) (node (lf 7315234853) (lf 1144031964036055126) (lf 7315234853) (lf 7315234853)) (node (lf 120410416439435) (lf 88521021857818) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925283) (lf 909801899707416584) (lf 1925283) (lf 1925283))) (node (node (lf 113811198697611) (lf 3342715) (lf 1098986069406154820) (lf 113811198697611)) (node (lf 1098981675520925860) (lf 9372026936926361485336) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448465) (lf 82472030093334) (lf 14027448465) (lf 14027448465)) (node (lf 1657395039200706640) (lf 891790799732785166) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 14563877001) (lf 1080953531236483100) (lf 14563877001) (lf 14563877001)) (node (lf 8389107765) (lf 8043591150937750011934) (lf 8389107765) (lf 8389107765)) (node (lf 972895731106496662) (lf 141301337702450) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852675792889672658419772) (lf 9002920917566147346454) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1351843) (lf 837768497676632116) (lf 1351843) (lf 1351843)) (node (lf 42336097181701) (lf 8043618184630142189620) (lf 42336097181701) (lf 42336097181701)) (node (lf 14832853197) (lf 7453124191697502322696) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 1098962979393536026) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001391241) (lf 3342675) (lf 91267653353510) (lf 92919001391241)) (node (lf 4228243471) (lf 6420169578360718196752) (lf 4228243471) (lf 4228243471)) (node (lf 121509793849541) (lf 891801246032773128) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175112393) (lf 675618017350172686) (lf 16175112393) (lf 16175112393))) (node (node (lf 936845490254913678) (lf 734172510832263184) (lf 8707809069770579001418) (lf 936845490254913678)) (node (lf 855785096552431766) (lf 6862945485923151052828) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1089988771796639938) (lf 1157540563290570778) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1675407239156768852) (lf 6051225692985136201750) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 120409073885339) (lf 963859941058854942) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341807) (lf 8855419026968287068190) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 1157559257807093828) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002893577273406) (lf 7453223280784909303834) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 8412526040113556504708) (lf 963870386754863158) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 9372062982216054931510) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523604055) (lf 6125012661583527231496) (lf 8523604055) (lf 8523604055)) (node (lf 3440927) (lf 1062939679261081636) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5167620113) (lf 3490145) (lf 1098989367538040882) (lf 5167620113)) (node (lf 7583703085) (lf 9297933711458680799248) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588720590862) (lf 1157515273717448718) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930637) (lf 7453223274187839537166) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 116560313385092) (lf 1144003925214478352) (lf 116560313385092) (lf 116560313385092)) (node (lf 16711622839) (lf 7822257242551085383708) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 1157536165915082788) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511255) (lf 8707601875600417259542) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1302559) (lf 1080956280485314600) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 8043618180232095678508) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694859) (lf 141300532691014) (lf 67626072694859) (lf 67626072694859)) (node (lf 3252619) (lf 891797393312727066) (lf 3252619) (lf 3252619))) (node (node (lf 1384489) (lf 1135009371618508858) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9298239979323086733370) (lf 1646665) (lf 1646665)) (node (lf 9371950412022486253726) (lf 747672308289945608) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162411) (lf 9002920925262728740900) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 1138821) (lf 3326251) (lf 945846089620799524) (lf 1138821)) (node (lf 10920724719606218145800) (lf 963880282359513160) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 48933166964745) (lf 9372026963314640552008) (lf 48933166964745) (lf 48933166964745)) (node (lf 761937) (lf 8707610875103090622472) (lf 761937) (lf 761937))) (node (node (lf 5167751197) (lf 3309933) (lf 115456640434226) (lf 5167751197)) (node (lf 11879702697) (lf 7527109330774125920272) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 1157532865903755278) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441600868396) (lf 747675606824828942) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 47830836387863) (lf 783715955561054232) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622825) (lf 9371783744745506291740) (lf 16711622825) (lf 16711622825)) (node (lf 134704738771141) (lf 1157559255659610148) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800663) (lf 7305658333195195957270) (lf 8523800663) (lf 8523800663))) (node (node (lf 52231030431771) (lf 810742501865848876) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 8043699245025388494892) (lf 516145) (lf 516145)) (node (lf 104576584825608357357961242) (lf 1157559258209747018) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 84670314594330) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3440961) (lf 7305793449980110340134) (lf 1613957)) (node (lf 6789194545579406164104) (lf 1135020366734786638) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14564270217) (lf 9372026971011221946454) (lf 14564270217) (lf 14564270217)) (node (lf 2105561) (lf 882780301674709000) (lf 2105561) (lf 2105561))) (node (node (lf 9961448981879765196806) (lf 3408249) (lf 9002920942854914785348) (lf 9961448981879765196806)) (node (lf 33538661834789) (lf 7527046284777389129752) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965263) (lf 882794047717539862) (lf 7583965263) (lf 7583965263)) (node (lf 17114734799) (lf 7305793436785970806798) (lf 17114734799) (lf 17114734799))) (node (node (lf 117659959279767) (lf 783715955829489692) (lf 117659959279767) (lf 117659959279767)) (node (lf 104466222637210) (lf 8043537107742221467678) (lf 104466222637210) (lf 104466222637210)) (node (lf 103367511432038939215052822) (lf 91270270599206) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827243499579) (lf 7748515298953851863062) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8191210140627843104910) (lf 900815593925050414) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105529) (lf 9298276000423524368428) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 134151224115316) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 8707773014585280905242) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134925950983) (lf 3244363) (lf 909818392113397798) (lf 40134925950983)) (node (lf 130304812884133) (lf 1144034163059310682) (lf 130304812884133) (lf 130304812884133)) (node (lf 8634058124478159274122) (lf 1157503178686709768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1876165) (lf 1098953083788886024) (lf 1876165) (lf 1876165))) (node (node (lf 927837191354318991) (lf 3473789) (lf 909835984299442246) (lf 927837191354318991)) (node (lf 30239992635415) (lf 6420178592157042720796) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027399313) (lf 1157516374034399258) (lf 14027399313) (lf 14027399313)) (node (lf 1974509) (lf 909805198242299918) (lf 1974509) (lf 1974509))) (node (node (lf 50031738724379) (lf 774708756708950046) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 7822257243650597011486) (lf 12685107373) (lf 12685107373)) (node (lf 5973401673) (lf 8187691041) (lf 5973401673) (lf 5973401673)) (node (lf 139104664527037) (lf 945838393307840534) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 29139809902597) (lf 963869287243235380) (lf 29139809902597) (lf 29139809902597)) (node (lf 1459208065542299652) (lf 9297996782744185028662) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832803997) (lf 6051207670890045292552) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 7305658340891777351716) (lf 3244315) (lf 3244315)))) (node (node (node (lf 900803498022609028) (lf 3359063) (lf 1098986069003108402) (lf 900803498022609028)) (node (lf 12819226791) (lf 6346391609265000529936) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769924) (lf 1157554855733985288) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16711753897) (lf 7231817309306648477710) (lf 16711753897) (lf 16711753897))) (node (node (lf 14295474329) (lf 810737552788455440) (lf 1062960570922008650) (lf 14295474329)) (node (lf 3825655833) (lf 9371720694350722990108) (lf 3825655833) (lf 3825655833)) (node (lf 51132995625029) (lf 88521021767706) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 7453178242589612261398) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 981886983952629915) (lf 774711505823563816) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341879) (lf 9372062969021915398174) (lf 8523341879) (lf 8523341879)) (node (lf 16711885001) (lf 909835981346619425) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 738675009471676442) (lf 1056893) (lf 1056893))) (node (node (lf 3691323431) (lf 1144014371850010678) (lf 3691323431) (lf 3691323431)) (node (lf 4899528711) (lf 9150503897146556252218) (lf 4899528711) (lf 4899528711)) (node (lf 105785658223678075989245982) (lf 8707556831907562078216) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227941) (lf 7748515306650433257508) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 106663500660868) (lf 3162419) (lf 1062939680201080868) (lf 106663500660868)) (node (lf 92919941079177) (lf 1144024267454660680) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 8855419052257054507084) (lf 114912455614661) (lf 114912455614661)) (node (lf 1056849) (lf 882780298319118344) (lf 1056849) (lf 1056849))) (node (node (lf 1207006484530167812) (lf 3408241) (lf 129750560243762) (lf 1207006484530167812)) (node (lf 11879686289) (lf 9297996761853464100880) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 1062938032275816462) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 7748380186566983991310) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10256632915856673923078) (lf 837759151089598488) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8254890043) (lf 9298077833243826683932) (lf 8254890043) (lf 8254890043)) (node (lf 14832804037) (lf 141298251022372) (lf 14832804037) (lf 14832804037)) (node (lf 66528440393785) (lf 9002758787979561713686) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86441664369572614550798350) (lf 918828892922937388) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 9371864818334892130348) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 121510733373595) (lf 141300801159242) (lf 121510733373595) (lf 121510733373595)) (node (lf 3514795) (lf 7748515301152875118618) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 9002893904764476096550) (lf 2617319431)) (node (lf 19998916652) (lf 1117009266760155220) (lf 19998916652) (lf 19998916652)) (node (lf 181424653697099) (lf 9298239996915272777818) (lf 181424653697099) (lf 181424653697099)) (node (lf 9445732885817342951584) (lf 8707754990291166740488) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 87420906365067) (lf 3506553) (lf 9002956971651933814852) (lf 87420906365067)) (node (lf 11363716799950966136882) (lf 9371765728147973521432) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436448785) (lf 909815645481811990) (lf 5436448785) (lf 5436448785)) (node (lf 17114456239) (lf 9002893891570336563214) (lf 17114456239) (lf 17114456239))) (node (node (lf 84628054252200188107210760) (lf 878304192388087836) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 7895981169550786134046) (lf 1548349) (lf 1548349)) (node (lf 122609976631495) (lf 107762944606258) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936633724986) (lf 882787998524538902) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 270365) (lf 963865988708352046) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 9297996778346138517550) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820749) (lf 17247977590) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 8707809043382299934746) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 945847189132427302) (lf 40134926016521)) (node (lf 129754989985965) (lf 1135043456478969976) (lf 129754989985965) (lf 129754989985965)) (node (lf 6241755211) (lf 1157509775756574728) (lf 6241755211) (lf 6241755211)) (node (lf 15906676901) (lf 6051207674188580175886) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288473615) (lf 3383707) (lf 945864781318471750) (lf 3288473615)) (node (lf 93696104730989123407757334) (lf 7526983236581629083676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1522266157846528083) (lf 882794047985975322) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16443662547) (lf 945833995261329422) (lf 16443662547) (lf 16443662547))) (node (node (lf 1270064576834273307) (lf 819744752982736926) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058205) (lf 9297996769550045495326) (lf 12685058205) (lf 12685058205)) (node (lf 8120901717) (lf 1157533969039278148) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609204256956) (lf 1098960780370280470) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1315079681447600132) (lf 1135006073083625524) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117111478853765) (lf 9371864823832450269238) (lf 117111478853765) (lf 117111478853765)) (node (lf 9298154428528259072156) (lf 7305586267904576503816) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3391773) (lf 9002758795676143108132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10403045515) (lf 3539291) (lf 945864778902454322) (lf 10403045515)) (node (lf 1450033) (lf 8043492064049366286352) (lf 1450033) (lf 1450033)) (node (lf 1062970472298815684) (lf 88519813840904) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 136354744303784) (lf 8707556835206096961550) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 12147990661) (lf 918823943845543952) (lf 9003074072938827055186) (lf 12147990661)) (node (lf 8120639541) (lf 8043591149838238384156) (lf 8120639541) (lf 8120639541)) (node (lf 12544200349672429731908) (lf 747687708901818404) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9298276040563618513108) (lf 693636813906198550) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 4093878299) (lf 819747502097350696) (lf 4093878299) (lf 4093878299)) (node (lf 12819325111) (lf 9372026945722454507560) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 1062958370958917665) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 7453232287984164061210) (lf 2105597) (lf 2105597))) (node (node (lf 3691307015) (lf 927843788759089210) (lf 3691307015) (lf 3691307015)) (node (lf 5839052807) (lf 8043735281518988918842) (lf 5839052807) (lf 5839052807)) (node (lf 14967070879) (lf 738665109035188232) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 7453376408669798318116) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 4630585349) (lf 3326259) (lf 882796790993535014) (lf 4630585349)) (node (lf 101716168335497) (lf 981896879892283468) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027399367) (lf 9298276018015710412876) (lf 14027399367) (lf 14027399367)) (node (lf 1827025) (lf 1062924286098292744) (lf 1827025) (lf 1827025))) (node (node (lf 43431850270727) (lf 3506545) (lf 7453376426261984362564) (lf 43431850270727)) (node (lf 16174686353) (lf 9372080975723843518480) (lf 16174686353) (lf 16174686353)) (node (lf 14966972615) (lf 88520216461326) (lf 14966972615) (lf 14966972615)) (node (lf 130307497500845) (lf 747675611656667150) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985504407) (lf 927831143637172248) (lf 100615985504407) (lf 100615985504407)) (node (lf 8254906427) (lf 8855419025868775440412) (lf 8254906427) (lf 8254906427)) (node (lf 1761367) (lf 891803996489564198) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125068344) (lf 891795194289471510) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 122606218076311) (lf 981879287706239020) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564833) (lf 7896161321232462676012) (lf 1564833) (lf 1564833)) (node (lf 120410684874907) (lf 141301337997394) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 882790197547794458) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 7748524314949199642662) (lf 4764852231)) (node (lf 401453) (lf 1080981569252753494) (lf 401453) (lf 401453)) (node (lf 113813212455051) (lf 9372063014101892137072) (lf 113813212455051) (lf 113813212455051)) (node (lf 1876131) (lf 7748542312855034740744) (lf 1876131) (lf 1876131))) (node (node (lf 113810124972175) (lf 3244411) (lf 1062957272118689860) (lf 113810124972175)) (node (lf 12685058213) (lf 8043618169236979400728) (lf 12685058213) (lf 12685058213)) (node (lf 14027448525) (lf 1098966829831716886) (lf 14027448525) (lf 14027448525)) (node (lf 139654084542638) (lf 7748524301755060109326) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 119307280507017) (lf 954852741669879836) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107771) (lf 6715425577628246376478) (lf 8389107771) (lf 8389107771)) (node (lf 999917878962176198) (lf 108860308766770) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 68727329366109) (lf 891795197510860822) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319069) (lf 1135002774548742190) (lf 1319069) (lf 1319069)) (node (lf 1728707) (lf 6863008549512073887796) (lf 1728707) (lf 1728707)) (node (lf 6241755165) (lf 639585917232857096) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 9003074042152501477402) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869319544422404) (lf 3227987) (lf 1062940779712708646) (lf 79791760605869319544422404)) (node (lf 3288719375) (lf 1144052856904466556) (lf 3288719375) (lf 3288719375)) (node (lf 7315497029) (lf 88519813251080) (lf 7315497029) (lf 7315497029)) (node (lf 974919) (lf 7305586271203111387150) (lf 974919) (lf 974919))) (node (node (lf 114908697059465) (lf 3506559) (lf 1062958371898753094) (lf 114908697059465)) (node (lf 104465954168998) (lf 9150296715071022415900) (lf 104465954168998) (lf 104465954168998)) (node (lf 120410953392339) (lf 909815645750247450) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867061) (lf 1098956382323769358) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407194837147) (lf 927831144039825438) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091037) (lf 8043699237328807100446) (lf 16980091037) (lf 16980091037)) (node (lf 8120901657) (lf 1062957275004371012) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 738675004639838234) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113757855906) (lf 927841589735833654) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 9298140897932261146678) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523604059) (lf 675614718815289352) (lf 8523604059) (lf 8523604059)) (node (lf 3522845) (lf 891802890870865956) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1946296325) (lf 3408225) (lf 108859839004722) (lf 1946296325)) (node (lf 7583703087) (lf 7527046280379342618640) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534031) (lf 725164211931660302) (lf 52232104534031) (lf 52232104534031)) (node (lf 15906726091) (lf 738668407570071566) (lf 15906726091) (lf 15906726091))) (node (node (lf 98966516727940) (lf 981874338628845584) (lf 1099008059638710380) (lf 98966516727940)) (node (lf 12416639157) (lf 7379535384781250838556) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771155) (lf 1157532867380150308) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298262528114529304756) (lf 7231862349700968775702) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14832345243) (lf 927833893154439208) (lf 14832345243) (lf 14832345243)) (node (lf 12819292335) (lf 7527109346167288709164) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978075) (lf 108859570569249) (lf 67626206978075) (lf 67626206978075)) (node (lf 3187075) (lf 747682208457998362) (lf 3187075) (lf 3187075))) (node (node (lf 95668787273890) (lf 981891933633462330) (lf 95668787273890) (lf 95668787273890)) (node (lf 113263121064130) (lf 9150566947541339553850) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114587343) (lf 7748371176069194350600) (lf 17114587343) (lf 17114587343)) (node (lf 3457321) (lf 891802894360690724) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1122437) (lf 3359035) (lf 1062940778772709414) (lf 1122437)) (node (lf 12416524453) (lf 1144026466477916236) (lf 12416524453) (lf 12416524453)) (node (lf 13490512009) (lf 9372081009808703979598) (lf 13490512009) (lf 13490512009)) (node (lf 1810641) (lf 7305793433487435923464) (lf 1810641) (lf 1810641))) (node (node (lf 25840603750407) (lf 3309941) (lf 891820486278299716) (lf 25840603750407)) (node (lf 168229171789875) (lf 6641539518842936737816) (lf 168229171789875) (lf 168229171789875)) (node (lf 8191291231262545068174) (lf 725164212468531222) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855504637150434525356) (lf 945833992576712718) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100066162573463) (lf 1116982327987077144) (lf 100066162573463) (lf 100066162573463)) (node (lf 8254873627) (lf 9372026939125384740892) (lf 8254873627) (lf 8254873627)) (node (lf 65426781003799) (lf 1157540564095877158) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410180837560) (lf 1098960780235522070) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 122606218043535) (lf 1144008874291871788) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548449) (lf 9371909854331165917228) (lf 1548449) (lf 1548449)) (node (lf 999920078253801626) (lf 141303082827884) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244301) (lf 9002902905366661087258) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3424585) (lf 891803993872318502) (lf 1122313)) (node (lf 892973) (lf 1144031966183538774) (lf 892973) (lf 892973)) (node (lf 8634058124478226456770) (lf 141303082745889) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990819) (lf 945830696726446088) (lf 1990819) (lf 1990819))) (node (node (lf 113811198828687) (lf 3375485) (lf 107760327770180) (lf 113811198828687)) (node (lf 1499191) (lf 9372062965723380514840) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 141297311465494) (lf 14027432137) (lf 14027432137)) (node (lf 1657395039200706608) (lf 7748542316153569624078) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 7969822190145161576584) (lf 1116982328255512604) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 8043600158137004769310) (lf 4094009373) (lf 4094009373)) (node (lf 999917878962077846) (lf 141303082745906) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 114852675792889672658288700) (lf 909809596020375574) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368227) (lf 900818892459933748) (lf 1368227) (lf 1368227)) (node (lf 46734143692805) (lf 9372026952319524274228) (lf 46734143692805) (lf 46734143692805)) (node (lf 16980353243) (lf 9002650693891923230728) (lf 16980353243) (lf 16980353243)) (node (lf 3473689) (lf 1098962979661971482) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187435657) (lf 3391829) (lf 891820483057057842) (lf 110511187435657)) (node (lf 11142112670088899641358) (lf 6862891436130552741904) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130305886871749) (lf 1157533965012746248) (lf 130305886871749) (lf 130305886871749)) (node (lf 15369576617) (lf 675618017618608142) (lf 15369576617) (lf 15369576617))) (node (node (lf 7674638256168252850312) (lf 734173610343907344) (lf 945866980341727306) (lf 7674638256168252850312)) (node (lf 104465886920854) (lf 8043537106642709839900) (lf 104465886920854) (lf 104465886920854)) (node (lf 1089990970819895490) (lf 1062938033081122842) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1675405039931916340) (lf 6125012669280108625942) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 120407194820747) (lf 981874339568369694) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228341791) (lf 9150566932148176764958) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 107760058925089) (lf 14564384921) (lf 14564384921)) (node (lf 14093889002893308837950) (lf 7748371185964799000602) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1368103) (lf 981884785264377910) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9372080996614564446262) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 7231817306008113594376) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 90167872733220) (lf 3473695) (lf 3473695)))) (node (node (node (lf 5167751185) (lf 3514795) (lf 111058593857586) (lf 5167751185)) (node (lf 3288670225) (lf 9371720687753653223440) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 747686058359308302) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 7748371179367729233934) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 116560313417860) (lf 734173610880778264) (lf 116560313417860) (lf 116560313417860)) (node (lf 12416622761) (lf 8043618171436002656284) (lf 12416622761) (lf 12416622761)) (node (lf 14832804051) (lf 1157540563961659428) (lf 14832804051) (lf 14832804051)) (node (lf 69827109511223) (lf 738672810179985430) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 17044242358287) (lf 1116985077504344104) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 8855274919476792344620) (lf 17114325167) (lf 17114325167)) (node (lf 50033349713947) (lf 108862456676422) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 909811792090644506) (lf 3260675) (lf 3260675))) (node (node (lf 26940786663461) (lf 1144016570873266234) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453701) (lf 9372026955618059157562) (lf 44535120453701) (lf 44535120453701)) (node (lf 778333) (lf 7231871349203642138632) (lf 778333) (lf 778333)) (node (lf 3195179) (lf 909817292601770020) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 1335429) (lf 3359023) (lf 945846089889234980) (lf 1335429)) (node (lf 10920724719606218129416) (lf 981894680869027912) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12101460473106039095364) (lf 9372062992111659581512) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 761889) (lf 9002758780282980319240) (lf 761889) (lf 761889))) (node (node (lf 1206988891270283268) (lf 3342701) (lf 115456908869682) (lf 1206988891270283268)) (node (lf 11879702673) (lf 7600896307069098344464) (lf 11879702673) (lf 11879702673)) (node (lf 14027448463) (lf 891801246435426318) (lf 14027448463) (lf 14027448463)) (node (lf 1639371844329504812) (lf 7231871352502177021966) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 47832447000599) (lf 878297595049787416) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 8043681221830785957916) (lf 16711622809) (lf 16711622809)) (node (lf 14564368581) (lf 90170758971428) (lf 14564368581) (lf 14564368581)) (node (lf 8523800631) (lf 7453232285785140805654) (lf 8523800631) (lf 8523800631))) (node (node (lf 86440483642843358226989070) (lf 819749701120606252) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 499769) (lf 8855355984270085161004) (lf 499769) (lf 499769)) (node (lf 104576584825608357357895706) (lf 111061479899210) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3416479) (lf 84670583029786) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 7453367402570055188518) (lf 13221798021)) (node (lf 3959808045) (lf 1144027565989544014) (lf 3959808045) (lf 3959808045)) (node (lf 7969930299079227113608) (lf 9298276023513268551766) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1777825) (lf 882780301943144456) (lf 1777825) (lf 1777825))) (node (node (lf 9961593097067841052678) (lf 3424633) (lf 909834884787814468) (lf 9961593097067841052678)) (node (lf 64324987412517) (lf 6715425574329711493144) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465169) (lf 882787998994300950) (lf 5436465169) (lf 5436465169)) (node (lf 17114734767) (lf 7453367389375915655182) (lf 17114734767) (lf 17114734767))) (node (node (lf 1253401) (lf 810737553593761820) (lf 1253401) (lf 1253401)) (node (lf 104466222637210) (lf 6862963501421172195358) (lf 104466222637210) (lf 104466222637210)) (node (lf 119311441748167) (lf 141298385207334) (lf 119311441748167) (lf 119311441748167)) (node (lf 1702429936701104218) (lf 8707745990788493377558) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 8191210140627843072142) (lf 918829992434565166) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1450145) (lf 9372062976718496792620) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 141303619731572) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 9002920919765170602010) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13745036271621) (lf 3260747) (lf 909818392381833254) (lf 13745036271621)) (node (lf 103365905588388) (lf 1135039058432458864) (lf 103365905588388) (lf 103365905588388)) (node (lf 1679437) (lf 725162012505718792) (lf 1679437) (lf 1679437)) (node (lf 1876133) (lf 1098953084057321480) (lf 1876133) (lf 1876133))) (node (node (lf 927837191354310794) (lf 3506557) (lf 909835984567877702) (lf 927837191354310794)) (node (lf 65424633258023) (lf 6715326497336932417564) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948497) (lf 88521021210650) (lf 16174948497) (lf 16174948497)) (node (lf 16175177905) (lf 8707809036785230168078) (lf 16175177905) (lf 16175177905))) (node (node (lf 50031738740763) (lf 878296495940796446) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 8043618172535514284062) (lf 12685107357) (lf 12685107357)) (node (lf 8120901719) (lf 10805526578) (lf 8120901719) (lf 8120901719)) (node (lf 139104664395965) (lf 9003074039953478221846) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10773132750418941878276) (lf 981883685752750132) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1459212463588810756) (lf 9371783759039157452854) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16980353229) (lf 6124994647185017716744) (lf 16980353229) (lf 16980353229)) (node (lf 3277083) (lf 7453232293481722200100) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900812294115631236) (lf 3424599) (lf 107760058925106) (lf 900812294115631236)) (node (lf 11745419407) (lf 6715326490739862650896) (lf 11745419407) (lf 11745419407)) (node (lf 1062963875027697860) (lf 1157559253780561928) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136355549839560) (lf 7305604285601620901902) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 12147957893) (lf 819744752043212816) (lf 1098989367672602698) (lf 12147957893)) (node (lf 8120639543) (lf 6862972507520915324956) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 88521021800474) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 7748326147769501958166) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 981886983818403978) (lf 783718705078321192) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228243487) (lf 9372080983420424912926) (lf 4228243487) (lf 4228243487)) (node (lf 14564270233) (lf 1157536168196784198) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 747682203894595610) (lf 1056889) (lf 1056889))) (node (node (lf 2751782919) (lf 1144021519950659638) (lf 2751782919) (lf 2751782919)) (node (lf 5839118407) (lf 9298077849736501100602) (lf 5839118407) (lf 5839118407)) (node (lf 14967070935) (lf 693629117324804104) (lf 14967070935) (lf 14967070935)) (node (lf 3260709) (lf 8707745998485074772004) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1089541) (lf 3227955) (lf 1098968476951674916) (lf 1089541)) (node (lf 11342766245) (lf 927853684363739212) (lf 11342766245) (lf 11342766245)) (node (lf 119310502125765) (lf 9298140910026889052236) (lf 119310502125765) (lf 119310502125765)) (node (lf 106390194915959185433296928) (lf 891787497708077064) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1171471) (lf 3441009) (lf 134148338384946) (lf 1171471)) (node (lf 16174686381) (lf 9371783738148436525072) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 1157554856136638478) (lf 14966972619) (lf 14966972619)) (node (lf 139104396091597) (lf 8707610878401625505806) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10256777031044749778950) (lf 878304192119652376) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 67624059232283) (lf 8043708243428550230044) (lf 67624059232283) (lf 67624059232283)) (node (lf 16443482325) (lf 91270270042150) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515480) (lf 747680009434742806) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 86441664369572614550765582) (lf 927836092177694764) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 8855364991469339918380) (lf 1564861) (lf 1564861)) (node (lf 122610245066955) (lf 1157554860700041298) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 8707745992987516633114) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 882796794349125670) (lf 4764803079)) (node (lf 19998916654) (lf 1135023665269669972) (lf 19998916654) (lf 19998916654)) (node (lf 181425459003467) (lf 9372026973210245202010) (lf 181425459003467) (lf 181425459003467)) (node (lf 1925349) (lf 9002902895471056437256) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387275) (lf 3539321) (lf 945863681806843972) (lf 96216999387275)) (node (lf 11363716799950966136868) (lf 7527109335172172431384) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965257) (lf 945844442500841494) (lf 7583965257) (lf 7583965257)) (node (lf 139654084772046) (lf 882783600209592334) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 10330573028833030774792) (lf 900809546141335580) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124085) (lf 8043555122140730982430) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631447) (lf 141300398063666) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072701) (lf 7453376400973216923670) (lf 2072701) (lf 2072701))) (node (node (lf 270361) (lf 981880387217866798) (lf 270361) (lf 270361)) (node (lf 1614019) (lf 9371783754641110941742) (lf 1614019) (lf 1614019)) (node (lf 8389369941) (lf 5534662808028219293704) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 9002956948562189631514) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 945847189400862758) (lf 40134926082057)) (node (lf 129754989961380) (lf 1144050655733727352) (lf 129754989961380) (lf 129754989961380)) (node (lf 7315497035) (lf 738678858701897736) (lf 7315497035) (lf 7315497035)) (node (lf 16443547845) (lf 6124994650483552600078) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435957263) (lf 3408255) (lf 945864781586907206) (lf 5435957263)) (node (lf 101717107859607) (lf 7600770212876601507868) (lf 101717107859607) (lf 101717107859607)) (node (lf 185823237144659) (lf 1157532866709061658) (lf 185823237144659) (lf 185823237144659)) (node (lf 16376553682) (lf 9003074035555431710734) (lf 16376553682) (lf 16376553682))) (node (node (lf 1270064576834289691) (lf 837759151492251678) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091061) (lf 9371783745845017919518) (lf 16980091061) (lf 16980091061)) (node (lf 5973385241) (lf 1157536168062566468) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609204125884) (lf 1098960780638715926) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 99517413531813) (lf 837769597188259894) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 9371900852629469298742) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826911) (lf 7453160220494521352200) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 747687706016137252) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624270987) (lf 3318163) (lf 1062958370958917682) (lf 13624270987)) (node (lf 3288719405) (lf 6346436645261274316816) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 141296371974152) (lf 1695823) (lf 1695823)) (node (lf 136355549610152) (lf 693632415859687438) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 14295474309) (lf 927831143100301328) (lf 1062964968968519762) (lf 14295474309)) (node (lf 3825541145) (lf 7896026204447548293148) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262711230546) (lf 1157516374705487908) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298276040563618513076) (lf 693636814174634006) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6241361947) (lf 837761900606865448) (lf 6241361947) (lf 6241361947)) (node (lf 12819325103) (lf 9372080988917983051816) (lf 12819325103) (lf 12819325103)) (node (lf 51133398278171) (lf 1062958374515998790) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105593) (lf 7748380193164053757978) (lf 2105593) (lf 2105593))) (node (node (lf 10846928735012546469894) (lf 954865386523361338) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12027664488512367419398) (lf 8043744288718243676218) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14967038159) (lf 7231862342004387381256) (lf 14967038159) (lf 14967038159)) (node (lf 3260711) (lf 8707755005684329529380) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 303109) (lf 3391797) (lf 891803990382493734) (lf 303109)) (node (lf 12416524455) (lf 1080976071694614604) (lf 12416524455) (lf 12416524455)) (node (lf 114912455614601) (lf 9372081008709192351820) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105567) (lf 1098953083654127624) (lf 2105567) (lf 2105567))) (node (node (lf 25840603766799) (lf 3539313) (lf 7748524331441874059332) (lf 25840603766799)) (node (lf 32439284441139) (lf 5829873772398985314328) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439662223) (lf 141296774594574) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127393965) (lf 882783596854001678) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171548823) (lf 954852741401444376) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840795) (lf 9150566931048665137180) (lf 3959840795) (lf 3959840795)) (node (lf 52232641470535) (lf 891803994342080550) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114393) (lf 909809593067388950) (lf 16712114393) (lf 16712114393))) (node (node (lf 105014032031887) (lf 1080958479508570156) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105535) (lf 8043744281021662281772) (lf 2105535) (lf 2105535)) (node (lf 999920078253867210) (lf 115459526443090) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 7453376403172240179226) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 8707755006783841157158) (lf 2617434119)) (node (lf 4094009381) (lf 1117010366271782998) (lf 4094009381) (lf 4094009381)) (node (lf 120410282221707) (lf 9372081028500401651824) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990891) (lf 9002920909869565952008) (lf 1990891) (lf 1990891))) (node (node (lf 113811198713999) (lf 3277179) (lf 1062957272387125316) (lf 113811198713999)) (node (lf 16443220149) (lf 9297996766251510611992) (lf 16443220149) (lf 16443220149)) (node (lf 14027448521) (lf 1157559254720086038) (lf 14027448521) (lf 14027448521)) (node (lf 139653681889454) (lf 9002902898769591320590) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 119309428007063) (lf 963859940924637212) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074925) (lf 6862999530218191224862) (lf 4094074925) (lf 4094074925)) (node (lf 8191327264458147414166) (lf 111061479538738) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 891795197779296278) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319065) (lf 1144009973803499566) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 7896026217641687826484) (lf 1613893) (lf 1613893)) (node (lf 8389369885) (lf 7231763262812585050120) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 1062934182374506522) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92918464454789) (lf 3277139) (lf 1098969576463302694) (lf 92918464454789)) (node (lf 4228243495) (lf 6862873421732043227152) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 882794046778015752) (lf 114912724082885) (lf 114912724082885)) (node (lf 974887) (lf 7453160223793056235534) (lf 974887) (lf 974887))) (node (node (lf 792721505079378056) (lf 3539327) (lf 1098987168917782598) (lf 792721505079378056)) (node (lf 104465954168982) (lf 9297870667660967264284) (lf 104465954168982) (lf 104465954168982)) (node (lf 133605361377491) (lf 1157536165243994138) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 1098956382592204814) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102814874558603) (lf 954852741804097566) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564735) (lf 8043708244528061857822) (lf 1564735) (lf 1564735)) (node (lf 14564384981) (lf 1157554859760517188) (lf 14564384981) (lf 14564384981)) (node (lf 69827243728991) (lf 7231862351899992031258) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 8412490009117514285188) (lf 927848737836482614) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 9371927874227233570870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087583) (lf 675614719083724808) (lf 6376087583) (lf 6376087583)) (node (lf 3359007) (lf 909817289648783396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 3020038149) (lf 3440993) (lf 945866977925742642) (lf 3020038149)) (node (lf 3288703017) (lf 7600833256674315042832) (lf 3288703017) (lf 3288703017)) (node (lf 12322848423588720623686) (lf 693632416597884942) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1925323) (lf 7231862345302922264590) (lf 1925323) (lf 1925323))) (node (node (lf 116558702772356) (lf 1116982327450206224) (lf 129750560325740) (lf 116558702772356)) (node (lf 12416639145) (lf 7527109337371195686940) (lf 12416639145) (lf 12416639145)) (node (lf 14564368595) (lf 891802896977936420) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040562678857908) (lf 7453223278585886048278) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14832607389) (lf 963862690173468712) (lf 14832607389) (lf 14832607389)) (node (lf 12819292319) (lf 7822257251347178405932) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195859) (lf 108862456643654) (lf 67626341195859) (lf 67626341195859)) (node (lf 3195139) (lf 747682208726433818) (lf 3195139) (lf 3195139))) (node (node (lf 100066833784994) (lf 1080966176089964602) (lf 100066833784994) (lf 100066833784994)) (node (lf 117661167575234) (lf 9298140900131284402234) (lf 117661167575234) (lf 117661167575234)) (node (lf 14966972575) (lf 738665113598590984) (lf 14966972575) (lf 14966972575)) (node (lf 3506473) (lf 7748542328248197529636) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 11074084997) (lf 3350935) (lf 1098969576328544294) (lf 11074084997)) (node (lf 11342749833) (lf 963883580894396494) (lf 11342749833) (lf 11342749833)) (node (lf 14027399365) (lf 9298122900026426048596) (lf 14027399365) (lf 14027399365)) (node (lf 2105565) (lf 7453367386077380771848) (lf 2105565) (lf 2105565))) (node (node (lf 43432789794823) (lf 3342709) (lf 891820486546735172) (lf 43432789794823)) (node (lf 168229171806259) (lf 6862900447727854010392) (lf 168229171806259) (lf 168229171806259)) (node (lf 1712209) (lf 738678859641421846) (lf 1712209) (lf 1712209)) (node (lf 9298240007368015970476) (lf 1062927584633176078) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117658348617879) (lf 1144003925751349272) (lf 117658348617879) (lf 117658348617879)) (node (lf 94905178124558541550665754) (lf 9372062967922403770396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65427317907527) (lf 1157554857747251238) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827377979483) (lf 82471291338774) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7010483411371519295630) (lf 810743601377476654) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105533) (lf 9298140892434703007788) (lf 2105533) (lf 2105533)) (node (lf 990912328639266970) (lf 129753177604204) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 891797396534116378) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13745036271623) (lf 3457353) (lf 7748542329347709157414) (lf 13745036271623)) (node (lf 7315234853) (lf 1080983768276009050) (lf 7315234853) (lf 7315234853)) (node (lf 8043708269824413548682) (lf 141303619682337) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1089999767986520226) (lf 9003074032256896827400) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 783713206245908618) (lf 3391869) (lf 7748542346939895201862) (lf 783713206245908618)) (node (lf 31339772796967) (lf 9372080980121890029592) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948557) (lf 88520753365014) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161132188794928) (lf 8707773007988211138574) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1269787) (lf 1134996726765027356) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 7379535385880762466334) (lf 8389107757) (lf 8389107757)) (node (lf 999917328870719638) (lf 141303619682354) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672121417788) (lf 909809596288811030) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351717) (lf 918833290969448500) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 9372062981116543303732) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832853149) (lf 639585921796259848) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 84670583586842) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261177481) (lf 3424597) (lf 909834881834975282) (lf 110512261177481)) (node (lf 97318524477583) (lf 7600761199080276983824) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629963) (lf 1157536164036034568) (lf 130306960629963) (lf 130306960629963)) (node (lf 16712081609) (lf 6051225688587089690638) (lf 16712081609) (lf 16712081609))) (node (node (lf 936845490254913672) (lf 756694357259911184) (lf 945866980610162762) (lf 936845490254913672)) (node (lf 1515577) (lf 6862963500321660567580) (lf 1515577) (lf 1515577)) (node (lf 1089990970954113218) (lf 1157554856941944858) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1675407238955171892) (lf 693636809342795798) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 120409073901723) (lf 1116982328389730334) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 9298140884738121613342) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 141300398473284) (lf 14564368585) (lf 14564368585)) (node (lf 140754602934462) (lf 8707601877799440515098) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 30239724216359) (lf 1080963977066709046) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 8043681238323460374586) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604047) (lf 7305604282303086018568) (lf 8523604047) (lf 8523604047)) (node (lf 3490079) (lf 90168141168676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 3020136453) (lf 3539297) (lf 111058862293042) (lf 3020136453)) (node (lf 7583703081) (lf 6862999522521609830416) (lf 7583703081) (lf 7583703081)) (node (lf 14027448523) (lf 1157516373229092878) (lf 14027448523) (lf 14027448523)) (node (lf 62129722466349) (lf 8707601871202370748430) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1237015) (lf 756694357796782104) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 8855274910680699322396) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 1062939682818326564) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147479) (lf 738672810448420886) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636696870935) (lf 1134999476013858856) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325151) (lf 9150422824656682041388) (lf 17114325151) (lf 17114325151)) (node (lf 67626072694811) (lf 141300532723782) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293443) (lf 945840589646479386) (lf 3293443) (lf 3293443))) (node (node (lf 31338833174565) (lf 918844286085726280) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 9298276008120105762874) (lf 48933166964805) (lf 48933166964805)) (node (lf 778329) (lf 7305658325498614562824) (lf 778329) (lf 778329)) (node (lf 3244331) (lf 909817292870205476) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 1335435) (lf 3457327) (lf 9003074047650059616292) (lf 1335435)) (node (lf 97318121824421) (lf 1117002669690388552) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039095304) (lf 9372081006510169096264) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 729169) (lf 747672312853348360) (lf 729169) (lf 729169))) (node (node (lf 1207006483456327684) (lf 3285391) (lf 1099008059235991602) (lf 1207006483456327684)) (node (lf 16174686383) (lf 7822257235954015617040) (lf 16174686383) (lf 16174686383)) (node (lf 122609439695047) (lf 1157533965415399438) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441399271468) (lf 7305658328797149446158) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 30238650327047) (lf 810737553325326360) (lf 30238650327047) (lf 30238650327047)) (node (lf 1531963) (lf 7822338307344378200092) (lf 1531963) (lf 1531963)) (node (lf 16443449557) (lf 141298250989604) (lf 16443449557) (lf 16443449557)) (node (lf 69826975031351) (lf 7748380190965030502422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664234464075638292494) (lf 837764099630121004) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499761) (lf 9150503889449974857772) (lf 499761) (lf 499761)) (node (lf 121510733439179) (lf 141300801126474) (lf 121510733439179) (lf 121510733439179)) (node (lf 3449251) (lf 7305793443383040573466) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 7748515307749944885286) (lf 1006706695)) (node (lf 163831125229612) (lf 963886879429279828) (lf 163831125229612) (lf 163831125229612)) (node (lf 1663051) (lf 9372062999808240975958) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 7453376393276635529224) (lf 2105553) (lf 2105553))) (node (node (lf 9961593105863934074886) (lf 3449251) (lf 909834885056249924) (lf 9961593105863934074886)) (node (lf 64325255864357) (lf 7896017195049270280216) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 891801246972297238) (lf 5436448841) (lf 5436448841)) (node (lf 16174932143) (lf 7748515294555805351950) (lf 16174932143) (lf 16174932143))) (node (node (lf 10330573015638421454856) (lf 819744752848519196) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12617998490) (lf 7527046288075924013086) (lf 12617998490) (lf 12617998490)) (node (lf 119311441748119) (lf 91270270631974) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702429936701104186) (lf 9002893895968383074326) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1318945) (lf 927837191689322542) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 9372080991117006307372) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 8188248097) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 909811795043631130) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541666230281) (lf 3293515) (lf 8707809049979369701414) (lf 22541666230281)) (node (lf 1062952877965025444) (lf 1144046257687216240) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928551710789) (lf 1157507576733286408) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443613413) (lf 74774978936840) (lf 16443613413) (lf 16443613413))) (node (node (lf 1187857) (lf 3539325) (lf 8707809067571555745862) (lf 1187857)) (node (lf 65424633258007) (lf 6862900449926877265948) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728595) (lf 84671052791834) (lf 1728595) (lf 1728595)) (node (lf 1974481) (lf 9002956941965119864846) (lf 1974481) (lf 1974481))) (node (node (lf 1270046982769180699) (lf 783715955963707422) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091067) (lf 8855274911780210950174) (lf 16980091067) (lf 16980091067)) (node (lf 5973401625) (lf 17247977522) (lf 5973401625) (lf 5973401625)) (node (lf 139104127525053) (lf 1062931983351250966) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1315075283132653572) (lf 1080962877555081268) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1459212463857246212) (lf 9371846809433940754486) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832738461) (lf 675614714251886600) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 7748380198661611896868) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900812294652502148) (lf 3359067) (lf 107760327360562) (lf 900812294652502148)) (node (lf 12819226767) (lf 6862900443329807499280) (lf 12819226767) (lf 12819226767)) (node (lf 1062970472298815690) (lf 88519813808136) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 136355549839528) (lf 7453178238191565750286) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 14295441541) (lf 837759150552727568) (lf 1098989367941038154) (lf 14295441541)) (node (lf 3825639465) (lf 7600842270470639566876) (lf 3825639465) (lf 3825639465)) (node (lf 64327403610181) (lf 141297579933722) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641074869) (lf 8707556839604143472662) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 981886983952621706) (lf 878297596123529256) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8523341871) (lf 9371765736944066543656) (lf 8523341871) (lf 8523341871)) (node (lf 16711884953) (lf 945864784204152902) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 7231871359099246788634) (lf 1056881) (lf 1056881))) (node (node (lf 3691372583) (lf 900822190994817082) (lf 3691372583) (lf 3691372583)) (node (lf 47834057990151) (lf 8043708259921224646714) (lf 47834057990151) (lf 47834057990151)) (node (lf 14967070927) (lf 693629117593239560) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 882795694837497892) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 73733) (lf 3277107) (lf 1098968477220110372) (lf 73733)) (node (lf 97318121824393) (lf 954875282128011340) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512069) (lf 9298239989218691383372) (lf 13490512069) (lf 13490512069)) (node (lf 1827037) (lf 909801896485994504) (lf 1827037) (lf 1827037))) (node (node (lf 17043571204103) (lf 3457393) (lf 134148606820402) (lf 17043571204103)) (node (lf 11879653521) (lf 9372026932528314974224) (lf 11879653521) (lf 11879653521)) (node (lf 122609439694991) (lf 1098966829294845966) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091565) (lf 9002758783581515202574) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10256777044238889312262) (lf 900809545872900120) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228341811) (lf 8043735265026314502172) (lf 4228341811) (lf 4228341811)) (node (lf 16443416773) (lf 882796797234806822) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955258445950812216) (lf 747680009703178262) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87421577519247) (lf 954857689941966892) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564857) (lf 9298086849239174463532) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 1157559258746617938) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 9002893898167406329882) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 882796794617561126) (lf 1543626759)) (node (lf 1417261) (lf 1144030864524427348) (lf 1417261) (lf 1417261)) (node (lf 181425459019851) (lf 9372063002007264231514) (lf 181425459019851) (lf 181425459019851)) (node (lf 1990885) (lf 891787500929466376) (lf 1990885) (lf 1990885))) (node (node (lf 113809185431691) (lf 3187075) (lf 945863682075279428) (lf 113809185431691)) (node (lf 12416622757) (lf 7822257240352062128152) (lf 12416622757) (lf 12416622757)) (node (lf 5436416017) (lf 1062938032812687382) (lf 5436416017) (lf 5436416017)) (node (lf 139654084772014) (lf 882783600478027790) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 10268893321) (lf 918823944650850332) (lf 10268893321) (lf 10268893321)) (node (lf 4094124077) (lf 6862972508620426952734) (lf 4094124077) (lf 4094124077)) (node (lf 118211661586583) (lf 108856349179937) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084845) (lf 7748524306153106620438) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270353) (lf 1080959579020197934) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 9298077843139431333934) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 6051171642093026263048) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 945840592062660634) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760533807327459983364) (lf 3539279) (lf 9003074048749571244070) (lf 79791760533807327459983364)) (node (lf 1062952877965025444) (lf 1144050657881211000) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436448837) (lf 1157515273314795528) (lf 5436448837) (lf 5436448837)) (node (lf 16443547813) (lf 675618012786769934) (lf 16443547813) (lf 16443547813))) (node (node (lf 3288473609) (lf 3441023) (lf 9003074066341757288518) (lf 3288473609)) (node (lf 105015642742935) (lf 8043492070646436053020) (lf 105015642742935) (lf 105015642742935)) (node (lf 185823505580115) (lf 891801247240732698) (lf 185823505580115) (lf 185823505580115)) (node (lf 2007157) (lf 1062927585304739854) (lf 2007157) (lf 2007157))) (node (node (lf 87421711769739) (lf 878304192522305566) (lf 87421711769739) (lf 87421711769739)) (node (lf 12684992669) (lf 8043681222930297585694) (lf 12684992669) (lf 12684992669)) (node (lf 8120901705) (lf 945863684692525124) (lf 8120901705) (lf 8120901705)) (node (lf 1153060608667254972) (lf 82471560331286) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 95119098552453) (lf 900819991971561526) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 9371909859828724056118) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376087639) (lf 8707538817509052563464) (lf 6376087639) (lf 6376087639)) (node (lf 3473693) (lf 747687706284572708) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624369291) (lf 3342687) (lf 1098987168514752562) (lf 13624369291)) (node (lf 3288719401) (lf 6420241635954756255760) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139599) (lf 725162012908371982) (lf 44535523139599) (lf 44535523139599)) (node (lf 1117024664285675688) (lf 693632416128122894) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14295670941) (lf 954852740864573456) (lf 1098993765987549266) (lf 14295670941)) (node (lf 8120639529) (lf 8043600157037493141532) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230532) (lf 90170758414372) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9298276040563618382004) (lf 6125057705276382412822) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10478164998020239958042) (lf 900812295390167080) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325087) (lf 6862999537914772619308) (lf 12819325087) (lf 12819325087)) (node (lf 67626206978123) (lf 1157554859894734918) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105585) (lf 8707610884998695272474) (lf 2105585) (lf 2105585))) (node (node (lf 100617059377319) (lf 963872585778118714) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 9371909862027747311674) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 7305649318299359805448) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 9002902910864219226148) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 565253) (lf 3424565) (lf 909818389160411174) (lf 565253)) (node (lf 11342766217) (lf 1117004868713644108) (lf 11342766217) (lf 11342766217)) (node (lf 14564270279) (lf 9372026966613175435342) (lf 14564270279) (lf 14564270279)) (node (lf 1826977) (lf 74774709944328) (lf 1826977) (lf 1826977))) (node (node (lf 43432789811215) (lf 3178869) (lf 8707755023276515573828) (lf 43432789811215)) (node (lf 1378133375436881971) (lf 6862891440528599253016) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 13893165199) (lf 88520216494094) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368016167116) (lf 891790796242960398) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782161559) (lf 963859940656201752) (lf 118209782161559) (lf 118209782161559)) (node (lf 8254873651) (lf 9298140883638609985564) (lf 8254873651) (lf 8254873651)) (node (lf 65426781003847) (lf 1157533967026012198) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114361) (lf 945838390623223830) (lf 16712114361) (lf 16712114361))) (node (node (lf 122606218076303) (lf 1116987276527599660) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548473) (lf 8855401020266358947884) (lf 1548473) (lf 1548473)) (node (lf 8191345281055680184474) (lf 141301338030162) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326217) (lf 7748524308352129875994) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 9002902911963730853926) (lf 4764917767)) (node (lf 368677) (lf 1135024764781297750) (lf 368677) (lf 368677)) (node (lf 129206375243915) (lf 9372081032898448162936) (lf 129206375243915) (lf 129206375243915)) (node (lf 1925315) (lf 909801899438981128) (lf 1925315) (lf 1925315))) (node (node (lf 113810124955787) (lf 3309947) (lf 1098986069137719364) (lf 113810124955787)) (node (lf 16443154597) (lf 9371909843336049639448) (lf 16443154597) (lf 16443154597)) (node (lf 16174948559) (lf 88520753332246) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 891790799464349710) (lf 1974385) (lf 1974385))) (node (node (lf 12416393353) (lf 981874339434151964) (lf 12416393353) (lf 12416393353)) (node (lf 4094074909) (lf 7896017198347805163550) (lf 4094074909) (lf 4094074909)) (node (lf 999917878962176150) (lf 115459526115378) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 114852675792889672658419804) (lf 7748542320551616135190) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319057) (lf 819754099167117364) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 9371765743541136310324) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 7305550239107557474312) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 1062934182642941978) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111941) (lf 3293523) (lf 1098969576731738150) (lf 110512261111941)) (node (lf 3154436111) (lf 5829873768000938803216) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323595) (lf 1157532865501102088) (lf 130306155323595) (lf 130306155323595)) (node (lf 581671) (lf 7748308128972945932302) (lf 581671) (lf 581671))) (node (node (lf 936836693155233928) (lf 734170311808974864) (lf 108859839397958) (lf 936836693155233928)) (node (lf 101167352037526) (lf 9371657643955939688476) (lf 101167352037526) (lf 101167352037526)) (node (lf 981902380739748034) (lf 945844442769276954) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727329169461) (lf 78073513820174) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120407060603019) (lf 954870333990141982) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341815) (lf 8043735266125826129950) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 1098986072023400516) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634616894) (lf 7305649328194964455450) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8412526037914533249156) (lf 954863187500105782) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 9372026953419035902006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376054863) (lf 6051225685288554807304) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 945846087204618276) (lf 3408159) (lf 3408159)))) (node (node (node (lf 3020136465) (lf 3473761) (lf 1062960569982206002) (lf 3020136465)) (node (lf 3288702993) (lf 8043555114444149587984) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720623630) (lf 1157509776159227918) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1941613) (lf 7305649321597894688782) (lf 1941613) (lf 1941613))) (node (node (lf 116560313417880) (lf 1134996725959720976) (lf 134148606836852) (lf 116560313417880)) (node (lf 12416639129) (lf 7600896313666168111132) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 1157533966891794468) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523817079) (lf 7748371183765775745046) (lf 8523817079) (lf 8523817079))) (node (node (lf 990895282853224602) (lf 981877088682983464) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325175) (lf 7896044227642150830124) (lf 17114325175) (lf 17114325175)) (node (lf 67626341195803) (lf 108860309160006) (lf 67626341195803) (lf 67626341195803)) (node (lf 3227907) (lf 882790193923768346) (lf 3227907) (lf 3227907))) (node (node (lf 100067236438178) (lf 1116994973108994106) (lf 100067236438178) (lf 100067236438178)) (node (lf 117661570228418) (lf 9371927876426256826426) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587295) (lf 738665113867026440) (lf 17114587295) (lf 17114587295)) (node (lf 3522857) (lf 8707773020082839044132) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 13221568645) (lf 3375425) (lf 91267384360998) (lf 13221568645)) (node (lf 11879653513) (lf 981897979403911246) (lf 11879653513) (lf 11879653513)) (node (lf 14564270277) (lf 9372026969911710318676) (lf 14564270277) (lf 14564270277)) (node (lf 1810593) (lf 7748515291257270468616) (lf 1810593) (lf 1810593))) (node (node (lf 43433863536647) (lf 3252619) (lf 7748542345840383574084) (lf 43433863536647)) (node (lf 1482805) (lf 8043492068447412797464) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 747686058896179222) (lf 5436465229) (lf 5436465229)) (node (lf 9298226494919463764140) (lf 78073244827662) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117659959230615) (lf 756694358065217564) (lf 117659959230615) (lf 117659959230615)) (node (lf 104466222637210) (lf 9372080982320913285148) (lf 104466222637210) (lf 104466222637210)) (node (lf 65426780905495) (lf 1098969579348983846) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979451) (lf 82471559774230) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8191075032088930599054) (lf 819750800632234030) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515697) (lf 9298239971626505338924) (lf 1515697) (lf 1515697)) (node (lf 999919527894007962) (lf 141303082860652) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326221) (lf 891797396802551834) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541129293831) (lf 3490121) (lf 8707773021182350671910) (lf 22541129293831)) (node (lf 7315365933) (lf 1117012565295038554) (lf 7315365933) (lf 7315365933)) (node (lf 8634004080183119200394) (lf 10805583994) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941733) (lf 1062924286769856520) (lf 1941733) (lf 1941733))) (node (node (lf 927828394321764490) (lf 3416479) (lf 8707773038774536716358) (lf 927828394321764490)) (node (lf 31339772796951) (lf 6198817663272125448220) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432081) (lf 738678859909857306) (lf 14027432081) (lf 14027432081)) (node (lf 1657395039200477232) (lf 9002920913168100835342) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 32437673631771) (lf 1144003926019784732) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 7527109338470707314718) (lf 8389107741) (lf 8389107741)) (node (lf 1777753) (lf 10805493810) (lf 1777753) (lf 1777753)) (node (lf 114852675792886373586534460) (lf 8707809041183276679190) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29140078370853) (lf 927840490224205876) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 9372080995515052818484) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832804045) (lf 639585922064695304) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 747687701452734500) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261243017) (lf 3473749) (lf 945863679390810162) (lf 110512261243017)) (node (lf 11879702695) (lf 8043483056850111528976) (lf 11879702695) (lf 11879702695)) (node (lf 130306960629957) (lf 945844441561317384) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712081577) (lf 6125012664882062114830) (lf 16712081577) (lf 16712081577))) (node (node (lf 10537345157) (lf 774708755769425936) (lf 9003074068540780544074) (lf 10537345157)) (node (lf 3825655861) (lf 8043555121041219354652) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 1098966830100152346) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 7231817313704694988822) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 837756402579759242) (lf 1134996726899245086) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228309039) (lf 9371927861033094037534) (lf 4228309039) (lf 4228309039)) (node (lf 16711885013) (lf 107762945048644) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 9002749782979330211866) (lf 2105473) (lf 2105473))) (node (node (lf 3154452519) (lf 1116992774085738550) (lf 3154452519) (lf 3154452519)) (node (lf 43435608825863) (lf 7896125300132025040954) (lf 43435608825863) (lf 43435608825863)) (node (lf 6375989279) (lf 7453178234893030866952) (lf 6375989279) (lf 6375989279)) (node (lf 3522847) (lf 7305793448880598712356) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5167620101) (lf 3178861) (lf 1062964968028782642) (lf 5167620101)) (node (lf 7583703057) (lf 7896026197850478526480) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 88520215904270) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 738668412133474318) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 17044108140551) (lf 774708756306296856) (lf 17044108140551) (lf 17044108140551)) (node (lf 16711622837) (lf 9150422815860589019164) (lf 16711622837) (lf 16711622837)) (node (lf 14295916741) (lf 1157554857613033508) (lf 14295916741) (lf 14295916741)) (node (lf 8121147447) (lf 747680004871340054) (lf 8121147447) (lf 8121147447))) (node (node (lf 52228882915351) (lf 1144006675268616232) (lf 52228882915351) (lf 52228882915351)) (node (lf 9371806279240076607646) (lf 9297996777246626889772) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626072629275) (lf 1157540566511796298) (lf 67626072629275) (lf 67626072629275)) (node (lf 3318163) (lf 1062934181702942746) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 918844288233209928) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 9372062984415078187066) (lf 40136939708425) (lf 40136939708425)) (node (lf 778321) (lf 7453232278088559411208) (lf 778321) (lf 778321)) (node (lf 3260715) (lf 8707809048879858073636) (lf 3260715) (lf 3260715)))))))
set_option maxRecDepth 524288 in
private def p40491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bd412781cd0ccd2f163b4876b17b61dbc5eb88a50cf22f2c20286270c3a2bc6210846a914b10143b4876d17b21dbc5eb876b17b61d7c6318bc517aa22343c388a518762bc45e686d11aff152c3894af18ed21db45ec840518c630ec20d876f17ae2f145ea888d0f0e1fc46b78af10aa62aac02f8b670cae080a61dc2ef05e22d9c02f8aaa95e3101463187690ede2f5c5e28bd5111a1e1c45287b918761db45ec876b17b61d7c38987110da62bc45db812b01d22aaa5eac7690ede2f5c3af86ba978b09f413f8b6700ba2a02578c0fd080a1da43118615083635bc29d851f179d20e620287690ede2f5c3b58bdb07922f2c33c842118c5101631f86710cee1da43b68bd90ede2f5c3b58bdb0ebe188c30e86150d2e2f1420286010c0e15142a5854f0aa62f3c5e68bc715560f2428886cf01c62bc419f873f0a6e22f40978785241e222c540827f0d8110165e2876f0ed619c434b86770ed21db45ec8bdb0ebe188c30e8615242a1b3c36886d3179a2edc28880e901de0ed422d83c915562bc45e381ad0b6a0cfc20287850f9622f40b7873d027a165c5ea857d0afe35fa202c7690ede2f5c256876d17b20bc40d6875f0c4618543db8839114604a4202871101fa147c29b8bcea42b19dc3b4876d17b21dbc5eb876b17b61d7c31383a9074e485457885b5067e484c39f838905de0bc445e8b6715561e1444586c1095a12c45e38a8100be037290ac76f0cee1da43b68bd917ae1d7c90a87131146229445587850f0e1e2c45e888d0f7a486455581ad025a00ec9078a81243709fc25886c0a4331dac3b48bdb0ebe038c0708bcd176e16b490bc3390e7d485617882eb155603845db5213867e16d4389873f1146484645f88bca41f189c1d483a701b94836368854b0b5a1c4c27691a911452f165e2920b8eda1dbc3334d3d8fce20ce4368832978b1dbc3b586710d321da43b68bd917b6278c4f283a3073a0e549049187176e1b4c69e8bc4a4131b2c31e47bf8f1a1efa5e2c321178934f66d283171a79481e8ae88a2a40b08dc67f5203862e44ba900c06b02cd47fe3b7876b0ce21a5a8fec32102cd47ee268885580022154443877aa3f3440442951f7889208dc0648a728f2322bc3c851f58a5e45428f9c06b001547c62bc84cea3df1da42f9862a82af16f40ab8176a3db0d7c16f838a95c30a240e68222867b0cf4199832f15c10cf656e833d160147ae2a2876505ca0d7c380838b0e2247a68d78822a39b12ec8e651b98c2a1da48dc51e7872a18540d1415582aa002a8f2c64307b1478e0ab800aa35718348d584eea3bf1d842d187230c1a477c3ab51e18c1a457c8efd19d10e1205640a82aca3bb0dcc8ee48c98f1e23248af51bf85d61d948df51dd8506476e0f78268a3b3232446588baa37f0cb439191bea3af06cc1a2836b075547560d98176a3a7470c2cb50f9873e0e3c87c51d18c8a075a8e7c281049547361e48424a3970f242df8462a39316dc2dc83d8a38f10c424d51c590420e2a8ddc4b5237618aa8e1c59b09ad47061d683d6a37f1d5c8cfd19f071546f60dc81bb044546ee206849aa373126c33a86aea36f1d843b28abaa36b0c5c14e51b38f1a21f28d8c1ef05a146861b191a0a35f1e1c45251ad8b46173c8d651a38366468a8d6c5410992183427591ab90e646a645f885a90f31e2c43c860ca34f06cc2e18176a34b3fc428c9002a347171c0bb51a185be1c1c1c5915f233f207c8cec8cb11911ec645887b0a337088c0fbc1bb03ed4666802857b1ff9465e45f88148f87227c3e151958c860f5a8c9c54b09dd464628782b8a31f0a241a481cd048946366848d0b0755462e0da916f0c460eaa8c4c8a7102d461e0e6918586920ae28c1c63f0c7906760d8819ca3031f441c5878b104d45ee0a6917b045545fe18a9016a2fb06e4157820903ad45ee3e29179910e1ffa8bbc445085545d62159111a22208aa8b9c22f045545c60da8565027545be0da813aa2db133c8b5c42d22d3210c429516790da22da8b2c89f0f451d6e3b085d90eb5206e465881aa2c70ebc244844287e30ebc1f851618ec217743ad515f8ec21d6a8aec8bf0f95456e3b386bf22b30e2c44788911049455e42988b3913e22ca8aac60d10ce232c43843f780120fda8a9c8cb10c5212e465884aa2a30ebc1fb514f8ff221fe457887ea29319148a4514d8452452e3fc877310fe1a1a8a4c2b703b11ece44387b2a22f445c21751478efe08b23bbc7770001451612b822c900744543e147838f06200a3bfc8010efb00043bf877ca28710bc8a0d11104591f060bd814d01521f043d0c8b10f4144fe2978122a27b00840054843913e210a3fec01903951de63fe81c70ef21f8a3f4c7830fd144ee89187f8a273442442851038002440c0e55137858a145c8975135853644b4267485790da215a899c88710a944c62078664a25f134414e912d90ae21b4408512b804203ea894c2c31975449e162829ca24b202c891c8af0fc14486152829a8f3322bc3cc511f804613fc07d511d8eda1dac28086eaa237221c4075119885a445e0008843222b227c3bb51138032071a885d10b07854446400910f90da211a886c4470859442e4209109915e20b2883c1c9220b0004881c7e1115e1dc2880c89f0ff943fe11d844d170543f629784dc8fd722c43f550fb8a26132a87cc1bb04d1) (ReplayFast.packedGroup 6 0x45c08a80dd03a22d8c5488361028248e613f86c1031246b644487d591961f520adc76d0ed248dc3b78c33102a116c01183b5075a16b43af86270c2a48e491d815b247e18320adc815075a0ed4011845b246e18741d4839d0bfe056c0bb91ac82b71db43b48a4d0c4e18549208c2f02b62d8c2ef8c1923e6126a0adc15b001549063b68769149a189c30a85d10baa30645b1849b016e002a8d6c76d0ed2187430a91ad0b3630ba8d6c4df0eda1da43af861507520e548d685d5184e2d8c0d0811501e948fe25184b118322a4424d80b5247b19c4357523b8b5a1db43b4875f0c46187430a887110e621d43c787850f0e1f543e5885b117a1ee427784eb0e7a1b5c2638bbd0b2a30bc390857d0af213242ba8bff02de33546138b1d02a214d40708b6301fa2aec0c48381025148e63b68769149a0e7419f8333163a2ffc0aa91a2a46f0ed42d6875f0da2152c277885b10ba1e143c388a311821cfc1c28712a3cb0eb451d4c11976e195c6904a3b8c9220e2370c02323c9071632086e10ed61db45b381c50ede1bac31a869714762edc5b84a3b8ede1dac370876d0dd618d434b865b056e30445c546e197161dbc3b587690c46185428086e1075e18c431b8a4914a61a5c33c8d6f1b1a14cc6cd851714751b865b381c50dc219045db52258c4e0ea41d383f300c602bc06c46e18a022d9c0e2801b17161dbc3b5861d07520e7491a81d1246e18bc31a863b0dc21a5c5b89225025e046c079800b029e05da912c6230c2a14dc9128c3aa46f48dc3b6876b056e193c3765237971644a46088b70a46b0e8c1ca82d2a463195c6b75229825e047a912c76f0eda1da49144b67875a2d9a0e2c1c5155548866b78d8d0a2e366a555c6230c4e109490e41c597161dbc3b683a3072a0ebc32086670cca0fe48ff9231038a35749108bc705a62aac68852219aaa304637a87e18ede1dac3b48c11244230d20e2c3a703f219045c5876d0ed61da431383a90fc21bb43759225053e0adc26f80dd246e33fc0e2808300f629823f0c1f9171648d414f82b70fc248de1d3839d049e304490a47e198c6367c67f801303921f843b9880b062e0a6a91ac6cb0c6a1db43b5865b09be48cc6318d8d1b3e004c1e2882d0ee62144267856b0afa15e466e8d8100de1102919c453171548c65c58d3b08a634b2901c579240548be2be9202838b00640e28d3d07892dc669d8d9b07460e545b8522d9aba111c6c3522b8eda1dac07180e10cb548a6913867918661c0461152278eda1dac3b48c370e0230a2912c76d0ed61bb4911c0ef0dd5488633e8ba6a42b1dac3b4862707520e9c1ce80dd049e2a4c907c07b174d44a63b7876b074e0e74122869c98231dbc3b48c109a831dbc3b6866c987735048948d24982319e433f8ba097b31dbc3b686270c4610943324b678a1e2d9a5ebc42107a92f3e69e81c8976f1dbc3b682170ccd1ebe3c687ae97170e9c5db8769102a1dac60a876f18220e741278b8b0cf648125e6c55302592f2e31383a9074e017406e4bc78c8a1dbc3b6820d0ccd2ede32288150eda1dbc1d18395176e34ec3338d9b041a2dc65b88d1c976f0e7440a83a70ed21dbc608876b182a19ec1258b8a96e30b4c555c2c503a12a061e189e59a7a071a446c7cb117e1eda40ac63f23fd1a863c4888e8d3b1a84316869c8deb0e9c1ce82468ddf1dbc3b6866700be1992337c76f0eda199232dc6f50c5e1bba202c63f0cc907463b7876d0ed61da43af8bdb17ae2f6432d8bc7095a153c40a8aab035a0bc40e88b7104f219ec360888d0f0e1ee44f2812c83a31da43b68bd90cb610143b58bdb074e0e7454086d3176e091c3b7876d03a207343374a818ed21db45ec881515560bc45e6876f17ae196c5e3854f095a10143b58bdb0ebe189c30e8d990e2619e44548bcb0f1220f44f28bcf081127963b488151556196c5e3803b0092483c540481593ca1da43b68bd90cb62f1c2a784050ed62f6c3af83a7073a485461d80e9176e0ce417587131146093c3c281bd102930ee4f287690eda2f643b58c3b17b548565e689e50ed21dbc5eb876d17b210143b58bdb16e219ec6cc8c3b8da603a45db4bcd8ede1db432d921493cb1da432d89e5179a008c8ca4bcd8ed61da45ed8bcd0ede2f5c32d8bc7080a189c30e8c3b08d62f2a90ec76f0eda48563208664987719e41db8d5496cf193441cc02307b1196e3b4865b179620e401d862707520e9c06e92151501196e20286270c3a48643b4876d17b2196c5b382ef080a1dac5ed875f0c4e18745e686d10a9616b438988a30f0a216c2778bcf876a11aa32dcc3b080a48746cc84450c4e187432d921910720fe420287690eda1dac31186150dea1bac14f86cb1b36363469d829910161dcc416921f1aaa103c6b785330a2e2f3a90fc0130785487620287690eda2f643b58bdb0c4e18743688bcd24330f242354c3b880a189c30e846b0ed21dac5ed8c3b0eda2f643af83b507922f34368854b0b5a1c4c451878510b613ba90ac769080a0e9c1ce807b04962dc25e2c177114b01bc0054839880a1da43b78bd70ed62f6c313861d114a19e45e58bc5107211aa61dc7690ede2f5c3b58bdb0cf62dc4202876d17b20e9c1ce82ef05d62d9c5db8bd5839a093a5e2c7690eda2f645e6876b17b61b443b78bd7114a19ec5b88405074e0e745e28c650c82)) (q (ReplayFast.packedGroup 6 0x291c524800a917b134c29b485b873a0e9c122876f0ed62e2c34e87e12409033630e86150c9a490c2cc40cb8ed21dbc1d3839d019a032c1228ba081971dac3b4876f186a16d406587850ebe1db461988bd196a19dc0ad8bbb067e1cfc3688c1f01e2216c5238a490c4e0ea41d38077151e03646a0800a996b32d43b4876f073a0e9c066824f04762e8265ac7690ede0e741d380cd049e48145d0485b819a1dbc3b483a7073a2e2c42d824f01062e8242dd129019b216c32591ff0ede1da43b58c350eda30cc19f80cb0f0a22f42da875f10b619dc39f86d1183e32d4066801d148e29241e4924890b732d4065878510b61dac3b4876f186a16d43b68c330c4e1874923846b076a0f2460f86d12325491e5c5876f0ed20e9c1ce808304962e8291bc7bd0f1622ac389521d8ca20f5a6c7c6770c4e18741d3839d00de092c6bfc4670fc22e2a6a0c76b0ed21dbc61a833f0b6a1d7c313861d0c2a0e741ca806b00da119c33b873d0b360c9491b4cb5819a08746a045fd8da60bac15640cd8ed61da43b78c350eda30cc31383a9074e037454785fd0da62eec03b8ba1039a35043b4876f01961e141c080cd183d17f63b7876901961e141c08c1f117a1f2c3b58c35067e16d43af873b0e7e19dc3b4876f0c4e0e9c1d480dd151e1dac61a833f0b6a06ac30e861502de01e409e8b8b08d6143c27f85991b1e15f461643818ed21dbc31383a70752037454788bd10b61dac61a833f0b6a1db4619875f0c3a1b442a5873f0cee13bc03c83b508d62e2a066c7690ede189c1d383a901ba2a3c06683c9030f01e45c540cd8c8a1da43b78627074e0ea406e8a8f01961e1445e876b186a16d43b68c330ebe1874333807700f22e845c581cd08d62eec33b815a81971da43b781ab0eda30cc3db80cb1572154c178812881971da43b780cb1776228c3b68c33074e0e8c1ce8395019a462c61e80e9196a307c2a58d7f05de2dac02f921c819b1da43b6876f0c4e0ea41d380cd151e037402c805b0cd903363b4876d0ede30cc2fe8c230a8a21cc3eb876b186a16d40d5875f030e0e0417281d102262d842ed860d019a06320c3c8a30ed21dbc3b68c330bfa308c2a2924710421dac61a833f03561d7c1ce8395071630f4387870103a2044c5b0835b17f60c7c09e8186a48f0e246bfc7690eda1dbc619875f187a1c4a2fec7690ede032c5dd88a30eda30cc3af811703a20b9461e80e91afe307a065c8210fae1edc3b587690ede30d419f81ab0eda30cc3af862707520e9c36982eb248e2ae492585fd0a8a152c2a78c23183e300c9268115022e2d840e883610716063404680d901962a3a926c76f0ed2291c5248cb501ce07141c1c50f2491032e3b787690c460e8c1c1827b01962dac0c6805f16c204548b7524b8ed21dbc3b68c3305d61dac61a86d311461d7c389418790e61f5c3b587690ede30d42da81ab0eda30cc3af862707520e9c38081d102262d842ed860d030e023406680d9151d492661d800aa48f0bac0d58553025149163dd87f391221fca921c76d0ed613f436586eaa4830e2c09588230f73229c3dc523f90460e2a91dc78511461c4a91cc6410dd948de5fd87211859485e3218664a3d347a41c551e78ede1da431391b90d651ea63dc88a70f51333660f80ef1775312e3228664987b1dac3b4876f186a1db461986d10da6307c0748bba9033232c40c4c3b8ede1da4313861d07520e9c1ce8463086a01b40378433185a03640bb91e7182e2a3c58d8b61012e050463b4c2f8cee11aa60cc2f10e1e04b4608c8ab180b21ec3de4bc58c962ef6338869896c701b400546078ce21ab20adc6d3242d03960ad80e50c0d2ade3b7876d03f219b2072c0e50a961b4426f803b0eda1dac3b4875f0c4618541d183950c7e2edc5b186eb0d961bbc169853303a248a41728c3b0e261c044558ab70f1606b43de812c96c718fc6088d70949f1dbc3b6876b0c8e1bac31a8698880b1dbc3b6840481cb056c0728a4e963b1f544384a4f902a181c00d87690eda293c52684df0c4e18742318abb8c3a0ea41ce8bc501e92a4630687ab8f72229c43a46078c7e2f62072c76d0ed2293c526815b102a189c30e8abb163a181c36b8bbd01ca002c3d58b63180a189c30e861507520e5409781a100de118a3d5c76d0ed2189c30e83a9074e118c0378c2f086601b463b8c1901b2025c54847898f121eaa602c4630eda1da43118627084a30140378c2f199a33441ff8c4a984f1e3443546078eda1da440a815b15762c7419f8607149e29342d684df0ebe189c30e873f118a1e2c3e8816f08c6309c072800b185f04f43b68769075210d40368c2f23ce05045b14c278eda1dac3b486270c46196c6ac8d7101f6006c2128c6507fe301255dc76d0ed2293c52686270c3a0ea41ce80df0016118c03781768c0f1db43b481ab035a2c7455d922b01c230f436b8bbc82b7137c3b687690c4e0ea41d383ad004619241eb923702b606b40d78abb1522016c06e415b8eda1da491b86230c2a056c2fe86070a8215346138abb247604f429d87690eda1dbc619875f0c4e0ea41d380fd025e045c08a80dd03a22d8c5488361247148ee3b492370eda056c2a08c270a9a2aec30385fd102a116c30e861507520e740bb8b1d0b361db43b486230c2a30bc29d87690eda1dbc619875f0c4e0ea41d380fd025e) (q (ReplayFast.packedGroup 6 0x447206fc3cb038a061c06f801b0ed61da4529850f08420f5a06fc3cb01be1da43b58ba7038a294452986230c3a1854555888d0a1e008c6108a4f229214cc6149221157230c426488669573165421a800a87970714313861d1576143c23183cb01be2ae21e5c76b0ed20ea430e8615073a0e54036843500de0c7c0d1817718020f2c58f4abb8eda1dac1d3839d019a196a55cc76b0ed22944529800b0046006c5554a8f8ed61da45288a53001529ee43d8a6191261afa433c23919f5037e1d7876d0ed6037c43381c5030e193428780230dd618ec0054a498a5e0472523c3af003e10441ea41878c4e1874231846b0ce6061a446c64d24851e3e3b58769244e1e3c614486781be0ebc1d3839d048a20b60dc913c904306b41788553246e04a240bc5b5067e1cfc0b787d1918a1f2e43d87d08f1f041465d478da42220823c5c3cf08d50e0e1c18b191606051456b438387062d340a08bf68f0b0ebc31e45fd875e1b2c87e40ef81de0c6c18a8d468b03094435944378f1a1f7a1e5c769070603be67383171991037e077806d01bd061e3b7876b079503be30e839d075203bc0bb8627074e03640c3807101ca10cc21b81548797191c34c40e58ede1dac5c5869d01c90e0e0a1813f16bd061e077876f0ed60e9c1ce8071049619cc3238697086605520abc31b045505563b787690d5903be03780de81cb1da41d3839d04960394530808314f5039603c807b15c5037e3b6876b0c4e18741d3839d038a119c231850f0cb6293c066c2b70489032e3b787690c4e18741d483a7073a292452380cb163605dc066801b01be48ac0e280e5001601ac61d80d901d7104403140e5873a18741d487690ede032c58d80df038a033400d8177148e1dac61a8a490c4e002c6c7806f1876119c28780e5183d037e1ce861d07521da43b780cb1636033400d818702ee291c3b58c351492002c0aa815717f630b43908da4819b037c06687690ede032c58d8a470ed629243b680eb01de0e0c32d40ef8ed21dbc0658b1b073a1874075922b019a291c5248627074e03bc15b8abb08ce091452740eb8eda1dac07580ed0cb5037e06687690ede189c1d383a901ba2a3c0c3861d073a032c58d81771492188c63280c9192201ac06f8ab90092300c1e5802308c611ac21286730916110c0a980be87971da43b783a90c3a0e740658b1b02ee01ac65a40df8ed21dbc0658b1b148e292406f40cd8ed21dbc31383a70752037454781870c3a0e740658b1b02ee291c52481c518ca032464880cd00d62dac0238ab901bf037c00541878ed21dbc0658b1b0ed630d43b68c330da21b4c66640cd8ed21dbc31383a70752037454780cd073a18740658b1b038a05dc523876b186a29243b68c33231e2eec3698c6501923244035800b00420912066cb8b0ede1da403d8ba081971da43b7862707520e9c1e580dd151e061c3b4876d0ede30cc1d38395073a0e8c06580fd0796462c55c82f10aa6189c1d480dd151e03343b58c35067e16d42c086d1183e1e148e58c03009203c22c0c627019a187423386770ed21db43b78c33074e0e541ce83a3019603f41e5918b15720bc42a9876b186a1d7c90943cb8ed21dbc01d8581183e17f455c876b186a16d419f87850eda30cc2a983ca8f0f113466a40f1835603c22fec785019a1dac3b4876f186a0cfc2da81ab0eda30cc3af86270c3a0e9c1ce8c3d01d22eec0b787cd0fa21e1c3c58817118a17f439f81bd0cee093c6bf4785819a032c07e876f0ed2187430a83a9072a1e122c0c0cd019603f43b4876f0c3a18541d483950b021e1609e81a116c205042cd8c2c8ee71e1c8c945818ed21db43b78c330a961dac61a86d1019a0cfc2da81ab0ebe189c30e816f0f9a1f443c3878b10ba2314277873f076a118c91943cb83560bc4078c12d111a05ba066c7690ede03c4066806f148e29241c0c01b001503c63b78769019a04f41c08c1f01e21db461983a7072a0e741d180cb01fa462c55c82f10aa6160461685930ed630d419f85b503561d7c0b787cb0f0a228c38986cf0d990e063b4876d0ede30cc1d38395073a0e8c06580fd23162ae417885530ed630d43af86d124760e02078c7690ede03340378a471492002c26f87690ede0e9c1ca839d0746032c07e918b1572189c1d480dd151e03342c08c2d0b2600340788c030092318403c84cf10a2008c3b98c57105a0f1a078c76d0ed6188c30e83cb0a2203c491c4581819603f43b4876f0c4618541d483950b0217442ea85cf182e2d8461181a5091614ea2c0c56b019a01bc09e84270ed61da43b78c35067e16d40d58a471492189c30e83a7073a05bc3e487d10f1e1e2c43388c50b02131c670824b1742002c010802308d6216a6a0c02300153386066806f0ed61da43b78c35067e16d4524876d18661d7c311861d0cee19cc39f84410d9e1b4422d8511183d30be1ce839506410336213876f0ed2033461687690ede0e5430a80cb01fa0ea40d08b610baa05043b58c35067e16d40d5839d02de1f243c788670b0a1c846a040cd8ed61da43b78c35067e16d40d5875f0c4e18748949247157230f40b78ce10fa207143c588c50e7e033461752478ed21dbc1ca8615019603f41d481a116c204040e883a3072a0b528c9c85d09d944a63b4876f072a185406580fd075206845b0839d027e35061928bfa996b) (ReplayFast.packedGroup 6 0x1b0633886b48d3b183458e818c8cdf0ce43b1826d0cfe47b43c682ee89d706ac198814302dd12b60c48583184e1f7a203c69514750f5e2a3810302510f2e01091d085df1d8c2d686d70e7d0b660008803028d08fe36583b30a02136a0e2c2f10aa618343d5812881bf08fc00d861d0c4e071416c846301be01b454742d981be08fc3b5876914a2294c1d4861d074e0e7460a881504962e9c42d8083003a2c7c8f98176847f1dac3b483a90c4e0e9c1ce80dd152608fc17782d904950bbe3b4876b15c50b6640a823f8c4e071406f861d08c611ac339823f0916055211fc627038a1db43b78623084a29843258664838b1da43b5861d01be008c547806b073a0ea40bb8b1f0c4e0e9c3b6876f047e03745498077174e01e460a80e70c86188c0e28667239a463c07d42798c4e18741d3839d0496119c072423f8c86108433241c58c8619ba09dc3d307ae192423340df838a037c073c76f0eda103c90b40df838a1dac3b483a90c4e0e9c06f8a9301b600ec20d823e81bf037c13c84df05de04ec63c8c8300321dac3b4801b01ce03b46218abd163e0124023807713ca0f1206fc0df02763244177876b0ed21db461b83a3073a308436a82b9177d09e63b58769027609e45b28a5114a61eb4646800b02760bbc3b587690752189c30e839d05b205dc63b8b1f028201e46188c15086a118a16cc76f0ed6189c30e83a7073a01bc12284630d3909e6177876b0ed2294452983a90c2a0e9c1ce83950346002c0a78b1f048a0f2a09dc1c50ed61da41d486270c460e9c1d182790836036c54982d90276101c08a811317b6489c0648c68880f071413c841b07521da43b58627074e036c549839516ca02545d882690ed61da45b28279038a189c1d383a90836036c549809718360fbc17783a30c460b6409d8123012a2ec406f839d03de0ae45b6920b177e18fc20380e30dea0f2c58f440785de1da43b580df0eda30dc61086d51a0606fc37a8ba685b31dac3b4876d186e2af42a982f1038a09e420d80cb0c4e0e9c1d480db152612c413f81af0ebe0b6407e840702510b663b4876b0c4e0e9c1d481c504f2106c06d8a930c2a0e8c1ca81a516ca025404b8bb118360fbc61481030f1e311c5ed804705b207bc5b6440794f61ef213cc4eb047f1db43b781c50cca18fc3b587690cda032c60384ad186e153c1ed8407107a22443dd883f10f6224c41380df0752188c30a83a3072a1e5c0d28b65035208fc632813b18d22af4385812c847f1dac3b48615072a0ea40d28b6503520bbc3b68c3701961d7c1d182170dea0b645d38bdb04f20b941b086c1047e0e2a3cbc76d0ede071433286430ed61da452983f514a214bc3fb801b025e489400544eb8ed61da41d48627074e00ec52742ef89d6218c092888f038a037c3b587690eda30dc3b783f9178e1914207866703f20bbc6488c7d190600ac00980530f2e207441a83c3078a111436a8bbf039a1f8434e8b7085df1dac3b4888f0c4e0e9c1d482ef149f036c0648a9290c71dac3b48abd0ed21dac31383a707520bbc06d8a93035e218c07e876d186e154c17881290f7a21ec44980cb096209fc58d4863911e1da43b58627074e0ea417780db152606bc0e283db0c4618541d183950276069455e8b650092011c6038b6d10c60fbc60d8a4f012e31c408091db17b5218e3b587690eda30dc2a982f107460e5461481030bb604a43da88cb10c6148c9138bdb178e0b62447c2ef178e314432a8c688fef315c06f8c650ed61da4311861d18c214442728c2085df06f43b587690eda30dc01d84eb15761fdc02e805b16da2af41778ab9035a154c922812c8f5b1dac3b48a5114a6189c30e86770f5a11ac58f807918291fde3b4876b152606bc2758ad7157600ec0de876d186e032c3af86bf111e2254448882b0f761fdc55c8b6d00be2af41788bcc95730bbc10244eb8ede1db462541c595721dbc3b686430cca1dbc3b4876b0c4e0e9c1d481c501b62a4c5b08ab90c861db45b58667076a032c258827f035e30dc3af86230c2a0e748f386bf03de09144478bdb174e2244172885b11521eec42f91cd1842152c3888713244e1b5429d8533177e03f4263812909d62af42d780e1163d2dae55c83a7038a190c3b7876d0746088c3334b61874e0e545e38b1984d2479a55cc627038a1dbc3b68623084a312c530c6270ed61da430e8bd90c7e11ac90a8c148f5b0ea430e839d02ee363c00541c58ed61da43b68c370f5a07143d68abb08422b5c3b4876b15722a4c0d7803b14c221ec5b0889510561fdc3de876d186e2c645b6805f179a2af25b0c0cb16371d7c35f4b1983f21dbc3b6876b0ed2189c30e83a7073a08140de86670c7e11ac1278ae3a41e3052530c7ad15ae2aec065875f14c12b5e3b5876901960ea431383a7096203645494abb81961dac3b4827d04fe2db402e8a928f5b1eb43b4876b157604bc55e4abb824a2aea3d6c7ad1577006c0318ab98c4e0e9c1d480d89557126c13486b28f5b1dac3b48615072a0ea40d28b650352032c60384ad00761dbc3b6875f0cda085c10e8059152609fc55580d10f5a21ec4498ab90cee486a55ccc790ed61da437a8ba704723232555c76b0ed20e9c1ca809504d22ec2527c7690ede1aca446c89310cf21ec3d643cb80ee2e9a0e2c2ef05e22db402f8abc81bf190406f41878d96)))) (q (q (ReplayFast.packedGroup 6 0x446fd51ed854a0a628efc65d0d5d476e8848000a3a30b4c8e6c2f70239472e12b8228a393009c3c051c7821e1ecc3bd51c3804e1df28dfc2c723671df44088298a3631e048cac8490855464e0fb81f3032a462e17a82d4a30f1a8435f4c1b8ca2306a8bec56701f145e615981d89147228c908873aa2cf111c90f5157819202228a4c29f053544f600881c6a2530aec0fb511d885e144c2369150a22b15ec1f983f508da144c87fc42f22d2226260cc57b183143f662381c69b4b07e40f94d9787e6214c2368843085d363e014877c9aff02246a3c79d100134e613281f299f70fcc1fc83c299cf125c1f94ce1857632460fb81f504a207e46484cd598fa072c15d87e303ee4404666c251045133262bd8899062a214c8979101057632ee116825103ed32d61fc846d07e532463bc82289907009c064800f0eee1e6c0444c7d853244940e54c71862a207a632c83110ea1a1a630c8411092448c3c181c7189708a4623c1f904a207ca61ec015038d30ee18a8c37853608ac61ac29f045e0762619c4e5099930c609780f4985b21e44694c2b8ca20f62614c25b100e1dc2613c651004a0f62611c23b089a1a1a610c46d0855307e42b84cc983700940ec4c19a2d622625d0c4cd22720f1a45fc44d085522c62bd8315085e0a74457c8131091229e2b5846d085d227e14f81ca913315ec2684897a21e10ba448c6bd0d4221c2256c1a90959221e1ae91de91030d748df413b875a04ea0e2c1ad038921f63b28c1890f70ecc8e148178356205a436c763241920fe0378ba09057153441f48218eca2082203c3ad080d0f5e0d683d68c0b1d8c302415b8eca056a40ec2f523611c4e3b287128e231d94388470d8eca1c320b7c1ab02dd1d5e3b087568eb31d843ac470f8eca1c3a39cc7630e711aee3b386ba8d731d9c35c412d835a04b2093c1ad024d04a60d68128825706b4095473b8ec61cea39fc7630e7d1cde3b187368e7b1d8c39e46bd8ece1af2404c82b10111f4e41587d28fbb21ec3ee4781903a1e02409c81d10251e7e40e879e8f8f21b43e3479d90da1e723cac86d0f292136448884c900f22444034865914e219242ec8a710b920ee453883a90d322fc4344877910e22623e2c8870f8921d644f88808f37227c3cd479391621e4a439c8af112d183643e860c90e321dc306486f90ea1832413c8730c192096438860c8bc721bc2f1438b904e0e2a3b8c825071500063b880008f031e0400047758eea00020c4c1a90311062e0d4818a830b06a40c240d1835e03420c6c1a903191f862f387e08f5b1dac3d647f78ed61fda41ec1b710791ef60db87bc982f009490e43cb83720f2a177c33905dd1e361d6878c982b00848a444eb8b5213aa605c767243520e61d688388dc30eb43704c07875a4722601c55d23992b8617d8ae097f70eb48ca4be585f6461a414c02122f903760db80dc81af06dc06b40d5836e035206dc1b701b50f561d683d481b306dc06c443f876210fa0d2c1b1034906860d881a087a70eb41e943d9875a0f6226cc3b309b1135e1d984d687a30eb41e843f5875e0fd21f9c3af07e5136e1d984da89bb0ecc26e443b876210ea221c3b1088507ce0dd81f2887b0ec421e4441876211023a8c76b0ea107d60dd81f483e306ec0f8471b8eda1c6a0eac1b903a9075e0dc81d683a706e40e941d9837207620cfc1b1033d068e0d881a28ebb1da43ae474f8ed61d3a3a6c76b0e991d2e3b5874a8e931dac3a44803836e200a3c7c3ad0f1d208e1a791a28407080c1c588230fe3229c3f8481f853a203c115481b871618348d98828863b0e2c18e881b103d2f6e1c5882b10512f6614e822d101f45e44074bd7831e02fa5e9c49722a12f360c79200957b01ac55e4bc3976e2f62465c889100b232c4024bc185760a725dfc6531b55211e3959167108d2eee64a851f18e11dee3bd80008d031cbc3404bb18cae35f25d7c0c9014d2e9e183912e8f4b21b43d24ba18b26110a45ac88711692a3e6be8a8f1b552e761ce839506492a3e28b8d9683a32a3c51d876b03a22a3c38f8bd296db1dbc3b580cb18561c7c5f8478b8c4e18743c54b6b888a1a5a5b0c57f085d2c7e2368580963b1cac8ab84d09637063c0914ae380ba02fa56bc71f0e3a450a55ec18f01892aee68d82c51a712ae668e8d9b058a34ea547c76b03a229865e0871d178528ee391872101bd27963b58b8b17ca1c745f043a996e62b7403c8a7084f308ec68e4177884e18741ce83a902ee09e431384670c2a0e54192859b14c228ec4f2878714f72a0c529c07715e91e1e21387870afe218a51dca610c4e109c30e84670ed608945298baf0e3e28ea530c4270c3a18542cd876b14c21e1c431857f111d2986213861d0c2a166c3138467149e28ea529c4270f0e0c6c4314a4f96e61c8c5c14a3b884e187430a859b0c4e119c6738d9f21fe08ec5b98145164d279657d807715111e1e3c38cdc911f2de438f8b9c90c711346cf485b981a302c33d8b828f4702a400091150f4520fe0d582ed025920f614580d89007131414980da8fef0d4c3a747e18966471a3efc4bb0b7218aa35fc7670d7d1ef626180d88f5b1ba42e0874c8f571dac17f86e50e35181619f873c8bf718142fd810307ae06243cbc7d50f691e3e00f864317ad1e3632483d88e17183c30984668deb155c2f684b50c55) (q (ReplayFast.packedGroup 6 0x36825bac7690c5a1dbc3568b9717362dd433c8b8108622e5438e8bbe96eb10143c5c6531b35037e316876f0ed21abc3b5876f16ea2e7c3b68ba301be03b431687690c461854128853317321be43568491192a11b43c54b758c8a190c320861d0c4603b428884ad080a1dac30a8b751aaa36642728533244230725bac23916df194c68348c99b3608e468347c1880a0e9c1ce8645048d1e2e06f803304521fec3d080a9014e194c1b485e104fe12c446486be895b03b431692f91ad2194c6c943cd90ea1a12065c0cb0cf2037a077c06d018903b62568b6f0ad618b41e6878b08da03b41ce839516ea0234192848923ce094407783a7073a10141258627011a036430e91d516f61f045bb8cdc96f70e9c1ce8405049632c45bbc23b07511f0601787c096eb18b41e6878b095a03b420286230c2a0e9c1ce8395064a092c248848918ee321c6468c990a760c6c5dd823b16ed2dbe25680ed0c5e188c30a84dd091214ea3c5c06f0b2611021e6c6270c3a101431784ad0862136c1e6846a895b18b40aa40ed8c5a055407e84c70c6618c4202876f0ed6189c30e8615074e0e741ca80ed0a5e0c843c5800b00de01b4219843901de46e40d180d9239e475407284ad080a19148ff44ad96e62dfc56e8b79164a16c42e9871d02820da4256478b81da18b4202800316de134c3c5844096df0e741ca83210c5e10143b7876d0ed60e9c1d184db0b2610c407786410c8a0ae4123930716ea2dbc5bd8b7d16e62dfc36a86791b314c1e20291fe81db18cc318862f09ba10e400584310b2613642028627074e0e741ca8021003603b412780dd064a47fc07783a8a47b06ec31e5205880a0e9c1d1839d072a367c11c918ca3ff08ec902514180460f5240ac01d1029345e6c584471ac12c7e28984d0947728ec3b7876904522c7c2174c5180320f1a627d1410855205610581d4880b20541fc8404902b48f4128876f0eda1dac1d3839d102a19240738665084219c434c822f048a2f1c6278c5b1a2e08a4007802b0efd313e32b8c510452003c016877e902b1dbc3b6876b0c4e188c31f86670cca07e440a8bc3084a087433891ff0d3211141178bbd150233b432b8cf6977b2f0c6a586571a21205640a84450eda1dbc31f8667247a4c1c0f78bc70cca106c3b58c4f19e6315c0088bbd1921313e3b6876f0c7e199c9838bc70cca106c0fc876b189e2ef61178bbc989f48f41288a81189e004c114930d878644243fc4a8180322a02985c01919214c2600c910aa47348e42155307a47a1dbc3b483a7072a09a433884970d594c1622283d0a60719c431e5301a5c61af297fc76f0ed20e9c1ca826909221ab297ec317228d4bee0fc9112a5f31dbc3b484890d594bde45a87fe8997215c41984e5078a4a4c26552f58372192c31e52e9a2261f9c97487e2a5e7443c21652f1a422209a977c6a10f9d4bb622284df184d4bae2bc84d0a5d3443c880842f147728ec11552e788621652464c8c9111149562bc9254a5cb08dc8918c3ca5c71a8446852e1841607ca96fc84d11a14b7618b881ea47b1dbc3b4923ca5b719cc21f52d997161c7421652d7835e21c443787890f7203441c4812ca5ab000c06c80d7051e019a969d1d5069603e2968c5b70b354b3e01283d4a59b0d3c12552cb86f2068a964c373258f0bdc169520fa41e0312962c28501b944a61289128a5870dcc16a52c183aa075c117829f24d14afe045879f8f3e212295ed211238949ce22383c7085a137c93952bb857607d295cc77f04554ade10681f4a56b0944959c2bb17b145268a481d8a563005c93f52af876647ca0a4c77b0f8a0522956c06b02c94aae1a4828107553366013927e99af336466b83aa90a31dfc11443bf877e20c4421842b08da21448a852a9843a075a8aad1af0e25160e8aa8582a33f467c3ac52a7908610b2952c3ad10594a8e15b83caa54312fc41e529f9002204461d43bf877e0fe41fa88518a26214294ec85310b244044098c3aa537004c92952998476022294bc645043a106c3345295899a4a4e1fc851307e94a4610681f2a47348e44244bc1978207da947c31517b14a360098de8a517376418a8df8a44b10849125289847608a2943c01300521dda73bc02d1ced4a1622383c6a50709441165281805249fe3bb9253108632d293ec29d24f7446c3bd5279890248ca93bd105038d19b6353866ca4eb0be438d52738ad6136a938c48124df104c1f9526d858e0a72925c3f324960fd2935c7e3220208aa934c22b101e0a6a16dc41107e90b5e16d838f05ad499e2ea84aca4cb190c20783d4a3b7476c1e35263900220cc88783c3196b32d42155261858a371a92fc6690cca4976181871aa4b7088438d52598ca619548195257842a07ca428c4cd10a621444219109085632d41df5255a2d61342929d1db0785494610a82cd03e939de0138e7684230e441cf825f04220b540f8524f84be493610881f2a497124c29b5249804e394287fc57b21fd1e963d28800a48f1c6c33351ed858e47b2922c3c30112490e3cf8834a477442c21552398f0608a291bc01f08224702919c40b07e548ae20783f2a44f008c1e9513d83fe44f2912c01f17f5232e465825aa43f00446c7521d909a21c290dc40f07e9485e3348665060648562ac871aa427009c6fd520f817e098406e520d825e006c033520b8032) (ReplayFast.packedGroup 6 0xe74123885b030e16520bbc0df0ede1db433283f90cce07e46818b7b1501014e0aa8bc702ee014c13c84cb0e5e195469044cb8c4e1874202805d01ce1184065844717161db43b580b684f3017407386551a21014e02e80e71aba032c02e80e701be1dbc3b686650cce07e41fc86270c3a10142308155178e09e40298d2484f3017406f876f0eda199420d8c6880a7111c0099167005620bc41887931086014c02892d90ede1db43b58c0f04f2304a0e8c2f10aa6074213cc2f10aa612c413f81d18e221afc35088a882ef055406f818700ba2f1c91a86270c3a1014073846101961dac30a859503a215e40bb8d9317162aec38e8bc883a301745e392350c4e187420280e708c2032c61789e503a2111c9168d11058a34b20aac0cb080a1db430e861504f216546c6857902aa2f1c69d92351b362ae45b88bd103a21be45d34155880a363402e80e71aaa037c3b7876d0cce07e467f81550fce47fc8894155819610143b6876f01be199402e841b01ce35542bc8c6300260fe43b58833221e132c1e2842f1b32137c23686eb0c6a055213cc39d074e101402e8d9b0caa34745e382470196039c06f876f0eda3554313861d08c2199c0fc827916fa366213cc0df030d05de2028d8d088e3542072c42f08da2c7c8a840b991664404115867f0e5102de37b8c1280bb039402e80b70196187430a80b9173a166c0bb82510cae09e21cac31b045909e6202876b1ade35f4668831b0afe2fd41168b6d100219e497941778ede1da40bb846d0d6505de05b840504f205dc9184279976202da0bbc0cb016e039402e80b90c3a18542cd8b9d0ed6195c668831b0afe2fd45b6867b0cf245d2072c0b703b61dbc3b486270c2a0e9c1ca8aaa80bb02dc065805d03b6037c202876f0eda0e9c1d186670cca195c0fc82231ade33dc6be842104724ba45de405d816e076c1d380df0ede1db43b483a308da1ab431b863900ba03945ce806b0016199c3328057044501763b4876f08da1ab431c80b703b6037c3b7876d0c3a18541d383a30cce19941118057255e2e742cd805c81cb187430a859500bb0e741d38405048e02dc0ed80cb01be1dbc3b6876b0ebe189c30e83a30cce199402e82230dde10842308b9523fe29cc5518b8317162dcc5c38b89170a06bc252827f0aa60bc42e885a706ba0ccc40d405d81be1dbc3b683a70746199c332805d044502e603580df0ede1db431386230cce199410e92a5084902de05b82790eda1dbc06f866703f2160423680cb080a34a45db8bc718da342c00888631702071a05bc27901be1dbc3b686650cce189c30a8581093610141d3839d016e06ec5e38bc31796091c1d680b900d6350205cc4050c4e187423380cb0ed618541ce8395064a166c8ea80e5149e1e1c44740b781be1dbc3b686650cce189c30a85810936032c2028623074e0e745c681b9043a2f2c21283ad004a002c12580b7017201ac0bb4279880a09e42028b19978e47fa2c0c40516fe09e45bf80cb080a34742268b7f0eda1dbc06f866701962e3410e86270cca188c212802503721da458c8581019608a4400910f085a34a42bc857f1a364abc6614b19872a0e9c58c4b8d880a347406f876f0eda19941fc866703f20e9c1d18ced044608e42108b931a212dfe06f876f0eda199c3b48bb7178e1acc128826503de10145bf88c9171a08e43298d6e971b194c67b4b7f873a0e9c202824701962dfc5df8c4308e2316a5bfc4050ede1dac3b49239171a2e445c7867916fd2efe0658bbb19ee11c463c4bbb802232425d1c2c30531232620288c88197037c0658ba31aca2edc62e802d178e33e4008876f0eda199c0fc84051b0208e493b40cb974610146c080df0ede1db43b58769177607cc35981f91b1619945e380e707f20fbc67c8d4d0472361c540911301961f8c880822b0dee1c0c38f8c24977710146c08ba301be1dbc3b68667178e039c0f78cf91a9a08e49854ba580d62f5a5d1cd190caa361a5cfc1f90ccd2e6e5fa813f162d03b618b8bd881bf190c06f80ed1a9a10146c0845301da037c313861d080a11846c08d8b0eda1dac5c58d870dee304c320872f1b052e6629784dc95af15fc18d9142956f101468b8d9e93cb1dac5c58c0d0e3e279242dc76f0ed6216a076c0ed0c862e52076c405073a0e9c322824f01be189c30e84670ed218b43b786ad08da1db43b583a3072a2adc56b8d9f231a005411e842b17122e1c076884095af037c20286270c3a119c5c5862d0ede1da435782510d5a11b456b80df080a189c30e8467073a0e9c127876b23fe2e2255bc645080a1da4316876f0d5a11b432186411b32340c6ac8015047a10ac42091232212071c5ba83f9156d2e5e11d9238972b113420284491aa92e4e2238a80970310ac88787e696ff2b5c6cf4b7d880a33fc00c876d0ed647fc88984490fce2e245c388330da20f1a5bdc405047236625bbc57b099d2dd600c83c2951f00641fc83c48f8313941e2478ba2360a62256d1110859037e3e0862d25f2037a076c6d32246072a06fc76d0ed2037c6bc80ed095a1c0c37e8ba4895b10146b782390c8a33da076c6150c4603b406f8533080a35bc256861d0c8619043228d4b0a2235c467b84e504722e4a06fc4050f16037c11c86530c8a341a06fc6150c4603b429980df095a2dd428b80ed080a4884547872f0c82))) (q (ReplayFast.packedGroup 6 0xccc5788b1505e2154c0d981b101ce185c1c98d9d0eba0e0c0d881b3159e17843b181b714be069c8888b1304fe12c45ed881b115a1ccc3895111836206cc56785e10ec606dc52f81a70eb2233c46988d5235e2f6c38982710e662ba443c86a7094a2c32578caf1153d36ae3738b0e95e3039c6ce81b3036e297c0d88dab162619e433d83a315be2bc46358049008e2c143318ada95e318a430f8af1036e0e6c1d281b500d208741274dab836606dc52f81b50cbe197456d8da180d2011c6354d9f8c2e0e4c3ae40e78c2e0e4c3ae80e69b3721bc43285209b3306dc0d88a6704fe2d1a57fc1b103662d240a08afe8c2b06c40d98614952f06c40d981b5152e050454e4d93962a04fc5ad4d8d827e16d45ae4a9f836206cc0da8a9f027e2a62073c61f07361d3c0db81b1036606d41c187611b16361c5a28a8917ea2bec55985e10b6a363413f827b04e22fc45b480e70cbe19843538bf317ba2f9c2a98049095e025c96b4d8d83662bec30f839b0e9e2fd42da833f03622d142f08369036a2acc0db8a890ec2069c6c68bdb11aa457c6c98bf10dee2fcc32e8bdd095e154440d4d93834e2f6c44a81b70f522a226c6c1b1168a17840da8ab3036e2a243b081a705da0bc45b48bf30cbe2fc425886630d7e2f74449855110f1362e0d881b30e461c7c30e4d87836206cc38e86158c2a2d2a6c1c44d19b5360620d91149afb08dc0e34d79835606bc0424d718b7a475208cc1190be20682284c5430bae1832281c5030a120ca26b7c239045535a601c87809acb0fd425a91509ac308ac6aed13b039535661a88d55850209126a8c4410966110a6a6c01f07a5352e2dc84669a7708ec22684ac9a5b0ecc36592f49a53194427f88389a4b137c07d4d218492262a68ec5f70eb9346e2788bfa9a3319d42214c17875a305a68bc88f0bce1102688c40f0c8619a2686c23d1879342e1d081b1072606d4683c2d30235340e32a8c9e99ff194c6534cf98a3644ba67bcd750caa344a679c6570ca6348a676c519058644ba66ec1b7036202fa668c1b70362122c05f4a49836206d45244cc382de06243ea87c89963333c3298ce299331ee491f4c958bc20da40c54c8d867e1cea643c35907151e4e3c9877498f3084c5e48068977f12e45df4c7785f60bcc0fa4c6d8afa1342634c41b07e509360308067098620f2124c24907320932631c03308e246c262ec4492489316e03380610aae130c19447a984fe12c435f453d85e2154c09587a901a114e629e86110a71315e25585ab10dd310e178870e985f00c40138dfc985715f42674c258aba15541fa4c1d8b3a166c2f3852b22a109061218241064d304e266913907891eb61a687ac981f01b4245843e8d67454446486b2880f101c32d4c0d8cea124421f42cf859e07da5ebc4c301b52f46105801d0c8a4a440eb8815179f07d41b982f300a52f2e32881d697930bdc0fa4bc786fa17dc0d14bc38b761d3a5e0c20d05f207d25dfc285016a03625dec5f311512eee012865118561104967855d0bce16dc25a8328976f0fcc8a88b858bca2e125d8c44907852eb6978873a9757076417d81d4974f00741058468974309940fb4b9d8b7e0ca2234c1d50692075a232c4690c3611925cac45b049d2e4e180811a972315e45c04b8f8bce17b426e4b8d8bd21d725c5c51721fd2e1e10b81f2970b155c3114b81885e45a42684b7f8bea17dc35a4b7d85120d0c1934b7b993a31145b8c1b7036a0074105806096df0fe40344b6d8642057a596d10916e92c7e32b8d0c9633008c07a4abb836606d407a4ab9836e06d400d8060956f1a6434d834d155717143a64aa38be2067a527c5ed065128ee223842a93cb1ab405a86ae917b155445e48c98bde22a61bb875c911f116c96d486386a21a543a7485b85260372417c5570aca047a3efc23b2532351c11447878c8a074a3b7c34d0e9d1db631986668ed71b0c3af876986f61ab23afc6c30d611bd62dc85bf09b51bbe27d863781f603d417e916e8c571b0c34d405380a64aaa311c0530fbd160602986f4880b014c8eb43ab80a646ea194c0530c550c9e02983aa81bf0c9c1c6832880a7037c20280530b0218d43b787690d5e2c6497f40df8b021dbc02986350ed21abc97f8bc725f2188c2c086350ede1da4357805325f24bfc3b680df0cce07bc5db8bbb18b6194c634462784722eea311cb6f19ed18765cd8b5c8c2b0504580458180a60ec406f876f0ed219d4357863d03764bfa0c3c3172565039e5d58bad0e3a2ea202ec019179e0f12029c05d00a6039c0c380531a5219546d541878b02014c0c38d61178e481402980df0ede1db43338bc703f22a04685458181be1dbc3b683f90cc9132e1b4875888c313945d043a7a33a1d62073c0e7156d0e8e5848b53027e2f821cecac1165a050c5924279812e025491c418781ce01720bbc7cb02dd05568d78710819709445e040b784a22f62029c0cb02aa061c22380b700a6189c30e840500ba039c230876b074e0e74123817711922e220c3c0b700ba039c6ae40b78eda1dbc06f8667074e199402e841b0746014c111815503f2039c06580b718ae33cc0088239038e1f8c6309101147502de3b6805d02aa189c30e840501ce1184065876b088e2e2c05b817780a6037c1d3805d01960554223872f02ee189c30e840501ce11845c5871d0c2a) (q (ReplayFast.packedGroup 6 0xd74373460182da06c40d987f489df05b41278143028a06c40d984ef0ba617441c186a3159913be0b6824f028a050c30084ef036206cc5788ad50666169c3b181b714ae06d454a80e70c4a0e840d388790c1a23143df873b0d9e1ba456480490e661c6c5694733836206d40d98a9505e204b2374c601036206cc0db8a57036a2a5432e866115a62afc1788047025918060d881b503662a542a885531592197456944ef849e06c40b68145028606cc5788ad506661d8c0db8a57036a2a5407381a70bfe12942578acd15921a8c353865d07062b0c569835d04e20bc48cf424f82da039c0db81b1034e06cc1cd861f152e18045638a670fe213bc57f82f1049e17fc25884a5168e2d0435186a70e9e0e0c597861506ce09c419f919e849f05b454b84ef15fe154c17887f1036206cc3008ac70b5206dc53381a70dd20e0c2e9860d0f7e093c8dc8751167a011c3308b208dd31fc40b68a9709de2bfc2a981b10366180456385a9034e1ba430687bf10f222ac17881b714ce2bc438986150da246e439947518f7e04b2374c601036205b42e88b410d46093e30081b1168e05b454b84ef15fe154c17881b3158e16a40db8a6701ce2bc43d4861511160cfc908817f0c0a1b4436986790cf62d0c59a8b3f049e0e72277c7f1036218040b681b30dd21d4427787f58ba62f523f8c1b103661d845ea4751836218040b68a970a9a1544399cb43167a06c40db8a6703662b1c314861f00f2486459f46e9836206dc5338609896212bc5a3865d167913be0b681b10366180456385a9036e299c54b81a710f2209c30688c50fea46a43df84ef168e197c32e8b21167a0bb48dc44ef82da06c40d98601158e16a40db8a67152e039c1cd86290c3e1adc13f84ef0d9e1d4430a86050cf219ec59f839d0c122d0c1278b3505d246e490c8b3c849f0e6c314861f074a093c2358645039a0f243344609836206dc533839b074a1b5c59a824f037a0734590804705da0812277c1b1036e299c0d98ac70736187c6468b4b0ea21b8c3728b43166a0ba48dc84ee8c0306dc0d9816d0282296c3048afd096209fc0d88d9f070618042ea80e70dcf1d648c388d08c1306c40d98d9f07061d8430081b702da050452d85d5152e039c0da8af10eb2185446788d311aa169c6ce91af0c122bfc32f865d1b422b62304c1b70366296c0d382f10aa61c4c43c8735094a2f6c57b82710d4e2b92300c1b303622c8a0b6c1b1036618045a2816d17e218241b4836507061a945d446098366180457d81b1168a05b45f88af117360cfc2da81b5156618245f9855305e21ba40db8a8901ce069c37383830bc21d6446988d510f22f6c252827117ce1a9c5d446e7836e2a240d88b45034e1a943518ba917ce09c42ef84a51035132e2f084ca82ff228c389416d836a1804559860917e6154c17886e903662bec0db8a8903622d140d38b4f02d605fc258827f02da206a0bfc27f02fd060e13f855305e20cfc373817f830605fc1c58c0502511b9e19f85b5096209fc2a982f1103605f40e246098dd218040da8ab3036606dc54481b1168a039c31283a1162e182417682e916d22ee432f8d9f17e20e0c25885e10e3606d455981b315f606c45a281a70d9e1b9c3728beb173616bc2a68bac8dd3039c61f46098c022d3c58b8609036a2acc0d98afb036e2a240d88b4501ce069c1cd861f074a0e2c8e2923f180a1ccc90887f117ba21845b4804710562fac3748751173619742da8605040a2fc40de867b049e2de2430c601169e2c5c3048860969f06c45a281b316470da45ea4b178366180457d81b1168a0e6c30f8337067e2ee45aa8b9a90c306d455981b71512069c1c587330cc62f72399cc050aa246e2374c6cf0dc62e6c2da873a8c1306dc544827b04fe2da432f8bf08c03039c0db81b1034e2a7c399813f066229ac37486090c0215342a8855316ae2d3c5ad8b1710c230b45ed827b04fe2c8c3308b58985b06c417686631645218631283a10362231c38d86cf0dc6218258bc1b103660d745ea46e983621ccc09f81b30dd22c8c58b8bd59b3e0e0a58bca9f05da06dc0d8813f14d60cc40d3876106ba2c5a374c1b10e6604fc54f80e70dd20b8c17882e916762d6c59c865f16622d625aac6e50ea12cc60d8813f036e29ac19886250f5649d46c68b5d0d9e1cec5aa88c28dd31ccc09f81b10dd20d641ab8b31167607bc1d0839305a52d5635087a88dd31ccc09f9139036e06c453580e7034e06cc1cd861f0dd209c413f8b3116b2198435386a5169e2d541c184af0bba1d3c3ac8d8d18591ba6399813f227206dc0d88a6b06622a7c0d3923f0f7246e45a786e90cc62d6a430c73b16b91ba6399813f036244bc59c8a9f036e29ac0d39139066248fc3dc91b9169e19845ac8bdb10c2231c1cd861f17aa1d4436786e916ae16bc277512f834e1ccc09f9139066248fc3dc8a9f225e04b2277c12d00f213bc01e804524a52f563998331027e039c0d881b307360e946c68b5d0c0a1cec369867b16722f541ce51b9809204b289cc1b10ece1d945ac865f16b544be39981b1027e2a7c0db8a6b007a01143c0883500922d3c14f80e7036601e41d18c9916ae0f04888c3c91abd32660d981b509be03da58bc04704f63264096473383661ccc5788b16962b1bdc3ab4af18c3e0e6c3a74733836206cc567835b153e) (ReplayFast.packedGroup 6 0x2c1492991108e7324ac0d9816b15f61874199876303622b3c1ad81b51532023c33b86250742069c3d3886724220e2c39c82f10d9e1c6c53c4a6b82d606cc0d88acf036e297c04b8b0d012a2ba40668d9f070624ac3058afb011e19dc35384cb260229f2495c1b302d62bec18d80cc90e3187443888a38c2e0e4c0d881b3019a18740b58afb0e3e1d741c14871836605ac57d83330ec6182c0d88acf06b606d454c80cd011e19dc31283a1034e1cf446288c717b60bc41748a7915d6367c1c185e110f215346d5871a8c1706cc0b58afb03622b3c1ad81b5153206dc52f80cd011e19dc0d3860b0c0612ac25884a5074629f458686910d1a187419e88710e7a231c5ed82ed05e22b6c44ac65f14f121c606681b103661c7c3aac6a3070505ae066816b112a21c4188875490e306dc0d880cd02d604fc535808f0ece1d8c53e8b5d0d1a21c244ac1b7036203340b5813f14d609fc53e808f036609dc1ce869110e301e45a94755836203340b5813f153e06cc43882e305e20ba459d8a791672367c1c188911b161d545988a7c912318943d54871834e05ac19888710ee21a840db81b1019a04fc535808f0cee06cc03b8079073a0e8c348892b14f921c60db81b1019a05ac09f8a6b011e06cc25584b1074629f40c1c69100ee0e720b5c1b7151205ac03b8b7882d706dc544808f02d609fc0c1416b912218740db8a89011e05ac0c1c8a317e105ae2da8763036e2a240da8ab303622d14066808f0cee069c0d98183096229e45a78c0b112a1a840b58b690cc6367c5ee83830aa217844384891836e2a24047869511212b9635086bc95931cfc25592f0958706cc0db8a5f15f60334047827704fe2b7c3478a7c8e6f169c39b4abf8d1a361a549c0cd1586023c3678677036206cc0da8d9f07062a4c0d881b3158e0da42ea86151b0e169c55f87369587023c36780cd0cee06c40d98143028a367c1c187230ba60d7455a8ad506661ce455fc3a711752ad60da81b315271b8c37280f6951b06c40d980cd1b3e0e0c567835b153e1b3c0d3830d1b160c643728aeb05d247148cb82aa94fb06c40d98b13027e2d620b5c2ed02d62f6a53cc0cd14f22fca30ec0cd036206cc30e4a79836206cc6c94a77858a2732538c1b1036a0472530c63f0d86199252ac1b7036629dc03c8ade94a71d744f940cd819a185c1c9875d011e27ce33886c30d5d20ae13f84b122b224aa3aac6c3011d1bfe2488d1881cf19c48c140cd8736187c6cf80e70e9a03340d881b302c633940d881b302c6331418b8cdf04a218941d08ce30e361d546008bff045a1b4c3ff911b0dfe0a5a3aac1b10366058c6718cc5062e30e41d083930eaa31cc1328cc105a60b1453047558eaa023c33b81b1034e06cc0da882b0e3a2c0455a8b4b17fa16a404b855317d21a243538bf890c31f74469915e90571bdc5f940e7819a06c40d9816319ca023c33b81b501ce20ac31a8cc5062e2d145598bf710c20da42f08bf1096224ac357888904a21f540c4810117b124ae13f86bc90c306cc57d808f10c22de4451c691112301e45f04861836601dc57d482b81ce023c323882b036206cc0b188a319c920ae04789f113e64c0a344c27f09622242073c1b10366058c66281b10366058c67280e7011e0e841cd83a507261a2443083170c8e0ec433992f50ce60ec41cd83a5048a261c31e4689836206cc0b18ce5062e03340d9882b01ce023c323807712522c0c495871d16021a2431e482b836601ec52940e7836206cc0b1863b198a039c1178237182a32fa073c1b10366058c18b8ce3036206d440f82bb058e046c64d40cd836206cc0b18ce514f220ac0668cc5036e06c40d981b5062e299c52a8a5b151a29f42ea85a906d20cdc6618101103d03361cd861f036206cc0b18ce5036e29e4073874d10560e946628317019a29c2545c3b10ce618f253cc1b10366058c67281b71512228e18b8cc4905706c40d98163105608dc65f486199a615e411f8cd690570e6c30f81b10366058c67281b701ce1d34399c22f0dd306e460a44ef87624bd2073c0e70e421c7454640e795161c8c549408f836206cc0b180e7011e0e941cd824b19b608ec0db8a7114ee06dc1cd861f0e9e33943908a78811f039c0d881b302c6336c04784451b06334c37484ef1892114c3c78cca8dd3111433a844089df01b40648c72811f06c40d9816301ce336c11d86290c3e1ba4233839b074a092c047416d836e06d410e8060811f06c40d9816301ce13bc399816d04562b7440080730fae31cc047877c8e671ccc3ebc06d09223372399c1b315be01cc6398095011e21420b6c4ef0baa0d6c21381b10366058c0738cdb0e6631cc0c587d710d2206c8a6806d036e06c40b6481b8b4e1c842c2473381ce06c40d9816309de336c04a82290ff221fc34387210e651fc610e81d48e6706c40d9816319c91ba607381b10366058c1cd83a504962e0c5b9839b0c3e1d3c672872117111b9e977816e8c031f2c27544ef836206cc0b180e719ca1b9c30b839309de06c40d9816301ce3394373861707261802373c1b10366058c0738ce50c3e0e6c3a78b5d16961c8c6cf8b648c032d1438e875d169913be390871f0eba2d7a0bbc1770715093e413915d02dd05b612880bc81cf06dc0d881b301ce05b412781450286295c2778ad104fe12c43008d9f0706))))) (q (q (q (ReplayFast.packedGroup 6 0x1161788710807b06c40d980cd17aa0c24066816b007a050c0d881b50366051454a82f10aa606dc52b8765011e19dc0d387230ba60d740228ad50b4e0ccc39e88c5118e21e45ed84ab096209dc5658ad10d220e72022c03d06ba05ac2e98723061203340a181b1036a06cc0a28a9505e206dc52b8765011e069c02285a515961a3434a8ad1073a09fc197919e808b023c066816b007a050c0a2804506ba174c3918309036206d40d98a950aa61d940d38825233a2c52022c1b3036e06c452b84ab09622b2c3468ad0807b0c243b2816b019a06dc0d881a703662a5c2a982f1007a05042d48a671b3e0e0c2e985ff02d606c40d980cd02fa00f40a08d9f0706174c0db8a670b521b3c1848a970aa61d940d38045095621e44558386808b05ac066803d028206c40d9808f1b3e0e0c2e981b714ce16a41848a9705e2154c3b28677167e01140c181b1036e299c0d38b47096215da022c1b1167a06dc53385530eca011c1d38b20807b03340b58a97036e06cc52d81810092011401e8af3061a16942d1857315ea494c8888af8861b05ac06681b103662b1c0db8a5b152e023c0be8d9f07060da42ea86cf06120bc42a98765034e0c341c488ab115a21e45ed84ab09622bd457e86910d1a0cf21c4c553070f1bdc621430d836606dc52d80cd02d62a5c0c0804915e6011c56c827f0cc22bf20c0c1b103660334047817d1b3e0e0c0b58ac70baa06dc52d86cf06122a5c17885530eca19dc0d3830d07122bf40c0838704ee2b74348868f15ea2b2430a41818366069c54b81b714b606c456385d507122bf41b4818109560e8c55f8af4871309fc2588180861b03340be816b0ae615b411f8d9482fb05ac066839b0c3e05f42d3830c82fb06dc0d9816b019a0e240a08a5b02fa2bf42ea8309152e154c3b2808f0cee069c344417d836605ac0668389028217541848a970aa61d9404781a70c1605f456c86030c1a1efc0db81b314b62a5c1788553025a01243308af28c0705ac0668389028206cc0db8a5b06122a5c1788765011e06c425584a515ea2bdc3488add0d4609dc1c183690c120e8a0bec08f019a05ac0a0860b036e06cc52d85d506122a5c17885530eca06c40d386030956129457a8af70d1a18540be871d0ea905f60a081b3036e296c0d38a970baa182c30184ab15ea1a3430a8691067a011c13d867707461cf40be88c10f7204aa305c1b30b4e169430a868d15e9180e023827b0303060430687af01a10e8e0db81b314b619dc0d3860309562bd4348868d067a18545ed88c70e790e260d881b714ce033404781b30746366413b8271073a2cbc3488b3f09561a94066816b036206cc1c186090ba62b1c2d48309152e154c3b2808f0cee069c1cd861f10f223141c446098736187c3a68d86874f06c40db8a67034e19841d345ff809212bc2bbc7510c190e8e0b581b103662b1c2d481b714ce0c240668a970aa61d940478677034e0e8c36183a78d122d1a1d1c0cd02d6023c0d885ff0cee0e8c35e86c3168d0e8e0d8857703662b1c2d486770736187c445921107131814186c74d0c290c260b580cd011e19dc0db81b1034e06cc0da8309028216a40a18a67153a2d2418686630cbe2cf43048b470aa21d9c60588930fea21e2186c16b019a0c240a081b102862d240da8a9d036e299c0d98b21008e0c346cf8ab50706361c55c8c6a861b03340b58309028606c40a08b490c4a0e8438d430982d60334184830c870b005c8ed430d836206cc57f814515a50c260b5862507422a4c38d416b819a06dc0d9816b15f6297c184827b04fe2b6c53e889502d60c2406681b315f606dc52f827f14fa0c3413d8adb04e22ba41c481b1159e06d454c83930aa60e1409580fd02022074577438582d60c24561861d036606dc52f827715be023c0668afb04fe29f43488b090b620e1c33b87b72422228c39e418182f60604548812a861b06cc0db8a5f04f62b6c0da8a99009219845824309836206cc0b58acf036a2a6457d80cd07460c240bd860b070a0cb4575889114f2154c09481b302d60c240d88acf036e297c04a8ae9012e2c343558afb019a0e0c186818106b60e9c3da460b836206cc066816b07460c2456781b714be02545748097161a1aac1c1876102f62bec1ad81b5153218941d081a70c161e9c53c8739247e1ee4095854d0e361b8c58747a78aa60bc4920460b836605ac0d88acf036e297c1d18afb06b606d454c81a7008e012456d8b050cc629e43b282f10f4d0c360d9816b03622b3c06683a315f60d6c0da8a99034e0e6c30f830c86130e8c0d9816b15f603340d88acf06b606d454c81a70736187c184830d861a1d343678d9f07061d845468a790aa60bc48aa923e861306cc0b58afb019a0c240da81b302d62a641d181b714be182c0238adb00922c143318a7905e21d9457d81b1159e0d6c0d387a7a47e46bc0da81b302d62a6456d8b050cc629e417885530736187c3a686cf0e25182e1d1860b036605ac57d81b1159e0d6c0db8a5f0c4a069c06888670f4e29e439c87ab15d630fc196838a8f4f06cc0db816b14be182c0d88acf036a2a641d083930a7a03f408082d515dd1ce60da81b302d62a64174889115d50e8e30581b302d603340d881b714be187443885b10b5a0e8c587892b14d61e9c39c80d08f4f06d40d98a99036e297c0248045007a) (ReplayFast.packedGroup 6 0x46e6017817b23721dea638c23918e1479e20b87150cc9335e017817b19ae1dea8ebc4971a721acc33083f2a377005c3be4ceb99d61efa8dcc7b3022146a62bc831709594686017851b23f544be3bd877d225d2b7628d8add24d9082e5b8820aa33f10dc46a5197a53a30aa8c5c29f2365460e32a907aa2db14343794bb5802e2ed28b5c6a70cd12e9e2bf842c902b1954801420b974e4b84105881503ea075c140837318ee0c9a8b1c655202d456624b8c68915f22bc9365157862e3dd28a6c48b18d12f3e948820d03ae2f3c0ea5139829a041c14e512fa236200461d512d805200d46ff46b3892e09943598ba099f728ec2238cfa8f7f19d43df51259dd60b0c7b94b5b8e5a0a7c37947338e6612b2565c03116b522c618a857b1992144c8a8846d116244a48a142cd859a2b2a88cc1f925760a72888c77f2289032e18a80caa21b0b0c8d950cf862a421e161927c9e8b137c1e24cfb88da33ea766cd9916c936ae12b8da1847208a26cfc237089219b43f3880117252a563f488131529367631f86411d993666223866c9b2b11145ba4d5d8c7e35726c9c5131b1b12248a84495892a120c19442b5856a196a6c5c56b22c5361e017877c97072e0c14e486790ce0f1a6c1c22f199935f624991508fa31f442ce43a3912a19041d14d6f853e05a426480f7024a04326aec641219d2d6e3be8b5a9a4300d48ed4d1d879a0f1a68dc447077d345e1d1889499c700bc9294cdd829a042414e4cd78f8a0532596ca91222a21041fc8b2c99a70aec9474cd186e609a23d5c7ab078d1ebe2b987ae996b1e04646c859106a2c223d5c7ab099d303e01787808f5f303c24587ae98e715ec8864c5785260a440324c4b888e2fda621c51908c130fe44c83e5085d2d663218b58901f0c545a2880f2241300631f8c0098730c5c1164c2f8c8a19047af4045808a30440954c158c7e3052616c315257130063228c00982b19048274c018c82401a5dcc63f17712ffe31f86411e892ff631f8fa297f318fc32090de97ef15ec8b584e516ed2fce3ce87e697e319047d24beb842e34e25f3c31517c308ec1154bdda486022a5eac63f0c82421a5e8c015046e440a5ddc63f0c823eca5dcc64121d52ed622991da96bb2bc418a8b5c975b0fac1f18c12861b0a3c1864ba980c21ef40334ba388a6494a5cdd12505352e4e62586bc9713124435840a58f4202925c1c14d0f8e20425bcc0190ef92a363be8a8c96d3200440880cb819608b25b2c2390fce20045afcc4b22252d76400822a96b720048e54b598c8218fc8584b579f260c548334b5580661df25a9c519006e47ea3dbc8690f6d2d3e42c8b4d80661e025a3c239168b0c541154b43862a2d0610b81f5256a07ca59fc02d07fe4a6a59ec06300c20fe40fc8a80967714648fd4b398ca63ab259bc81311712cd601b851914bd1e9e2bd87a6966715ec88b43cd879a20c2598c31b25712cbe2f580be96470a141934b21a40e011258bc37903412c5630786190a692c4e2f392d0961f1f9c336c833221e32d45ba43a398d2085c0f981f5074619b2586c83310ae2c2694a83c4960b14bc1fa4b0380561e0257fc44724fd2bf6221843f0bca16e42cc4afb85720d2c07a4af985fa156c8b74af7888e494a57ac16902952bce408912095e300dc3be4aef86820ae2575c57b22d92ba617e80f495bf1cbc3944adda25a133256dc6571d6d2b6693d829a95ab07dc8c581f295a7085c0fa4ad18c5e2b4220cc41907e92b462928c2509b1293e2218d51149d2b3e1668b9303e92b2e10981f495930de435a4aa5976a2ccc0818aa4954f17ac0cf4a9b95362cdc0808aa6958f393c18a8e488d8b1b143564a9b8212041454d4ac3836a06cc0794abf850a036a336c3ef0cd92ae6292841707e92ad641a83c695670f8c3be4a9f8ca63b0254ec6531d3d1e2e0e4878b0fc922b621b88ac953316ec3a44a979926194c6424a95854a2a22549c57b062a44d2548c57b08592a363f38811151307240fc92bb053129f642c8835099a0f841e24a79882a0fca535c4170a520fd2533c5b70b7e110252fc78110b2226252dc13700cd24ae3298e90918f195473f48bd8b6e0ca2451d1231016448244ac41b07e922462bd9118910f21242164881806a1e0243ec2a5174521c62bc9285088e219e9538830907f0c5c41f4863862a216e93d9120907f08e46ae8d6e9057166401e481da2de45c42ad83f090331b241344817891231a23fbc7810feb216461547ab8ad61eaa3dfc489087e1ebe5db84428f57111422047a790aa133a3b8c76123411dae0d7882a8ebf174c44347558ba62202066c357019905b600e816c8a1312842844751835e315a39ccbbb087d07163b281c48def06b443e46bd802a35f234ac45b1a2d1a260dc8d208c3b003c8ab46158ec6205a022c553008918362da8c8c8c171934011850f238118260198c2e8c0b107c68d46038aa6310a2ffc6710ebd169e2f288bc8b4719c43b5459f876620fa2cec5b50c0915de1b9881c82330dd408c457380da33422b6c37d1a390e9e5b88bd08747156493a439d898a216a1c4c37117190e1e2e2886287071944967433d8b921fda186c4b901b10c261d7923c85971b0c333427787220e7c16841838b3e183c2ce41818b761d320bec28104d105ae13986be819b0cb416f8770811f04ac16588190f69)) (q (ReplayFast.packedGroup 6 0x7e40e94111806a13843d78489022206f456e80350caa33ac8868cb5053e01bc6178e6d03b208bc5654855876220b2270c4e510aa4cb2088c6570cea138468a8111006a33aa270c1110cea138401a8ceb03b64cf2101c2c3006a080a675c0031b2531763cb818a8223076c32b81108ee317643b8476b8ece1daa3dbc01718b90b2e31f82ca8d2b19cc34a40eb803e03aa088c11100521edc675867515ba364c03792e89b27122465ac443087e15ac2228cb499d71edc68a4cb5a3f6494c28983f907e11ede08884e183fe0b0c0148d8f210e1f9c3f7913d044a07b2101c775221a1fac12b81ed037e2b2a088cadd040601bc0888f69102e3762088cadd02223d5c40b8dd682234434843842705424cf418b8d93006a1dec3d9878110b20b0c56e91fb238e133408884e309c217542c287b70259080e1018cb519d63f0a99fc30702f2059a65ac203196a34526c5c56b02cd345632a8ff0840734541018d93196a0ec40058639267e00bc6c591fa996b364c01a908723f60c1c2b5803d0f7d043e0878cb50531080e99e8e87005e080a99ec035040534561d88d15001535e62c884429a2b18e43d7933d0a364d0c31c87af1fe2080e00091230eee44043cd823717a21af46bc822904560a84151826f03be0d6468a8202a68700d481c533da67a00d4161910d0f02471c14f8859024a13349a0c4df01f14cf631c87af098e03f429c82d720720b1c4ec5339862e40ea99bc25717b136561fc8d949a030084680532789120fca991c04b011138de2b98e36a63f00746fe52ab82d24cc2920c01b1bf938de03687be966b194c7fd4add802e2b7401b851926462cd471b933723f538de56e8e37264600dc28c878123f620dc2b5857d1c8e0ffc92983ed088a4902941c44508da10ea920c46d0cea10ea71bcb4315ba195c92092830c8a004c32b8e37043a194c7035283803249163298fcca4832b7432b80370a324c8c99e91fa9c6f00340eb81d51adf0a7c1178cf9862a0a6c40691011689337694180bc996b0a7c09280f898f3049407a4add802e2b721d1c3a31add2f3e3228bce95bb33e407e84c7255631e456e86411ade32d498f851b058e48bc4588e38996b131c07e86411ade146c163922f23720ed49938cb495bb31e467c92ab01fa131c1da8d1719ba4c9c98f8add116238d266ec51b058e46e498f8add1b7532d698f8dbe98f333e495580fd098e31e43208cb51ade337471b4d6f98d2225420d82170bda19ac2ac8536996b03f495584c7076a205c9938cb5248931e69558c79196b00bc0bd8c0f0efa1dec64688110f66137c18a8cd705b235bc14d4c79a55633e407e8cb5248200a471b83a718f239fc54a8ed2a48322c43c0924121c9337618a88b119ba4cde2be90e89c6f22c471b4c7998d2106c10b81f315a602d41b98c7905a932d607e92ab098e0ed440b93271da636f42728cb4a64f1ebc8ff806d091619cc1f98413082e14dc30785e508d610f2922ced7248a36f2955d3270a360b1c9178cf9255600a4718821703e609449474add89ca2b72993ccf9062a4c9c861857b19ba4cda993c31519f24c9c3be8811053a0aec5698e2f19ba15f486b5337968638ba993c02f00523adc717801b265133e600b8cf8a29b15ec8744cf9a67245349938315266e146c16391b919f215ec74492ab22b244b299fcc7b0f7d4c9e99b851b058e46e4917932718d24aac0148e08a29b433c18a914d208615ec66e8d811c0d453618a914d267b15f482c514d99ae3374748914d1c0d4cee882913ca6734ce428d82c7245e433c81d5339a19e40e299bc03525554cd61d7838099a707cc0fa825119a532d60148cb4a667095c94747ab90b220d43d55331853e03ea997c21d07954cb624484cf099a15ac289932b87ee3462983d139260d4b86634841b042e006c970532983762d8e1d88b62a64f3a4c245903a8f5f01b43d74c138a2e304a992c0311ca5304e00c8c12a64700dc95553218ca63f6a98fc02925552b7618a8adca63b1954861531b8efa2d9298cd101223630da98bc6531e194c560d481ad02154aa67e692a91c0d4c4e28b9010a62312442ff530f8ca64242985c0190f014c1e00b8780a603066c05f52ff84ca17fa59bc7090e062cdc14e52f98caa41c25add11b116a0a6c5ad872899f30b1c67c52bba5760a72979c6c30d2d4bc6338869ea5df15f486252e99ec219547a852e183e62efc03252d984a24b5e3a989f2a5a309441ca52cf8d8619a259bcb370e554aee382872aa56b363c40852b385ea0b4a955c51b058e1dec8fd87b3223604440a2926c883314a420c5205862e4812359c6c30d652a5600c84e5152a32322cbc59700794a9e10681d4a21b00d488652a5862e421a94dc5bb0d2d363e0098d8ea52b112493f527d902644e2065c77d019549de01a802f1d19421e01a9086a19f00d486740cb902220040655245863215f466ec029250e1dec8fd87c322363372921c30122dd49062728c8ca47f11241df523d8af244763c091fb1092447291cc449046e12b2584c4e5161148d618b927ca46315e4916c3172285454e396869e8a47454c2915221862e44d290cc1e705394446015912e905700c418b911086470e4c30f839b064620aa903c57b208947a655b81d88e1f47a43875205a4da00bc93d4cfb906a212467d5125858e44928ffc48b22a1) (q (ReplayFast.packedGroup 6 0x4eda58fc393063d29be007877c94af003c3c04a498ad610b4217846d14ad205e00c81c881ef292407b93bb09a3164c52e40f7949229bc07b8b1f1a56005c5248d370b2e15ac0d881b50ae6047463f851309a221643c08027102e314a58fc0f7149234dc2cb856b036e06c40d981b5163e34c42b980eb18fe314c013800f0f02216401180f5023a137c87d4b1f81ee2db46778b4f001e2c7a5a7c0f716da33bc01280f71a6e165c0d981b501ea1f5c26f8c7f169e133a5b6c39b074206cc0da81bd00462b0c8c880f4963f314c5b88b1e94e311149294a4981ee292469f8d3081ef03dc00d92f481ef29c452e8a49036206d4685811b023a03dc26a8d0481ef0aec07b4ac180d62db207bc1bb076606dc0d880e71ada03dc6428d3904ca083405e8cf500d631c466740f798b22b040d981b5004e49ec14e8299060e0a7c01e84d301ed2b060098b191a9129c697a801b14ba341497a8d0b036206d408d8a7109a6000c9d982bb001a06cc560918b01ed4a9e32292a6a5eb297468281b1036606d497a80f4a78b0ae456152f589a60472682c39b07262e5e190803c963306cc0da84ff16310f3e1e784da959b194c6824ac1805a00cc6204a75a242004493d4a6f8c4a185c2998a7094c7103c5fd4a5d864606c40d9839b07264eec190806f02bd0c8e30b832294b3113412b8b9694af06dc0d88a5d14ea295c0418a63014229ba52bc1b7036206cc52c80a114ad29d60d881b300f6025c03c8ac094bb297403c8acc94bb06dc0d98a7501062972004c617036206cc30f8009076616540b0417da5ea0c9403593b302f94f0e3298c669b23146428f8d90a5eb4bd49dc53c18ca632da69fc6531a7d4bd69d5817d25ea4a429dfc42923f54bd600193ab02fa4bd48ee93ab0d260e84312871b07360e94165824aa5eb07d40e68ac298f7195c653417d98f6185c1cd8629074a0e4c9df817d09364bd29dfd3b900d60c929decc9304954ee65b6832495cf0b0c69f4acd836206cc573809515994bd62ff824a98f731ec192c6170736187c1c98324992719c497a4c7b872631ec046817d0c2e0e6c1d28a53049531ee64993b918f54eee30b839b0c3e0e4c19085950079324e0358c7b98f6195464953b9836e06c424b80be8b2f185c1cd861f0726165a5b6c1b103660e6c1c98b6c864b0c942cd803ca75f072c3f387e3221e44049d7842ea7570e941cd82448b2f0c7c2cb4b9587360e945ca533b806200bc64f52fb803206dc0da925300020fe489192fb00d11a2e015933a89df0a7c56141cf876a06c40d9839b0c52187c1c98463039e10c421993bb0079073e1cd83a504961a2c30f8629076a118c1228617036206cc1c981cf2756000c22184ef0d960c849dc53ab876206e41cd93aa8d27008415b8ac2839f4ef41d2839b048a073c12586910d2618941d09246a77b187c31483b508c60ec41d2839b048a06e49d5c3930016209c21a93aaa777058418f53b982be16629dbc1b7036a018a9dac6250366187c0da8ac301ea0adc28853b3836e06c49d8c26501794ebe11593ad8ad60c1c01e53ab863e00f259ec1b7036a2cf2072c857221e03929d4c5050a160ca29d2c0210c8a4e929d3c44910cd4e961e58b7d03b14e8e2af871aa74315ac11f52758ac649d29cfc55f09b11d2e3a58bc326f21d3a9cec55b0ac213629cdc20d07954e6614780dca72f0c6c18b8f528fe319143f853958aaa1704194539386ea047c0cf52ef869a1d328ecc11f034122962ec871f0eae476439d486990d23e5497790bc90d321a4866857f1f2d21a62bd85791f3d209e1d888a48b0b209c434858488f30f7423c52e3a5c61d62482c90d12032404482800aa723006c675538f83760b42482c8ff044a240a480c901044a2412486c90b121a002a9c6c34f04894e2e144824496470dcc5915389897e118a4abc28b048925564ab895500150ab6460918905594e1e32881d4928b250c4a2800a929f25344a7800aa70b171c2335383a2aa23029c0c3b726dd4d862629360a6ff0dd4959537d80621df29bdc34f064e0a249bd52cd85124b329bdc28b00c14de627c935e859f098c167424d803604bc1265377801e2b2a8d3c0f3234e03e2552c65521d12a6e54d8aa4a6eb190c20e8668a6e716dc2f48328a6e339a475d857f1d954dbe9b793710af615f48535371a15e15fc84f536f9f263e2c2bc8f88a6db46647b18f5b0af23d628ccd1990afe15f47fa536ba34a3bea5e5c02517954da681f84532049481e903904d1eda15fc81e5207a40e15f42bc8f6aa40f481c7ba535794ce4d5a9b3c5b90862166a9b2cc070b314d8e29c85370aae0fca404c80911a94d8614980d8a6bf1b2c26d535d86e60a1c193535b8c7e1b0c9acc69b0d2e0d442e0874ca6af155452753558b6e15542f28328a67b4cf48e05353897a19929a8c4b70cc919ee50c86890cf628529a7c00501f145f68be86f0a69b11242164135826604d49a5c66b2693199414891bca68f0dd416947258af21c929a2c0df06420dbc0b05343822a14da99ec3d9170a136a996c1f90f154ba631982fb05fe19aa5ced1c107aa15545ce525f847a26228b2c63324bd364e0af85eb02c933ae0dd800a996b15f466b4bafa2ca2eba088c017022130be18b8de68f5713943d541118cae19d40889087062e138632a90d683a7095c56581ed045e) (ReplayFast.packedGroup 6 0x1b42b98d31006e46ec4008cdc861300f42b581b1036606d40af84d1000634d407a80170892137c433405d94ba0e6c1c98321007a15ac004805d09a22b040be8309064634ac69a83a918fd0c8e0be8009007a15ac1918d5f1b12325c1d4c449181e221a191c1b703660c5c1918c811912112453d8b7286470c5c004803d005e1df43bb88011022210c116926d04a229246c24309802e00543748cf081d744a48da4075801200f42b581b502ae207c40087ff0f8e446c0a69139020204243be8aad15620ef42698aae80bb0c941cd8393064200f42b5800900ba34ac6a28cc5002e0c6c66b8c7f0ae634c401b877d1002055c349823719dd017600483250d9600f42b5839b00ae01746658ce5002e421c66080750e5a1d2c39486470ce622dc1848af1199d01d636583b307360e9403a93bd048901d603a8cdb0c8e19cc34f405d80ae0c9401e856b00120c8c0758d5f075201f402e87290ce6454a03ec8b711721f1c3c18813029608ac89c807d0ef90ea61cd83a50d260912075c32500ae0c8c1cd83a501d619cc1d48d2d04890ea602b803d0ad600240db81b30d3e1cb42cb86dd046e0ea236ecd2d1a11165e39488b711721f1c93e91ba81d700f42b5801707360e94125807501d608dc3748cfc864700f42b5839b074a191c327824b00ba01d467e8237002e03ae0048cd7191615cc5ae8d6c80eb114c11d8b7280bb00240d881b51aa608ec40f8b2502022a8202bc315062e3392004c0f700ba32cc03a8057001211140758237193a309c27e93ba81d703dc02e8cb30012111403a864d00ae05f46558cbd0c2e187c075800307b213f465685950af22952075c057277101d607b8057195600242248ca280af015c58c84d10645015e07b805d1966015c3658a5c80af03dc02b800700e9015e07b80572782329a03ac05d196600246518453195e191c54540578012111407b8ca309121e9a004c0f7001232ac33a80f7001232ac1d0839300ea31bc0758ca30dba320c622882d25f64cec0198597194e4c9c02b82d503e920b607b807518de1b746418b7b10591b7607b8237193a03dc11d8caf01ee01746598d2d14b903ae36e80f700ea31bc0db81b5196e08dc07546dd81ee327401286dd045e4a9c416c0f71a0632da36ec0f7196e01d463781b7036a03ae6418c4501d633fa2cbc0f7004e462c5428c45167a328a13cc237045101d607b8009195606dc0d8806d276203dc0048cab0ae631ea004c39b07262e5c213832501ee05f40db81b1036606d42b5842d108221243cc87830012057c87d800318de01d400a8237045218740448c4504f2026459e8b271652328c07587e080eb03dc02e8cb30d263272004c0f700ba32cc30b861f0b2a1b2c1928009060e01d411544398c8e4c0a03ac0f7046e08ec64e8c93195d017607b8439195601746378c99053e06dc0d9839b0c52187c1c981b50dba32740108ca1105a326c18f8597062a33e458c829b01ea328c231881109be1124541883300ea0f1a416c0f700ba2b0463746dd836e06c400a823703961f9c3f1910f220208ac114830704a200f445380c2887303dc02e87d718dd017636e882d087211b464c829f01ee21cc651805d19422a143be91db10221114224829b0f4e32ac037831519352a1607b80271a15017607b81b7036a2f440138c450036018403181f907f20172439c6dd105a326414f80f723162c6465687810efa216440884cf0ad600f4183829b19411b7607b81b7036a005c00780150db920b626f8d368f4f03dc224845319564b6c65744399a7e06f407b81b7036a10e400b800f0dbb3414651443981ee34fc6508b6d036e0e6c1c986dd19361e9c65583b1063e0c5401e8a85087220b23d3c0f71a7e1b7464d81bd1a6e137c3d3887319451e9e26f80f7231613fc3d38cac90e711241e391db1a4620d236ec6dd09a306c40d9806f09a2058236ec0f71a7e34dc64c84df053e05f46b088411092442443986dd0e5a46441e38ca323161e028c8c0f7195611142268caf0c964bc26b0c0f719560e6c1c9842f0ad62e5a69fcc99053e03dc64e80151a7e35840378237275e32aa69fc0f7193a005464c829f193634fc0e587e32202055c65e4d3799320a7c07b8d37193a2aec00d8c45004e2f426b0c015036206cc0af8307046e358269bc1b3036a008407a4b6d81ee0324622801b15762db464c84df01ee0324622801b053e06dc0da80eb19460184031801703f20fe402e8d3707892db607b80c9188a006c5b6822f0fe234fe07b823719392db607b8ca70066032464c829f1a7e2dec5b64d3f802a440a69bc83501ee2dec99d8780993f06c40d98d3e993332640108ac2993334dc64c8c9f01ee328c2298caf0ce61114367839b0c3e4eac3a6863f0d3d327e07b8ca3089232aa64cc0f7193e31bc64c8d371946005c56183c7003620d48e48c44993f326469b80f7194606dc0d88ac3000602fc05e846d193e11242488caa993f005c07b83c71062210c64f8ca70ae610ac6554c9f81ee195c1328c9ea1f706c40d990faa31703dc0db81b5004e00cc62280eb194d43ee035815e9a7f164c3cbc06f02c106163cb81849a6f008c5614d2381ee4724685cb7b267534166228b7b01d631ee63d8c9e990b03dc6658c8119ae328a5b6c657193d2b9e5738d228f271e4c02840f781ee34125a7c01f0842)))) (q (q (ReplayFast.packedGroup 6 0x11247fb4aed837218e4319869f06762b9c0418a13046e3ffc7fb857b0af21f463e8816e95cf020c50c4acd846e4db2562c93d0cfe24ba561c273190d2b0613f80d09577008c27f80089563232435a4aaf906a1fa44189101155b08dc5c94aa1a2a235942f38328952f15e491c4a8b846e072a542c161068a0c82541d1f5173214bc53585e714d235942c48328950304bc08e4213a1be0a947fb420f841e084c1934a7f896610741ea4a7b8bda0f5425987f094d3136458984dc94cb1b2c27e800894bb1de41154a5588360192527c5f5016612e40d1839101b129267b589ff8caa3e9a4eacf670caa3e42480d0030caa3f1a45ecfb1062e3df2453c8a7121a20844fb48a7914e24041128821132d229e48188211361227e4e989d50015002600484d8910f27f44ff863c90cf18bc5cc852f07050026004933c905b002459147f180122e723ebc00927511efe00493948f5700249ae47a780124d5a3cbc009149d1ce600493728dff00249aa462980124e92312c00926f5188e0048bce892b002424a461f80121efa281c0090a05185e0048bb68483002412045978012316a2c0c009170915ce0048b7c89a3002439c40538012014a1d5c0090c450e960048580874300248f7439b80120eaa194c00906510c9e0048326872713944334383801245442f38d6509b22b4445e432580da1bfa184c025270e19141c186910cd1073e0358197241d030e1b980c2836f36fc6348eb883631114610403d97e61872004c00909a200f20a3c81124d903de3c088490b2e10ba01ed3bb163200f2004c1cf19620c943eb800880eb007c5b14009839e00f418480f70ca6002403a8c0f10b2008c58c8d670a36133426f8aba81ef0024184817b007a06dc192862501ee185c0e7853b00ea06c46ba8147163236448dc8a6900f2032403b8b5118ce2cac5ca8b7115cd0c260e78a96857f11c42154233853e306a0e7c03d064a06d6244922a83670944014914682db15e4216414991ca07744704075807a01d400a800f169e313203ac16d007a2c640078c5f18a6002407b86250c2e0e841c982d50a6e319c28d82c7036e06cc576807314fd015e3618698807b05242688075036a052402b839b07260c7c1f98431007901d60a48057074a06d42b98075088a0fe420d82bf24a506d602b86290c3e11ac02b8075039e06d4325823300420752119c1b50612083467b41b5861233d403a8057002e11140db81b50f2e07e43d582331a26494c0ff87a68f57002402b879700ea005c22282370f563164014928724a61e6c99147ab81ee0e841c982d515a51e9e5b78c588f2f01d40048057088a06dc0da86bd046e1f9c5408d8f07f2316400d80628613015c0048075039e06dc0da8037074a1e0441a83090e961e5c1fc8069042e33ca3cbc07500ae11145ba8acc8e9700743f84309874a01d418483ff27850e9600b80748613002401b807514e2015a15fc74b0011052602b86290c3e118a03ac61f0c52015c23180750ad606c40d9879700ea15ac01e839b163d01d603a8d4f00ae002407b83a1036e06c40d986290c3e0e4c2318c9f199605240068015001e33c46958c5503722d8c5b88c811a1e0b440bd82c3158a01cc53241498c3e18a402b846300ea353c64f83090fae321203ac057001218a430f846300ea15cc6a480370a3247ec0a48ccb0c3e18a402b846300ea15cc6a48009002a003c15f8cf11a5631545b88ced1a1d05261d2800d02910e96004861f0c52015c23187ab00e9052630f862900ae118c03a806d036206cc0a4815e80eb015c03a8c81088a08bc6418c55098e0e6c1d2801b276a091203ac61f0c52015c231882d00ea10d401e8149860e1e9a03ac82d0c3e18a402b8463029215cc6a4807516a600220a4c82d029201d600a800f00ea33c20a4cc810292332c15f8c848293187c314805708c605240d881b302c120b602b8445105a320400d802118aa33c4439c237190520b6006861f0c52015c23180090f5715cc5a98d488f4f06cc0da8ac301ea0a7c26f91351a5505262188009005e47ec289851922a235220a3c009005e1dec3e2817b028e4eb40a4474b805200bc62047318afe335a36ec06d18191a4e00d8b628b2f02848a344ef846e49ac35e43a9846e227a191c01b01e90c2666582bf8636357a119c009006a00dc6894149805e05ec0a441a78f021eaa0bec46d222d01f60068cea80bb2ebc3bb4057861201741cd839306420e840d881b300ae057c2688ac1000605f456182b90646005c00780758fe2315202bc32500120c2430f839b00ba1d341c98321007a15ac03a8d571996357c02b807d15be354c33980ff19e200843258ac31ade1a7a07fc237101d01d6192800914ba0e6c1c98321007a15ac00b80ff19be368c18a8cd700ea421c64782371a3e340499440ff864a29741cd83930642005c00483b3007a15ac1d0839b074a0e4c02b9087034e335c07f8c971a4e01b42b99329272235ec0108c6b006e29d48c641a787420e6c66081a718922dc400d93c4834f00240148d8f14ea204465f829b004213ba07fc017001200f4843856b036a165c03a807d19ae1d8c39882330e56069c3e391bb0296053407f80831559069e00481a71002204411691b506ce0afc614430987360e4c190803d0ad600240db81b11a5635141848325198a0c6c00b8cd718fe) (q (ReplayFast.packedGroup 6 0x1f243ea85090a9a29444af89b3192a023404a80d911ed153633f86148a13286c4a889a5192a023404a80d911d50cbe1a0832106d60dc41aa870d038a0b842e580df02ba162409e80730c32183c2d08999124226144cd8943067e178466180fd021214dc4c842e18e1a07140bf86cf00e616842e385bd02e6038406f8639000e1104319869f000a0f64170883f130d0b8631d84db0c7218cc34f800507b20b84506899885c318e4319869f000e110431d84db000a0f640dc82e10a122c645668a1285c30ccc31c8007088218ec26d8633000a0f640dd898b132623fc4c7920726de1c842a683b70e76262445d88c11096217427684c91322195c43483ef131a174424f842908e905fe3868073038a1684319863903720b841a585c70b7a05cc07082b90d3e0e3c16e82ff05f60c7c1978999132623fc4c78987132e1c842a683330da205fa197c6390c76001c22084db0c6600141ec81bb037221dc506832f0a12230458c87b9141e284c4888971240e4db42a681ff0259283631c8007088206e450c8a41163208f49b648778c6600141ec883f93d2283458c432f8c72001c220832f0a122c6439e87211425142631c8007088206e411e867f26da284a170cb2310ee06e40e2800501ea0bf415c834106560e641c6870d00e618cc0038509180e0b82284cb2310ee06e40e2800501ea0bf415c834106560e641c6870d00e6001c28485b905c329040b2899313e21d8c170807711e50b860d5861b0c1e16840dd80dd025e016416881a112ee276c4ad827506ae0b8409f81768a13142411d883e941b27e433f89e8907f14240398005164606e40e280f505fa0ae41cc829f0c3601fe4c581b900f2114c226807f11be036436e90a720ba20fc7f045098c7218cc039870d0d3e001459181b9038a03d417e82b906820e6430d85091316263c4c3807911be037402d8989076e1f4e85a831720c1142631c863300e61c3434f8005038a172c59181b901ea0bf415c834106560e641c68a3d0c36183c03b808311d6286406c80dd00b61d8c284812f027a04fc0d089508a1318ec31c8633110e06ac2d0800702de2c9c3e9815f0b1202cc0c783f3141a2c542848a10964721dc0dc81c5000a03d417e82b906820e6438680730c6618e44908937125216e4603869f125e2b145918b270b162c62593c1b9046e3d72591c00501ea2ca45918b2712592ca685a831920c12c9e4978b2900b62c9a594c61b01ba2c9e03d88d890ef21dc31c870d00e618cc02b4b2582862c9427288bc90ef071400280f510ee186417e871a95d3195c4344877800e06e40e2800501ea0bf415c83410ad60594386887715d224ec49e86d112652ba60e2870d06822ba41c680730c1e050c593899916521c8c3ae8a50965306e47db82391ec52c9e0dc87211f6e3d8c11c898f0da2265a574c9f913ee1b444f64877800e06e40e2800501ea0bf415c83410ad605943868399071a01cc307887715d22c944c380070c7215ac221861b0922036403b88e6964b050c7dd83171f012ba60dc8921127a24a439090f3047a403a43bc0070ad6059431d84db000a03d40dc936d15ca21dc490893d12521c8411c90f290ef001400381410286253c0d08115022621da572cfa51f5a15e47dd487793f227dc4f689ef139a1324172886c8e1b071400281b9069a17243868ae905711c362dd8639000e1714220863b038a136c2e480730d9e1b9443b8ae50e1a05841b781648e1b06ec0dc80df0e192c8e49983b7125d2b9631d81c50b76136c2e28073069a172436786e5037221dc31c800708820c840b281bb0e1b481c9b6870d046e2482386c237131e265c4c3854b09d61f348d786550e1928f604189e890ef264c5098083126d1dce02f91bc8e6f01dc03c898a8db718e43584349837209220f0c6330c7206e4591824880e70d242d086330c7206e41248957048a19dc1c8826b073e0a3415c86cf0e821a5c2e385b90e6e01cc51e8a4111e60cfc25886db0e7d01ce1a4918f0372255c1248677048a0e441358281051a0e7c15c86cf0e8218e431986970b8e16e422e87370356071400280f50c761bd4117829f0c32183c2d0800700e618544be8a2d11ee26cc52284b10ece07844f081dd10ee05843b99343146d1dce2e784c90a821dcc43748778c761bd40dd920683c326cc47b81bb000e09dc08b8113146e02f40b0895f0992025473440738c761bd43078005000e04f40a18141063e239c4a780730342044c0f04737926e24f446c893910ee12c439b86db95ca230a0e2c6330c7206e42df85c10db60714124834916471a5c1468244963f00ec09541e1827a06ec0dc81432332481c4e6896d03c2440a576c1ff12d921de390832112511b6e30d860f0fad071657685c3124216fc4c5807911be2c7c2db89930c7218cc2e0869f000e06ec0e28449085240a44c68bbf1302095c75480b3128605840a08f8c838b06e431c800714ce18cc2e085bf0d3e2c7c576898b1626170c490807f0b6e264c26f829f0b4206ec81f90772142113c0e587e70fca215c88d88770a1a437c27d80e910fa436447f86db038a173c2664b1f95da17044cc85bf1316001c31c8a670c36183c28687d708a61134851872f214d2bb600385c30b7e16dc2e0863914ce186c30785a10fae13ec11d86390c661a7c576892f163306e411b8b139fca) (ReplayFast.packedGroup 6 0x7f634b869f051a4e320fdc8010f8e052a0e2c15b0b8e18e400385bd088218ec2e184db0c6600141ec80730b921bcc0dc81c502e6092419d82a5042643ac7d982370af6264a0e2c0730372092439e415b80e6001407d81c505d607f4039815b0b6e07ec4e289cb000e26e40b281430e423eda0e2c1fd0c6618e40e285bf0b6e1a7c188807302b60bac0fe81c50b6e27144e5833f0b4226e40a187210fa1071617581fd00e6056c0e2863b0c6618e43798601138216742a792f300e618ec37a85b908ba152a2cec07302b61cf22a7c1b90512153a2c5c1b90a9f0d0c122454b938a001c4dc8165164a4dba0adc1fd00e618ec319916d02b607f4039861b0c1e001c31c81b90a961c3453385bf0fae0cec1528213216208dc22486888a9701cc00286330c720b8434b433b846e20fc34443378c6619920adc2eb03fa0714148815b066e0c048de805911ee06e403c8077143226643488248866f01cc00280f282b7071414882eb03fa01cc32f866102b6281c19d833711821ee42a5858b142d152e30d807911ea4e6401d805912360ba40964337866e16840028633000e18e4177859d0e7e28ac1528a670b7e16dc1ea8a17147e1c844fb84eb06861a7c41f433b85d607142a485511456246c2df8301142e46f402c807911e90c461a184ea82b716840ad854f0aa6152c4878a01060216fc8de89fd00b201e447442eb838a01cc2d08925062207f449e865f0cc224ec496854f02b70bac0ad86d327050c460398925038a18ec31980070c7206e40fe893d06221a5c34c85bf0dea16e422e82890de624cc49b82450dae0d0c0b2892915ca1c8418a908e862301cc49281fd127a0ce449c81c50b42001c31c870d14ce16fc497831109520e641cb91bd0f1e1ae444592110e7e0a9441f431180e624940fe893d000a03ec28685b7126e13ac494872121160a9487941c580e600140e285c101f5091e1a881b90d1e0a3412341fd800a170403980fa838b01cc42e85b7062207140fdc4eb06861cf20e2c31110ba16dc2df8639000e299c0e28633067607ec0fe81bf02fe1a7c4cc89211316264c0d586bb132626644cd871d01be422c09e82a50c291aee19c87630b421aec4ca86a50d4626044c6825704aa174424f842917b6213c23b46bb867212a435d915b1116095490889810e7e1aac152898d085241da275c00726890cee11b817f12c50c4642e85b7038a01cc0038165062225a44be891f12da25dc0a187211f0a0a9419d431180e607ec0fe84eb0e7a06fc18889868e7b08dc4c144eb8b7e18cc31c81b925e60922188c0070b6e05942d0832d06220a9418a83170a1a3eea188c00702ca0c44275876310ee24dc390873d1a864af243bc76303564714908915d0b3a0c6c0b744eb927a29040d5814309d6331c8c04313893e10a423b431186220c4c7c24601800a18cc22f83d8867706e403f813d062a08dc4b6896306860c7c1c88244838b01cc0dd81c506761c34300850d2039180618a8639000e299c19d861b0c1e06ec28687d709f640ac82490410af648e219dc073000a06ec00386390676406c15280fb09f6137c5339047152640fa19dc073000a18cc31c86010d3e0cec07d81bb0c36183c003863914ce405c3eb84fb202640642248bf6867701cc18a82a502fe26e20e2c0730376001c0e2833b0c0207841a1885d0b6e05947ba8f65062e0a944dc485d80e61c3600280fa8c0301cc2c5c00505c10cee0398633037618e411b898313320a9436b901b131e16fc34f42e18b7e03ea0e2c1c500e600140dd904f0a1a03ea0e2c073000a18cc0dd80070c7203ec28685bf0b6e3dc434f816502ff0d0c0f0407f92fa185448f40738b160cec18d807f0b7207142c5833b0e420b8449b8007065e0594039817f0d9e21dc33b861486770b8403f85b900e60cbc0e286010676001c0b2863b0dea27c4494870d10ba117443bc23b164d21760dc8acc8e1b27c40028007028215b44a7433b800e059449f8a4313f6050c390833a8c030714170807f0b720cbc2c5871f0e3a27c22c5c073000e0b8403f85b9065e059431d86f503720cec2c589f1047608dc9b6845d2015162e0dc8237062a3f7219dc1b90675071600382e100fe16e4197816500e61c340dc893d13f229040a181c514a21c8c19dc2371ec5071638681c5145a01fc2dc8a41000e0b8419781650c761bd44fc893d028622f42648a3700e601dc47b861b0c32183c464875d0ada14dc1c88293823604bc06e407380fe16e4170817f0d9e1c34039829313310cbe003832e8527001c1498987065f0d049a2429393262484390860d0c02231203fc2e10e1a01cc0e2829f0c360014319863907b2172c34f832f0676262c4cc8921130e01e446f858b0cf22654149807e8b171f4c224885d211641dc18d858b1efd217618b83151f6e162c871483fa0c2112483b433b8e1a0b8419d8ae712790cee19786390c6601cc386869f037220fc4f4823b06760c5c11b8fd8907f19fc0e2870d05c2001403986390c661a7c2e5832f07b20cec41f8b190b160c6c593483f810624a239dc9e914361c7c11d833b83720cea284c23b067708dc805432f8c7218cc039870d0d3e001417081c50b960f6406f858b065e0cec4978ac516310cee197834106420db41b883910e1a071417085cb01be057409e817f0d9e186c2d0833b02de))) (q (ReplayFast.packedGroup 6 0x28fe78985171e2d28b638c871706060c1417c82ff12d2286403983290b9a23f44b586390be217bc2f2894112fe25dc0808361145a25bc51ec65d0d5928b63b0894112e600ec0d6863307f2154402484a10cd22374401808d031a1f6c3ea87dd109a209446984cb0ade11da50cc8fd12d601cc0dc8329074217d42f6897f023623d44ba8a178e0e283678e8efb054a3d2a500c4b9096a23744fec04912dd272e16382c31c0d265e025890e8e77262c39d8a189327276c4e2829513e125f6023804d11d1258e6ea8dcd05d637024a8d0f90d6124ee0dd83171c1124e62a58328926f25940df898092630f74434492d92d601344e7491f92d604144ba48f7931a0f744c848f591ea2764080895891eb040c082894a918324b449a83dd1261222e05a90f890ef17b42f786b490a33c0c78685171e0d1f4647e81dd1205170618785e10b811cf60dd92b28b830c5418b8189233e1d5a05bc0b70932195c05b85e70bea17b42e087d10e7a2144091850d07ea3cca428c1bb000e0b5c08e85c905ee0b4c1b589a102ce0c5418b8fbc8fa306ec4288f1d024604741b592c68b8302dc2fa861300e618441d085e70b82195c39e888b092641c239ec25709263ada2e0c499016f18ec0dd873d0fa2454446085c10bd617dc0cd819709ba0b5c43b82c313b2276c05b8f9d0af6432a05bc2c30c7214647d78315016e1ad243bc73d0b82066c3e891510b8517063e891510e7a001c06285c90b8206ec3e880070e7a03142e482d704a2230404685cd0586252c5ec835b060e0c5418b818b0fba234c3ab89e30bd221da460c7d11177454442e47d18e7a001c2f285f10bde031412887d11116213c428c00702ce2142445c1bb01fa0b5c00382c313b6252c4f18bd9060e1c8c0a2887782ce3ef23e8c0070e7a17c43e880c48b831704799485d8cae41c23e8c5f10bca001c42781670fa221447a78fbd0a5a0c54878857b13e1213e00380df06da2a123e8c5f10bca001c0b382eb10a23bac18b852d13e215e47d7473d8376001c31c86570e7a17942f885ef0fa20944356828719a209a41b68167109e21741758f9d0a623baa42ed0d70a623d3a427c00702ce213c428d09105d63e0a427c2c313b6278c4e6928f0e463ef23e8c73d0bde1f2e31c86b48e7b195c8a88eb704ae00c40dc83bf1fe11c3640c86ac8d77105c194468f8c761a3a35cc63b09ea136234fc9d907ba273a348c28304d11a3e2ae855709b1180624083288b9306ec08e92c9024514360dd8f0d0a1a170e32b8f328b8306ec32b8f0c8b4318ec26c85e509b5167620983288a9718ec29591510bce1372286c1bb1e1a1434015841b1ba514361fc840f08363ca46e980130892494a1dfc237002a214219dc049008e26ec33189688623292c51686d513950b86002800713e205044a741fd8c6612ec9a941c58c661594180934882ff0a248de4175a726068a0adc347064101ce31c80730b8218cc2df817502fe1a7c0038a6709be056c30d860f037606e40e28fc91fee1f5c27d8b131fca3ffc32b83bf1fd90716039850b02ea05fc31c800700e6299c2df815b037208ec4c58453089a3f820bac07309f605d20bfc0730b8216fc0bf41758c72001c0398a670b8616dc0ad8165038a07844f8407380e600142e48073000a05d407d41e183720c420bac63b0c66056c00280070c7206e42e385bd07b2110426d81fd1fc63f447f0817302ea3d540f083150af61a7c5098d3b162507f617081fd0c7616f426d8639000e171c2208633000a0f6403986f302b606e40b9817503c21a7c7ff90071eba2c4c5fb41fd8c72001c2de85c7088218cc0ad81b903fa3fda170c63b0b7a136c31c80070b8e110431980730de6056c0dc82e11ff23fd42728453141d0b8631d85bd09b618cc2e380730de60b840ad81b9088e28645098a0f0dae40040b9857b1ebd0b862d0815b00e618ec003863903720b8419d85c70b7a11044e284db02e64db219dc07305c21c32188d39703723f7418a8f6285c3056c0398007037216dc2e182e11372152c0b28315062e3d8a170c5c30b7e16dc319863905c20c4434f42e180e6170c49285bf137a0d240418982838b001c0dc816526d9056e03981b902b619dc2ce8073000a0b840ad8239038a0a9433b80730c76001431980070c7206e412486890b42266433c8995067614341ec86f308a6428c22085bd01f5143633b868908a606e433b82490b86248431c800714ce1cdc46f839d0f1e1434851433b8676056a2d0c073000a18020e2c073000a16840e286018b8217262e480fa8b43056c33b807303721676124823913050b862e382e0851b0a34358454b937224944e58007138a05940a187211f090cee33b823d089a1a22175c57f054f0c6c4f841c582b601cc0028633000e18e40e280fb02ea171c2de81e107b21104153844d08a64172153c239131507160e285b70b8616fc31c800714ce056c30d860f0a1a1f5c27d82a70e5e286452082eb20ea08e42be89991ef60c440b242eb888e15e482f42a7a0c641e484084470af2284a0e2c1c50a1a423a0e2c2a9054e0712109c019250907160ad85c30b7e18e40038a6709be186c30785a10fae13ec84281bb038a460c80b41c5a0ce08e400c844718964a1468e892f10621d9c0d5816f22021f2c1158ac30451056e31986390372056c2e385c9038a) (q (ReplayFast.packedGroup 6 0x1ecc88d810e96e307cc1d68421003e1e3c03284bf19d602b45b84c59871a0e641344c5588a608ec3434c53a43648ac20785ed1841313605a8abe98970a9400a823718f931261418223071e09a2622c2f305a60e3415c4bcb9796019c0748c1698830a3c06a4c2988b63c8a432c865119d308601183d5238212cc3eb4c0d825e006c26d84d901f203d4296834b0b7a0ae417d859695f72bec07c4c0782c229040b24bf78d622fce5b786ac97af0e641cf82b8829f006c09780f501f205c40a782b905e6046a5e7c31709dd2ebe3178593175e13725dfcf3b0a5e430a5dbd2d301e92ebe317862d0b2601bc3d3c7a709b50e0e317838309b92e768a88d6507412e5e007877a972b0a145eb4a2d86fa28b23abc5d90ead2e4e3da87d503112e1608981a496fb016c8b84479894211e2404d15f1012096a5bdc30104452dce1b085df03192dc614280d896df0dec3ae4b6d89ee1b825aec6571ee92d4e34b8d590d352d4616291b2969f190c8988d110606485490d47418ce21d049794b3d8aae0ca2595c347064d2ca62f48594911b1ea4446897c964f1b2c28084d8964b15241db91aa9647107c5fd4b1584fe456a573c31721392b9638a8328959b0d6c0c54ac58a5e135a561c6e30e352b062f581a295371714346922508d52a1611b823b1eb904ae08082e302550c16182856722dd29061b781a4945b17dc0d04a178b7e271e25d8328932f159c182871a8eaf1c1c3ab44798bae11e24bec4b1158125a611b823b1fd924de081812a92630d041b68326923f446c89988b50536133c36b8728920b1b0c303488ba4e22ae4194852b1af91fce14f93408fa318b490b47178476308c390822a8d7f12e49cc45718c7e4b3a225c72b045a1d4c12886c082930c0c17f82f9060a18ec38b844b02921afc30986110bce17d42f985ed04fa13742b887f3121224b432e87d08fe71fcc47a88fb0212245a3f9c1b90fe6222c0238907123a285c48b488b837223e44788a1711c51fce01d807303720e7c44580db092a1fcc0ff81dd1df626d438389aa8fe706ec0dc88511dde3bfc78582a513851f4601d8639073e242402388e513ca036a2b8c6bf0e2e0be40a485f30bda0c1413e85f5000a18e418182ff0ae20184033888b23bd15c60dd81b90fa208142b88a9b1b891f460dc8909136e23d451647bb8ac612d4194471995260ca235fc14900e618cc181871915860ca2288c97d132e235a0a4c91f000a0c0c182839f0292144432e806701b9081610292611ba514461cf891f02920c1417f87170e3203748b28073065218ec002863908421ab42f785e909ba144407c431f800a001c482427d823617c408f4149923e01cc38c832904fa112c38b80050376001c0dc830305fe0be41828061029237e42b889b71482272c87c93011b89052618280050606018448f80730e320ca413e863b000e18e417c8397071e052405f89510be2066c0cb85eb0cba454418f844309ba258c10289d3139e276449889da840b06ec4e582c91c2d052622582f921f2052417c844b21f21afc182830306760014030827d0e2e06e417f82dd072e0e7c36d865d040a26dc4cf80991b7636bc1528db2840b09ec0dc8a4103ba268c2a8812d0f761fcc122893704091afe4e981dd134d0cee3e8890884fb247c2258073060a1c64194833b04fa235c025890f0cba1afc4a8c0070c7202fc2fb86ac8d7f18e44a8427d923e01cc38c8329067609f422587170c720be4182897d0cba290c02388e50c7606ec00381b922a2047c4788105141a1c1c47c85e90bee137405f885121f207744b444a3865a456a19dc39f123e00ec06e4339865a0ce44fc427d8076247c225807305fe0be4182839f120e0cec02688e31376036c2b1832904fa19744e3427d8b9a26fc48389b70c721adc13e84a3159a270c08286b1011a02c44a486bf06c246b40c64a4191c626fc0dd8007133a03040ee80991b61286680f8653202925e631986c70cd125a6481804711c1247e309838f0eba11da437c6390d8e1ac22b8cdf91c0a0a946f444778c721b1c356444b8e2e0c0c17f82f9060a25a45628a1908960c0c50c89730e2e2b1423b830511fa06b417f896905f225ac03980070c7206e416e839f06521734520865d12f21d9c2518acd023e25d448f8547141a04ac38387b50f7225fc3ea886f0bd217dc221897712822a142b8836103112b3631c8a438bde1ab2520c5cd11fa25ac002806712de29042a885ef0be204b44bf894114861ed41b1810101b21f54046818c94332b1417f830312d21c5c31982f9060a2b0c50c4ac588ee0bfc18189690e2e001417c83050ab2158c0338a40958712d4549c4b70cd12a1679c8ef5054a3c52528c4c50d59290e46e800500c225cc47e896b000e046c4a080bf0202025c6d64a4191fa06e408f891f145b370c6e382a51ba1280631c86ac88ef0c0c18288fd145a280438c82ff12d20be438b844b8896184c47e81ad12d618e41cb838f24e21b1c358853b12f2459487c811b0ece130c0c788dd063e09fc3d4896d0d420332225c973093a23f40d6863912ea175c2a386c70d6225e48b290f90ece130c25d808d11ba25c43d488891126212c43c844b08ed28b638c82ff060625a418288fd05f225ac38b80730c7606ec0dc8329143228b48a8811f12ea247c506870712fe17a426e8851058a) (ReplayFast.packedGroup 6 0x236a8e4c3ff1119471618a9146939306a40d688fa8daf1b5c18886d1139143ee87d8328a30701cc0038639065229448c1869183761a42528c48514a2254a348c36d0d2146b600280f501f60bf449e51998ab6155407a51918b2e018a8c6c4db26c51f7e22987de8daf1b5c188518b930a06fc4db51838d5e12dc35a5181896e0cda8b6c5e1031945964a1809511bd456e2ab84c30651454e1619336a283252c4e980a1133d290e2f68a42a27318cc0bf81490cc944d600c8aca92a702fc24c85b091db1fc423148db91b6254c4768095134d25364a688e7012a2682898c15301e9165e194855b01b2035c14785969acf06ec6b35109800a156c87dc55501f143ce31992e9269523f60a49214825323f44bd8553025143ae19485590cd5437e0318633269543660bf8668a16306ec0dc82371bd1011616182c5008928b631c8a2d15920682094c2f10252180a851c6332691413e319904ea143159c3198d48838b04e40e2500f835e403a831c6e5269d413e3518664a01f06b446b500793fa047a145c0050abe03d2140c00705160a0406050018586368a7fcc633023e20bc2b3813493fb06ec9a348dd8ace349c4c445118a2223744fe88fc9fcb02cc06c4ebd800a03d2695c6330cd5262e0dd89c3136e24be51f851a810724bc041898a9a4f06ec1ba92c6931326246938a34931334ac51c86fb13b124861ba873c914f001400388a68a7b23dc4c44047808e14f2041c92f01062482754cebd08923aa2497c92f00ee3f92497c8d900f624ba7fbc8e5052a239a7f2c08311d53d7e0fc8f238c6619a233ec67d1e45020e39b8082933306e41248999144523fe46f804911fd37460dd81b9051e016411148c1837224844608968933306e451b89991ba22822791c9950cf2266278bc07b142139f60dc88f111be23b44748dd187ba25a2041c08311bd0c4e18985a52439370624280070c72030426286b09b4741c428c90829b23267c084894691b736444a3809911b53646050809711c1362678284711c9936164b58109128135ee0dd8f0d04ae39626bac007017a12e40624d6f897a1ac26b6c6330c7212cc25b86969acf0a1413448518ace18cc09c8d488a37214428d90390a32412a28dc51b0a3e40ca51fc2c5059228fa6b0c0b71d8114362868f3a9abf3d041628f169ab705246acc0050372355e2af871515f5340e68188f511f5354e4a381031205353e0dd82d29a930714335476d8c6619ac260876c81a7001c06980bc9a8b195477f4d438c7618cc0dc834b24460ae269fcedb058a3baa69bc0e101c61bca69ac1bb05ad34c64da86f9136134b64fd86f913ed34ae37c870113c5349e526870713bd2a861fa85631541349617d893c9a4706e400a8fda9a3f038c4934d13a0e206ec32b901e9a1f02dc79d4d0b82120c544f74d0987ea15945504d059a0a048a550c073154134168e68a45837634122a4c5410a92280a33fc5af0b5624ba291c523104919f633e867f14892bbe25c8064927b06e457745498a92150c51345b1890a0ca2170c5b10b6624f209fc2e1028604fc4ad44cb8eb2132c2ec895886df17ac1b7815d034534161b582d280a70db40294d0382f2144c47a81091211340630c862108c521962f0886499ff16e42f2832899fb3da43298f7298233ccc79d84711cb1148638385210eb504a6608812899ef08ec30e4cf5998633ce2c7832880d31084912932f043a01a2678c58909f6135a63ec781106e212463e8a7c99df006c957488f847639f234ac64908b6223c34a8cee961320cc42b8b0899df20e48a084b50fad01a60748068975b13945d6878114f933b61d793171e050e4e224839299d70adc8954309843a10841844a6f805a29ba672c64323ce2d3a65bc40f196d2c2e0978b0a962f02fc58b80c094cb000c3268a6499bf00448e14cdd8f32442404583c702d23492604c23d089a18723adc7070eb52c96308861925cd2c4621d843f00de1662585c00300c5185636b8614960f176459245ad96222c1c2d685af16152c1e5888b070b6a3022588c5ab0b6216cc5884b258ec24782372c34d0dc9219625385ab16491d6e1b1875a8a4321942904cdb876e17643b083630e0e356c8f04cd78ec2176438391e08dcb0bfc37282b881230104138809101a1333e2ab855914c1332e22a8328998f10ec37f9150998b2ebc55d80230c76209a661c4dd09b6330629584f789ee0ca265fc447261210b265ecc170976119a65bc64307ea29ec1f94cb39b1a2a0a629c64318a50f3e32684fd0d960f441e791c099630ffc009802d07da10bc289856b078a137c26b4cafa38232b631784d899570a948d94ca7804a188a651c5610651180624986009943000c30f4c9f80de187a64ec63318a5326e03983f51aca20bc1944c4d8972313264cc4690495325e2928328987f15ec8878857187d323e2f2859a991724c41bc815e99130acc1934c87862e49a2642c21903a92dc610b8b70990317ac63f8599030601b405d85b9087d31fe2f592ca814b009c06480a50ee931f61f684c9085d31ee26e8c6f89b20e2e8a88d650bce16dc612832884eb09d419a838a98d715942b086210c3204ec2314c67828205ba5cac05b17290bbe2f384b306510ab636b82ad05dd317e2b1871a98b717b43f84a7f8c86291e00f8895244a291c63485550b7e17b453f8328821f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a9c857846b02f600bc18d85c70b7e08ec11587fb0f6231e40865105862e454a71ec6552159185e24486171bdb369424486751c6e10fc21d806f0ad606d47c58ea7215e05ec18d823b22f536960da90a8985330a479f4d9d84762b2a6aec32908d6179421d4bdd802e2f741e14d11a61a4a22663c25f159e0c9a643c015001e37b261ec019002637ca40ec2fd103930560ff881698270fcc8a88531138d30062448675036a24449388cc70b7e11aa488c4890bfe2414361822796de122433a8a430bd24caa0a1d0cd0912089c8268237037a31a471d8143227a43b43f386730c7e1e743d786c30bfe3b2c5a984450c39089e11389111e852e2697287f8844f08dc84286750c3e0b3c2448d8d00de14c47d8875d062a1ad412882270ff21ffc891911b223230f2488c015122207e435e92c91c6e3b2a488ce37046e07cc1288015045220046c38eca828708dc0a188010ff2448c43f8c3d03f224440258685215e1adc6888c129223050c4008453089a42bc86e81b51825050e60a8237045209440a187e71221050e11b822b060e08a412880150f3a443c045861d02d23b2c4888b8921ba10b42b581431801244611b8910971308a412887e310ea1a1435b86751711305622690dd190e1f9c66f8c14990f08dc11482511223244461e8da5209930567658e37182729bc8664c01a55a3ec2146d1cf051a092a5afc8010ff21e7443f8089111a1a12103c20704120c9a3f4c2370fd21e0c5af4bff881e339a438c0171e1e3c244388f04966f15e418b8b37062e15e490187051639012e00a88010ff21e74419912301122dd402581c697f31c6c4cb8559023d2f562ac86649777009c4314b21964205ba5dcc00d03aa075c5bcc22f053e321a5acc06d0dba0c9424885b9157a03140cd8598961f40bc2bc902694cf299c2ae8328864704bc1914aad89ca304a3decc590d610a161629332815b000c0338061015a0a143de4a8991922ef48a84a7d854a4a123f5c7630eca1b62336cc7d076e29f2318c66d182a18c45fc8c0116b200642248d9f1aba2a24419910f0fd60f0c1efc3df08552a263f388011559219e62382788cdb18c45fc8b5918022a2401c8d5d089219b44334a898fd6219e40087e718021af40ef82788fd730045bc8b588d27112458786bc8c631fac71e86330c62305443386931b39219e6008237226a2d62318c7eb1c7a2a246008b59003208dc88292e717764c8c5ff8bd5062a18c46ce80331aba219c5dc8c8d09be006c09780f9053e2e6e5cd87fc8c631fac71e863100da4e42991c62d005e00dc99152e78fd638f4318806f2721441660082370fd638f45ac80190c6600043bb912322021af40fc81f304a2089c5ea83151776006c41347eba64e30045ac8019220a4cec6ce932718022d6400c87750eee1fac88092e7182a07fc12b881703da451414a8bd4a5cf4c9c9738c00a6774c9c6008b59003218b43d78d5d0cae3054985c00122464b9a544c62d151236743d78d5d26762a246ce806d26164cf471e530b8c624e42544c8130fd230045ac80190c6602349858027005e00c471e8bff182a2f54544829f003604bc41391a707321af49a0c1f9175138f6320863f1c794c2e600930b16b14cf66008b5900324c9c3c0533b8cae3052993c62d004e00b4991cd9d0f5e3572984c7770f02210c939c83524e54c062ad8cfe96570db45954cd78a86335a4b3c96712ca002a02cc30100b245ba97dc2fb12614bd62ef818aa5e301ac06251ef85ea47ba0d8c5ff036218ae338863f0c55083e10781f2a413193c90452e7877e311c35e4b298ada057c0b385bd16510fc61fc846d07e14b8e6a8844108ba0ca296dc02d007237a296ac48f06514b4e206852507e903ae2bc80e5100220440758c388f4b1e9405352cf8822339a964cd870fcd4a3e9479287806a4a1a947d28f1c9a00ac6d6528f806200bc94752c7806a00c472a52bd9546067c2fa915097930c045e452a7a54e42142bf9074a54f15ec2be907c951b009c546528f804e3712943c02f005236c2942c239190d43f687e8da0a4fb1954832526b805246ca8dbc2c3236d498632a8fe6a4470aec8d94aeb888a2baa90ec5870651485e2fa8174a4231b2433347398aba1ce2605d2e3181547be14181ef044545f601184ff17f520261b388089797007c5e54c8b8722322a047c2e3011d229619988a49a7f141c8be452198ce34fa19fc5d90a4109d61738274855b0cfc15640a5801e029254dc4bd1535073e30981cea24b19c49ad4c6781fa44923c6c78d18351b5e26f86d68b5316a463347418c7e1d0249bc547126d45b61b4916c8a93137c2a44b25964a0bba048c4af01212e161ba8b849587157c561475786c61d5a8f3c019078947862f39366841700741054bc3868e2f0a177c5b905dd285e2ae8a169a830c5414b46df8c7a1b7c34b478d804a19443c687ad25e10c761d68d4085532d8c1d8800b25aa018a137c01904721f9c4009113039608ac11482e704de0a941548359063946de163902c97b71564194491d8ca640b2488c23d2279243e1bc8373023523ee31986a70cc921964e488fb121e24548db891d10ca2442178c2e305e2277a11ac23517b507ee18a81fb0459263603190f29287250c4c6809711bd20660dd8818a3bf18cc549481986da2062447c237111d473631c86b1098a) (ReplayFast.packedGroup 6 0x114c224908b20fa110421f85e70b32071c9be91bb1d4200e42459072838f30040dc8fdd000e1f9c0e381f90ae2108c5674c01837208dc7ee4bf5837612225f4cbe9062e0c547db4be9a1160c6c7bf4b9194c62d2e22284df085a45a48f84b1da43648ac588c51308da2e42580c19306512bd618c829a88ff12d41d0440d8ce64d62205c47f25a90f4e34d869706a20602113c02309fe2b441e984110046103427f852b0a5e0f4c1ec840b07de18bc66183290b7a089a568c02309fe32b41ec44c5898a0302567c675087e110423e8c28957f0b1496e440d89e2103456883d0879316fc25d83c9081a33cc26b4aaf804613fc657487b903a13fc2dc85e723a516fe2dc85bf09ad037619485590abe21ea02ac28f097e015406e4a85897e2afa536c3870e9e0d3460d491192220c5418d907292233de418b8f9e903b13fc26b47458166018a27bc55509ed1bd611d82371ffd1aee11b8a5c887b01b461483290dea10f2345c5c7180d04ee27f801f08221a2c91b83d3027618bc37a42ff85fe4852345c40b1a9a12cc919465995ea03ea1e7c40f079d142622c8cca88bb19cc22e845719fe1e5a1cec0dd27320e741cf924689131b2c21c44698a520ca221dc84924e50ad618d84688533359435d83f4836f00443454143876238dc33a8489194204340a183f30c3e4544298852907f2001c03781b70a264d8435b84c1065224443308c6918021964364865d0c7a0a340da82b50532005c0a0850910263b448058e411596009c9859052853319d42448ca1028624441f981b70cc2454429884c10cb20a3430f806f150a31a41d88e37021a4d84294832918021b2432e80070c7a06d415a801704921adc1fc82990876204c7ae443b902639ac6f18f6f019207fc5364299950a131c16781f503e6068c15d8251198e1b343a2865b053e08a43fc87ff2246446c3fe82991ea50ad61248c69190e0ad46ed8f551cc62a1401380c914da07fc9858f66856b31a464391510a260ad416781411d5e42d46ce902e856b454429884c703460fdc56783270d9a1d1415a43cd8caa3ca20a1c911021a19d42448143079a34640378d8d0a2606d421d84451c6e20740a08e631f1a08ec6418c691bb5207675790b50476320c6348e2488d315f458e43cd891231a464f810d098e36342f285990b6e16f46508489044d0f0632a8eac844f03ec40e80f4828719d4244810d098e36340a1843b0bca4d8a0a1c489021a131c1da8142828315f40a0414387e6363425d8aae82830c6c6368b1d10a61d4c88092d10d69043624486751c6e04340a083cd1a3210ec037844507e636341fc85570286137c2df8a17182621dc1288017078220c4880822708d20e5458041438286122433a83cd08760fcc25d8d8d021a05041da8aaf922211ac3079362828712241e68d1907e636342ab867508760fe4037810d028232841ed8531182606dc6ae85c70d6e198432c828d0285089e24483cd07e60fe433a843b088a04340a08ca11c6e31a43118c3d044e2abc5ba43cd92220f32580ce691efa20ac7b64469a10a3ec47a190cf20990f361e6848907e6328433a81b70cc21914146c1d508d20a3230bc01708a634421e6c61f00de04340a08d8d0bca16642db85bd09120fcc1fc8ca107b624440a186b7036d050e00b83cd028608dc4098fab02ae1fe489180fb053e1ff21e6c0171ffe185c11d83cc9027114c1e6461788a63ffa2cfc6551d91161e79f90ed1d8a411c882907e879b0f341e142279dee338c73d41b7891219d435882270d5905060a081b70c3d0fde3ae82690d6906de24483f707e614942c38c288283050430b84890cea167c71b84d708764d7c2958525088a35741f983f9036e2c044098b111cd5204e5a58813162239b25a5cf85002e08ec3978c650785204e16388131cde2c4600b8ce296033eec7dc8fb31f020b1c409c23b25b906de71b86750912050430b84d708761114292852b1aba0fcc1fc8b01002e0f0c6719253106220d401a80292202204c0db8319053a49b415d8cbb1d2106de1ed81b69603005c1e18ce31d4220c441a9101181e055c11d8e9c8283185c24491f50cea167c6508e370c3e0fdc1f992bd0a5614941fc858718520ca421d935f08ba171c2e284450282005c1e18831106a440443a881316022c445f38f4896230c64998829a96033c7c78c8f1b0e5e31520a0c0df1dda3b9c7248edd1dd2005c18b872f1a222fa40508b4a821b04345888617036a12240a083f30b0f184c24486751b4905062c3848923ea19d42cf8edf1e5638dc26b843b26be14ac2928aa301be2d5c6ae8f2706523c9439785c70b8a2d2c580814117e930a62c6921c8b0f12242c68587065214948a84b119222122433a8c29087610fc6c685e5162216dc2de806f194206d48548f8b047603ec14f8cf920bd30a66148445091238dc30f81b500de42a475390af1f1608ec18d822b10021e7467b8c691c3d30a608684890cee117461491510a52304a086c9110219357622e84570651185e244867507e6363429584d3142e10ea086c10d036a122433a8617087616342c383f31b1a155c6ae8da589822fda30bcd8d09120fcc2958489194212ec50b846b0b8e185a5abcb5718f30c6c18b8f768c2f03f407a80fb18d22072086cca1091238dc6d28ded0c2e346403783f31b1a12ec28981b51f16)) (q (ReplayFast.packedGroup 6 0x2742698005038e07f687980f8838f104c15380730bca166407783290dba001c31c843f074a18ec002939d232103be003863908fa10fa04ec0070ab22b3c03985e50ab20ca41288639086235ba004c41301be001c31c81b901de0274004843f03fa156422e81c683fb03bc06f82a7013a001c2098639001210fc4fb823d03fa33fa11ec009054e027400384130c7210fc2c083f300e617942cc80df01de26840dd852716de0b5c4fd89cd0df6407c8388d230072451a004c0df01de0a9c04e80730bca166426989ed0c7618cc0028009082606ec8f083a508fa27a44f38329076e1494809865720b50276153841300e618ec11e809d0bce11f42cc8395a73e0ca204ec40d047a18e451e809c838f09244c3823704763f6204ec0ef01be27ac00384130c7210fc4f7840d13f617643b082a7047a2a844d081c70c76001431981bb0372279c2a183dd094234bc7bc90151fa60e54400883310ae22448e084d913da416c640906b0776138c4a7914706d2027401a869c9123111426f855f18563144835905b08aa30a2206c2a7047a2a8406f80ef13de268420980730c76001c31c81b90bd21aac2cc843f13d6136450b855f13ce35741ee8969071709244c3423d81be03bc4d082a7082601cc31d8633000e18e411e85e90d561a942cc843f09b2285c332423d81be03bc4f789a1054e104c0398d2d047a179c23e859906521a3c47d423d837622ec80f40ef854e104c0e381bb000e18e4077838b081a10fc11e85eb112226a42e482d7131223da4d4c007082618e421f81c714021974502868d067a26a2502d15101be332c4888a050e3e338c51b4a0594720f7450549a9829200140dc86e5158603ea448c38b081a454448889a707ca26aa206c38b01de0a9c20981c700e618ec31985e723c2166426c8891136a1c7c4d989a90abe1b8c1948a99096e10324d4c38b135603bc0e38d3111ef0c6c7c14891854e104c2f3863b00e6166426c859d08fa0ca42af88fa87170a9c20981c700e618ec00286330bca1664269800918f20e2c8f083a50df211f4194855911f51e9e37d901e8717104c07780070c7210fc1c5863300e60a9c2f283290c76166400284d30012333c235438b800e18e421f84bd0d5903be15385e916de071c31d82a700e617a42cc8633000a0e2c269800918f21e9c00384130c7210fc2b680ef0636398446d84bf0b2d1e9e03985e90b32134c8f086ab074a1be64d289a9076e268a1c5c2a700e617a42cc84130c76001c31c84d90716244411e843f0d5626ac2ce83e1134516760038639096a299a11ec2a700e6166431d84d9071624440f08413037210c450b86b91aba16745f48249047a23da2cec1b91aba2fa4124925e854f104c00382a70c3e1672153c4130832071c06f81bb195a0a9c0dd857d0cae40622cec4130832071c06f8f79122241ac2be89f0883318ec00386390f4e1372209c1c701be18ec209859d0df22e6420c8a6911220bac7bc48918c76136c2aa80730c0110662098b990df216740e380df197627c44888481038e1be465d8413173201cc68883a5140a167406f89f1122233cc6b28419000a18cc0dd87f1065231e42aa8529003228a416b83b713b619540f5908311223e0a688c59d01be104c5cc89f1122233cc039829899e7104c5cc86f90b3a071c06f863b0bda137465d89f1198f124c4884b9980e6179c2cd46f98b3a01cc83486f90a96166c5cc459d8376353420980730c76167453485ed0b3634422cec1831a221be2209c59d03061be46b2865708251be60c180df1ef633cc95389f08827071c06f80731aca32ec4f8891107e645442ab84130652195405b459d838e037c31d86f909b6331c5cc859d13d627c42bf84291ef227a42a58a1707e5167631d84dd09b6155403989110a9616741f94d65838e037c0dd82eb1ec92e6606f863b0376405c8348cf317323c5416b907b059227326a6c657202d331e37c8cc719e634460e380df03760bac6564cf3838e0c6c7bd4cc78df2037c4f88657038e06ec80b857f1ec91be603981bb0b3617a42f2854b0b421be480b865720d11be606f86f913de24443298cc699c7037c4fc8a0907ba2442665c9eb144a1c7c51146f9838e037c6638ccb13d6289438f87070df2288c4e98a2105f22b0a665c1bb07ca195480a4cc7837602dc80f49c780e6001431991c107b2155c4e34cbb8af215fc7be4caf8cae2442656c6571ec9328632b8fd28833071c06f81b91ea60bac7ea41c783723f740e380190022419c70c81bb204218cc20c4c9d8bd22412632d30f20e5300631d939d0a4e2cbe0ba811c8833291c32b9072838f071c8338419000a18cc1ea8c01037640840dc8fdd036e108470c4419838e419c7c281bb204206e47ee863b0c66111464e907300721ddc3cd910110862cbc7508abb04ae10646d0845b21152cbe0dd90211f0a071c8338c9d20e6300431d80050c66001c04480c7157635a44248419064a12445979364883341f4953842c838f30040dd902103723f740e38445036e3864632803100723a848398419006a3c7a20cc073083212546094c6583723f746008005193d071e0dc8fdd180206ec8108005036e38640e38c65193f0004881829f19b931960dd902100e600c401c80351d4241cc78f8419092a31a20e3c1bb204206e47ee8c01036e386403980070c72) (q (ReplayFast.packedGroup 6 0xe2c50f819d047a002431d81bb09b613749ce832908ae39bc7ba8257134e2dbc23b4457800a001c3918721144a288c46487ad113e0a544df438b833a0c5400442318c72001c221843f033a08f41189301086245442c685e90bd6244434f83398012037c0dd81230ed20ce44ec85211a16256219cc0090a320c5445e4235800a001c4c8898502122512118c639000e10fc30984bd17e61b6a0cec23d01be001c31c81b913d6067421f84430462268419c85a90862115c11a838a8b5306740038639088608c422ec5e90d6910c6039863b0b324e741944235845e45440038639087e06e425f8457097608d473e4339800e06e4980855b08ba12fc12488e7130e08d604c888e846318e4003819d088610fc06f89eb047a06ec0dc8c591aaa261c11a86ad046212f49804235800e037c0028c7f129e01cc31d81b90bd20dec2cc8d67273a239c6ae8097111d08c606f89ef000e001431c819d088631fc4a781a9037206ec62c8d55130e00244fd84310ec20da44e6812302121c1c3ad8f0d1df6235411882bd0469067606f89eb047a01cc0028007033a253c19c859b122634242f489ef13f616a421889cd024604243838c108b530ce4039859b0bd21f2a19cc23d11ee0ce42f785a900e6156c43783288b5317bc5b74339847a037c4f889eb000e00140ce894f0bbe01cc31d81bb0c7227ec3e5836918b243e421886ad139a256c46688d322ba1f744a1853d09b608fc07480e30e9a26e449483390b51256e06f89f1001218ec0dd875922be1c7416286fb13f2481c4fb8ac309b5250e07e90f901be45b404b88e7172a200c6e8920c91ef08f40ce863b09ba14f409182f70376172416983770f95067606f89eb047a00244798891081a23dc95e8aa3033a27bc1ba89cd058628fc60848f781be23cc4f8823d11222f1c4fd89eb022a044c8a889ef139a21a4383893911ee453487849399cda11c47d348f785d615f486d48918c76224408a84dc847b18e411e87ab0e1b1c3435a48f380e617ac2cd470d837618e4487870c8f572f1c08e88c902351a7e35a8431837618e462c90f90f561ab211ec23d01be01cc00280070c721a7c2638891086224344a788f313e2166c48985e913de27ec08185470d6a22ec19fc33f139923ce06f89eb000e2244002894f11e62684050863b0ad6137449c8943139a040447b82eb1ca9250e31d84dd0c722ac249cc9eb1342028431c8e5b02022ac44e648f38ad6001c06f8891000a253c004863b0c6606ec0dc82511176273408088f711e63bf47878e5b00622aec8e280191e5523de00481bb0a4123ce00480df0c7618cc0dd81b905d63c149638ef5238a2aec00c8f2088631a7c448823d08621da447988bb0c7615ac26e84db0aaa002403981bb062a0c5c7d48e6f1eea0b0c4e9894b085211c404b89d11222239425f8938917706ec45d48f38ed2224400481bb062a0c5c7378f7505860b5c8a0476980120c5400483171dd910c634f8891047a10c456388f71226287c4ad809711e61da405089ac8ed318e44a187691acd250e87c81bb18b2002406f81b90f56264c11f82b8922701cc64748f78d3e131c11e80730c7606ec31c84dd22a2166c48885e90f96316487c86ad0f5623dc32b8d8891ef00140038a1d113e28944898547067d10c634f823d00e610c42cd854b0bca23dc48849199aa626aa47bc69f112208f400481bb062a0c5c7d48e6f1eea095c2388413134e22ee13b8cd088631a7c448863b037618e426e891912b604044ed8277119210c2448c63b154e2a8c26e469f847a18e429e8bc71592067229ec40d0306002406f8005000e138c4f8894f0a7a16042bf857d1e6e441475d45818b0215ec765817b1e851606761817b1e7914f606f818313e21034004853d1dda454c737453d8a7a39a48828ee48a7b15e477191531ccd138e20680090c660c5418b81e11dda39bc101801900222d5c6f38a47195d10360c1800901be06ec90389f107570c548ab423d8012037c03981bb000e18e4221823d0b322bf42f59151023a138c1d5851b13de276418a85208757138c1d580070c7208f457e844300e616642f5811d0012104c20644e3800e18e411e8afd088601cc2cc85eb023a17a40dd82770863334435a440d800e18e457e9151088601cc2cc85e903761f2c62c90f90d5a1eac32e89890b850eae0038639000a1034031844300e608f42cc861307560a3c06c441391ea0b0c6818aa8881b0eac0038639047a110c03985990bd206ec0dc8c490d690eae0038639047a110c03985990bd210fc002806707562a143e543ab800a019c0038639047a2bf422180730b3217ac08e91510c6606e4288866b0cd2052436182490756223c29e8db6875706e412491510376236c4a18c590f5625a48588205013908f631c8007088610fc2c6823d075601cc0028329097e018c0dc84bd03763c8c624886e854f14446d6423d80e6001427a8bb6813b1a7c4e9400980e6001c31c8413054e0024128809d047a10fc35886b5097a17a419486b90b3108f604e82a7082601cc00385e723c2166435c8ace838f1ae4194409d88260a9c0e38431001201cc2f28599013a134c128863b000a18cc31c81b90d621ad425e930119fe1d741c6838f269e0ae437591990d1a0cf20e3c413054e01cc2f285990c7600240778329273a001c31c843f074a) (ReplayFast.packedGroup 6 0x49606f8175028a01cc0ce85ed027e11f4194855513da18cc1d2800518b6001c30f8125121a067c551894f03f6273408089e7001206ec29c8d7b08320b148f08f01076e27a20fdc19f1a6905d609f8009000e0c541dd86570c3e24420a2c13f033a12340cf813f024a067400480df0c76001431981bb000e05d44e482eb0716131c20c84d90ad647842ce83d5028a24344f7894f13d20e1c4f385470bb6129c1dc8edf1e023944652825703f60a1420143b9833e00241dc81bb07c2394c79a882b1e05100e2d98d9a828b04940ba819f0ed20cfc45d891900120c540a24387800a001c1c3890c871701cc2cc82eb024a05d40cf800901be06ec16b833f0ed227c44e689ef0a42146c6af82c50afa3d3a19fc8f51a06245a175cd8d027d067e092819d082a0674039819f074a18cc549819d0bda049419f811b03460e441c78073074a0ca47f2855905d5067e0ce85ed024a0cfc08d81a307220e3c03983a5033e00140dc919b149e018a19fc19d00e60e940928005067e12e425b80631e460bd48de83910e790cfe0ce85ed00e60e941948c010ab20cfc17a8d2a867f04fc31c8007033a17b4039859908820ca400281bb05a60e348d1919885d704940028633037606e403182230cd5067e09f8125033a06ec87c890f091a068c683413f824a04fc0cf861325960e2c0ce8b99024a067c25a80050972018c09f81b903763124288833f01be06ec7048dd905d637fa1c5d0f90376243c683433f833a04fc0cf8481096a12e45cc81250012037c45d833f058632bc4e6419f827e067435380730c66067c1d285ed17aa0ca20cfc38b081a067409f81250012037c0cf85f5023a22ec209876914ee343a0cfc38b081a067409f86ab024a002403981bb093605d41fa85c905ae1eec20989890a1904fe092819d00e604fc1c5840d033e100c20ad2170239100e2f6846909350e2e0ce80730c7608c45348c970935067e09f819d0012037c039819f05860e2c20185ed09360ca429284e28807037c0ce819f00120b0c1c5863b14d2138a1c5c1bb05ae27321c3c9ef0206253a0cfc19d1732037c3b489a113e2095c72a8e490afe396a09fc19d1732049400480730c76184c31084b9096a04fc0cf87ab0c0222a419f853b14d2104c206433f800a018c06f80070ed2258c11ec90d13ce0124473419f833a12dc31c86ae828b10541dd413f833a12dc31c8bc70d5d04960ce8639024a17d45e392cb027e115c25b86ae827f04945e3819d0bea067c08a8b85193604fc03980050c66001c31c847d08620ca422085610aca2374099844523823e747c88b3f1bc904960a28125033a01cc319847d0d4e123419485650ace19920a2c125027e067400480730c7608f40a283bb082a251c19f939d04620ca423d8cae867f002418781e10776109c0038639071610c42208237135a26042ea83871366206c4358015086e080c0c4414581be01cc0dd89a1129a095c25c8431091a10644f883291eda156c2b08144847b04fc0ce800901be01cc7378317091a11f42188329083227c42ad85611cd205164f784c913d9049609f819d01be01cc31d8005000e2e640a28125129e27c44d081a90baa0d9411e8e671cde062c63a85790ade1f549b8823114d20cfc22b83a51cca127425c84b713ce209447389f50806223211ec14501be04944d0819d129a095c25c840d0462115a092c63b033a04fc0a2823d08ae12d4259847714d2144c2638633000a0f545ab83bb17320494004831703c20c3c20a8e6f003226b44a389a50062169493382c3238d11de319800507aa2d5c1dd8009117a0c5c0f084151cde00644d189a50062195c3c083b7191a244211ec19d047a331a20ac31704ae39ba0a2c13f033a051419f8414877700240dd9156867f124c2408456828b06ec0ce86a70d5631645cc80df00e6001431980070c7206e44a789f113f627d40d485d506d20eec22285a50952051419f88e718161c744fc8b530e9d0eee06f819d173227c44f484b308ae08c42498ae908190cfe35589fb037643e462c84b9172a20b422b89e7139a17b466b89ee828b01cc33b86790e9e27e209fc19d0012037c31d80050c660c5423b81451732115c4f884b50966279c1ea89e9067e04fc49480e309b64e044f6433f833a11dc0a28457096e18e45e392cb0d5d051623b819d00e618ec0a2939d08fa0ca20a2c47700120c5406f80730c76001431981bb0b320e2c4f883290a7e156c2b085650ace27bc4f689e7238227dc264833f027e24a407081450de21b5476390ef215641241dd882a867f11dc004831501be2f1c0cf8b8513f603f419f4477833a123406f8009062a06742f389f10462103423b82eb0afa3aec14290da88ef0674118840d000e037c0048315000a17d44a785e713e217b42c0812305764cdc761857b26e1115e03983290936156c2b283f48863179c218438b80e6001c31c86130b3235420a2c9b9129205144e242318c762e3a0cec38b033a08c420ac911047b00240dd831716b908c611e82310a9645442f885310a7908f60ce8009062a115c03982310b36067411e80090c7611dc9ce889106520c5c7378fa908e224441f991f5082a473487c917088ef00240ce8231081a0c5c32a8fbc88af01cc118859b033a00240dc8a1f0716115c206936d062e39bc12b8031077d115e03982310b36)))) (q (q (ReplayFast.packedGroup 6 0x26b45879024808b125c02280c7000a06e402889a1031a1d140338063011e0a3c2c58981199e25a20c6c5ed001201cc002855b0652023c25984b9032a054403288e112460c042b9873680a301cc0028007017602d4031855b12a501162428d350bda01cc31c83290ab601443d78525008a165409289a31206267c102804d00922594470828f237a062e1c783970641049605d884e80a301cc2f683290aaa156c2ac80c7024a268405a8050824b18ec03985ed0652155429c84db000a00240ac9198818f06ec16b80c682334d4419440c78bda01cc06381078ab616c2063c5ed00e616c41838045018e15642aa810711f6267a083c051016a02cc4818101128d031e78983171e690146002806303f901162f6800900e600140dd86390f5e125429285950ab60b5c90080bb01661d144d18903133e238402482048013041c02281250316041c02281c303c2041c022800903fe07046348118801306840c68125000e06e40fd80090aee47bc0cd8ae2801307ec0c68283048e06840f08251020e0114004827d0ed200d416181ed12121fb488d887d033e05244ef855300a2195437b4051820e002402281fb031a0a0c12381a104fa1da41618251006a07b43f7879507f2078409280110cc201440638950833f01140fd818d0506041c0cf91bc848f0c043b941fb8342041c0228125011a00244b9824712820d6c0fd82bb05860b145b987690fba048c46985ef22c225fa0fdc1a103f61844083804500e625ac1368769182632ba136c1bb01fa0b5a123c107008a0494004819b0ed234d4161896a83f725c40038639087e25cc0d085cd008a04940468009061e0c5418b8fa9085225dc48988f30bd225044bf8acd233e132a0f0c1e1008907060228009062a30ba0d0c1a1031a049413381c1008a041c0e1c3f3195d06a631c81a8838318e433081a98eba1ab20d0c04500e618cc0d081490eda19ac1948417023106860c68251008a01cc31986390372068451681a906521b1c4bc937509760fe45ab8b530c2e2fa20d4c18d024a099c31981bb035219ac2ac856705a647620d4c9fd105d06860c6812504ce01cc0dd8007017e06a419482d3034106a62618978834306340838045001206842ac85670b92104c3b441a1808a01cc319866b082e456c34783391221067e6348cae82330464488418d800e04940c680c50c7215b435a419d86963af20c6c045024a041c0c5c497195d046632b8107808a002418a83ba81bb18e45bf4047800e12dc2624045824a002406f80730c7618e40dc81070ada27ec02289a116fe370435a836706521244059853f1732239c4f881af04e2011c4e6811913fa27bc53482dd02920bcc9b689f71a5a05d44dc404781be041c2b689fb0c72011435a812509222e644f885d3134201cc5bf8dc1065214fc1b386af0012011c16282bd03ba457c4b688cf0cbe46bc38889f6808f037c083856d13f618e402286b5024a12445cc89f10ba6268405988e704e237045bf808d00e6202420686fb01ba27da022c107024a002406f863b03760de402280fd05ae06844e685f10bd60b0c4f78bd309ba146a022c0df020e049405d89eb0162239c252808d000a001c0228d2713fa2484486814912da27dc13d8046808b037c0838125017627ac058856d13f602340398007139a062c58b818d065220bc4f3804513de1d6c96f8478808b037c083856d13f60d8c0028007022a0114486418d81be041c2b689fb06c6049405d89eb0162239c25281af0bba18e43568761011a001c26084bd13ce10fc4f488f313e216941898cd70aa227bc08a890a8317037c083856d13f6049431d81bb000e17c42f5819b13de2f4c26e8d190e0e343c28d41078012037c039863b000a06ec003894f020e27ec0c586ab16de0dec30885ef0bd22e744f781450b92137468c89cd0a3604241628d0e8317037c08389fb000e00144a78125001201cc0dd89a1018a02f46ba849109321a8c1d08b9911521d744fa853f13e227341c7839104e617540c58c670202342c2ad890a8317037c4e689a106ca04940468009000a001c0dc818d0fb21f6c3dc880704b60af40ee896d1ba2466c58f890c820f001c06f8005129e04940468073037618e43a985e106d2041c0c589cd05ae03f48b687db0fba201c4698759033a26840628d750d5e124424c8b99065227c438e89f9048e261c136825b033e27bc08e85671a59067e039812509320ca406f8491173227c424b852715d1067600380df000a253c092808d0376041c0c589cd05ae03f48b687dd06d21d840d481b906e60984169873d072e0bcc4b689b904ea09144c3418b800e037c002894f06d217843a98125011a00240398639058e1c1c37d916d13de27dc3ee85590292234c047895314a202d419485e51a32256a083c00701be00144a783690bc20494046800900e606ec0dc915f11a61f748b6818b01fa0b5c4e681010586041c685890b1f9a156c047895304a201648a3896d0382070c67c41758eca0a94151870e828b06ec8e882d6811f01cc00380c51aea17b4194404581fa002406f8073037614fc29485270aaa15642ab8599138e27dc4f389f10df6023c09f80451f2242ec2be90ac827f3e7486b857d2195011617183ff0089023e047902d07fe40e2092c0df02ea05140ce8073074a17b409f847d0652156409288fb1341) (q (ReplayFast.packedGroup 6 0xca4186808f020e011418381bb009202d40dc8047051e088c1fa80050e8a0cfc6ac89891e663c3477d803901e308dc00a92b8811f06ec02480b50372011c147822301e206341864047809202d40028063237a0e441cc8321018e06ec13b829104d6428c0bf808f008a0fd403986330c7206e43ae810503822f5c3728c210d9e1c5434c8329096604ac39d804700a238fc6e78e2b0a3e2762023c3f5008e04943e984510342282c5018a09139e0d7c38388a4834306e447f83ff12d104960028007047904160028063000e04140288047047a00140318051201e0cb4092822511fd0496505877114050416807899f139e24244e688e513ba12bc17483590945012605a8045000a0e3c0a482f503160bec063875d1312049435381a100c6070402480511c2e391c18b89cc8093011c08289cf121201244724105a01e041448b88d71236242c13881c2820b041402482711406281c4f381c3865a47aa082c8f11fee041478e41c1800a018c4db89bb120e238c0248050834302d411086be831b031c0048073000a001c3a281a0824b052419b40f18c6603c49a88045046201cc0e340f181e202d402283f500e6001431981bb0c72052432f81c1096612e403191bd02fe0e6434d874f0256380c32b8e2a81e308c405a803b011e04940a4865f237a0e4431c80f0824b011411880730c66199425b81c6816b063405a8125008a18cc0e1866b029207049c783731ae9070e05a81bb024a002431981c2831b02d408381bb024a0024319818d2402070e0ca82d1029219aa0c6c125016a041c0638073031906860b3818d8922165205ac045024a0634059833f139202d425c808d000a019c1fa8009027a18cc0dd81b90cd6068406681c1009a146c19d8d5f147e0b8c2a38cb91e663c7477d8515058207fc4b78941080217ec34e404d92ea245c0268a02838301cc31d82310729068619f81bb1b96371419d81bb1b8a002409e80511ba625ac4cf89d912961474176825518ba24da0c6c1250c66001c3358669031a1a9c05e418d896e05240048073000a06e40cb8184824b001403381250a2201141fa863303763c8c25b8d350cd6063419f8dcb0cae37120c6c14900e600140dc85f5030b355c19441258c7212e462680db10060e441cc8321018e03c63ae86ae818f002400385e70bea059a022c0730c6617b402290eb23be01160228633000a29ec2f680731a6a031c2ad832901e20614180916f096612dc00481b9024a03840b8938b06023744319863903721a6c19e821f064e0d54095812d163220fc58989951306237c15182a10ed5061603985ed06520024003863908f61e5c2c98534825b27444de8689142a23ac16f83350ed504ae31c86330d3619f433d412589660c046e8800501f6463c04140f180e617b42ad83290012001c0718c0709a614d423d8594818f34d40228633000a29ec2f6800900e606ec00386390372031c19484b7096612e40318c492272199434d814923360e441cc81a506421d3c0b385a70012069400381670c6618e434d85370eba164c39d867d1d5225343e98b1922ca1be2063c0450bda01cc00286210ab2155407c859705f6018c85140479346240c02488e0808b06ec16b80470c6617b403980c706521564022934a819b24b44844051837608140288df8808b01cc2f680c70652156c2ac804504a2001431987450cca033407886a306fd03c63198073065215642ad8665000a019c01d85550a7e0234004813d0c760dc40788d250d9e1bac54d886505e204b43da8c050faa22ac3898a4d192a2572078c07322120ca2066c0730bda031c194855b000a019c023821f0e8a00ec2aa85590a7e02340048633000e1d74193832b02560d041a3834502c20334263859311da16b407889150dae2192078c009027a0bc409280f10202249a095c04700e617b406383290ab60014033821f064e1d1401d85550ab214fc0228251011a002409e80072402057c3128353019a131c18f82f1024a04044ef89d710da2782092c005000e25744aa886d12bd033603986390a721ebc2ca4047829218cc023866a818f17b431084830a7501460dd820513963712023c0c70292011412885ed00e6001431982fb0cca011c87d40458c6606ec02889a3008a033406389031a6a267c095812502920bec0c589b10cca26744d086a3052a1e9c4da412b8bda01cc3198d2b0ab21c62092c1bb0372466c1c88399051e0c8447089a1009224ec6fc410783160dac9c740cd80a2268c0468009027a001401d80cd0e8a240c4a38551020234d44cf410186c204040c2812a819b00ec028808d0bda01cc2ad818d0652268469a84b7096612e44cf89af134a23843b3827f12fa06bc3c480cd00f226740708922808b195c0224051808a195c083856b016a11b40dd8051018e023c2888df91276450c2488dfe811f06ec0dc828311f605241114045808a023c08384910ad617b42368073037616540929015207648b481841258a4a1252083c0bb00120494900408f808a268c0478d35133e031c481849703763c0c6fe81010092251c05988e0818f17b40398106811f011403981bb011e156c0c6849513424ce480a408f808a17b40028633037606e43a289031aea023c4a38c5b018e4054781903b1f8604040cfc23725b9031e2aa8073000a18cc0dd86390f5e149447685950df2) (ReplayFast.packedGroup 6 0x1cc02283a50176023c308868f01de0416211812c811f02ec03b8045096a01cc1d281bb065217d4047833f03c63c32047c073008a12d419480c7000e17d400485e702c20d141908391109e02ec023863b0c6606e407080e30de2162c0478d91141a2672047c077008e01cc02283a5037606e404781dd021208d47e681bf129102ee0238045096a002403980070176068419485e70bea08c4063810713b60584427894b00b605a44cf80bd11ca041404a84c91d9106862118044817701dc4ef8047008a12d403983a5001204f405d8909020e0ca42ae868f13ae04b4681856d13c605544e6818d13b62c940a9867f124e0cc4590418d8e4613248784155801200140a880f4825b06ec0dc8f0d1df607fc6e9410780e601141d285e70bea031c19f884f011e267a05dc045096a01cc2b291710652062c0634077808a12d403983a500ee25ac3318107131204b405d83290bea031c19f818b00be45c205dc073008a0e9403b896b0cc6041c4c4812d008e277c30885650092242468181a5016602ec472899f04e219844ee84b103a1041e25a80730be60e84024875c80ef011c02284b500e60e9403b85f50ada0ca4083812d0d1e01cc077c29901a706ec800851a80ef011c0398045074a034c07786ab020e04b419f80771b0904b60398045074a06ec786850d0b8601cc243829881df002409e8005000e259c6c889470cc6176c1b0818913621f642a282e50e020552069c04700e601141d28009000e034c2f385f3018e05841a28321072203bc047810793121c1c331897e81df0cfc1238d8481a7011c02284b500e60e943dd83290aca340c04789890e021d74024897a811f01146bd84910a1901260dd81b9071e0e440474047808a12d403983a5037606e40238a390be60e843dd875d0d460e3c1c8804912ea023e2118222809318cc5cf404780e601141d286390ea6011c02489890f7601ee32e85f500f3031c42786ae809301cc02283a5009225d402389d9096a06ec003807900ca159419480c70bea062c427895916fa26ac47880bd03ba025474840799462002400381b902ca0cbc27589c306860d1c4c88a37037e1c748084049808e01cc02283a50ea60124331898900ca01de2b2805f2485019651889d9037601944f78723212241641618f4e80cb28c42e989d906c6002409e8151067e25644308188809312d400480730376001c0dc816509d605840c583990bea088c2118328808f01cc02283a50ea612d400285e70f760ca44c485650aba03d4004815902a627bc19f89590b823c72022c045008e01240328d3500ee153c03c807b13220c046e88f1711e101ee2a783011ba2023c50d88f900f6266a047c54f060237441fa8009011e214406981590105034e383854f001218ec0dd80070c721374220851b010605448c190010249023e47289d100f6261203cc0770092011c0048073000a18cc00384b300f20ca417785f502c2213c07191c113e611aa03cc04700f2019203bc077018e011c032807309660ca403cc567038901de024863b008a34d40238065060237441fa80050c660f54047807709be152426c80790b5603bc06988e911ca129c66d40ef8376146c4f18a0b147e0edc83282c31e51034e2a480d3139a279c1b180ee81a706bc2a484ab0b561d842ec887911a60fd41ae80ef139e1d5c18b80d281df17643b08751107612ac0d785ab076e03bc4c48b0681df0c1401d840880f3012431d80451a6a137c26c8549018e011c03283011ba201cc3198639110e274447589e9143612bc38381af0ebe2144509832901de165203bc633018e012431d8d35008e01941808dd100e618e403b888713a223ac4f48a0f143612bc1b181af0ac203a419489bd096e0b7c1968b15142901de047804700ca0c046e88049001204f403b88e911f2239c4778543094e1d842ec80e901c6238c46c832d035616cc1274077808e012403b8a2f01c601e449f4077811e011469a804707ea01dc2d98105020e24a4170893301a61eb414a8924820f038407189ed13820a5406941059a3e275a03bcd35008e01dc4eb80e300f2249a03bc08f095606bc022804700ca0fd41b1807719ae279a03bc0d3052a01dc07080e3138101de08280e9231e263c03b8932820b01e449240d38e0e344a047c0c70092011469a804700ca0c046e88009027a01cc47889d9147228444f781af0ec20d8c0478a270ac203a419489c301c612dc16f832d126a28cc2d9827f02ed023e4788a11001204f40dc807b13220a24124918f048a4e341a88677138624d430a8a3680cb34ac02380b500e60014319830500ca19a425c8c570652126406c4049808e012404780b58ace34aa047c0470be601243ae838f00e600141948aef22dd0126023807300920e842b3904e8093012402383011ba207e4355804507ea002431d86330376001c31c81b90c4212dc259916f011e0d541c8837706fa034c0b3815f0ad6038c070938d09b21a6c19e812b0b0e04b405a8f491e322f3c77c40b5837606e493b823512d2020459d408f8be61d72023c08f008e01262f983710eb9011e0478107016a0124023804507ea00240398633000e18e408286110bce17d40b0833f031a102c2a781251312197c38d860b27121a6c19e812b0ca63cc2092c1bb02490636023830d016904966878f0c820b02d402384b900e6))) (q (ReplayFast.packedGroup 6 0xd4c3a6863b0de204ac4e3855b0aae14fc367833d008a04b404b813502fe028451086fb1449028602281bb0c72040404680a102321b14134417f92ba1bec4b0410186ae002409e92f5115a040209ac9f70df627ea080c009027a04d448d8101007643ca09ac2e50e25025e03980070012056c0af83530e9a1b3c022813d13a624244ef89cd13c6252c2ee82f1012e2b348aa87d8812f252c02289d3011a025c8a08d6711c904b608d8073000e00240ad815f06a61d3402283f30d9e02cc2b58135025a274c48489df139a278c301835d114246748b041358c7618cc0dd81b91e1a407c7e69059207240b418b803700322d6c3bd412d808a0fcc42e82c30b8504ae3678045001204f400281bb000e05140918989024e0cfc7a78f1d1e1a0c5c4fb890b13de27344a789eb0c06175c16088ad0311049e2b28850816b01cc00380090092056c0af83530e9a02cc03c863b0c66179408280e101c61bc2059c009000e05840b383530641012603c8045001201cc003838d071e0e443a780b3016a01241948129024e04160dd811d05ae0412094c009000e17a41b88166824f17940b38b2b0d8104664da89b10df6267a082c27d02120cfc4c4812480930124039838d0a0e1d32024c0b5016601cc1c6874d0d9e0e4403c863b000a18cc3788049020a03644c64105801202d402280ef84ce4bc2024c04500121a3c2ab8049023a03bc978837306f60cfc4c48105025103be004811d008a45441c880050376001c06c8ba901de0dec1bb837111b60cfc0b38e5b1ca6393472c8e571c9e15ac18b913681df04740dd82d7067e26240968128816b01cc1c6874f008a0df41bc86c0816701cc1c78079001202cc0cc83290aca04e485180b4816701e40778073071a1d3c1c8838f008a002400380e302be2cac05940ef80e60e343a6874f071e0114004863b0c66001c37880e11916057c059c3710d8101fe00481930376001c08c407980f21b8c03f80730e9e02cc2b183290212168432e80450012001c07783211652181a077c07300fe03bc3a7411986420b4c0b385e5024503be02285a2816701cc03f874f01de02cc2b841178a7204240dc8125046a08dc8d240b3829201140594109808a002400386391af103be03c86e300e603bc2b38329000a18cc8e0807f0e9e06e40a480090376001c31c8305032604245bd865f02fe0e4434d832108c616440b3410980e615c43a740ef80f21b8c0dc9062818f01141f98051013a372a05dc0450012001c0cb80be8167087c2d1832680ff01e40048073000e0d4c1a3815f02ca17ac5724079808a0024039863b000e18e43a68749071a0d4c1a3815f02ca17ac19485590abe13642ca843f0d1a06a2022c07900fe001406380b30372011437280f2808b031c08c807900fe02cc0a4804500e603bc1a48d6d017503be07780c7023201e403f80b30292011403980bb8652156405d40ef818e12cc25c8082818f02cc03980c70bda15641948481018e17b4059855901de23f4280853281df002403c807f000a01cc06385ed0166156419484b900c612dc0a480450c7618cc0dd8669237a14cc1c884db05a6054c08d40c780f201fc0598149008a02ee803811c80ff02cc2b38045001201cc31980070c7202ec2f68115065212dc259810902be01fc6b6869b068e03ba03fc007008a02ec08a8009021205840af80730166159c2f68329096612dc08b814906922f0c0958f5f025e031c004813d000a001c0dc80fb235a01ec36783911916466c03f4109801205c4084833d0166052407080bb0c6618ec07186f32429042605980730ace02ec2f68329096612dc319863903721a6c12282890cd102ee022812f0166159c03981b9018e02ec37280e102320ca425984b91ada042208cc0450012001c08c40c78166159c022800900e6001c07180c7065204660c985e702c1031e0dc84b30972031c084c2490105031e25984b7016618cc31c8d6d0dc64d6205dc0b30ace0024039800501f605c406380bb0651031e02280090326031c091836b064102ee03980b30012001407d81710c6618ec05d86f30e9e052431c84b70966436434d40bb932e02ce08c8079000a02cc0338221008a02cc002807900ce04d400480bb031e0c3203bc6d700ee270205dc045000a01e40598067017600ec29f80fd0012001c08e811b0aaa149c464873d148a0d540b38b2501f2002409e81bb037231143678865024e20843da8a4d12ba1f542f08188816704d40848079008a200c059811b1a56068617a90a2826b02ec03c8005026a156c2aa80630342428c97480f8834301e4695413580f201143198119023a047c490866a823302ec03c80450c6604d2084c079066d02ee022863300f201cc00480bb0326046205dc07900e602ec0c580c723020ca205dc07900e618cc05d80c7023102ee03c80730c6602ec2f68118820f0e441cc832081df162c1c8832081770114522812280f301140048073074a12d403c8329032634140634079808a002403983a50aca04740c8882f037601e4047c2f305a501ee1a0832080f315742b2934e80ef1b5c18886d31455011e846831721ed011669a804500e60e94319807703f2011c03c856313121a8c3334079808e011425a8073074a18e41d083291312179c03d4047808a01cc31c80470f7619742f385f50be601e2023c077008e) (q (ReplayFast.packedGroup 6 0x134022800900e60014003863900c61ad41b68321068a0d0c028815d032e02c4221832918d6020a028c04500a2062c0268633000e02fc6e8866a80c70114004856d0712213c9784051820e062c0268045001201cc2b3832901b2065c978836d109e1a94498832102b20cac1a18a45001201cc02685670652163c0cb8109008a45440468049027a001458d80fb0e36137c28789050d9e11ac4cc88c10b6a05bc3e487cd109646240318051024a045c11a854d14210146022915113160b7c02882aa80c701144e989cf08f22762028c2c7058a03ba026c073000a06e4032814900c6013432f805101b20612028c065009a018c022865f0c721a44358404d80c601940228073000e0134194855f02aa019c062805080cf0554004884f02b23af2028c06500e60134194855900c60524522811f000a02840338a41067e031c06b8510809b00140508067008a0fcc0318065029218cc31c8a4504fa19a402688191006144402889d311ca267c04c8db710ee0272026c06300ca0524522827d021200140508067008a0fcc00480730376065c978884f0202163c19f80c7024a013449780cc8143018c03280730ac60ca432e80a101b3011400480070c72065c05f92f1109e17a44f240a180ca018c32e8045037618e405087bd06410286031804506e20db43e5406380ca00240398005000e02840b380f302360ca42fb806300ce1974082406380ca0284079811b0012001c0b380730652065c0028663043e0364031411b8012001c0b38045000a18e42b180670cbe15b435640f380ca0524079865f237a0a0c02286da81e7002400380a102ce0114032814900e603cc19481930332065c2fb85f1271e4544082865d1006144402889e313b6273404e87231c6104160228a0081e7356c03240a1801202840a9806500e617ac1458328814301cc03281010292011400480050c720474050938f020a17a435a86ad0cbe0a1c32e8067039e03ca082c07300ca05246ac832881df06ec78388711e010286004804501de0e4403980650202047402280050c7202842f4837706f60ca419f85630d62197c06c806711b60a9a050c39100e60194080811d008a18e4050837301e61ab2080c5e517b503ce032865f000a0cfc32e80d900ce144406340a1808a1f2a04bc3170af24bac59b822d085a1cac1b3849f160d01ee4e186d3008d01e60dc834f12ad0196024800900e618ec0028633037201e40b8807b00ca054c04b80a10dd603e457d8bd705e60e3c122811b02020cfc0798b8d131104062f28b3c8143025c004807900ca054c039855d0dfe1ce40828328812f18cc335800900f201940a9807b02e20124022863b000a18cc0dc8097051e255c06c92f101421bfc37580f905f62bea050c11d0aee0cfc07989890bd22dba04bc00900f201940a9807b02e2011400281bb000e06e405f806303423124851811b11b60e7c17d824501f21bfc19f8e4f1c96229c15281c080cb01ec004800702ce15b4032800900f62f3402286390e190196004807b000e059c050807902e20124022807303760b5c0598329034a04048a886b91312019404b828101e609ac1cf80d31a8624244ef89cd13c6276c4db81ad0ea9025e0dd82d703720c9c122809701e6368c8d280d3139a312c0234101808a18ec2aa918c81e706e47a78f1d1df60c5c11b8986816706ec16b8009000e059c31c8045088617c44c4812d024902860048079009201cc002838f072206640ca8d430652036407c855d21bd01ee004807902e2011431c815102b20c8442783710d6901e60048073000a03cc03c8329011e01ec197837103321794082408f8012001c6c94079800a03d426f80f3037606e43089199184a157428384f50a0a31147fc92e9037206ec622829f001201cc00382b9127a0e340b2875d0ad616544c4811900f23d3c78e92211e8101e602281bb00f2419484d91b7013901e600380450c7210fc2228079210642348388d23188501e602282c3022202748654049809201e4047875c812f18ec0028633056234fa047c5f70bd202ca03cc045001201cc31c808f014201e42f883290ab6025c0c7870c812f01142f8863b001200149b1913109b501e6050863b00f2025c047804902b613644c481010232049c084812d1a1d049e080809700f22624050863b09b201148a8808f0092056c00480730c66001c31c8329024e15a409a86f102fe054c221850d00ca034c4e689e313ae06344ed406580ca28e20bfc073033a1d3c0228009000e18e40b28595087e1a34303413580e6001497780f88203025c047800900e6064c7fc83288143025c047800900e6028408081931946047a080c09700f2023c0508989008a45443d6804902b606e409a8f4f1e3a3ccc18b89ef13d626e41ee8a0d13ce0404084850c826b025c03c808f014226243d6804902b601cc002812d065204042b0874d06a603ca096c0090c7604242f5819709ba04646b080b7025741ec88290e8823301148a881bb0a36407c82c831713dd0406039863b000a18cc69f8328816b06ec7999039058641c204bc08f009201e400480730376353c17a809705ae064c194855d1a5502862f887be812f01cc31d8633072e0bcc378874c811f01240ad8079001201cc31d86330376001c0af83530e9a02d4194812b0f7e1bc4047863300e6001c004815b02be) (ReplayFast.packedGroup 6 0x3a2079c019088e08e47c1831714fa421c2568fb91dd615ac2fe40e9800a0ecc07386cb1f723e0c152910d1dd647d489f849701d103be0fc822f0ae2365431540e98bea4b2c89f856d13e503863298f5681b3011406c86551ea23dd47b680e101c700141d980e7016a1b2c1b992b3016d036602286551ea23dd47b680d901c33dbc22382391eca0c5c53e84ad27423dc206cc0d9017d037661c822b04a208bc0d840d98c7e3dd47a880d91ee23d9406f8317054a19c436180dd052e2ecc4058ab7224608bc3fe40dd8e121c14290852f227e15b45f740d9800a0ecc24440d78a5e01ea069c02b24a503363298f96818f195c7ce40bf8ca63da2031c1f900c502ee2248384816b27cc5de85fe815f19441208ab7183501ce15b86e90a1e101a022c0730089012618b8a74808b3e9c0228c5300923e22031c3f90ae101267ac8fa700c602bc7d286531f2a292400c804916122d92057cfa7015e01145248049098e3ea47bd80b51bbe085c20d920d074502d605a87e5223602ec15d91b48177189c52440b58472444a057c6cf149207e40578ddf03e6194c7ca8bf1083645ac63440af83f2292469c8e6719be2d92031cfa71eb23e8c05780631bbe011452480b1842e106c2b8406380923e9427280b11f463e9c00c80631f2a2ff433886c316121f9c44d9113045e18ac34c84450e5a118437e86d8816708bc31540af9eb23e8c7d38019015e377c5248217016502be7d38fa30ca63e545248f591f4e3ea400c86b31cce3dec01380af016a07bc54489f2816b29240fb825125f902c67d18fa7149207e405880b4816f15c493a82ca816b15c4165927503e902c60fc80190162377c059ca491a72399c2b880af083600cc7ca40b183f200645248d391cce009c057c0050ae20fe416586c30ce2191c3298f95075e29c436f40ab8c9a007c097850f07b230c407c834b2345019615280648143007410e8c69252e29540579360813b1714231406387fe2ab2026c00500990186002801b150204bc1c0922906ea018416980ab073e2ea2024c04900c63e52047c4ff1819020e5d092ca80ff265c17f80f880f71b2c63785fc80f314bc659404980923dea03bc025196d01260248f5900e727fc7b580678042188a02cc6a70ccd01267d0805900923e24207917c809314947d3852f1dc60b1c29580190caa3dac02486cb1f4a3ea415291ed0f1620340fc910103e6094461c4049800a0ecc93880e71f520ca47d1804914fa4de47d2405980b23e9a032c01103fe0b0c3c540599f42019402c863518f5016644a8ddf054a486c7c4801111162f4c733802700b246fc7714059870616fc27d8ac500b216ec9798fa280cb3e847d286cb18f5018e3298fa680b700a48df40599ef63ea4024c6551ed6060c60e85b71f4e018c02c8ddf002e016c5e98e67004e0122031c0510305016e02d80591f4d016e14f84d90d963e94152939b1eb101666ef852f1dc60b1c95a91b480a300146348895170e345c26a86a9009b19043c240498ca63e5432a8f6b03062ae40268bc9009245bc2978bd2809b194c7ca8c1d0b7a16dc07a8021250a3d62024c6531f2a19547b58183179245bc1678ac1244644fa023c4df0ad62b12022c6531f29002600b8ba2800f0ca43008a78800b001c3638004800f001430980450c722fda002c00900e60134028804700b200140918133160100160238005009a011403981bb0c7204dc09c8329000e316402485f706f21ab41438326809306ec002800718b201cc023804d02720ca4084805900a2012402280090c7618cc31c805b0bf21ab42c78819011e038407186f3132e262403b8119016e4392003c073008e013409c8329008a0024003863900c6019422e816080cb01cc023804d02720374194406380e6011c026813906520124004863b0c6603840b880e30de6018c0a885f70bd6265c0594063808a18e435a805b8012001c09485e923f9016600280450c721a7c02682f7008e002403981bb000e0ddc168813302260ca42f4816702c2041c202404780a201340048073008e158419480590326048c17b8a4501c6023a02cc56101c645bc0c5808e808f013402d804722de45c485040478c6618ec024804d00b60c1437581bb05ae01440dc838f03160bf4180805900ee2624721900d008e2bb482a405b80a218ec26c804d008a002403980070c72016c2b283290212064c2e4812305ee291459486b480b70134039863300b60e441cc839f00fe0ca42b38d4880b7014400280450c72016c2e481230d6a0ddc0a2405b808a00240dd8639032606441fb4051809a01140048073000e18e42ad83290be217942f78167109e1ad2002c04d008a00240398007000a156c19485f10bca4bc44278166800b0134022800900e600142b283290176016c0e74005809a0124039863b0c66001402885670652023c69b899680a30114004800700c601440ca80c480a3018c1b9837b00a1018e002804d00b2014417b89fd028901464c4805080b30024003856d0eba17a40b340518092002458d8051000a013431d863300b227bc51a806301d21bac51386d1008d018e51a863b0c661bb403d405980122c6c002804522a201340398007037221441948109011e065c05d812500f203840b380590b1e3614069918b234901460229151144628dc50489e114960f7438080b4800b))))) (q (q (q (ReplayFast.packedGroup 6 0x6fe53f84210c1643220d6c78f035a48920ddc285214906e632a90a4836f194c83d41b38caa436a0d6c4df15d5020e3c080828353195c835410d821a41aa09cc023084204bc3c78455027106960a18f78834301b41d8811c8327137c2648658831b143c912418b805600c46da4183805636da0bfc8a30395047e32a90ca81c313f491b40cd803e002a05fc317032501463f3880121f9012602480bf008a037c06680511ec23e0c7de8eeb01c2131c0c1817f0a723e7428c811e82ff03cc0d28de481e70c5c008818a81c33e0c7de80f301c23e72079cf831dd63ef418b817f1f7229f48908fb51022192490f80f2823f0c5c2bc8bec80a3047c06681a9009202fc5b881a10ca63b840288ddd243e20420bfc64d020a291c6f080111f623b9445e818b1bc1033602480bf023e03347b08f9d1f063ef4070c0e10319033608f8045035a0332070c31702fd033605f925100922dc408f80cd01c2194c7bc8f9f12223e5c7cd8ddd22fa29f40088c5f1f320b2c0d7c1f90d75033608f8045019a06b63298f79166e3e7a066c049023e04dc53280cc82ff0044016817e8353047c07041a588220b6c58883f28343194c7bc418d96e2379208fcc53009102c61d7811e810721249a640498092020c0c680b10ca63e42058c0bf008a02c43298fb50032111c59f8de5042e2d9469c8b551cd9065612e924c8163194c00c8045016206546f282171a7215c473683f9006631f20cac02d07fe31f2041c049008a06340418194833b009c88b41959f3e3e7459b8f7881070124022808303290666013911c832b3e447c98b371eed064e013801102fd059615280111519020e02480bf032a01140c9808302ca2cdc0224195809201140ca8f831f7a0c5c54b4195808a012400c80bf0d6606540cc8579166e39848d08edc83333bb47378197805e4c2a0cac0450c7e131c00c83af24a21b0c938924f0ce2039c16786cd064e1d0c34b8699088a08bc93184630c1e1d7466689f2832311241178c82831b01247b080451ea62cdc7b1418b805205fa0c2c31702ff48d40b8d129228d052601b930881073b347db40519dc224449364049810605c4041804902fe3e42024c08300a202fc02280491f7a06147da844704723e0c53e831702923ee20c2c0bf008a3ef47ce83b31f060c5c5fa8fb901622bcc8878449085502c623692ff1271012602280490162194c7bc8f99122229f422382391f3605269d084ac80930ecc0248bf503150126058863f00320ecc0fa8ad3192208541178bf50d862e8431581490ca63de47708e651bba3e6c017804882932fe433284bb105e1092058c6531f3d020e02880bf008a020c7c580b11d9a3eaa058cfaf1efa22f40588ee5074649b495a8de081633ec47be88bd01622a240a482a51f5a29ac361867113e61ab4128846d0c02313c2228740816300640fb8c9104a208bc61c819124c5020e05f805101063e447de801901623ee47c182a50293006418b814905760a5c405880d224644040e48c47187105260fa81f703f2094440b913b187102c67de86cb15063bac7c1831701620aec5ec923504a200a45c38de481632b4c0fb81b31bc9020e02880831f2602c47c681491f1e29f47bb41498d962a0c76f8f77058e2d5c11c881e816302fc0c28f8f1eee2d5c05886b31bb6398c0138a74810702fc028818d008a00640c9888b0c1e065415d814903ee020c89f41959d9a2fa411b881e82930aec16381491921064e7668f7e809b1b2c026418d80a202fc0c2818c832311143154047a3ce011c217418d803208dc648818b816e07bc05a4185875e2fd20bfc6531f0d05c60668fae82cb3e447668fb480a33d547b08f5b00a2038405f8f5502ca345c00b8dd7008a3d742238f631ec2222c0b892811db105c62238ab924a214bc06f93970e3616fc5f186fd17bd05967b18f611eaa02fc05886b31bae005c4458e5d1ea6009c0ae8ed9058e48d20aed24f0ce21b0c31f9251059e14bc19385bf0e8e1a5a028cf5b1ec20144070405b908e10ba028c6cb1ec202fc5418ed90d9631ec2958ab90c8249c419484f926f216ec37980511ea60a7c6eb801700b5056e1d98bf482b308ac0aad2f715bd054e9128b4b0f1d054611b81b6829308e47734005800a48220a2c0050dbd04e600282a8826f001418e4135800a33ba099c005087101d60028074825b00148f14129800a209a093c005266904960028b62823f001498140e7800a039a08ec0050701046e00292ae823300148f9400b800a002a089c0050c79038e0f281eb0f150366223826f1066443c1098b75147610b427384e9094217442c140c7847206da05fc0c71ee603640718dd914fe02fa071c0c71ee63d4406c804502263db47ba9207017e103c0088ce701c6397a08bc003196d044e0638f73017e031c06c8f511eca004420781051ee20a945828edb0a4249aa063c65501b2314c063410980462fec53085710a0a4972083c227075a14bc43d91f4820b103c32184fd079e48ac8f083d0820300141d68649260503ce5238de481d315c492d8a6081b3275402280d901d23d847b980c71f7a15e47b98f83020203cc6f24101912a31a4289846d170103ce0ff8bce81d3036402286551eea2cdc7b240e3a23a009c6ec88950836144c6cb92ea81b303647b08f731f5e031c02280191ee63ef40798fb501c6) (q (ReplayFast.packedGroup 6 0x90c3a640598c8a016202dc03d01ba016c03b901281bb037401e805b01423a0c6fc90211dfe009c8fa80630f0211b47b2884916c1037601e80a1250e4a5202dc03d0c8a016c02cc20d157207cc06e925123ea035c38d805881bb4adc10681f306e60b541cb82f305f21e1c16591ce80b700f402d80dd014201dc9098e8481bb00f40c8805b0f02212406e426f8d6e1a0206ec0dd160a47d4031840f08da3d9c5b0902e81bb01dc780405b807a028406e928f160a47d41fc846d04da028494791f508da018c13782731d26397c18b805a84e7009c9458e091bb2016e2bf8ad725b2016a137ce03004e3a3206ecaff03221e0441a80dd160a47d41fc846d222e15ac7a28ac481bb1ddc880878110923c3c06e8f0884db111c91d426b88da2d820c8c03d01424a1c0c8807704bb40bc8db9234832300f4050928703222bfc12e4191807a028407e928f0eee44043c088490c8a09ac16392351d2603f49478021032109ae82c80dd862e03720c8d2352366382414f819103b109768299277246a0b1c828425588922e9a050c3af003a0284005405184720142127c3b310f5051632381448423186410841098c160422123c02101f108f600b8812844f13c466042138b8a29b20cec67325c5038632680e082f711645b64177802e321a002c3b3000905d614192fa8207176c0818b9307ad057600b8cdc821706ac0bb40f799ca2d3c08286cb009b49c402640f3881e2c1432184270d861b1c90d85250a5613dc19487f1244e352c2e38003180e48ac024846d0afe445a03dc0291955013667a8589198500f6213803d009a01ec031804919a614bc63d863507ea19841678d7d03461d7489f91dd0d5d026e29783c9044d01ee026803d084e03cc024852f112a47d403d846d013639c47e78de90afe067204dc09b1d26415c5dd8e0881370c542bf8b6115ae445c42287c522360534890809b1d1d03ce031804d807a109c026804901ee03cc0858efd1c9606146698027042e370a085c10b1d0206146698029042e36ba085c315005e1cc43be881124da4042079d2bd062a03cc629810b1ca2396c2bf92388217042c7958ecd1e9218fc0ae80271baa106c10b8ad3170e19ac17c92c282bb0ecc4318bf51e99042e18a857f030a334c10b923902b903ce06f810b18a603cc7578ecd1da205d401492e11b7d05d61d9886317ea3b52085c315005e1df40bd8775238a204416c87b104a20964129926d035607cc0fb82bb2372350408585130a8e0a841fa81750cc62d22079c315047a03cc2bf8cd3042e48e46da40f7807a109c0268049062a03dc7388fcf0e623bba07bc31501ee4a3c634846d04263c3c7268f0d0afe2b5c02d809b0e0a2e0a109c02f1d263a444578b6081ef0c543bb87c304263c3c726857f01ee0532109c3150efa2004115822f168e47141288781109206c4829823d1d1905769248dc880ff036c445404d80fe0fd48a88417009901fe295852524e20ca403f8c6902b901fe295852524e20ca42c49379084e0fbc123815d003605cc27d807f042603ec53082b9069a11942e54249846e05fa123c589196e2db4001868a82bb1624295852502ba000c108c1730ddd05760b98c0681b716249bc40d58fa22fda01ec03d0a5e03547df8ab924360fd48a88fd107f211b491d84471fb2057430040d5807a109c06a80490a5e2c148fa83f908da036c8fa8ab908da180427d8ac50ad610bc11b8c6081b7408490d857f06362b5c8098cbf00b6094496b901a81ab00f4031d1f50a5e2ae4026ccf10c0100f601e8e731de23efc7ee823d1ea608447398ab9084e4b8493880631bd6036c7e880c9089201347ec8465049208ec539403d884e00f40248247049e4b8406a424f849e3a843c0857f06361df43bb88491172445c4008ba708da02e42258e9c849f2ae412781052436190c207922b169e11b425b91b119824c12127c24f252a419a127c57f063608f491c8f10848f3a0c77f9021047b0c6c398403d807a03549708e83005e3bfa06ac0d51b6600bc6e340d5804e00a4727403d884e00f409d92e101a908d6224869324c6219a06ad295202500f601e8ab900c749e4321840f243648ac65b852b1982180400183d10b121a2a01ec063111616249bc803d1c1608dc3498ecd192207e405b8e1280c737e401ec03d081e1e04424921b15720fcc9388cc108da45dc913403d884e00f48098e95249e035411b80c9009a11941249061089a29ca01ec03d084e119412480631d9a493c74e80d523ed018e11b8e832042406c11a8c090892012c3ce88830e2d00f60268e83019208dc3db806300790136338804d0d8618fc445860f02e6162427d8c07000603ec63b9185156d08d674180c9046e11249a6879f011108c600d8118844708dc18a8a5c8443195478e421f80d6033210ac6551e8d084e00d822114b508163298e1683fb112464f41fb8f0220d488180ef220d07d65e98bbf21b507be18a877d238a204490c40e390c60a94071417f854a05fa0f6c4450bfe360c31541e1802a07820f1c1e3220d07860f081e58efa1f9c1df81df0d7907860f481e5171209e20eec1791b15049e0938c6908362c2c186920c807b112401e911283a331a42368a58819b0eb406641cb8f3a02120e4d1dd016d05f60be8c68838f19546de41c588922ad20e1c39917ae469a0e0c52f1501) (ReplayFast.packedGroup 6 0x71a0b2c0e10382001c0b28143042a4114152803116a243a20b2c143000e05949708e3882cb059410ac1431e7a035c87341c18286001c00c80111e4238748fa806103460702070c143000e03847fe8177028648147fd40e183c2001c10a80e1000e050c0e38227a40a410a10ac007042a00bc0a1930b208908860a180171fc103860a180e1003200449708e1c842b050c00c90a6838f08dc64882bb25b906460fc80ad03e505de00b80151fc104ee74481e11cf103de32a8fc481c33f1400c9024808f3a9400c8e78807b005c0c84007807a038421380470142038402c800701ee001c087c017001e37ea070c10f01c1018629783af00c1043e01e852f112901860e0922926fe0182070c03d084e011c0bb80068163482c058403d81c2043c050810f007a001c02c813b0782004c0e34203802e003c6da413b9b62004c742410f821e080c213813a840700f400382150406231c00c83c0842b4b8408742039ce20064742410f807a001c006804d021e36bc00c8db4821f00440098e7481ab00540078dae807b00f4050810f000e003406a8cb70caa07fe79480131ba507ee00b8f0083a3003c6e2410f807a0284003800d196e074408780070caa078e83280131c2d074608781d10079074e6fc8013202507460038059001e37e20c8c00f1c15043e01e80a101aa001c006810f196e064400980d2832319547234181801e005c712410fa20a035207bc65501e7003c00b8e2281ab0354070c007001a32da06ac03d0142035206cc0172059035601e80d5000e005c02c8dfa81ab003c003403d800e00f406a80e1084e0044079865501b103ce00c83cc81ab003406a8cb7002e3bca06cc13b1ba50356006804d0022006478092e11b9102c69468fc0807b001c006803d009b013413b403d816200f493e910501a7195485d40b1807a02c400392e102ed02c60038065802a3f0201ec017000f03540328007007a034c32580b10d9619c432a809b1cb1034e06a806501a6035c0798e4e81a7001c08780d500ca001c01e86551cb23b3c75680a10a5e0fd42238dbd07f2034a06ac03d006a019432a8e9f01b23b5a032c0f7007a019406a80d70441035603280f7000e00f40188781106a088458291f507f211b488b856b158a137c1e2818080cb03dc01e83af01aa1b2c099804d01ae01941e64105820a44aa06ac0f7007a001c06a81d10ce2026c0c841d1807a03dc06a803d00621e044248007084e19540c891f508da011c215844d2165064632a810f1e51035606a8671013619544158f4e81ab00c43c088490efa220c32a81d1088e10ac929819108da0fe4295852f1e9e3d2c13780d483a3195441590f4820b075c96681d881ef0414003803d01ee060401e8007020a03dc026927c830319540879064809b1b2c02640f780621df43f78645221a0a7c16180f6821f009413b4105807a041432a83b5007a00c408786cb0485043e01e8acb045e00c43c08849000e076c0508e17021e42240d8862b0d8631645558bc4821f1ddc3cd844719ed041e15783ca820b00f40188007075e041464993090caa441487a4105807a0b0c886829f0c5e00f4018877d0fde001c07bc03103a5038632a8efa80cb00c49848214800f0194003825f1d3d013608292d30099001e032803d01c600f40038065075e1b2c0998655211207fc6d580e1100236648324065800e035c03280f3807a195476b92a51cb10366161923480cb001c032803d01ae195406c8efa80cb001c01e865501ae20ac1018f4e800f001c2138065150618d404dd1f514d614bc31f86c30c0216fc31591250d2e0d440c08ac480cb019401e809b0caa396204dc00700ca00f401886550d8603dc77d8a0d03f63ca2032c065007a00d400386c301ee195494a906480cb00f4003809b058619540328ed31cfe106c152932d0ae1026e01e86550136036688290108137080c01e4047960a026c0834007808e001c06c803c81c719547ed40d9844214bc58291f524360fe42368655211209b48324047800e00f402382c501b2038c73f40d9807a011c162800701b200f402382bb01e647d489f846d02f200c40f387a281e700f40188047058a001c50681e2808f001c023803d118e00f432a80e39cb23b4c767852f160a0a9444a921b07f236f475691671a7a3052023c03d000e011c32a80d99df640242978b0523ea486c1fc846d04da3f9a023c03d0caa00f40188007008e14bc50691b2808f00c490d91b30f0228341528849106a011c85b400781b200f46348ab90926001c07182c3059203cc74f40e381b200f401a825f01c63a7c91a8ed681c72254289803501c603ce0e8908881c71dec00d84fb021d036601e803501b20b0c1649091211203cc01e803515fe419206cd271007a131c06c840f243648ac113846d244e1114440919481b3195403281ff04f643dc87a8da7202242ec6d480e301b107fe7ed8e17211208e40ff87791b5509ee01a923484ef2d3c531921b0d8e089a079c0f3169d019674f8ed31b7a019473f425f8caa00f2107c32704be083a0d1c5f5059e068a13acc8903b109ce45f844d2512026494c4243875e090c9849064848704cc84442339022200418b822b053608bc11940478a5e0fd48fa83f908da011a02dc6cb026500f601e805900b50646424883508560fc41e140dd8d8619c4322862b0d2e))) (q (ReplayFast.packedGroup 6 0x194c73f426d80da002a12fc6531fcd033625f82ef1749023e0078df4803f0334532801f09fe04bc0478323176e18bc2e3883880bb003c02e425d97c2003c3bf42438c9a1b2c55d4227804645f4302841d02f60ca4614852d1039088627f91e4842b194c80841ffa58a2e920f7c78103dd07d611b926883df2164424840f243648ac289846d099a10ac26f8445244d00fe62981e103ea109c07b81e50162010c01f817d20b100fe21380f703fe07bc673823708921a4c1fc803f24fd07be0f78b371d2507fe7038b371c1107ee272923e83df11240f741f583ca40b40218b37205d07966cf81e483df006466c41e58086109c07b81e50022475c0ac81c71d5d07967118b371c49070611b81c082b30044013930a813b1b0c04e862a8087001c021881518a605620c3c251030d056600380431f8e001c0218fe30892109c07b8df3001e49fc0138e7b0d66001c0218fe3084e03dc6f98fff088e49fc01391d71cf5010e62981e502b205440088007204e112411b869324fe010c01fc03f0f6d056621380f7000e380470f8c3d02b1079662981e50022367c00381c7215d079621380f7000e367c6298e1e83bb009c05281dd222d078e521807a83bf00540f241d3862e2f820e0c01519c2312a0ddc22f22364522082c2b702090566224926304f2077c3494083802e020a07bc0f7024f0ebc00d81190036001c44a841b18d2049c2f6924b0c42056207bc0f7014201220dcc237045505f62bc844900c64a4c92a4177805e303c6c38001109220043cc827282b3156c30c919081ef29fc07b815920f64b848b1415981ee05640bb865501423fea0bbc15901ee4b840bb415982b205f400c831503de068e0f581e917b105f607b815903764564752415981ee05649709043112a144c822922f0e0a0ad20bbc0a11f89056600380f725c240f400381b281ef29fc07b413b802e2ec207bd1590142001c07b813b254e4b846c080071fae406474d801902b104ee07b92e10275059632a901082773604003813b1f8e39ec142900282b300c40be413b800e04ec0ac859f1d15056618c857f0032001c634846d085e445c4228031223622d495d904a8277001c826865521e1011e88a801707f2011a07bd2e11b02035e0038e3d204d030e00b839280b3030c169400780b214bc5e98006813715fc03fc31b1a75018e00b804680b3001c04d806300b201fc78e901f20f600d424b8bd317fe4564295906503c601ec57f908880ff016404d8d450caa026c02c8063000e405c24b8ce717a62ffc8ac83f90a56404c0e98df900f600a457b901a80b3018c00384c707b6125c6738bd317fe45641fc852b00b201fc06b81f51e5207fc6e9802b00f62bdc7a340d780fe0164003915917fe018c06b90e9062e03cc84340d7800e2ffc8ac8ce707f22f4c295807f00b200d4161849700f6035c08d800d246a1e0485d8e4721ea20d48b340d7800e2ffc8ac8bd30a5601fc02c80350586125c03d80d701e648d43c08cfb21e9035e5ab8e23001e421a03fc65500b3001c5e9852b19ce0fe48ac8bff092e018c04d80591e1a410c8168e070052004c3c0807b106a459c8284059800e2f4c2958bff092e018c04d80591e0a3c040fd8f0f062e01ec784844724c62f8203dc5ff16de241202cc00722b22ffc031809b058e01648129045225a37fc8da801324f50166163800717a614ac67383f922b22ffc9388497157203dc035811b00fe003406b805900f619141ce80c104a22dbc5ec8905062e185c829407b80f60c5c91a8bd9005209446f485ff14fa380a03dce0900f63f3a07bc2c7075649b45ec8811101a094488785ff0276363c7048dd901ee380a09dcf67205e40a4095c57f01722e9a02cd05700b2381207bc447174d038600b93a681af37ec014825c8137475c003407996a62aac34c40639572001c24587af23fe018c31a852b087901660149234809b4d3442288490f8a446c98340478892442c9a640078286001c0268ec1009a001c023805900f10136023809b004a013204dc13b01ee0384003812b02b22a0c06b8b050c6a0fe404d82570c2e43820acc0071e7504ee0708007037103de070800701ed027604e86988257195407040f78caa04aa070c007008e016481280e11e0a035c58283f901422a0c31a8dff0026009c04d902526d2494a070c04700b2001c8229017204a02846ff8013044d01e632a8e88808f314c023406388f649ba030c6470225011e0038143008e41ec02380070286458c03c8063000e050c02380611d3101e60038143008e3f5474c804901c214bc8fa83f500f2035c6be8b2f20fa18d483c85650c020c6c04d907709f608e4562856b02b103860a180619e2a3f5482e8019032d011e003814300c204ec003814300c239e402381c71d8501860a1800701c2018477a8063000e050c7fd80f70286001c7fe8049063214bc6be8b2f23ea08840d1913f05760a74408877d004e04bc6f8406182ca14bc6be806119e20a620b2c00701c205940e0814302ee001c0a1882b1e0907060a18aa5208905960b28007028605dc0e3416581c20184031800702863cf2030c0e10286001c1ed80490382059418c82150486035c030904321ca00c442d406184be4104890881119be01846ff425f806249ec89342439e0a00c43be8811224e44845df8b271e7108560b280e10382) (q (ReplayFast.packedGroup 6 0x4e440428e0c803f035404b9073002208dc74b8f791222055c07887f9005e009c8918f131c1a0b3c00d812f059a007c107905b07324d04889401181aa025c83580ab20d2005404b80d520e6004414b905a80233a5c14c85791a5e34cc008802723861e0488b91fb100222dc42c884908da11bc23991f1085a137c2a085ab088a21e446286e120b61394223822320da1cfc199844a8157035404b906b015a006c09483b101aa025c8398e971ef22444055905b003232d49c88f13025e064427740ab81aa025c83980151ef2006c74b8cb51e2604bc05581c3035e2ea2056ce971a6641cc7068027015a416c05f813d010b004401380010f32337c3f380c9046e0efc0788bd10d7a320c042825304b20c2c1738451021502fe48880f0815b3a5c013802301e204a4488409781aa025c1438eb8812f02fc14780d5015a025c05f81c7002a070486a81c50d96056c3f4843b21a5071e14790c4838b4354121909c817f005406a81c703c902e645f879f1811025e05c828f012d02e604b80d5017200645b8909c8173025c06a80ad003643145b8909d261600bc79a812f046e33543f981c4812f07d406a8097017e38a204bc1f501aa02b40ee80150af2085c01391c30f021ddc88b91fb100222dc42c884908da47c421685410b560c5c2258097017235aa111c5790e4a1ca41ae8703160d085e59b8e2e83eb03540f2c1591c61077686280bf1c4d058618b81f4815b0a1c0564117888a0512056c0d5022e2dc410b8ad3170e427415d8c4b21aa02b48668675036d02b61d8939100de02b47cf812f15ba3cd208bc0d5076238c40138cdf0fce08dc6418675088a2f4435e82a503f243545b3909d08a6434c36181450595035606a81171d42050c74c80071d36367c58e8e94822f050c06a8117076a056407b826b1c1d045e06a814301ee0054003816120ea421470882d5022e48ac236802701e20c1c18d81dd117905860b081e502c2009c00a923d04890796013801520fa419c08b922b08da445c59980f1014a15ac99f804882c303dc70c8e0b01ee2c7470740d582c207940a180f701aa071a0f2c161028600fc7614161800e050c07b816103ca010c05f8e3283cb050c0b080bf0286058407b81e50032071a0f2c0eb18a638720b0c0f7000e088c0f28019152a08d4013877726361e6c318803f076a438c938924f0d8619c404e823702c1079662981e4846b006411a8e3883ef009c0fb41939856064c636426b884e03dc6cf8e0a848b314c82e40b7842e02dc56941f781921e4a0cac06f07624e420b0c24506a22dac30e412b801e37c203ec14301ed0156224815c80a304ac0a0800700a23f4c1328ba11a7202d45c381f920da383411c801114ba07dc488405180aa109c0958d3903f209ac028804905564c3a028cba104ca02d41359257032a01540958141076601ac15a807d02c24bc42b5846d085e194c887805084d74c84095c05517420aec095842705120a9c02441b787661b2c3208112825706dc09541f38afe09aa095c055084e05040038ba105760a240248315053a2044406910f0256194c0f9412ba02204ac80441f39fe615fc142405580aa06de13280b51741057e0c7815e80c30ecc3658060826b43a432990c480ab05040038055036e0b5c02a8d3903f22e8415d82650282001c16c8653058a04d40a08007058a07cc02442d9979e43a20dbc1b720d10b5e02a8141000e2cd47f542d5a13e010c82f42d38fd211248ca41c580321fa40e242d180d604da164c65321110b167f58c71217d0af652f82b987ca2cca158c01105610ad6132818f2325079685381e520cd0a665b88e0c80a30144844427d985647e40ab4223a1ba010c842414182820154144804904fa34e40fc82ab210a00541114283845e45d213ec289028201540248ff526da2e8415d900506363f5c14e881f1022203437a910f220222cc135c26b089505068eb828900aa09f40a0828310d2244415c82b48507050402a8289009234e40fc82ab02820154144804917420aec153930e828301541448ba105764db40a08ff3050a3faa0a0c05505124db45d082bb00920a640248283028230fc4084141a72e46d40a08fda85330a647ee42b98032071c91c9068856b48e486242b1805a1df2154c317037109f68eb82a9051209f402a80491a7207e4155c31b09dd0aa6144827d00aa2e8402482bb18ca0a9e18a829d101a440418a81b88547194c874427da3ae09f2150cfdd11623ff213ec28905424e5c02a936d1742012415d8283050a05047ed8cc9170603042898179011e2a049b541419716145c2368899183209f40a04285850a3f4a0a0ccc9028219c47ec428385063faa150cfdd1fe63d8c7f4802326520a667fe931319910a5e2bc823718c24d3214ac653217509ee13d8fd6851f0c5c5a0428b862e0972144cbeb03ed0a1e00a81c683ef09940f9c1f7031e07ca0e7c5e7039d07de0fb8ad506ea07ce03592f1017a1afc0f94285862e46d4408880d221e4404459842f085a11b405c844b1fd90a0e7ea8ffd1ff6145c91741678ca6374a060c579236a0614901881107ce225a02ad32900da124413286dd018201540f9416182ce10140b042818b3201b4309848f241d09f605c885284f7010c7fa42778056447202ec02700b907fe0ff8abc84e720dc4248835196104d609a804884df) (ReplayFast.packedGroup 6 0x4e462980c70472195c32a8151002a38bc03a8acb1d6d054e1528160818f314c09c80c70cae065c86990bf02a6431a0cbc19720d6433453e81be832f108430581a9244a142c3c781ad0092087c0ce84671b5612f49ba87f903f2448c68640c798a604e432a8657031208e40638b67088a435c83890c32352432a063c0c7032d06a683490c514fa43020ceceb51d2e29f475c41979c5a383453e8e308257008c095407d80e601f20cac00f225d01ce30592a30cc601ca0c8cc530313195432b90d08307247c0158b96812f195c7f6407f812e01fc0aa86550cae314c75b4159843a10845e5413fa21e215c21692ed23e102a601c818280ff02a46298023075a056408c86550cae04fc7ce807f2185056632a8ada8153314c054415580460eb4136413998a6047e0ed8655016e3fc204bc08d012e023a034c78f0e964a840344097823e19dc0768c5302b2064432a809681db143c30592a316ce0adc33182130cb502a632a865721ad025e32b8257062e08b43fd87a1220a00c401180a921923cbc85e8155027219d42b58e290192025c94180a68153095c18b822d0ffe446c882865100620a6c076829f05820764997822f0152097471640a984ae08b43ff88b50ff221fc3fd87a100621cbc0aa87270d0e1a0c2ba857d22be12a446888d3109a1f7423a8189015106460d4865704ae1944834906f0e5e19d411d928910021fe442b887f0d0e111441c84d109be01bc61581a482b3195c08f8c53011a431411d93771c621e3c3a5806908aa20f208fc65718a6047c32b8c5309c2095c2bc81910caa20ac18b82331aee35cc0aa910f10ae05620c8c65718a64be20b8c24f15a1059600781f6819b18840664065802e01920a0c1070c5100fe0de803e827b04047e3405180a2004209ac42701ed041e10d81068203050400840b1802e07f2047c08f0022231c738408f8202023c0088900811f023c00881351f8604f40b28fcf19d2109c2bc81711f7e03dc18b80b11bd2009c8e1877b2572451c3c09235102222dc899884905361ca48f8866f085905c62bc8b671f7e111418b842d24aa211488d88b5236a1cac3838fcc827b023c00881351f8604f40b2c1431f8904f604780111f9e15e47e5813d01863f0209ec023026a00440478fc3027a3f3a0a7c649029d023e09a808f1a2905662bc9231085a47c4975847308de16ac2a083bd2355023e04781430caa3fea047c159028603dc32a808e82b300c488e857902c9054e2bc815282ab05548a24157a29e308a0a7c45f0a1620e209ec5791722499209ac011016d04be24686c30c7e19d416585710ac61eec6ae929b033904ae3eb8b230651044e2b1810b884a040e30984b500f5040600880d5800e02dc060cd151f8502de32b924481571e8405340a38c86028a04fc6531e9d007e0e480b48023004400f93210022027c00f826e813f027c00b8011003e02aa04fc011003e027c12f40ad862a052c955829a813f2dc4008801f013e02ae01981850429027e329808e803f005404f80d5003e02ac05b801f013e02b401d8011111e194c76b8ecf0552114c5af40ad813e02b459c80108157027c0088a9d0156027c00f801101820a3c76540c1832a2b4c15d8a9f0182194c76b40ab813e004454e809f003e00445a180aa81d7317c33440bf88e200cc3c0866d18c502de0ad80b6815b2dc400fc015003e02b40088db3005a4c2a056c011003e0564102407d8d9a040202ecb230a11013e01683ff18fa2cfc1f293be803f007c0088653050e3b5a00fc05d0022007c027847100664e8488b401f80220174027801f00661e043298471222e15e48d884450cda2d9c85d404f802201f4056804e803f00cc5aa88110ca6007c878404f96aa2044019804f003e0a8a027cb55102220043f38033017e19cc00f806f0ca604f414a804f1c8d02fe05f818501d502b600880ad00f903ae32990f4815b2d541ed80ad01d60a1c09a40eb80de1a52056c7e7100202fc329828721e902960ae884080bb004404f81c100b902763bd91330af24bac1f2911680bb194c769404f87fe00cc06481f700021e0459f82010f2220dc222804f087e11b4052805d07da0d94081407d802a01f40568011013a398206aca9d0021032e22d8220817f08e487e40ad80fa00440568db30562200411b81571d4102b603e8159040a004203ec0150022027c03e80ab8ca639b203ec09f0022032c016807c81470ec433a8112813f004404ec0332615021e3168635157501f63298dbc8023004403e80871fa60a3c7f9409797c2351c67b4087802201f47e98ff31bde39dc007818480fb0044003807d1fba39cc7eb814301ee3f546f58579010e0662049c67124e20272043c00f1bd501f603e80070022021c0a1827b0126025c04f80eb0255027e0138184812f03ac73c409381d637c2043c00700223a048028df7001e009c3be81431ffa0a845b4819900920c1c04282251906021c2248fe8810f07bc02140858ad6009c00087990eea1e84064805d014610a40bc808702d2058a00fc31702e246d2008c0d5012e02ac8348e97002234cc8398237003e04f40498e0d010a320c82d844509fe1b82049c237002a006c056905b08920b4c0fe809f012635fc13c40ad87664e4400a824309fe053c0cb8f128157025c06a8011076634cc74b9073003e04f4662806f20b6)))) (q (q (ReplayFast.packedGroup 6 0x440442188b303e503ce00e821d19321d2a070cad9186a4ae2066c4910dba0c9406681fe81a7124403d40c597c208ec229818881871d2c5bc932e817b0a7c67c40ab843a050201ec03d000e016432a86570156426a059c15703a502ae32b8655007a001c838803d002e195c32a80070186435a040c0810dd208fc0ba834f1ae1029e0038f3281030ecc010823f025a05d203fc0210251014e01082af01f100f601e842700b2014c03f86570256425203fc053007a195c086865702860ec4010826d219a0c5c083802103b63acc0188257220a451479787fb022a1e8471480131d6603243ef80a7218e11b42ff85a301e9014e01e865700a601fc0a1802100b2416c84e8645043a2ee441581251d4501fe0a1865700b2416c70d8ae70056016484e800f04ba20ac84b80811d45014e01e805302860084092865700fe3a5c3a5822f002e2b2a03fc021024a044403f8017017901fe01081250229014e01e805302860084374822f0cae19541d88017159609b475b40538cae00f40598021024a050c00b802120de01fc7068e9720e6139432281070192095c3fb81a500de1f7c836805303b208bc12091cb0b461fec23680aa80a71b0c33a8645156e07340298240816700f40108059016502f632b81431ca620ac79a40b38cae049432280b3028601fa059c143024a02cc05e829f03b208bc00b92b881670c5c488806f016502f614d8811101a44048a282030ef902ce86a81810cea069a052c77b0eee0c5c98c4081818e4c42029c12f0b4500f601e8655210601648568017018643c201ec053007a1ba411782b7004201649978655010215e40599065269a112405240b381e6030a040c655056e4cbc374822f0c9e01640c090910cae00845658081089200040ae81e90ff208a2040c059017a3aba029c1b3007a1954374822f056e193c02c932f0102005c874907b00420c5c02980b302c64ae401c802b1c4d014e18b8021008a4a7c94e87c700a502ce09892b8810341748538e1d062e00ac00792b880a7064c022403d8c8a00f4040865700a6423c837908120f215e407b8017269a3854581884880a7195c040803d00a641ac07b8e11005601c483a405389ca014c010805920fa41a40b880b31d32058c02281230fe902ce0b8802b002e476c5da8acb088a02cc41f40bb8af20382040c03d0cae020405d90ef002e030a05dc0bb0042005c22480c501a60c5c2bc816d095a06ec42240d38042435407b81631c8a3eec01591bb253d0316062882b02da3ad442480f7024636ea062c65521ed02ee01090c121ce03dc00b8e35105600ac75f877d02c64a7c0224081807a195c04081b3002e02ec061c31703460c5c91a81e7228d02ee2248017219a03dc93f802b1c750206040805389ca005c0618449017615e46908031247e21a475c80531e6902060108081006a00ac06280d31e5a03dc6e640d383d207ac5ec8307062a05cc0224081802e13948ed87810ef61df4040844f08a2216441a889d0f66446c94f86551866133c3e087eb0b9e150c06982c3236a4c542c240d39952148a062c031026203dc758408181fa005c27291db0f02113c2288859106a227432a8c33099e1f043f585130b9e0fe42a183f51ac6148a038c449256100f602c865700e2416c833905d20be03dc2bc8e0b007a09da038c657004201640388081213203dc0b18e21018a3e3a040c0590042020484a80f702c6387c7c580c580560652040c0bd062e03142bc891f108a1ffc0b68c39045602040f4877a818b008402c909301ee058c70e936f030502f602c8021213a03dc0b18e25030244447c940718cae016403890b921323aac07b882b001e3882038c65700b238f402c8071062e02f42bc891f108a1ffc0b6914504563a8c04080f703161dea05ecea5212620ac07b800f1c3901c602c80d280a705cc0c7806b00e2014c19080c5017a0e441b584b9052505ce5e6806b031e057c0b985950bca2a040e7418982ba1fe20bac50119d505c607b8e0e82c70ebc08c41418ae2317c16541398caa195c84d412b8286427a000c01702ba0002091c02b14ad04563a5821d049903d63228241190a09a2029c1070c8a00841b6814102ea014c0ea40c7820e1914010826704c2090413a409b95224bb45bb407d83f20592038c38d05660502034cd290ca2008c0ec8823223d016603e84ff0272305c69484bb037e05c403486510486001c01181db0c0a0e741688059029e195c32a8189018e3e7404d90d680b305c402c812a80d301f427f8139182e34a425d806902e2021c0038023033a048c6a5870b08ce06a42e3912b01ea0acc08a813700e2058c190837106da06420b8c4ff004605ec6628bb70382089c8b8406980d204e2091caaf15a212ec0d7405989fe008c5db81c122e2066c296812302e201620e0c397176e475417e80fa837f01f427f9224835f2b446a5881c835345f420e84ff244a1b84011860503524e1431b41a9a2fa107427f92250dc2008c302817b198a30a45db84d722de2be41cb91a3223d06768be841d029e04ac27f86e1010e001c3618a43103a1f8464e41978d862ada0c8c6af0d6a12f424d4151807200d49924131806200ac6dc40f9826203e2054c5ff0be627ca03fc031015101f603f807d0273078409c40c78cae4c7203ccd5500f101fe06381bd00fe0642063cc530312) (q (ReplayFast.packedGroup 6 0xe5c1258baa818f195c000408381063bfa05ac72f0476452c0e940af8c46040204dc143000101a6003812280af109c07b8de900ae37ec0988e0880af0ed421380f71bf6015c2bc8e0880af109c07b80571c06192c07288011022382418b8021186d015e33b8d1b09be1394022864f0209010e00380432031007e32580211ed20c6c80a80df253e4b043e3910f003e0a7c15b82b317ca2bd44069101116608b41288057029a1cac0bc875300fa01a4818407d81362e9a034c2b705660abc3258673156e0a4419380b506fd015e325857f206219cc02b401f9ed2007c2bf857d206240cc040807c803f3da418d80210c960764117822b0ffe22d480a9269103e0b7c94f910f0f8e19dc0de814b0e520ab48cb903300d2408c00b8255003e40c204dc445013640d40578449204502be3c68221184e08bc81984df04f9026e04d83192029026e0579037010240cc04d880122e61ba204dd10f10ae31cc04d9022815f15fc18d8adf116e443c42b842d088a111c8118d29013640ca03cd03b0d8619c431f8317015e0e3c1cb806f02ba031c03c40af888a00043618671028207e407d902301d237f400786bb1f8602bc01285a302e211b414141038d8619c40578c170b46099c20f847f0d5d03ee0a081f9076a13bc6808fc30e3602ac0858a6080fb034c74380cb204640e480a86c30ce240ec00b801f09be0c5c9028f0300de05040fc84ef1f86008408a81711bfa08bc5f280c9045644ac4008169039501be1c7839f04d2057200fc67301a601847439015008a40e481d8317240a007c781806f02a63f0a037c6c30c7e01bc55b8be5020e0502037ce87265e37f4064806f059601f4530406f80aa265c089857101f2310426b812106de2a1a02ad125180629842b883032745000e81980fb202a011481980550c7e40ec05d9031002e0c5c00182491f85000e42a800300de465c7b440bb817640ea07dc0172076015481c901501f604b47e140fb8552067c4008709183d015600b84e5206e40ec0968fc300aa1f8c88082a92029015600b84df09ca40dc81d812d1f8608dc1da8a8b0d7a0a7c0fc86710ae21b0c16583f90e2a040c212801b00aa03ec81881690762045c5ee412d8c7e041c01092a30dd2090410e90151bfa40e40528b370b4604b4248903080ab112402a884102da40ea02ac237002a448c1d4805482c304f40038fc2828b050c0fd8000826b00f465041119782199a07fc007143103860719014810b01ac6e28ced023901160a29049203a04447e586450042058407f902b008a40dc09a8e050026060c0c791c3253e3dc401380e1060e06640428449044a320a0c1c1111f9600843228045206e0514824901d02c22f4c0b185131ee24a7444c4181804203820bac17522dd04460888001008a40dc01f901c82c30004088c143022105160038111808a40da07fc04518a640da050c3e30f0101de2229264808b194c82a4001831a00040c090248003405c0cd903100023f141da904503460aa40b0823709de20040d381f9106600047e28145151e15c2000c00100ee4092000c3b501fe4104088903f26d208ec0228021056e0002022c0ff208204440cd9031014237fc81f8027031e008415b8163018a45fc02240ff8c8a00840c1903d033640c405080ff1bfe011480b801302c6063c013819c831b060c81e4111831a409400b819b022240c20c6c18d00e63f120c6c237031a200411581a3208906360d7818f031a37fc5378bff206106be0c68cdf1bfd06a6019818e81ff139407b8dff0026405c5868801102206a407f8fc4835300845f38c3b0c9640fa03bc19b00ed06068218c530301069e1159025207e4da4062804b003637fa0d1c317202d058614f8161202d051682284e52082005c33886c30c7e0ebc80b80f7062e37fc0888fc5055208dc277804b03f211140a28666822303dc6ff9017037a04440d1410580420412067c23b002634741e388310f36440494c861d04522f8406787a906b2232a0d2c021014901de03b90308347063c7e2864f004e00840cec0a52089060e00381828337194c8214197a48a3f0a0c8d259209505c632591e8802300440b88263032202d40f841718042192c414824102e207520c8c20d0021063e0c58e85031e3a240c88e928317314c0c5419183223a2c2bc806302fa3a1a0c7ce910286063a0cac0251a5213fc1088cbc8327194455d4191800e062a0c7c6531d0d062e4958e86831300f40f0808e828f0c540a3412d805a04b20c1d0430303194c81841718c9605c20bac2fd0602075a03ec3f900f905ce00b902e81a70c942c680d282e3081c120917881d348942108a610abe03a202bc057155618aa0aec0a914a5055e11b8abf01c504fe246806f0b223462098c2330af204fa096c0271d0d04ae329901e8107020c781812b025a3c0478180071e0e04c40fd8f0a82633c3c0038f07062e1124097c5790e6504b67818eef028600fc78240839e06020c095c1431e09020e5ff8a7f251e001c78381d103dd00be019802f1e05018e03183e30105048e48e9022823f194c82c40e383c2038a088cbd3092e0442071c03d01c50446361867103c5043601e811e80bb1154281805c81fb065c60d40b38e5e02ca075c6450432484436480ea819b19d406683250dba2d642dc8c81050103e62b88a610436485207ac7770636) (ReplayFast.packedGroup 6 0x441d380508023005c0028011007a00e40718c2d047608dc804401181ca003600b84c70636003411d845317c220043fc879d106621fc044808b07860f1c62a8685095e16bc1fe872f04fe13b48c3885e801b00141648011017200f4006401f94de380a008c0510cae00360858005800e00340088145003e192c01e8671005e034c3618005010201e41e94005801a00440a2801f005e001c01e903b000a034c04080790186037489286190c36135c21280f8805f00440068145003e00f4003903b000a408c32583b3031e039c03786cb0156005c30481a4803f0034003801f002e00440608007001a00440a283b303c240ec18b823702fe016c022401f801a00440028007213a3f7c811815721350046028814700210036017801f001a001401b80d5007a013c48e803d01ca194c22480c301e500de069808f007a034c0c780330099007e0068007026a00bc095400d8cae06f402880e50ca6407c18b80050ce2018402282a5224220444058833224640b45cd80ef102d001600680050486007c02c8045006b054c072401f801a051432b812b001b0034002c00500a2329c002c007000a007c0a583091f85007e0028309016d001602c80cb0046000407280ff003e001404792db1bd2046c00780f50091001600284ff00b2032c0008221088a03940a7824300a600c4081818e80630afc8878232803f01640728023076a001c1d980a91bfa007c119800f0232470c0c5402f80a2192c106815b02821b0c0834005800a00760338050801b06f40284005813e0074002800d005e00d40ef402f807a001c04783250b263d5c0748030801b195c002c01d013e00bc002800d00fa034c047400d806e01f40478fc901ca08ec18b92b9001a049203ec0e5006e0c5c0784005813e00bc01b801d0ca601340728675000a414411d80eb05164b7407689ca809b194c065864b023e0c5c06c8180805f001c00e809f005e01347e1807d014a2ebc6629023002e0692052c00700fa01347e180a5001a005c00790231bfa05ec32884ff176e2ee402f8c16814b001c03e8317029101f6003903a809b001c99c80f0805f001c00e809f076600bc014806d023a37f200ec09f000e031c084800101b63f0c0268f69003a00bc014931f02350076003804d1ed201f46fe801d0236063c052801702b2408a052c177206a192c052407d800e003c3be881101ca0c5c087404d809a00a4007814c809b001c6fe801d009a18bc94f80e5221e01f2026c007062a064c81181110099053618a800702931df4408810fa4da40e206dc007018e042404f80db008a312c16390388213027c01a82c3007a031c00380e90efa20448da810910fa3fca084c03d000e078406d8fee81d300f400b80150151031e32b800101b6031c329804501ca0c5c0748811101a443c8808c390456094411781b1021229f4828410981663f22074c045224202da063c653018e03940618e06818f036c04f8109006e031c010803d0c8a0292063c09f018e04240878651001a00f401d80e504662ee4329910f029218140ba80e9032a3dca0a4c03d01ca2e9c2228d28821f00f401d810e81d3001c074805515c2091a084c0b70cae011401b8a75014f0c5c072409f821205240a8820b029a0524053815d005a061404f415d82ce029a0a6c017029905463228108814b0294072414d829a0526084803d029105360a6810901723caa0a6cca70211052698b80a68213029c0288657262d029e0038f35014e1954041805101734adc0c392908153001c263816100b23f7a03dc18f000211c43298e07017240b4054814f00f60e6c0844133811e08c46f4410b8ca64142042c037005a00e4042802e81b71b2c1d980e7026608fc2c78b270a02036c36580070c8214ec2ac810b0ede1baa0a3c265252104ce0408132805f00bc0a8818e828b001c070413380a201240a381e10d9601240a28147000e0ecc0008149202a020c81c82c718e204cc81a414980321b2c1d9865302663c340a49050828f090c263814b00ca05847778fbf1f9a2bc40a3414b800e04320a2c243028a49847e041458486012400381e100ca3c04811901315e20c54408926d205904fe41883c302770f8c3bb41178af6045c09d90fe817302e4828413b87d247ea08bc3eb057102ee27280ba822315fc81d410b8d9613cc378855909b1041e104811081fb3dcc32981431ed103ee229903481e72cfc70340e581e6011e02380e501fa3f3a072c0fb008e03940118107031e01dc07b8e08820f2ffc023d02f209a0394000813b1f9e1124083903b0216011c022818f0dd203dc1178c831c11041e0838e09043a4a8c08b410781ca041c000413b823e03940009021007e40ea096c6dd031d039608f80e48243112400b8833221e1df41ef813a822f045c0224047808e3dd40108162821740ec003810a808f011c04d4117898e0ed40b98bad021503ce00380fa81db1914079407380e603b2075c39f01d5045600b87de8063433c071402f806200ba089c06b02bd013e01e80008027004c027410ba0760514826410780260ffc016877d0f02200441a916720a6041c23681ed167d041e01680130f020ffc1398c7d209901de03b8872820b4afc21640fd804a32dc07dc11f207503a6338865101f9011e2bd804700c640ea023c57b008d03960a1903a80bb04fc02e40df873e))) (q (ReplayFast.packedGroup 6 0x24a006c005001900560028003001603dc0008df900ae3802009c009001600042248003002e3362008c0090006026c002813d001b05f4023400b8286000a004c0070012404c00380090006050c00080d701ca2cdc81640098caa00f400381e11fcd000e001810d03c2000e00280030ca6412c00380091432001c00580650006194c05b8237001a000408b80130242018c05f80491c0e20042b5818f003606e40588307179a0212006c0e5062e03c401680331c0e06840c7400b800e000c0108009002e06f45d68045056e193c95181f90ca64aa41ff8b3f00260594222812d0001000e00280e12066001c811800d1f86000c000800b089240ec0228317025d000e0068fc300420384003902300fe3da400780032069003e18a823b017a0312001c0050005003600280e1001a0c5c023400d800a001c81180e1046e2e6c14f8003037208dc81a80fb018a012c920400b800a000481180bb2065002609c8122800f01640038b71001229fc210860b008a00d450c40098016001c5b8805900123f0c967808e8017001c0ac800700b2003404780750015003602c800716e208dc210860b008a194c00682a519f23dcc10f81a917a1003602c800716e204aa005c00516e2000401d83ad027a04cc0d6804880130564003c005004602bc00381b5001201640cb8005000e01cc36680a2800f314c02c8a19000e002402c800101ca04c46f48fc3001e4b6c04e8000801308dc00a80590012000402c800b008a050c0118155031e1824006812919f900364318a18801700140a1802300b2182c5b3850f01ca017422c80fd176e070459891710c1203340c7400980b20024703865318a637f2004c00700b2002c329800d031e00244398059088a11343708b6700aa40d2006c653084e08dc0de8c5305a2012400687ff168a0382006c57b00461f1488d913316ee137c05680e08017109c00a81bd000e016401183ad0016063c6299039005a0af408c80488017109c02c83b5011a009c0648009207201ec23882510f4a09e2004c02300ed001e02c8c53032200160058189003a00340008005001206f4003806500221b2c07280370472007c811901508760c5c3c1822a803f004401b801d001a1b2c0028009037a0194000800b031e00cc9848038802300740228037003a00240178a7d01c9003601b800d003a19d40db804501ca002453e804c801b00e4002c01d01ca090c0228009001a194c0028a7d203d001600e800520a1003600e80e5048601140048005000e40d453e90148013002c047803d003a001401080090ca2021c27f8d29182e00340008cc502f604dc06f8bb7086a10cc2b2881d051a142402f852d22dd003600e800b011e00f400480e51a5211140408045031e001400380ff006202d481a4009807a00740408045000e00340088001009e007c00480b32075007e01e8038802301fc01e800d00220a7c028804f047633e2008c03d001a01440278315001a00f401080c50071003601e803680170044005803d000e00340128ff2801b002c0718317001a007c01e800704764b7432b81e703d63f7c00b9146804b195c005401f801600f40028007012e00460f0800a801b0164005c01d01ca00340088005003a007c7e48007206a002c814901b05520484400400b801a109c002801d0022007c7e4823704860114005806b0092203c80d400b8766008c005400d803a007c000832500da164c09b800c803f004400e801f000e065a00fc01f003a039400e8243008a001c53e8a18803f013c029801d00220194046823b17c24ae440087f90f3a20cc43f80390476114c1e192990d0a01044464011803a00bc040804501ca004400f80b508a600e200fc01d01020114017801101ca009409280b30001004600e80e5000a001c81a801102b2007c1194011800a001c00e9035002240a2029c01d014d014600e80071ece00247b4400d803a00140039035205200347b7404f8072013600e8009028900e600e8068806f00740028007021640d2017c01d01fd0046002803d02160026004800d002213a401b9289005e2f8201bc23b08a6005c40087f90f3a21fc94c808b18aa1a143d487350dcd00be229801700720d64004801109d2195c11d8453001a005c94c808b04e20cc40b787c90f9e20143c486a104b61ea467b804d0479004632b823b08a6005c1e38d1d019e20c441a879b005e4a62004c453002e08ec0048bdd01161e6c09d40098022114c00b800918aa220c4198ab30785002611d8453002e00dc30688c3167e1e2402783c3047a002441880330f3625f494c404f8c1a230c350878908a62cfc11d801707f6013408a92990f3a220c0b58684809b08ec02688010ff22d5443f897d0d09013611d928901221df444187a90d0900de11d8453002e013494c8037047a1a140508884809b114c00b80398f3604fa01bc453002e00dc1e18039009a2f8201cc01708a600dc1e18039009b2acc40040398e3e1c8400b8453006e0f0c1fe9289239212c43b185af0356026404a87a9112621e45a683e10bc500de13f8017106220d4880928917c2074c1ac80e30f5222244028b4d04b5004611d8453002e0f1c68e8831106a1e6c88088752532022c62a827f096200440e980e3019e00be5a6888c802318344618789169a2cfc068400d8ca6003400290f508a6004459f8e468023) (q (ReplayFast.packedGroup 2 0x63c000800f089221ca008c2370032050c000844924c606e4183801102262f340b4856b0209004600083db010601c4014800f807e37e2006c0070012000c0a181bd0002012402184491659001e0028011004200240018007002e002c0008449002a004c0c7816324c6003480c8f6d001e2d143229047045e) (ReplayFast.packedGroup 1 0x1400080670201000600180090002002c0f080f70caa00f4003802b1be9001e0388ffa8003000c0a180030012001c00681270022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40491 : (runProg 6 (evenMask 217) (s40491,get4 s40491 0) p40491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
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
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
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
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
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
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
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
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h116 h119 h123 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s40491 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3524,Z7549,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1003,Z4562,Z1003,Z1003⟩,⟨Z1825,Z5752,Z1825,Z1825⟩,⟨(R u48 Z2461 48),Z6811,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u6 Z266 6),Z3813,(R Z7715 u89 89),(R u6 Z266 6)⟩,⟨(R u96 Z1229 96),Z4848,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2009 119),Z6130,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7094 u125 125),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z518,Z4064,Z518,Z518⟩,⟨(R u96 Z1456 96),Z5146,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2172 74),Z6390,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3009,Z7322,Z3009,Z3009⟩⟩,⟨⟨Z739,Z4314,Z739,Z739⟩,⟨(R u32 Z1628 32),Z5475,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2317,Z6612,Z2317,Z2317⟩,⟨Z3327,(R Z7441 u89 89),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3615,(R (R Z7587 u89 89) u125 125),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 Z1035 116),Z4638,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1860 116),Z5852,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2481 112),Z6845,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z320,Z3858,Z7743,Z320⟩,⟨Z1309,Z4955,Z1309,Z1309⟩,⟨(R u48 Z2035 48),(R Z6250 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2786,(R (R Z7127 u89 89) u125 125),Z2786,Z2786⟩⟩,⟨⟨(R Z563 u67 67),Z4130,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5197,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2212,Z6440,Z2212,Z2212⟩,⟨Z3115,Z7354,Z3115,Z3115⟩⟩,⟨⟨Z773,Z4378,Z773,Z773⟩,⟨(R u96 Z1653 96),Z5505,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2348,(R Z6704 u123 123),Z2348,Z2348⟩,⟨Z3384,Z7461,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z148,Z3661,Z7609,Z148⟩,⟨Z1134,Z4702,Z1134,Z1134⟩,⟨Z1922,Z5958,Z1922,Z1922⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6877 u125 125),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3876,Z7773,(R Z349 u67 67)⟩,⟨Z1371,Z5058,Z1371,Z1371⟩,⟨(R u112 Z2073 112),Z6298,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2866 u52 52),(R Z7150 u123 123),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z622,Z4190,Z622,Z622⟩,⟨(R u96 Z1546 96),Z5260,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2243 48),(R (R Z6528 u89 89) u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3201,(R Z7381 u123 123),Z3201,Z3201⟩⟩,⟨⟨Z895,Z4442,Z895,Z895⟩,⟨(R Z1734 u33 33),Z5658,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2386 112),Z6764,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3443,Z7491,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3715,(R Z7692 u89 89),(R Z188 u67 67)⟩,⟨(R u119 Z1184 119),Z4767,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1971,Z6004,Z1971,Z1971⟩,⟨(R u116 Z2673 116),(R Z7071 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3994,(R Z7810 u123 123),(R u74 Z497 74)⟩,⟨(R u32 Z1418 32),Z5100,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2138,Z6340,Z2138,Z2138⟩,⟨Z2982,Z7298,Z2982,Z2982⟩⟩,⟨⟨(R Z666 u73 73),Z4250,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1578 32),Z5309,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2281 112),(R Z6568 u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7409 u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z944,Z4506,Z944,Z944⟩,⟨(R u51 Z1773 51),Z5720,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2411 48),Z6786,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3488,Z7523,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3543,(R Z7559 u123 123),(R u65 Z30 65)⟩,⟨Z1017,Z4582,Z1017,Z1017⟩,⟨(R Z1844 u52 52),Z5800,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2466 48),(R Z6817 u125 125),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z3826,(R (R Z7725 u89 89) u123 123),(R u6 (R Z270 u5 5) 6)⟩,⟨(R u96 Z1238 96),Z4854,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2015 119),Z6138,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2768,Z7099,Z2768,Z2768⟩⟩,⟨⟨Z531,Z4074,Z531,Z531⟩,⟨(R u21 Z1474 21),Z5160,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2179,(R Z6398 u125 125),Z2179,Z2179⟩,⟨(R u51 Z3019 51),Z7327,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z747,Z4330,Z747,Z747⟩,⟨(R u32 Z1636 32),Z5479,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2328,(R Z6626 u125 125),Z2328,Z2328⟩,⟨Z3335,Z7445,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,Z7592,(R u1 Z90 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4654,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1873,Z5862,Z1873,Z1873⟩,⟨(R u112 Z2485 112),Z6849,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3862,Z7749,(R Z326 u5 5)⟩,⟨Z1325,Z4996,Z1325,Z1325⟩,⟨(R u48 Z2044 48),Z6261,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2829 119),Z7132,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R Z588 u10 10),Z4146,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5214,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2224,(R Z6448 u125 125),Z2224,Z2224⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7360 u123 123),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4394,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),Z5537,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),(R (R Z6711 u123 123) u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,(R Z7467 u125 125),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z159,Z3670,Z7615,Z159⟩,⟨(R (R Z1144 u70 70) u85 85),Z4720,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u6 Z1931 6),Z5970,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u113 Z2554 113),Z7053,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u6 Z354 6),Z3880,Z7779,(R u6 Z354 6)⟩,⟨Z1380,Z5063,Z1380,Z1380⟩,⟨Z2084,(R Z6308 u89 89),Z2084,Z2084⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7156 u123 123),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4202,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z5265,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2253 48),Z6534,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3205 u125 125),(R Z7391 u125 125),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4458,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1749,Z5678,Z1749,Z1749⟩,⟨(R u112 Z2390 112),Z6769,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3451,Z7496,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3735,(R Z7697 u89 89),(R Z192 u67 67)⟩,⟨(R Z1195 u85 85),Z4778,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1975 u70 70),(R Z6024 u123 123),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7075,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u74 Z501 74),Z4010,(R (R Z7817 u123 123) u125 125),(R u74 Z501 74)⟩,⟨(R u32 Z1425 32),Z5110,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2153,Z6349,Z2153,Z2153⟩,⟨Z2991,Z7304,Z2991,Z2991⟩⟩,⟨⟨Z671,Z4262,Z671,Z671⟩,⟨(R u32 Z1582 32),Z5368,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2292,Z6576,Z2292,Z2292⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7414,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u51 Z955 51),Z4518,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u51 Z1784 51),Z5730,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2430 112),Z6793,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3496,(R Z7530 u125 125),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3560,(R (R Z7566 u123 123) u125 125),(R u1 Z38 1)⟩,⟨(R u116 Z1022 116),Z4598,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1848,Z5813,Z1848,Z1848⟩,⟨(R u112 Z2473 112),(R Z6832 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z306,Z3830,(R (R (R Z7732 u89 89) u123 123) u125 125),Z306⟩,⟨(R u96 Z1245 96),Z4902,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2019 119),Z6160,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2776,(R Z7105 u123 123),Z2776,Z2776⟩⟩,⟨⟨(R Z538 u9 9),Z4086,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u21 Z1480 21),Z5176,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2183,Z6412,Z2183,Z2183⟩,⟨(R Z3077 u52 52),(R Z7343 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z762,Z4346,Z762,Z762⟩,⟨(R u96 Z1645 96),Z5487,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2336,(R Z6646 u123 123),Z2336,Z2336⟩,⟨Z3351,(R Z7451 u123 123),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7597,(R u1 Z100 1)⟩,⟨(R u21 Z1096 21),Z4674,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1899,Z5868,Z1899,Z1899⟩,⟨(R u113 Z2509 113),(R Z6855 u125 125),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z334,Z3868,Z7760,Z334⟩,⟨(R u74 Z1349 74),Z5006,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2050 48),Z6276,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7137,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R u74 Z594 74),Z4158,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1522 32),Z5230,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2233,(R Z6498 u89 89),Z2233,Z2233⟩,⟨Z3165,Z7365,Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4410,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5586,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2362 48),Z6735,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,(R Z7473 u125 125),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z164,Z3697,(R Z7625 u123 123),Z164⟩,⟨Z1148,Z4730,Z1148,Z1148⟩,⟨(R u6 Z1942 6),Z5980,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨(R u113 Z2558 113),Z7058,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z378,Z3884,(R Z7789 u123 123),Z378⟩,⟨(R Z1407 u89 89),Z5069,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6316,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2958,(R Z7166 u125 125),Z2958,Z2958⟩⟩,⟨⟨Z647,Z4218,Z647,Z647⟩,⟨(R u96 Z1560 96),Z5279,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2260 48),Z6544,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3210,Z7398,Z3210,Z3210⟩⟩,⟨⟨Z927,Z4478,Z927,Z927⟩,⟨Z1759,Z5699,Z1759,Z1759⟩,⟨(R u48 Z2403 48),Z6776,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3456,(R Z7512 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3758,(R (R Z7703 u89 89) u123 123),(R (R Z244 u70 70) u85 85)⟩,⟨(R u32 Z1209 32),Z4802,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z6108,Z1990,Z1990⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7082,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R u74 Z505 74),Z4026,(R (R Z7832 u123 123) u125 125),(R u74 Z505 74)⟩,⟨(R u32 Z1432 32),Z5137,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2164,Z6362,Z2164,Z2164⟩,⟨Z2996,(R Z7309 u89 89),Z2996,Z2996⟩⟩,⟨⟨(R u74 Z703 74),Z4278,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1602 96),Z5453,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2304,Z6592,Z2304,Z2304⟩,⟨Z3317,Z7420,Z3317,Z3317⟩⟩,⟨⟨(R Z984 u115 115),Z4534,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R Z1812 u115 115),Z5743,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2434 112),Z6798,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3510,(R Z7537 u123 123),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3572,(R Z7581 u89 89),(R u1 Z45 1)⟩,⟨(R u116 Z1028 116),Z4614,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1853,Z5836,Z1853,Z1853⟩,⟨(R u112 Z2477 112),(R (R Z6838 u89 89) u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z310,Z3847,Z7738,Z310⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4916,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2023 119),(R Z6168 u125 125),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2782,(R Z7120 u89 89),Z2782,Z2782⟩⟩,⟨⟨Z557,Z4102,Z557,Z557⟩,⟨Z1485,Z5186,Z1485,Z1485⟩,⟨Z2204,Z6420,Z2204,Z2204⟩,⟨(R u116 Z3098 116),(R Z7348 u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z766,Z4362,Z766,Z766⟩,⟨(R u96 Z1649 96),Z5497,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2344 u125 125),Z6680,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,Z7456,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3653,(R Z7603 u123 123),(R u1 Z104 1)⟩,⟨(R u21 Z1102 21),Z4690,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1912,Z5895,Z1912,Z1912⟩,⟨(R u113 Z2517 113),(R Z6862 u125 125),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z342,Z3872,(R Z7767 u125 125),Z342⟩,⟨(R Z1355 u89 89),Z5053,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2065 112),(R Z6287 u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2861 u52 52) u55 55),(R Z7144 u125 125),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R u74 Z606 74),Z4174,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1532 32),Z5242,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2239 u123 123),(R Z6508 u89 89),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3180,Z7374,Z3180,Z3180⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4426,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1725,Z5603,Z1725,Z1725⟩,⟨(R u112 Z2376 112),Z6740,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3434,(R Z7486 u123 123),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z184,Z3706,(R (R Z7632 u123 123) u125 125),Z184⟩,⟨(R u21 Z1162 21),Z4754,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1955,Z5994,Z1955,Z1955⟩,⟨(R u116 Z2666 116),(R Z7066 u123 123),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R Z403 u70 70),Z3978,Z7798,(R Z403 u70 70)⟩,⟨(R Z1411 u123 123),Z5077,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R Z2133 u73 73),Z6324,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7293,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z654,Z4230,Z654,Z654⟩,⟨(R u32 Z1574 32),Z5303,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2274 112),Z6560,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3235 u55 55),Z7403,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z934,Z4490,Z934,Z934⟩,⟨Z1763,Z5706,Z1763,Z1763⟩,⟨(R u48 Z2407 48),Z6780,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3463,(R Z7517 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3762,(R Z7709 u89 89),(R u6 Z262 6)⟩,⟨(R u32 Z1216 32),Z4811,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2002 u55 55),Z6116,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2748,Z7087,Z2748,Z2748⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4046,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5141,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2168,Z6372,Z2168,Z2168⟩,⟨Z3005,Z7315,Z3005,Z3005⟩⟩,⟨⟨Z724,Z4298,Z724,Z724⟩,⟨(R u96 Z1606 96),Z5459,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2312,(R Z6596 u123 123),Z2312,Z2312⟩,⟨Z3322,(R Z7435 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z989,Z4546,Z989,Z989⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨Z2453,(R Z6807 u89 89),Z2453,Z2453⟩,⟨Z3517,Z7543,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R Z7550 u123 123),(R u65 Z20 65)⟩,⟨(R Z1014 u52 52),Z4566,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1827,Z5785,Z1827,Z1827⟩,⟨(R u48 Z2462 48),Z6813,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R u6 Z267 6),Z3816,(R (R Z7716 u89 89) u123 123),(R u6 Z267 6)⟩,⟨(R u96 Z1232 96),Z4850,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2010,Z6132,Z2010,Z2010⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7096 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z519,Z4066,Z519,Z519⟩,⟨(R u96 Z1457 96),Z5147,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2176,Z6392,Z2176,Z2176⟩,⟨(R u51 Z3016 51),Z7323,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z740,Z4318,Z740,Z740⟩,⟨(R u32 Z1629 32),Z5476,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2318,Z6620,Z2318,Z2318⟩,⟨Z3328,(R (R Z7442 u89 89) u123 123),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3616,Z7588,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1036,Z4642,Z1036,Z1036⟩,⟨(R u116 Z1864 116),Z5859,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2482 112),(R Z6846 u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z321 u5 5),Z3859,Z7745,(R Z321 u5 5)⟩,⟨Z1312,Z4957,Z1312,Z1312⟩,⟨(R u48 Z2038 48),Z6254,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2821 119),Z7128,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4134,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1515 u89 89) u125 125),Z5203,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2214,(R Z6442 u123 123),Z2214,Z2214⟩,⟨Z3121,Z7355,Z3121,Z3121⟩⟩,⟨⟨Z774,Z4382,Z774,Z774⟩,⟨(R u96 Z1654 96),Z5506,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),(R Z6706 u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,Z7463,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z151,Z3665,(R Z7610 u123 123),Z151⟩,⟨Z1139,Z4706,Z1139,Z1139⟩,⟨Z1923,Z5960,Z1923,Z1923⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6881 u123 123),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3877,(R Z7774 u123 123),(R Z351 u67 67)⟩,⟨Z1374,Z5059,Z1374,Z1374⟩,⟨(R u112 Z2074 112),Z6300,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7151 u125 125),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z628,Z4194,Z628,Z628⟩,⟨(R u96 Z1547 96),Z5261,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2247 48),(R (R Z6529 u89 89) u125 125),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3202,(R Z7382 u125 125),Z3202,Z3202⟩⟩,⟨⟨Z897,Z4446,Z897,Z897⟩,⟨(R (R Z1735 u33 33) u50 50),Z5661,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2387 112),Z6765,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3445,Z7492,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3716,(R Z7694 u89 89),(R Z189 u67 67)⟩,⟨(R u119 Z1192 119),Z4769,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z1972 u70 70),Z6012,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u116 Z2674 116),Z7072,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3998,(R Z7811 u125 125),(R u74 Z498 74)⟩,⟨(R u32 Z1419 32),Z5101,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2141,(R Z6342 u123 123),Z2141,Z2141⟩,⟨Z2984,Z7299,Z2984,Z2984⟩⟩,⟨⟨(R Z667 u73 73),Z4254,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1579 32),Z5311,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2285 112),Z6569,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7410 u125 125),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u51 Z945 51),Z4510,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u51 Z1775 51),Z5722,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨Z2427,Z6788,Z2427,Z2427⟩,⟨Z3491,Z7524,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3553,(R Z7560 u125 125),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1018,Z4586,Z1018,Z1018⟩,⟨Z1845,Z5807,Z1845,Z1845⟩,⟨(R u48 Z2468 48),(R Z6829 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z3827,(R (R Z7726 u89 89) u125 125),(R u6 (R Z272 u5 5) 6)⟩,⟨(R u96 Z1241 96),Z4857,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,Z6150,Z2016,Z2016⟩,⟨Z2770,Z7100,Z2770,Z2770⟩⟩,⟨⟨(R Z533 u9 9),Z4078,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u21 Z1475 21),Z5163,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u74 Z2180 74),(R Z6400 u125 125),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3056,Z7329,Z3056,Z3056⟩⟩,⟨⟨Z748,Z4334,Z748,Z748⟩,⟨(R u32 Z1642 32),Z5480,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2330,(R Z6628 u125 125),Z2330,Z2330⟩,⟨Z3337,Z7446,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7594,(R u1 Z91 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4662,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5864,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),Z6851,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z328,Z3863,Z7751,Z328⟩,⟨(R Z1330 u10 10),Z5001,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2045 48),Z6262,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2833 119),Z7134,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z590,Z4148,Z590,Z590⟩,⟨Z1519,Z5216,Z1519,Z1519⟩,⟨Z2226,(R Z6494 u89 89),Z2226,Z2226⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7361 u125 125),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4398,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z5540,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2359 48),(R (R Z6712 u123 123) u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3395,Z7469,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z160,Z3680,(R Z7616 u123 123),Z160⟩,⟨(R (R Z1145 u70 70) u85 85),Z4722,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u6 Z1933 6),Z5972,(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨(R u113 Z2555 113),Z7054,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u6 Z356 6),Z3881,(R Z7780 u123 123),(R u6 Z356 6)⟩,⟨Z1385,Z5064,Z1385,Z1385⟩,⟨(R (R Z2105 u9 9) u33 33),Z6310,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2927 113),(R Z7157 u125 125),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4206,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z5266,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2254 48),Z6536,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3206 u125 125),(R Z7395 u123 123),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4462,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1753,Z5679,Z1753,Z1753⟩,⟨Z2399,Z6770,Z2399,Z2399⟩,⟨Z3452,Z7498,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3741,(R Z7698 u89 89),(R u65 Z231 65)⟩,⟨Z1201,Z4779,Z1201,Z1201⟩,⟨(R Z1976 u70 70),(R Z6026 u125 125),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7077,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u74 Z502 74),Z4014,Z7824,(R u74 Z502 74)⟩,⟨(R u32 Z1426 32),Z5122,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2158 u10 10),Z6350,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2993,(R Z7305 u123 123),Z2993,Z2993⟩⟩,⟨⟨(R u6 Z679 6),Z4266,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u96 Z1599 96),Z5414,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,Z6581,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7415,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u51 Z956 51),Z4522,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u51 Z1785 51),Z5733,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2431 112),(R Z6795 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3500,Z7531,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3561,(R Z7578 u89 89),(R u1 Z39 1)⟩,⟨Z1023,Z4602,Z1023,Z1023⟩,⟨(R u116 Z1850 116),Z5814,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2474 112),(R Z6834 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z307,Z3831,Z7733,Z307⟩,⟨(R u96 Z1247 96),Z4903,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2020 119),(R Z6162 u123 123),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2779,(R Z7106 u125 125),Z2779,Z2779⟩⟩,⟨⟨Z544,Z4090,Z544,Z544⟩,⟨(R u21 Z1481 21),Z5183,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨(R Z3078 u52 52),(R Z7344 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z763,Z4350,Z763,Z763⟩,⟨(R u96 Z1646 96),Z5488,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2339,(R Z6648 u123 123),Z2339,Z2339⟩,⟨Z3352,(R Z7452 u125 125),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,Z7598,(R u1 Z101 1)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z4678,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z1901,Z5870,Z1901,Z1901⟩,⟨(R u113 Z2510 113),Z6856,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z335,Z3869,(R Z7761 u123 123),Z335⟩,⟨(R u74 Z1350 74),Z5007,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2058 112),Z6282,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7138,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z600,Z4162,Z600,Z600⟩,⟨(R u32 Z1523 32),Z5235,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2236 u123 123),(R Z6499 u89 89),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3175,(R Z7368 u123 123),Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4414,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5587,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2363 48),(R Z6737 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3427,Z7480,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z165,Z3701,(R Z7626 u125 125),Z165⟩,⟨(R u21 Z1151 21),Z4732,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u6 Z1943 6),(R Z5986 u89 89),(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7059,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z386,Z3885,(R Z7790 u125 125),Z386⟩,⟨(R (R Z1408 u89 89) u123 123),Z5070,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2110,Z6318,Z2110,Z2110⟩,⟨Z2959,(R Z7170 u123 123),Z2959,Z2959⟩⟩,⟨⟨Z648,Z4222,Z648,Z648⟩,⟨(R u96 Z1561 96),Z5280,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2261 48),Z6550,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,(R Z7400 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z931,Z4482,Z931,Z931⟩,⟨Z1760,Z5700,Z1760,Z1760⟩,⟨(R u48 Z2404 48),(R Z6777 u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3458,(R Z7513 u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3759,(R (R Z7704 u89 89) u125 125),(R u6 Z258 6)⟩,⟨(R u32 Z1210 32),Z4804,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1992,Z6110,Z1992,Z1992⟩,⟨(R u113 Z2713 113),(R Z7084 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4030,(R Z7847 u125 125),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5138,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2165,Z6364,Z2165,Z2165⟩,⟨Z2997,Z7310,Z2997,Z2997⟩⟩,⟨⟨(R u74 Z704 74),Z4282,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1603 96),Z5455,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2305,(R Z6593 u123 123),Z2305,Z2305⟩,⟨Z3318,(R Z7421 u123 123),Z3318,Z3318⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4536,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5744,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2435 112),Z6799,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3512,(R Z7538 u125 125),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3589,(R Z7583 u89 89),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 Z1030 116),Z4618,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1854 116),Z5837,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2478 112),Z6839,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z317,Z3848,(R Z7739 u123 123),Z317⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4924,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2025,Z6234,Z2025,Z2025⟩,⟨Z2783,(R Z7121 u89 89),Z2783,Z2783⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4110,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u21 Z1486 21),Z5189,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2205,Z6424,Z2205,Z2205⟩,⟨(R Z3101 u123 123),(R Z7350 u89 89),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z768,Z4366,Z768,Z768⟩,⟨(R u96 Z1650 96),Z5498,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2345 u125 125),(R Z6684 u123 123),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3375,Z7458,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R Z7604 u125 125),Z141⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4692,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z1918,Z5934,Z1918,Z1918⟩,⟨(R u113 Z2519 113),(R Z6868 u125 125),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z346,Z3873,(R (R Z7768 u123 123) u125 125),Z346⟩,⟨Z1360,Z5055,Z1360,Z1360⟩,⟨(R u112 Z2067 112),(R Z6288 u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7145,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z616,Z4178,Z616,Z616⟩,⟨(R u32 Z1533 32),Z5253,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2240 u123 123),(R Z6516 u89 89),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3181,(R Z7375 u123 123),Z3181,Z3181⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4430,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1727,Z5649,Z1727,Z1727⟩,⟨(R u112 Z2377 112),Z6745,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3436,(R Z7487 u125 125),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z185,Z3708,(R Z7688 u89 89),Z185⟩,⟨(R Z1173 u55 55),Z4757,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1956,Z5996,Z1956,Z1956⟩,⟨(R u116 Z2670 116),(R Z7067 u125 125),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z404,Z3982,(R Z7801 u123 123),Z404⟩,⟨(R (R Z1412 u89 89) u123 123),Z5083,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R Z2134 u73 73),Z6330,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7294,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z659,Z4234,Z659,Z659⟩,⟨(R u32 Z1575 32),Z5304,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2275 112),(R Z6561 u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3236 u55 55),Z7404,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z936,Z4494,Z936,Z936⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨(R u48 Z2408 48),Z6783,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3464,(R (R Z7520 u89 89) u123 123),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3763,(R (R Z7710 u89 89) u123 123),(R u6 Z263 6)⟩,⟨(R u32 Z1218 32),Z4812,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,Z6118,Z2004,Z2004⟩,⟨Z2749,Z7088,Z2749,Z2749⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4054,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1450 96),Z5143,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2169 74),Z6376,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3006,(R Z7318 u123 123),Z3006,Z3006⟩⟩,⟨⟨Z735,Z4302,Z735,Z735⟩,⟨(R u96 Z1607 96),Z5460,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2313,(R Z6598 u125 125),Z2313,Z2313⟩,⟨Z3323,(R Z7436 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z990,Z4550,Z990,Z990⟩,⟨Z1819,Z5749,Z1819,Z1819⟩,⟨(R u48 Z2456 48),Z6808,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3519,(R Z7544 u123 123),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R Z7551 u125 125),(R u65 Z22 65)⟩,⟨(R Z1015 u52 52),Z4570,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1839 u52 52),Z5787,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u48 Z2464 48),Z6815,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z3817,(R (R Z7717 u89 89) u125 125),(R u6 (R Z268 u5 5) 6)⟩,⟨(R u96 Z1235 96),Z4851,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2013 119),Z6134,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7097,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z522,Z4068,Z522,Z522⟩,⟨(R u96 Z1458 96),Z5152,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2177 74),(R Z6394 u123 123),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u51 Z3017 51),Z7324,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z745,Z4322,Z745,Z745⟩,⟨(R u32 Z1632 32),Z5477,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2319,(R Z6622 u123 123),Z2319,Z2319⟩,⟨Z3331,(R (R Z7443 u89 89) u125 125),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,Z7589,(R u65 Z71 65)⟩,⟨(R u21 Z1044 21),Z4646,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1866,Z5860,Z1866,Z1866⟩,⟨(R u112 Z2483 112),(R Z6847 u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3860,(R Z7746 u123 123),(R Z322 u5 5)⟩,⟨Z1316,Z4979,Z1316,Z1316⟩,⟨(R u48 Z2039 48),Z6255,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2822 119),Z7129,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,⟨(R (R Z1516 u85 85) u125 125),Z5211,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2217,(R Z6444 u123 123),Z2217,Z2217⟩,⟨(R (R Z3126 u53 53) u57 57),Z7357,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z775,Z4386,Z775,Z775⟩,⟨(R u96 Z1655 96),Z5507,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),(R Z6708 u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3388,Z7465,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z152,Z3666,(R Z7611 u125 125),Z152⟩,⟨(R (R Z1142 u70 70) u85 85),Z4714,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6882 u125 125),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3878,(R Z7775 u125 125),(R Z352 u67 67)⟩,⟨Z1375,Z5061,Z1375,Z1375⟩,⟨(R u112 Z2076 112),(R Z6306 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2870 119),Z7153,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z634,Z4196,Z634,Z634⟩,⟨(R u96 Z1548 96),Z5263,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2248 48),(R (R Z6530 u89 89) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3203,Z7389,Z3203,Z3203⟩⟩,⟨⟨(R Z904 u17 17),Z4450,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5662,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),Z6766,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3446,Z7493,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3719,(R (R Z7695 u89 89) u123 123),(R Z190 u67 67)⟩,⟨(R u119 Z1193 119),Z4772,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1973 u70 70),Z6020,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7073,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R u74 Z499 74),Z4002,(R Z7815 u123 123),(R u74 Z499 74)⟩,⟨(R u32 Z1420 32),Z5104,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,(R Z6346 u125 125),Z2144,Z2144⟩,⟨Z2985,Z7300,Z2985,Z2985⟩⟩,⟨⟨(R Z669 u73 73),Z4258,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1580 32),Z5312,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2286 112),Z6572,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7412 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u51 Z946 51),Z4512,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u51 Z1782 51),Z5723,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2428 112),(R Z6791 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3493,Z7526,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3557,(R Z7564 u123 123),Z35⟩,⟨(R u116 Z1019 116),Z4590,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1846,Z5809,Z1846,Z1846⟩,⟨(R u48 Z2471 48),(R Z6830 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z300,Z3828,(R (R Z7730 u89 89) u123 123),Z300⟩,⟨(R u96 Z1242 96),Z4858,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2017 119),Z6152,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2774,Z7102,Z2774,Z2774⟩⟩,⟨⟨(R Z534 u9 9),Z4080,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1476,Z5167,Z1476,Z1476⟩,⟨(R u74 Z2181 74),(R Z6406 u89 89),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3073 u52 52),(R Z7330 u123 123),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z749,Z4338,Z749,Z749⟩,⟨(R u96 Z1643 96),Z5484,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2332,Z6636,Z2332,Z2332⟩,⟨Z3339,Z7448,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R Z7595 u123 123),(R u1 Z92 1)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4666,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5865,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2507 113),Z6853,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z329,Z3864,(R Z7752 u123 123),Z329⟩,⟨(R Z1333 u10 10),Z5003,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2047 48),Z6266,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7135 u123 123),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R Z591 u10 10),Z4150,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1520 32),Z5217,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2228,(R Z6496 u89 89),Z2228,Z2228⟩,⟨Z3158,Z7362,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4402,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5541,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2360 48),Z6732,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3397,Z7471,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z161,Z3684,(R Z7617 u125 125),Z161⟩,⟨(R (R Z1146 u70 70) u85 85),Z4726,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u6 Z1934 6),Z5974,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u113 Z2556 113),Z7055,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u6 Z357 6),Z3882,(R Z7781 u125 125),(R u6 Z357 6)⟩,⟨Z1394,Z5065,Z1394,Z1394⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6312,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R (R Z2942 u89 89) u123 123) u125 125),Z7164,(R (R (R Z2942 u89 89) u123 123) u125 125),(R (R (R Z2942 u89 89) u123 123) u125 125)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4210,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5267,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2255 48),Z6540,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3207 u125 125),(R Z7396 u125 125),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z920,Z4470,Z920,Z920⟩,⟨Z1755,Z5692,Z1755,Z1755⟩,⟨Z2401,Z6771,Z2401,Z2401⟩,⟨Z3454,(R Z7499 u123 123),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3756,(R Z7700 u89 89),(R u65 Z233 65)⟩,⟨(R u32 Z1203 32),Z4784,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,(R Z6028 u125 125),Z1977,Z1977⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7080 u123 123),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u74 Z503 74),Z4018,(R Z7826 u125 125),(R u74 Z503 74)⟩,⟨(R u32 Z1430 32),Z5132,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2159 u10 10),Z6352,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2994,(R Z7306 u125 125),Z2994,Z2994⟩⟩,⟨⟨(R u6 Z680 6),Z4270,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u96 Z1600 96),Z5417,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2302,Z6582,Z2302,Z2302⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7416,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z957 u17 17),Z4526,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1787 u33 33),Z5738,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2432 112),Z6796,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3503,Z7534,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3564,(R Z7579 u89 89),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u116 Z1024 116),Z4606,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1851,Z5816,Z1851,Z1851⟩,⟨(R u112 Z2475 112),(R Z6836 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z308,Z3832,Z7734,Z308⟩,⟨Z1255,Z4904,Z1255,Z1255⟩,⟨Z2021,(R Z6164 u123 123),Z2021,Z2021⟩,⟨Z2780,(R Z7118 u89 89),Z2780,Z2780⟩⟩,⟨⟨Z545,Z4094,Z545,Z545⟩,⟨(R u21 Z1483 21),Z5184,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2200,Z6415,Z2200,Z2200⟩,⟨(R u116 Z3092 116),(R Z7345 u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z764,Z4354,Z764,Z764⟩,⟨(R u96 Z1647 96),Z5494,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2342 u125 125),(R Z6650 u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,Z7453,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,Z7600,(R u1 Z102 1)⟩,⟨(R u21 Z1100 21),Z4682,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1906,Z5871,Z1906,Z1906⟩,⟨(R u113 Z2515 113),Z6860,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z336,Z3870,(R Z7762 u125 125),Z336⟩,⟨(R u74 Z1352 74),Z5010,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2061 112),Z6284,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7142,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z601,Z4166,Z601,Z601⟩,⟨(R u32 Z1530 32),Z5236,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2237,(R Z6502 u89 89),Z2237,Z2237⟩,⟨Z3176,(R Z7369 u125 125),Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4418,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨(R u48 Z2364 48),Z6738,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3432,(R Z7481 u123 123),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z179,Z3703,(R Z7630 u123 123),Z179⟩,⟨(R u21 Z1159 21),Z4740,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1951,Z5990,Z1951,Z1951⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7060,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R Z400 u70 70),Z3886,(R Z7795 u125 125),(R Z400 u70 70)⟩,⟨(R (R Z1409 u89 89) u123 123),Z5071,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2121,Z6320,Z2121,Z2121⟩,⟨Z2962,(R Z7171 u125 125),Z2962,Z2962⟩⟩,⟨⟨Z652,Z4226,Z652,Z652⟩,⟨Z1572,Z5287,Z1572,Z1572⟩,⟨(R u112 Z2269 112),Z6552,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3223,Z7401,Z3223,Z3223⟩⟩,⟨⟨Z932,Z4484,Z932,Z932⟩,⟨Z1761,Z5701,Z1761,Z1761⟩,⟨(R u48 Z2405 48),(R Z6778 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3460,(R Z7514 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3760,(R Z7705 u89 89),(R u6 Z259 6)⟩,⟨(R u32 Z1212 32),Z4805,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1998 u55 55),Z6111,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7085,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4038,(R (R Z7848 u123 123) u125 125),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5139,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2166 74),Z6366,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2998,Z7312,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z716 74),Z4290,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1604 96),Z5457,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2307,(R Z6594 u123 123),Z2307,Z2307⟩,⟨Z3319,(R Z7422 u125 125),Z3319,Z3319⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4538,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5745,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2436 112),(R Z6804 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3514,Z7539,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3613,(R Z7585 u89 89),(R u65 Z64 65)⟩,⟨(R u116 Z1031 116),Z4626,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1856 116),Z5841,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2479 112),Z6840,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z318,Z3849,(R Z7740 u125 125),Z318⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4926,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,⟨Z2784,(R Z7123 u89 89),Z2784,Z2784⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4118,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1489,Z5191,Z1489,Z1489⟩,⟨Z2206,Z6432,Z2206,Z2206⟩,⟨Z3108,(R (R Z7351 u89 89) u123 123),Z3108,Z3108⟩⟩,⟨⟨Z771,Z4370,Z771,Z771⟩,⟨(R u96 Z1651 96),Z5501,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2346 u125 125),(R Z6686 u125 125),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3378,(R Z7459 u123 123),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z146,Z3656,Z7605,Z146⟩,⟨(R u6 Z1114 6),Z4694,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1919,Z5942,Z1919,Z1919⟩,⟨(R (R u113 Z2521 113) u115 115),Z6875,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨(R Z347 u67 67),Z3874,Z7769,(R Z347 u67 67)⟩,⟨Z1362,Z5056,Z1362,Z1362⟩,⟨(R u112 Z2070 112),(R Z6290 u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2864 u55 55),Z7147,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z618,Z4182,Z618,Z618⟩,⟨(R u32 Z1534 32),Z5258,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2241 u123 123),(R Z6524 u89 89),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3182,(R Z7376 u125 125),Z3182,Z3182⟩⟩,⟨⟨Z883,Z4434,Z883,Z883⟩,⟨Z1730,Z5651,Z1730,Z1730⟩,⟨(R u112 Z2378 112),(R Z6746 u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3437,(R (R Z7488 u123 123) u125 125),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z186,Z3710,(R Z7689 u89 89),Z186⟩,⟨Z1180,Z4760,Z1180,Z1180⟩,⟨Z1958,Z6000,Z1958,Z1958⟩,⟨(R u116 Z2671 116),Z7068,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z405 u70 70),Z3986,(R Z7802 u125 125),(R Z405 u70 70)⟩,⟨Z1413,Z5091,Z1413,Z1413⟩,⟨(R Z2135 u73 73),Z6332,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7296 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z660,Z4242,Z660,Z660⟩,⟨(R u32 Z1576 32),Z5305,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2279 112),(R Z6564 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3260 u123 123) u125 125),Z7406,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z941,Z4498,Z941,Z941⟩,⟨Z1770,Z5712,Z1770,Z1770⟩,⟨(R u48 Z2409 48),Z6784,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3465,(R (R Z7521 u89 89) u125 125),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u6 Z264 6),Z3764,(R (R Z7711 u89 89) u125 125),(R u6 Z264 6)⟩,⟨(R u32 Z1219 32),Z4827,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2006 119),Z6120,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2750,Z7090,Z2750,Z2750⟩⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,⟨(R u96 Z1451 96),Z5144,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2170,Z6382,Z2170,Z2170⟩,⟨(R u51 Z3007 51),(R Z7319 u125 125),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z736,Z4306,Z736,Z736⟩,⟨(R u96 Z1608 96),Z5461,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2314,(R Z6600 u125 125),Z2314,Z2314⟩,⟨Z3325,(R Z7437 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z991,Z4554,Z991,Z991⟩,⟨Z1820,Z5750,Z1820,Z1820⟩,⟨(R u48 Z2457 48),Z6809,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3521,(R Z7545 u125 125),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3540,Z7558,(R u65 Z29 65)⟩,⟨Z1016,Z4578,Z1016,Z1016⟩,⟨(R Z1843 u52 52),Z5788,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2465 48),(R Z6816 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z3823,(R Z7724 u89 89),(R u6 (R Z269 u5 5) 6)⟩,⟨(R u96 Z1236 96),Z4852,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2014,Z6136,Z2014,Z2014⟩,⟨(R (R Z2759 u50 50) u53 53),Z7098,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z529,Z4070,Z529,Z529⟩,⟨Z1466,Z5158,Z1466,Z1466⟩,⟨(R u74 Z2178 74),(R Z6396 u123 123),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3018,Z7325,Z3018,Z3018⟩⟩,⟨⟨Z746,Z4326,Z746,Z746⟩,⟨(R u32 Z1633 32),Z5478,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2326,(R Z6624 u123 123),Z2326,Z2326⟩,⟨Z3333,Z7444,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,Z7590,(R u1 Z89 1)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4650,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1871,Z5861,Z1871,Z1871⟩,⟨(R u112 Z2484 112),Z6848,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3861,(R Z7747 u125 125),(R Z323 u5 5)⟩,⟨Z1322,Z4985,Z1322,Z1322⟩,⟨(R u48 Z2041 48),Z6258,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2823 119),Z7130,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z587 u10 10),Z4142,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5213,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2219,(R Z6446 u125 125),Z2219,Z2219⟩,⟨(R (R Z3127 u53 53) u57 57),Z7359,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z777,Z4390,Z777,Z777⟩,⟨(R u96 Z1656 96),Z5508,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),(R (R Z6709 u123 123) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,(R Z7466 u123 123),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z158,Z3668,Z7613,Z158⟩,⟨(R Z1143 u85 85),Z4718,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1930,Z5968,Z1930,Z1930⟩,⟨(R u113 Z2553 113),(R (R Z6883 u123 123) u125 125),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z353,Z3879,Z7777,Z353⟩,⟨Z1376,Z5062,Z1376,Z1376⟩,⟨Z2083,(R Z6307 u89 89),Z2083,Z2083⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7155,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4198,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5264,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2249 48),(R (R Z6532 u89 89) u125 125),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3204,(R Z7390 u123 123),Z3204,Z3204⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4454,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5671,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R Z6768 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3447,Z7494,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3733,(R (R Z7696 u89 89) u125 125),(R Z191 u67 67)⟩,⟨(R u119 Z1194 119),Z4773,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z1974 u70 70),(R Z6022 u123 123),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7074,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u74 Z500 74),Z4006,(R Z7816 u125 125),(R u74 Z500 74)⟩,⟨(R u32 Z1424 32),Z5107,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2150,(R Z6348 u125 125),Z2150,Z2150⟩,⟨Z2988,Z7302,Z2988,Z2988⟩⟩,⟨⟨(R Z670 u73 73),Z4260,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1581 32),Z5362,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2287 112),Z6574,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7413,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u51 Z954 51),Z4514,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1783,Z5727,Z1783,Z1783⟩,⟨(R u112 Z2429 112),(R Z6792 u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3495,(R Z7529 u123 123),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3559,(R Z7565 u125 125),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1021,Z4594,Z1021,Z1021⟩,⟨(R u116 Z1847 116),Z5812,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2472 112),(R Z6831 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z305,Z3829,(R (R Z7731 u89 89) u125 125),Z305⟩,⟨(R u96 Z1244 96),Z4900,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2018,Z6158,Z2018,Z2018⟩,⟨Z2775,Z7104,Z2775,Z2775⟩⟩,⟨⟨(R Z536 u9 9),Z4082,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u21 Z1477 21),Z5173,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u74 Z2182 74),Z6410,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3075,(R Z7331 u125 125),Z3075,Z3075⟩⟩,⟨⟨Z761,Z4342,Z761,Z761⟩,⟨(R u96 Z1644 96),Z5486,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,Z6644,Z2334,Z2334⟩,⟨Z3341,Z7450,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,(R Z7596 u125 125),(R u1 Z99 1)⟩,⟨Z1095,Z4670,Z1095,Z1095⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5867,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2508 113),(R Z6854 u123 123),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z330,Z3866,(R Z7753 u125 125),Z330⟩,⟨(R u74 Z1347 74),Z5005,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2048 48),Z6274,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7136 u125 125),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R u74 Z593 74),Z4154,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1521 32),Z5224,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2230,(R Z6497 u89 89),Z2230,Z2230⟩,⟨Z3163,Z7363,Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4406,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5557,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2361 48),Z6734,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,(R Z7472 u123 123),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z163,Z3688,Z7624,Z163⟩,⟨(R Z1147 u70 70),Z4728,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u6 Z1937 6),Z5976,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R u113 Z2557 113),(R Z7057 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u6 Z365 6),Z3883,Z7788,(R u6 Z365 6)⟩,⟨Z1403,Z5068,Z1403,Z1403⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6314,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2946,(R Z7165 u123 123),Z2946,Z2946⟩⟩,⟨⟨Z646,Z4212,Z646,Z646⟩,⟨(R u96 Z1559 96),Z5272,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2259 48),Z6542,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3208 u125 125),(R (R Z7397 u123 123) u125 125),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z921,Z4474,Z921,Z921⟩,⟨Z1756,Z5697,Z1756,Z1756⟩,⟨(R u48 Z2402 48),Z6774,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3455,(R Z7500 u125 125),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3757,(R Z7702 u89 89),(R u65 Z238 65)⟩,⟨(R u32 Z1206 32),Z4799,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1981,Z6106,Z1981,Z1981⟩,⟨(R u116 Z2680 116),(R Z7081 u125 125),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 Z504 74),Z4022,(R Z7831 u125 125),(R u74 Z504 74)⟩,⟨(R u32 Z1431 32),Z5133,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2162 u10 10),(R Z6358 u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2995,Z7307,Z2995,Z2995⟩⟩,⟨⟨(R Z694 u10 10),Z4274,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1601 96),Z5432,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2303,Z6584,Z2303,Z2303⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7418,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z967,Z4530,Z967,Z967⟩,⟨Z1796,Z5742,Z1796,Z1796⟩,⟨(R u112 Z2433 112),Z6797,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3505,Z7536,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3566,(R Z7580 u89 89),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u116 Z1025 116),Z4610,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1852 116),Z5834,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2476 112),(R (R Z6837 u89 89) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z309,Z3842,Z7736,Z309⟩,⟨(R (R Z1275 u9 9) u17 17),Z4910,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u119 Z2022 119),(R Z6166 u125 125),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2781,(R Z7119 u89 89),Z2781,Z2781⟩⟩,⟨⟨Z548,Z4098,Z548,Z548⟩,⟨(R u21 Z1484 21),Z5185,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2203,Z6416,Z2203,Z2203⟩,⟨(R u116 Z3093 116),(R Z7346 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z765,Z4358,Z765,Z765⟩,⟨(R u96 Z1648 96),Z5495,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2343,(R Z6652 u125 125),Z2343,Z2343⟩,⟨Z3359,Z7454,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,Z7602,(R u1 Z103 1)⟩,⟨(R u21 (R u6 Z1101 6) 21),Z4686,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨Z1907,Z5872,Z1907,Z1907⟩,⟨(R u113 Z2516 113),(R Z6861 u123 123),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z341,Z3871,(R Z7766 u123 123),Z341⟩,⟨(R u74 Z1353 74),Z5046,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2064 112),(R Z6286 u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,(R Z7143 u123 123),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z605 74),Z4170,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1531 32),Z5241,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2238 u123 123),(R Z6506 u89 89),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3179,Z7370,Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4422,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z5597,Z1723,Z1723⟩,⟨(R u112 Z2375 112),Z6739,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3433,(R Z7482 u125 125),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z183,Z3704,(R Z7631 u125 125),Z183⟩,⟨(R u21 Z1160 21),Z4751,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1953,Z5992,Z1953,Z1953⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7061,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R Z401 u70 70),Z3974,(R (R Z7796 u123 123) u125 125),(R Z401 u70 70)⟩,⟨(R (R Z1410 u89 89) u123 123),Z5072,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R Z2131 u73 73),Z6322,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2965,(R (R Z7172 u123 123) u125 125),Z2965,Z2965⟩⟩,⟨⟨Z653,Z4228,Z653,Z653⟩,⟨(R u32 Z1573 32),Z5293,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),Z6558,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3234,Z7402,Z3234,Z3234⟩⟩,⟨⟨Z933,Z4486,Z933,Z933⟩,⟨Z1762,Z5704,Z1762,Z1762⟩,⟨(R u48 Z2406 48),Z6779,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3462,(R Z7515 u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3761,(R Z7707 u89 89),(R u6 Z261 6)⟩,⟨(R u32 Z1215 32),Z4808,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2001 u55 55),Z6112,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2734,Z7086,Z2734,Z2734⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4042,(R (R Z7852 u123 123) u125 125),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5140,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,Z6368,Z2167,Z2167⟩,⟨(R u51 Z3004 51),Z7313,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z721 u70 70),Z4294,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1605 96),Z5458,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2311,(R Z6595 u123 123),Z2311,Z2311⟩,⟨Z3321,(R Z7434 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4542,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5746,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2437 112),(R Z6805 u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3515,Z7541,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3614,(R (R Z7586 u89 89) u123 123),(R u65 Z65 65)⟩,⟨(R u116 Z1034 116),Z4630,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1858 116),Z5849,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2480 112),Z6841,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z319,Z3854,Z7741,Z319⟩,⟨Z1307,Z4932,Z1307,Z1307⟩,⟨(R u48 Z2032 48),Z6242,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2785,(R (R Z7126 u89 89) u123 123),Z2785,Z2785⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4126,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5192,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2209,Z6438,Z2209,Z2209⟩,⟨Z3109,(R (R Z7352 u89 89) u125 125),Z3109,Z3109⟩⟩,⟨⟨Z772,Z4374,Z772,Z772⟩,⟨(R u96 Z1652 96),Z5504,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2347 u125 125),(R Z6688 u125 125),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3380,(R Z7460 u125 125),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z147,Z3658,Z7607,Z147⟩,⟨(R u6 Z1115 6),Z4698,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z1920,(R Z5951 u125 125),Z1920,Z1920⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6876 u123 123),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3875,Z7771,(R Z348 u67 67)⟩,⟨Z1363,Z5057,Z1363,Z1363⟩,⟨(R u112 Z2071 112),Z6294,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7149,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z621,Z4186,Z621,Z621⟩,⟨(R u32 Z1535 32),Z5259,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2242,(R (R Z6526 u89 89) u123 123),Z2242,Z2242⟩,⟨Z3184,Z7378,Z3184,Z3184⟩⟩,⟨⟨Z894,Z4438,Z894,Z894⟩,⟨(R (R Z1733 u33 33) u50 50),Z5652,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2385 112),(R Z6747 u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3439,(R Z7490 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z187,Z3712,(R Z7690 u89 89),Z187⟩,⟨(R u119 Z1181 119),Z4763,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1967,Z6002,Z1967,Z1967⟩,⟨(R u116 Z2672 116),Z7069,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u74 Z496 74),Z3990,Z7809,(R u74 Z496 74)⟩,⟨(R u32 Z1414 32),Z5097,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2136,Z6338,Z2136,Z2136⟩,⟨Z2973,Z7297,Z2973,Z2973⟩⟩,⟨⟨(R Z665 u73 73),Z4246,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1577 32),Z5306,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2280 112),(R Z6566 u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,Z7408,Z3264,Z3264⟩⟩,⟨⟨(R u51 Z943 51),Z4502,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1772,Z5719,Z1772,Z1772⟩,⟨(R u48 Z2410 48),Z6785,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3467,Z7522,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u6 Z265 6),Z3810,(R Z7713 u89 89),(R u6 Z265 6)⟩,⟨(R u32 Z1221 32),Z4843,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,(R Z6126 u89 89),Z2007,Z2007⟩,⟨Z2754,(R Z7093 u123 123),Z2754,Z2754⟩⟩,⟨⟨Z517,Z4062,Z517,Z517⟩,⟨(R u96 Z1452 96),Z5145,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2171 74),Z6384,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u51 Z3008 51),(R Z7321 u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z737,Z4310,Z737,Z737⟩,⟨Z1624,Z5462,Z1624,Z1624⟩,⟨Z2315,Z6604,Z2315,Z2315⟩,⟨Z3326,(R Z7439 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z992,Z4556,Z992,Z992⟩,⟨Z1822,Z5751,Z1822,Z1822⟩,⟨(R u48 Z2458 48),Z6810,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3522,Z7547,Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40491 ok40491)
