import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s21028 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 8855364989270316662824) (lf 1597579) (lf 1597579)) (node (lf 16711622837) (lf 1157559257807093828) (lf 16711622837) (lf 16711622837)) (lf 6241869853) (lf 3219847)) (node (node (lf 14295474329) (lf 8855364995867386429492) (lf 14295474329) (lf 14295474329)) (node (lf 2105535) (lf 127552476479496) (lf 2105535) (lf 2105535)) (lf 66528037642281) (lf 3342661)) (node (node (lf 12819095707) (lf 9150666036628746534988) (lf 12819095707) (lf 12819095707)) (node (lf 181425459019851) (lf 882796790993535014) (lf 181425459019851) (lf 181425459019851)) (lf 7852679219) (lf 3244411)) (node (node (lf 385039) (lf 141300800765964) (lf 385039) (lf 385039)) (lf 14027448525) (lf 69827377979507) (lf 6346391615862070296604))) (node (node (node (lf 900812294652559497) (lf 7600977387255553949740) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1126004373065261210) (lf 1157552661139882058) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6376087639) (lf 3293453)) (node (node (lf 1261056277933719577) (lf 8855392018564662329398) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1459212463857270853) (lf 127550328553484) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16846266603) (lf 3391829)) (node (node (lf 12148121769) (lf 9371909876321398472788) (lf 12148121769) (lf 12148121769)) (node (lf 59929625469003) (lf 909835981346619442) (lf 59929625469003) (lf 59929625469003)) (lf 139104664576213) (lf 981891931754414110)) (node (node (lf 11879702701) (lf 17248141326) (lf 11879702701) (lf 11879702701)) (lf 14832804037) (lf 9372081034555501134042) (lf 9150566931048665137180))) (node (node (node (lf 43432789811215) (lf 8855274920576303972398) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684992669) (lf 1157559260223012968) (lf 12684992669) (lf 12684992669)) (lf 14967038111) (lf 3522845)) (node (node (lf 6107389979) (lf 9371873833230728282170) (lf 6107389979) (lf 6107389979)) (node (lf 117661167575234) (lf 9529868302) (lf 117661167575234) (lf 117661167575234)) (lf 139104396091565) (lf 3342691)) (node (node (lf 57728185999369) (lf 9372081028500401651824) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472298815684) (lf 127556503011396) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 69826975031351) (lf 8043492064049366286352)) (node (node (lf 1482805) (lf 1157562553523453978) (lf 1482805) (lf 1482805)) (lf 5973385241) (lf 139105067245805) (lf 8043699237328807100446))) (node (node (node (lf 9346855575561) (lf 9150539919346505515054) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325175) (lf 84671522357256) (lf 17114325175) (lf 17114325175)) (lf 1810641) (lf 3309867)) (node (node (lf 51129237069837) (lf 9371873840927309676616) (lf 51129237069837) (lf 51129237069837)) (node (lf 128107132035271) (lf 135249460641806) (lf 128107132035271) (lf 128107132035271)) (lf 1974385) (lf 3441009)) (node (node (lf 19998818348) (lf 10805641224) (lf 19998818348) (lf 19998818348)) (node (lf 999913480378728646) (lf 135253487173706) (lf 999913480378728646) (lf 999913480378728646)) (lf 66528440393785) (lf 9371900831738748370960)) (node (node (lf 16577388711) (lf 141300800766002) (lf 16577388711) (lf 16577388711)) (lf 67626341195803) (lf 140204578889951) (lf 8043564134837543878696)))) (node (node (node (node (lf 40133852274697) (lf 9150548923247225389096) (lf 40133852274697) (lf 40133852274697)) (node (lf 1531963) (lf 1157536168196784198) (lf 1531963) (lf 1531963)) (lf 6241755165) (lf 3416479)) (node (node (lf 14228357272) (lf 9371927873127721943092) (lf 14228357272) (lf 14228357272)) (node (lf 1515697) (lf 78068681129996) (lf 1515697) (lf 1515697)) (lf 1621361844068098088) (lf 3260743)) (node (node (lf 14966579343) (lf 9372062994310682837068) (lf 14966579343) (lf 14966579343)) (node (lf 120410282221707) (lf 107763280150566) (lf 120410282221707) (lf 120410282221707)) (lf 16577896691) (lf 3441021)) (node (node (lf 855780697969049742) (lf 141302814277644) (lf 855780697969049742) (lf 855780697969049742)) (lf 14027432137) (lf 68727732068411) (lf 8043537106642709839900))) (node (node (node (lf 13624369291) (lf 9371873825534146887724) (lf 13624369291) (lf 13624369291)) (node (lf 4094124061) (lf 1157562556744679498) (lf 4094124061) (lf 4094124061)) (lf 6376054863) (lf 3293455)) (node (node (lf 1515673) (lf 9372026953419035902006) (lf 1515673) (lf 1515673)) (node (lf 178126521466949) (lf 13153894412) (lf 178126521466949) (lf 178126521466949)) (lf 68727060930637) (lf 3375457)) (node (node (lf 1474732) (lf 9372081013107238862932) (lf 1474732) (lf 1474732)) (node (lf 114912724082885) (lf 1107994367903711282) (lf 114912724082885) (lf 114912724082885)) (lf 136905641074869) (lf 1144021519950659638)) (node (node (lf 11879686289) (lf 1157560353694859278) (lf 11879686289) (lf 11879686289)) (lf 135804250415303) (lf 9298289549712696230074) (lf 9372026939125384740892))) (node (node (node (lf 1216014783430770703) (lf 8855337970971087274030) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228341815) (lf 1157560360003092588) (lf 4228341815) (lf 4228341815)) (lf 9371950412022486253726) (lf 3162407)) (node (node (lf 120407060603019) (lf 9298140900131284402234) (lf 120407060603019) (lf 120407060603019)) (node (lf 40136939708425) (lf 1107963581577969678) (lf 40136939708425) (lf 40136939708425)) (lf 1135039063399415980) (lf 3309929)) (node (node (lf 11342766217) (lf 141300800765985) (lf 11342766217) (lf 11342766217)) (node (lf 52232104534087) (lf 137452107808836) (lf 52232104534087) (lf 52232104534087)) (lf 140204444672215) (lf 8855220860888101011472)) (node (node (lf 1515701) (lf 1157536166049300518) (lf 1515701) (lf 1515701)) (lf 14564384981) (lf 139105067180221) (lf 9371900839435329765406))) (node (node (node (lf 44531361898505) (lf 9371909855430677545006) (lf 44531361898505) (lf 44531361898505)) (node (lf 9371806279240076607646) (lf 891787497708077064) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 2105561) (lf 3424565)) (node (node (lf 12684861595) (lf 9298140907827865796680) (lf 12684861595) (lf 12684861595)) (node (lf 128107668906181) (lf 10335174682) (lf 128107668906181) (lf 128107668906181)) (lf 7584161841) (lf 3178869)) (node (node (lf 7315267629) (lf 1107974028146950152) (lf 7315267629) (lf 7315267629)) (node (lf 999913480378695822) (lf 135255500439656) (lf 999913480378695822) (lf 999913480378695822)) (lf 66528306077753) (lf 8043483061248158040088)) (node (node (lf 8120639543) (lf 141303082745906) (lf 8120639543) (lf 8120639543)) (lf 138003676356763) (lf 1153061709118423230) (lf 9371729708147047514152)))) (node (node (node (node (lf 1188989886728962057) (lf 9372062974519473537064) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3959840795) (lf 17248600134) (lf 3959840795) (lf 3959840795)) (lf 16980353243) (lf 3547567)) (node (node (lf 14429708441) (lf 8043618185729653817398) (lf 14429708441) (lf 14429708441)) (node (lf 2105521) (lf 10334978060) (lf 2105521) (lf 2105521)) (lf 136905372803241) (lf 3490121)) (node (node (lf 270367) (lf 9371909873022863589454) (lf 270367) (lf 270367)) (node (lf 8634058124478226456770) (lf 127554489745446) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 2007157) (lf 3383707)) (node (node (lf 855780697969049742) (lf 1157509776159227918) (lf 855780697969049742) (lf 855780697969049742)) (lf 14027399313) (lf 69827243499579) (lf 9371765730346996776988))) (node (node (node (lf 42334217707533) (lf 9150395804158429397038) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094009373) (lf 17248911468) (lf 4094009373) (lf 4094009373)) (lf 6375989279) (lf 3408153)) (node (node (lf 32437673631771) (lf 9298059835337991585850) (lf 32437673631771) (lf 32437673631771)) (node (lf 116561924366530) (lf 15838576652) (lf 116561924366530) (lf 116561924366530)) (lf 1639378441600868428) (lf 3490145)) (node (node (lf 161631833538599) (lf 9372081014206750490710) (lf 161631833538599) (lf 161631833538599)) (node (lf 130306960629963) (lf 15570108466) (lf 130306960629963) (lf 130306960629963)) (lf 1117027414004367540) (lf 1144024269602144328)) (node (node (lf 16174686353) (lf 1157533966220705818) (lf 16174686353) (lf 16174686353)) (lf 16577716439) (lf 68727732084829) (lf 6862963501421172195358))) (node (node (node (lf 113810124955787) (lf 8855355985369596788782) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228309039) (lf 1157562559697469558) (lf 4228309039) (lf 4228309039)) (lf 761945) (lf 3309863)) (node (node (lf 120409073901723) (lf 9372026955618059157562) (lf 120409073901723) (lf 120409073901723)) (node (lf 57730333745221) (lf 8560172033800502018062) (lf 57730333745221) (lf 57730333745221)) (lf 8523751503) (lf 3309933)) (node (node (lf 11879653513) (lf 141303753916449) (lf 11879653513) (lf 11879653513)) (node (lf 5302214671) (lf 129755660517446) (lf 5302214671) (lf 5302214671)) (lf 1144050661371822294) (lf 9371765723749927010320)) (node (node (lf 2007221) (lf 17248337958) (lf 2007221) (lf 2007221)) (lf 14564368585) (lf 2089087) (lf 9298140884738121613342))) (node (node (node (lf 114908697059465) (lf 9298239972726016966702) (lf 114908697059465) (lf 114908697059465)) (node (lf 499745) (lf 1062924286098292744) (lf 499745) (lf 499745)) (lf 9445732885817342951584) (lf 3473729)) (node (node (lf 990895282853224602) (lf 9372081006510169096264) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8560226109437932765320) (lf 127553684439066) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507057856689) (lf 3277175)) (node (node (lf 15906250925) (lf 88520215609356) (lf 15906250925) (lf 15906250925)) (node (lf 7583965263) (lf 137455463252086) (lf 7583965263) (lf 7583965263)) (lf 113643749955258445145505848) (lf 8043618169236979400728)) (node (node (lf 8120639529) (lf 1157533969039278148) (lf 8120639529) (lf 8120639529)) (lf 1126021967399051418) (lf 1056893) (lf 9371765736944066543656)))) (node (node (node (node (lf 92369178460297) (lf 9297942734051098345516) (lf 92369178460297) (lf 92369178460297)) (node (lf 138001528610971) (lf 1157560357452955718) (lf 138001528610971) (lf 138001528610971)) (lf 14832803997) (lf 3293449)) (node (node (lf 14362591384) (lf 9371846809433940754486) (lf 14362591384) (lf 14362591384)) (node (lf 1630403) (lf 11140382732) (lf 1630403) (lf 1630403)) (lf 136355549880488) (lf 3244363)) (node (node (lf 1319071) (lf 9298239990318203011150) (lf 1319071) (lf 1319071)) (node (lf 1679437) (lf 137450094542886) (lf 1679437) (lf 1679437)) (lf 66528305913909) (lf 878296495806578716)) (node (node (lf 7583703085) (lf 1157533965415399438) (lf 7583703085) (lf 7583703085)) (lf 1531287651155116117) (lf 140204713140467) (lf 8043699236229295472668))) (node (node (node (lf 1207006484530069517) (lf 9150404811357684154414) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12685107373) (lf 17248993398) (lf 12685107373) (lf 12685107373)) (lf 17114587355) (lf 3391773)) (node (node (lf 50031738724379) (lf 9371864826031473524794) (lf 50031738724379) (lf 50031738724379)) (node (lf 179226167279687) (lf 84671925010446) (lf 179226167279687) (lf 179226167279687)) (lf 132507057873069) (lf 3195235)) (node (node (lf 12215189671) (lf 9372063002007264231514) (lf 12215189671) (lf 12215189671)) (node (lf 990906280989769924) (lf 16778215474) (lf 990906280989769924) (lf 990906280989769924)) (lf 69827109511283) (lf 1144046259834699888)) (node (node (lf 3959873587) (lf 1157552657918656538) (lf 3959873587) (lf 3959873587)) (lf 8120901719) (lf 114852675792889672658419772) (lf 8043618172535514284062))) (node (node (node (lf 927837190414786698) (lf 8855364992568851546158) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819325111) (lf 639585917232857096) (lf 12819325111) (lf 12819325111)) (lf 1827033) (lf 3522857)) (node (node (lf 981886983818403978) (lf 8855355999663247949896) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 114912455614661) (lf 8560199055398266290190) (lf 114912455614661) (lf 114912455614661)) (lf 201219084517454) (lf 3309935)) (node (node (lf 15637749897) (lf 1157516372826439688) (lf 15637749897) (lf 15637749897)) (node (lf 114912858267791) (lf 9076897071433748742214) (lf 114912858267791) (lf 114912858267791)) (lf 1144050111280234678) (lf 8043681215233716191248)) (node (node (lf 135802102669479) (lf 1157560355305472038) (lf 135802102669479) (lf 135802102669479)) (lf 16711884953) (lf 8523833407) (lf 9372062969021915398174))) (node (node (node (lf 7674638256168252850312) (lf 9371765743541136310324) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564861) (lf 107761266884616) (lf 1564861) (lf 1564861)) (lf 1990851) (lf 3178821)) (node (node (lf 10551960982613844549658) (lf 9298122895628379537484) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1663051) (lf 137449289236506) (lf 1663051) (lf 1663051)) (lf 9445818463007429755056) (lf 3473785)) (node (node (lf 401455) (lf 107762944606220) (lf 401455) (lf 401455)) (lf 5436448785) (lf 9445854497302812229816) (lf 8855419023669752184856)) (node (node (lf 12416639129) (lf 13154394180) (lf 12416639129) (lf 12416639129)) (lf 1810525) (lf 2105597) (lf 7600959370658021179432))))) (node (node (node (node (node (lf 1589386) (lf 9150512894450206359592) (lf 1589386) (lf 1589386)) (node (lf 12416524441) (lf 1157560357318737988) (lf 12416524441) (lf 12416524441)) (lf 8389369941) (lf 3252619)) (node (node (lf 14295670937) (lf 9371873829932193398836) (lf 14295670937) (lf 14295670937)) (node (lf 1548473) (lf 129751499767816) (lf 1548473) (lf 1548473)) (lf 62129453998121) (lf 3162439)) (node (node (lf 14966579355) (lf 9298239989218691383372) (lf 14966579355) (lf 14966579355)) (node (lf 129206509478091) (lf 891803990382493734) (lf 129206509478091) (lf 129206509478091)) (lf 8255365235) (lf 3375485)) (node (node (lf 3154436111) (lf 270348) (lf 3154436111) (lf 3154436111)) (lf 14027448521) (lf 69827377979483) (lf 6862900449926877265948))) (node (node (node (lf 900812294652559497) (lf 8043699245025388494892) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 137451571470490) (lf 1157554860163170378) (lf 137451571470490) (lf 137451571470490)) (lf 6376087631) (lf 3162383)) (node (node (lf 10330573028833030774792) (lf 9371900852629469298742) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1459212463857270853) (lf 129749620244492) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 15906726091) (lf 3424597)) (node (node (lf 12081004712) (lf 9371927890719907987540) (lf 12081004712) (lf 12081004712)) (node (lf 59928551710733) (lf 13288128562) (lf 59928551710733) (lf 59928551710733)) (lf 134706483601589) (lf 1135014319756378152)) (node (node (lf 11879702697) (lf 1157552657113350158) (lf 11879702697) (lf 11879702697)) (lf 16443416773) (lf 9372081034555501134010) (lf 9298140883638609985564))) (node (node (node (lf 43433863553039) (lf 9297996778346138517550) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091053) (lf 1157560359734657128) (lf 16980091053) (lf 16980091053)) (lf 17114587343) (lf 3359007)) (node (node (lf 87421711769739) (lf 8043735281518988918842) (lf 87421711769739) (lf 87421711769739)) (node (lf 117661570228418) (lf 1044913185855258638) (lf 117661570228418) (lf 117661570228418)) (lf 132507057627309) (lf 3178857)) (node (node (lf 10920940896786848227336) (lf 9372081032898448162936) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1695823) (lf 129755526299716) (lf 1695823) (lf 1695823)) (lf 13798732086666477846582) (lf 7379454313390888255504)) (node (node (lf 1387141674337476658) (lf 1157532867514368038) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 8120901705) (lf 139105067245789) (lf 9298077834343338311710))) (node (node (node (lf 26939175854093) (lf 9298113871936450363438) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819226783) (lf 7305658325498614562824) (lf 12819226783) (lf 12819226783)) (lf 2105565) (lf 3326251)) (node (node (lf 10478164998020239958042) (lf 9371900862525073948744) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 128106595147913) (lf 137448483930126) (lf 128106595147913) (lf 128106595147913)) (lf 7584194665) (lf 3457393)) (node (node (lf 19998916652) (lf 17248092168) (lf 19998916652) (lf 19998916652)) (node (lf 8191291231262545068174) (lf 137452510462026) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528440295513) (lf 9372026932528314974224)) (node (node (lf 1107989974287311014) (lf 1318962) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 67626072629275) (lf 140204578889919) (lf 8855220874082240544808)))) (node (node (node (node (lf 40134926016521) (lf 9298140890235679752232) (lf 40134926016521) (lf 40134926016521)) (node (lf 67624193450035) (lf 13288128545) (lf 67624193450035) (lf 67624193450035)) (lf 8389369885) (lf 3449251)) (node (node (lf 14228553880) (lf 9372026952319524274228) (lf 14228553880) (lf 14228553880)) (node (lf 1515681) (lf 9529573388) (lf 1515681) (lf 1515681)) (lf 1621357445551554600) (lf 3293511)) (node (node (lf 14966841503) (lf 9372081008709192351820) (lf 14966841503) (lf 14966841503)) (node (lf 129206375243915) (lf 7453376409769309945894) (lf 129206375243915) (lf 129206375243915)) (lf 16846332147) (lf 3506557)) (node (node (lf 104465417232550) (lf 141303082745868) (lf 104465417232550) (lf 104465417232550)) (lf 16174948557) (lf 68727731871803) (lf 9371720694350722990108))) (node (node (node (lf 111061010333835) (lf 9372026947921477763116) (lf 111061010333835) (lf 111061010333835)) (node (lf 8389107771) (lf 15570575464) (lf 8389107771) (lf 8389107771)) (lf 8523604055) (lf 3440913)) (node (node (lf 1777817) (lf 9372062982216054931510) (lf 1777817) (lf 1777817)) (node (lf 117111747322053) (lf 13288128524) (lf 117111747322053) (lf 117111747322053)) (lf 68727060930605) (lf 3408225)) (node (node (lf 1368103) (lf 9150666042126304673878) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 13556596786) (lf 130306155323595) (lf 130306155323595)) (lf 139104664330421) (lf 981891933633462330)) (node (node (lf 16174686381) (lf 1157516374034399258) (lf 16174686381) (lf 16174686381)) (lf 14564384967) (lf 9372076526007534436538) (lf 9372062967922403770396))) (node (node (node (lf 87420906365067) (lf 9150485876150976970798) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228341807) (lf 1157560360539963508) (lf 4228341807) (lf 4228341807)) (lf 778333) (lf 3211559)) (node (node (lf 120409073885339) (lf 9371927876426256826426) (lf 120409073885339) (lf 120409073885339)) (node (lf 57729796874311) (lf 1125977980355887118) (lf 57729796874311) (lf 57729796874311)) (lf 1080994218401956012) (lf 3342697)) (node (node (lf 15637749927) (lf 2105377) (lf 15637749927) (lf 15637749927)) (node (lf 5302214727) (lf 111063962566726) (lf 5302214727) (lf 5302214727)) (lf 140204444672183) (lf 9371729694952907980816)) (node (node (lf 16443187381) (lf 11140382753) (lf 16443187381) (lf 16443187381)) (lf 14564384969) (lf 9445872513900345000124) (lf 8043744273325080887326))) (node (node (node (lf 82209907429036952849072140) (lf 9298140893534214635566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 516153) (lf 909801896485994504) (lf 516153) (lf 516153)) (lf 1777825) (lf 3350935)) (node (node (lf 14832345243) (lf 9371927884122838220872) (lf 14832345243) (lf 14832345243)) (node (lf 128106595131529) (lf 107762474844186) (lf 128106595131529) (lf 128106595131529)) (lf 62129722695761) (lf 3277173)) (node (node (lf 4094009357) (lf 1157560353292206088) (lf 4094009357) (lf 4094009357)) (node (lf 999912930287337614) (lf 134156257230956) (lf 999912930287337614) (lf 999912930287337614)) (lf 66528305946681) (lf 8043492068447412797464)) (node (node (lf 3825639449) (lf 141303619682354) (lf 3825639449) (lf 3825639449)) (lf 138003407790235) (lf 1153061708849987774) (lf 7379517376979811090472)))) (node (node (node (node (lf 110511187435657) (lf 9372080988917983051816) (lf 110511187435657) (lf 110511187435657)) (node (lf 8254873651) (lf 1157552660871446598) (lf 8254873651) (lf 8254873651)) (lf 14832853149) (lf 3383707)) (node (node (lf 14429905049) (lf 9371783759039157452854) (lf 14429905049) (lf 14429905049)) (node (lf 2105505) (lf 1044919782924828684) (lf 2105505) (lf 2105505)) (lf 132506789159081) (lf 3539273)) (node (node (lf 270365) (lf 9298140911126400680014) (lf 270365) (lf 270365)) (node (lf 8634004080183119200394) (lf 129753513033766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727597867123) (lf 3506559)) (node (node (lf 104465350049934) (lf 747686058359308302) (lf 104465350049934) (lf 104465350049934)) (lf 16174948497) (lf 13946306041455445950522) (lf 8043618171436002656284))) (node (node (node (lf 42334217805837) (lf 9297969756748374245422) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107757) (lf 16375881844) (lf 8389107757) (lf 8389107757)) (lf 8523603999) (lf 3424537)) (node (node (lf 50029859676187) (lf 9371846811632964010042) (lf 50029859676187) (lf 50029859676187)) (node (lf 1630279) (lf 16375513100) (lf 1630279) (lf 1630279)) (lf 1639378441600868396) (lf 3514795)) (node (node (lf 100617059377319) (lf 9298239996915272777818) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306155323589) (lf 15838576690) (lf 130306155323589) (lf 130306155323589)) (lf 1135041812513849524) (lf 927853686511222860)) (node (node (lf 32439284441139) (lf 1157536165243994138) (lf 32439284441139) (lf 32439284441139)) (lf 16577650887) (lf 68727732084797) (lf 8043555122140730982430))) (node (node (node (lf 113811198697611) (lf 9298077843139431333934) (lf 113811198697611) (lf 113811198697611)) (node (lf 4228309023) (lf 74770146230280) (lf 4228309023) (lf 4228309023)) (lf 729169) (lf 3326247)) (node (node (lf 120409073868939) (lf 9298276008120105762874) (lf 120409073868939) (lf 120409073868939)) (node (lf 57729259970569) (lf 108861181181966) (lf 57729259970569) (lf 57729259970569)) (lf 8523751471) (lf 3211631)) (node (node (lf 15637815465) (lf 88519812939784) (lf 15637815465) (lf 15637815465)) (node (lf 5302181903) (lf 134153707094086) (lf 5302181903) (lf 5302181903)) (lf 1144050661371822262) (lf 7527109330774125920272)) (node (node (lf 1499191) (lf 1157552658723962918) (lf 1499191) (lf 1499191)) (lf 16711885013) (lf 8523833463) (lf 9371927861033094037534))) (node (node (node (lf 792721505079378056) (lf 9298276001523035996206) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 466993) (lf 1098953083654127624) (lf 466993) (lf 466993)) (lf 2900082) (lf 3506497)) (node (node (lf 1302559) (lf 8855365009061525962828) (lf 1302559) (lf 1302559)) (node (lf 8560262138234951729288) (lf 129752707727386) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1153054011597586608) (lf 3408249)) (node (node (lf 15906349229) (lf 141296773742604) (lf 15906349229) (lf 15906349229)) (lf 5436465169) (lf 113643749955257345633878072) (lf 9371864807339775852568)) (node (node (lf 8120639513) (lf 1157536168062566468) (lf 8120639513) (lf 8120639513)) (lf 9224371956933029609626) (lf 1056889) (lf 8043618178033072422952)))) (node (node (node (node (lf 109961364504713) (lf 9371729710346070769708) (lf 109961364504713) (lf 109961364504713)) (node (lf 104466222637210) (lf 1157562556476244038) (lf 104466222637210) (lf 104466222637210)) (lf 16980353229) (lf 3326217)) (node (node (lf 14362787992) (lf 9371864823832450269238) (lf 14362787992) (lf 14362787992)) (node (lf 1663171) (lf 108856349179916) (lf 1663171) (lf 1663171)) (lf 131957033337000) (lf 3293515)) (node (node (lf 1319069) (lf 9372026966613175435342) (lf 1319069) (lf 1319069)) (node (lf 59928820162635) (lf 891820483057057842) (lf 59928820162635) (lf 59928820162635)) (lf 68727329169461) (lf 900827138327379996)) (node (node (lf 3288670225) (lf 909815644944941070) (lf 3288670225) (lf 3288670225)) (lf 12544308438262711230532) (lf 140204713140459) (lf 9371864809538799108124))) (node (node (node (lf 1207006484530167821) (lf 9297978763947629002798) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12685058221) (lf 16778535034) (lf 12685058221) (lf 12685058221)) (lf 14967070879) (lf 3440925)) (node (node (lf 3959676955) (lf 8043708259921224646714) (lf 3959676955) (lf 3959676955)) (node (lf 179226167328839) (lf 91268994875406) (lf 179226167328839) (lf 179226167328839)) (lf 139104127639725) (lf 3228003)) (node (node (lf 12215238823) (lf 9372081016405773746266) (lf 12215238823) (lf 12215238823)) (node (lf 1062963875027697860) (lf 1062977062656868402) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 69827109511255) (lf 1144050657881211000)) (node (node (lf 7717969971) (lf 1157554856941944858) (lf 7717969971) (lf 7717969971)) (lf 5973401625) (lf 114852675792889672658288700) (lf 9297996769550045495326))) (node (node (node (lf 927837191354318991) (lf 9150512897748741242926) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819325103) (lf 7231763262812585050120) (lf 12819325103) (lf 12819325103)) (lf 1827025) (lf 3162411)) (node (node (lf 981886983952621706) (lf 9371864833728054919240) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 119310502125765) (lf 127552879132686) (lf 119310502125765) (lf 119310502125765)) (lf 201219084517422) (lf 3342703)) (node (node (lf 8560118009301034123400) (lf 1157532865501102088) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 122609439695047) (lf 127556905664586) (lf 122609439695047) (lf 122609439695047)) (lf 2039929) (lf 9371846788543219826704)) (node (node (lf 12819292327) (lf 1157562554328760358) (lf 12819292327) (lf 12819292327)) (lf 1794139) (lf 8523800671) (lf 9372080983420424912926))) (node (node (node (lf 936845490254913672) (lf 8043618184630142189620) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1564857) (lf 108860778528776) (lf 1564857) (lf 1564857)) (lf 16242262210) (lf 3195205)) (node (node (lf 86441664369572614550798350) (lf 8855419052257054507084) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 50033081294923) (lf 9224416956638909235226) (lf 50033081294923) (lf 50033081294923)) (lf 1990771) (lf 3506553)) (node (node (lf 3154436111) (lf 141300398063628) (lf 3154436111) (lf 3154436111)) (lf 7583965257) (lf 9445854497302006923448) (lf 9372026936926361485336)) (node (node (lf 16711622839) (lf 17248583748) (lf 16711622839) (lf 16711622839)) (lf 6241869909) (lf 2105593) (lf 7896107275837910876200))))) (node (node (node (node (node (lf 1122313) (lf 9371873823335123632168) (lf 1122313) (lf 1122313)) (node (lf 16711622825) (lf 1157562556342026308) (lf 16711622825) (lf 16711622825)) (lf 6241820701) (lf 3318163)) (node (node (lf 14295670941) (lf 9371900851529957670964) (lf 14295670941) (lf 14295670941)) (node (lf 1548449) (lf 134149546344456) (lf 1548449) (lf 1548449)) (lf 66527500509225) (lf 3211591)) (node (node (lf 105014032031887) (lf 9372026965513663807564) (lf 105014032031887) (lf 105014032031887)) (node (lf 113813212455051) (lf 11140481062) (lf 113813212455051) (lf 113813212455051)) (lf 7986896947) (lf 3391869)) (node (node (lf 97318524477583) (lf 1318924) (lf 97318524477583) (lf 97318524477583)) (lf 16174948559) (lf 69827377979451) (lf 8043492070646436053020))) (node (node (node (lf 10403045515) (lf 9371864818334892130348) (lf 10403045515) (lf 10403045515)) (node (lf 137451705688218) (lf 1157559258209747018) (lf 137451705688218) (lf 137451705688218)) (lf 8523604059) (lf 3211535)) (node (node (lf 10330573028833030774792) (lf 9371927874227233570870) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 178125984563269) (lf 134148203626508) (lf 178125984563269) (lf 178125984563269)) (lf 16846250187) (lf 3359067)) (node (node (lf 1409192) (lf 9372026969911710318676) (lf 1409192) (lf 1409192)) (node (lf 59928551661581) (lf 1044943972181000242) (lf 59928551661581) (lf 59928551661581)) (lf 139104933028053) (lf 1135014320024813612)) (node (node (lf 16174686383) (lf 1157554856136638478) (lf 16174686383) (lf 16174686383)) (lf 1098999269854716100) (lf 9372081034555501002938) (lf 9371927859933582409756))) (node (node (node (lf 1216014782356914191) (lf 9371783754641110941742) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16980091037) (lf 1157562558757945448) (lf 16980091037) (lf 16980091037)) (lf 14966972575) (lf 3408159)) (node (node (lf 102815008792731) (lf 8855419042361449857082) (lf 102815008792731) (lf 102815008792731)) (node (lf 1646665) (lf 1062927584633176078) (lf 1646665) (lf 1646665)) (lf 139104127393965) (lf 3211625)) (node (node (lf 11879653543) (lf 10805583884) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139655) (lf 134153572876356) (lf 44535523139655) (lf 44535523139655)) (lf 13798705064518622036022) (lf 9371720687753653223440)) (node (node (lf 11363716799950966136882) (lf 1157533967026012198) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 5973286937) (lf 139105067245757) (lf 8043708244528061857822))) (node (node (node (lf 44531361898509) (lf 9371900848231422787630) (lf 44531361898509) (lf 44531361898509)) (node (lf 17114325167) (lf 91268592222216) (lf 17114325167) (lf 17114325167)) (lf 1810593) (lf 3326259)) (node (node (lf 85837127663781805736280076) (lf 8855401035659521736776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128107132035269) (lf 9224470993237368012814) (lf 128107132035269) (lf 128107132035269)) (lf 7584194641) (lf 3482023)) (node (node (lf 19998916654) (lf 1157552656710696968) (lf 19998916654) (lf 19998916654)) (node (lf 936862535504150670) (lf 129757942218856) (lf 936862535504150670) (lf 936862535504150670)) (lf 66528440295481) (lf 9372062961325334003728)) (node (node (lf 3825655861) (lf 2105394) (lf 3825655861) (lf 3825655861)) (lf 12765696389844770185242) (lf 140204578693311) (lf 9150368779262130241576)))) (node (node (node (node (lf 40134926082057) (lf 9371927866530652176424) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228341787) (lf 13288874054) (lf 4228341787) (lf 4228341787)) (lf 14832853205) (lf 3482023)) (node (node (lf 14228553884) (lf 9372062981116543303732) (lf 14228553884) (lf 14228553884)) (node (lf 2105529) (lf 1044913185854963724) (lf 2105529) (lf 2105529)) (lf 1621361843598065704) (lf 3342663)) (node (node (lf 8191210140627843104910) (lf 8855401038958056620110) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 129207314800843) (lf 108862791794726) (lf 129207314800843) (lf 129207314800843)) (lf 16846348531) (lf 3539325)) (node (node (lf 96768768655502) (lf 141303619682316) (lf 96768768655502) (lf 96768768655502)) (lf 14027432081) (lf 69827243696219) (lf 7600842270470639566876))) (node (node (node (lf 24740957921293) (lf 9372080991117006307372) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094074909) (lf 17248878696) (lf 4094074909) (lf 4094074909)) (lf 6376054815) (lf 3457297)) (node (node (lf 1269787) (lf 9372080996614564446262) (lf 1269787) (lf 1269787)) (node (lf 112163609419970) (lf 13556596748) (lf 112163609419970) (lf 112163609419970)) (lf 62129722466349) (lf 3440993)) (node (node (lf 161631296618535) (lf 9372026971011221946454) (lf 161631296618535) (lf 161631296618535)) (node (lf 121509793849541) (lf 1044946171204288562) (lf 121509793849541) (lf 121509793849541)) (lf 1135043461982863572) (lf 927851487487967304)) (node (node (lf 11879653521) (lf 141297579343898) (lf 11879653521) (lf 11879653521)) (lf 135804653068487) (lf 2072701) (lf 9372080982320913285148))) (node (node (node (lf 113809185431691) (lf 9371846805035894243374) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228341791) (lf 1157562559563251828) (lf 4228341791) (lf 4228341791)) (lf 778329) (lf 3227943)) (node (node (lf 102815008776331) (lf 9150666026733141884986) (lf 102815008776331) (lf 102815008776331)) (node (lf 57729259986953) (lf 7453367389375915655182) (lf 57729259986953) (lf 57729259986953)) (lf 1135037413930401964) (lf 3178861)) (node (node (lf 128104984289447) (lf 141302814277665) (lf 128104984289447) (lf 128104984289447)) (node (lf 43435743043599) (lf 8560199086184591867974) (lf 43435743043599) (lf 43435743043599)) (lf 136905775308983) (lf 7527082309176361648144)) (node (node (lf 1548469) (lf 11141390374) (lf 1548469) (lf 1548469)) (lf 16711885015) (lf 9445872513899808129212) (lf 8855419026968287068190))) (node (node (node (lf 82209907429036952849072136) (lf 9371927869829187059758) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 516145) (lf 9127215112) (lf 516145) (lf 516145)) (lf 2105553) (lf 3408193)) (node (node (lf 121508719730843) (lf 9372026963314640552008) (lf 121508719730843) (lf 121508719730843)) (node (lf 8560262142083443769540) (lf 108861986488346) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129722695729) (lf 3211639)) (node (node (lf 7315365933) (lf 1125988426656464904) (lf 7315365933) (lf 7315365933)) (node (lf 5436465229) (lf 135256305746036) (lf 5436465229) (lf 5436465229)) (lf 113643749955258445950943288) (lf 7600842268271616311320)) (node (node (lf 8120639541) (lf 141303753916466) (lf 8120639541) (lf 8120639541)) (lf 1126021967399051466) (lf 2105473) (lf 8855256902879259574312)))) (node (node (node (node (lf 110512261177481) (lf 7600842279266732589100) (lf 110512261177481) (lf 110512261177481)) (node (lf 8254873627) (lf 1157554859894734918) (lf 8254873627) (lf 8254873627)) (lf 14832804045) (lf 3178761)) (node (node (lf 14429905055) (lf 8855337975369133785142) (lf 14429905055) (lf 14429905055)) (node (lf 9445588753034933305504) (lf 91262820859916) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 136904835670185) (lf 3162443)) (node (node (lf 270361) (lf 9371927887421373104206) (lf 270361) (lf 270361)) (node (lf 8634058123378647646346) (lf 134151559610406) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 68727597867093) (lf 3539327)) (node (node (lf 7583703087) (lf 1157516373229092878) (lf 7583703087) (lf 7583703087)) (lf 1744981) (lf 13946297033705831219258) (lf 9297996768450533867548))) (node (node (node (lf 1206988891270283277) (lf 7822239238048180518958) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8389107741) (lf 17248977012) (lf 8389107741) (lf 8389107741)) (lf 14967070935) (lf 3473689)) (node (node (lf 3959660571) (lf 8043699252721969889338) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 16509747212) (lf 47834058006599) (lf 47834058006599)) (lf 1639371844329504812) (lf 3539297)) (node (node (lf 100067236446375) (lf 9372026973210245202010) (lf 100067236446375) (lf 100067236446375)) (node (lf 130306960629957) (lf 16375513138) (lf 130306960629957) (lf 130306960629957)) (lf 1135043461982617780) (lf 1144026468625399884)) (node (node (lf 3691421747) (lf 10805788698) (lf 3691421747) (lf 3691421747)) (lf 1108007568621101254) (lf 68727732019293) (lf 8043591150937750011934))) (node (node (node (lf 113811198828687) (lf 9371864819434403758126) (lf 113811198828687) (lf 113811198828687)) (node (lf 8523341871) (lf 9126903816) (lf 8523341871) (lf 8523341871)) (lf 106390194915959185433296928) (lf 3424553)) (node (node (lf 837756402579759242) (lf 9372062984415078187066) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 99135164195684672269221896) (lf 8560181040999756775438) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7583948847) (lf 3244399)) (node (node (lf 12416524425) (lf 141296371073032) (lf 12416524425) (lf 12416524425)) (node (lf 6375989263) (lf 135253218738246) (lf 6375989263) (lf 6375989263)) (lf 1117028513516011702) (lf 8043618164838932889616)) (node (node (lf 65424633258023) (lf 1157554857747251238) (lf 65424633258023) (lf 65424633258023)) (lf 16711885001) (lf 69827243728959) (lf 9298239963929923944478))) (node (node (node (lf 936836693155233928) (lf 9372062977818008420398) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 401441) (lf 1107960283043086344) (lf 401441) (lf 401441)) (lf 1990891) (lf 3522881)) (node (node (lf 52231030431771) (lf 9298086866831360507980) (lf 52231030431771) (lf 52231030431771)) (node (lf 8560262142083443769480) (lf 134150754304026) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1153054011597390000) (lf 3424633)) (node (node (lf 129754989985965) (lf 91270269943820) (lf 129754989985965) (lf 129754989985965)) (lf 5436448841) (lf 136905775554793) (lf 9371873814539030609944)) (node (node (lf 12416639157) (lf 13153894433) (lf 12416639157) (lf 12416639157)) (lf 1126020867820175514) (lf 1056881) (lf 9297996775047603634216)))) (node (node (node (node (lf 109962438246537) (lf 9371765739143089799212) (lf 109962438246537) (lf 109962438246537)) (node (lf 137451705696443) (lf 13557309514) (lf 137451705696443) (lf 137451705696443)) (lf 14832738461) (lf 3178765)) (node (node (lf 14362787998) (lf 7896134305132256542774) (lf 14362787998) (lf 14362787998)) (node (lf 1613893) (lf 111055640870924) (lf 1613893) (lf 1613893)) (lf 136355079848104) (lf 3342667)) (node (node (lf 1319065) (lf 9372062995410194464846) (lf 1319065) (lf 1319065)) (node (lf 59928551710789) (lf 13153894450) (lf 59928551710789) (lf 59928551710789)) (lf 13724936103172250681428) (lf 954870333855924252)) (node (node (lf 7583703081) (lf 1157536164438687758) (lf 7583703081) (lf 7583703081)) (lf 14564368581) (lf 139105067229403) (lf 9371900838335818137628))) (node (node (node (lf 1171471) (lf 7600896323561772761134) (lf 1171471) (lf 1171471)) (node (lf 12685058205) (lf 17249026170) (lf 12685058205) (lf 12685058205)) (lf 14967038159) (lf 3473693)) (node (node (lf 6107160603) (lf 8855364999165921312826) (lf 6107160603) (lf 6107160603)) (node (lf 118211393167559) (lf 891790796242960398) (lf 118211393167559) (lf 118211393167559)) (lf 130307900154029) (lf 3260771)) (node (node (lf 1384489) (lf 9298276037806919712880) (lf 1384489) (lf 1384489)) (node (lf 1062970472298815690) (lf 108864805060676) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 69827109511223) (lf 1144052856904466556)) (node (node (lf 7718002739) (lf 1157559254988521498) (lf 7718002739) (lf 7718002739)) (lf 5973385289) (lf 114852675792889672121417788) (lf 9371783745845017919518))) (node (node (node (lf 927837191354310794) (lf 9298086850338686091310) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12819292335) (lf 78074452492296) (lf 12819292335) (lf 12819292335)) (lf 2105567) (lf 3195179)) (node (node (lf 1286173) (lf 8855365006862502707272) (lf 1286173) (lf 1286173)) (node (lf 128106595147973) (lf 129751902421006) (lf 128106595147973) (lf 128106595147973)) (lf 201218144714798) (lf 3375473)) (node (node (lf 3959808045) (lf 1157533965012746248) (lf 3959808045) (lf 3959808045)) (node (lf 113813078204559) (lf 129755928952906) (lf 113813078204559) (lf 113813078204559)) (lf 66528440393833) (lf 9371864802941729341456)) (node (node (lf 135802505322663) (lf 141300398063666) (lf 135802505322663) (lf 135802505322663)) (lf 67626206978123) (lf 8523800639) (lf 7379481348182792060968))) (node (node (node (lf 417819) (lf 9371846808334429126708) (lf 417819) (lf 417819)) (node (lf 1564849) (lf 111059801817096) (lf 1564849) (lf 1564849)) (lf 1908841) (lf 3227973)) (node (node (lf 10551960982613844549646) (lf 9298140910026889052236) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 181424653697099) (lf 9224434971037418749978) (lf 181424653697099) (lf 181424653697099)) (lf 7986913395) (lf 3187075)) (node (node (lf 385063) (lf 108862456250380) (lf 385063) (lf 385063)) (lf 5436416017) (lf 9445854496202495295672) (lf 9372062965723380514840)) (node (node (lf 12416622761) (lf 1157552660737228868) (lf 12416622761) (lf 12416622761)) (lf 6241869901) (lf 2105585) (lf 9371846801737359360040))))) (node (node (node (node (node (lf 22541666230281) (lf 8855401018067335692328) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622809) (lf 909835987185123398) (lf 16711622809) (lf 16711622809)) (lf 8389369933) (lf 3350935)) (node (node (lf 12080873624) (lf 8855419039062914973748) (lf 12080873624) (lf 12080873624)) (node (lf 2105533) (lf 135249057988616) (lf 2105533) (lf 2105533)) (lf 1621361844068098120) (lf 3227975)) (node (node (lf 122608365592731) (lf 9298276018015710412876) (lf 122608365592731) (lf 122608365592731)) (node (lf 129207314784459) (lf 1044926379994791974) (lf 129207314784459) (lf 129207314784459)) (lf 8255332403) (lf 3416479)) (node (node (lf 105015105872015) (lf 2105356) (lf 105015105872015) (lf 105015105872015)) (lf 14027448465) (lf 68727732068443) (lf 9371657643955939688476))) (node (node (node (lf 13624270987) (lf 8855364991469339918380) (lf 13624270987) (lf 13624270987)) (node (lf 4094124085) (lf 1157560357721391178) (lf 4094124085) (lf 4094124085)) (lf 6376087583) (lf 3244303)) (node (node (lf 1253513) (lf 9150666024534118629430) (lf 1253513) (lf 1253513)) (node (lf 178126521434181) (lf 135247849472012) (lf 178126521434181) (lf 178126521434181)) (lf 1941613) (lf 3318163)) (node (node (lf 1474728) (lf 9372062998708729348180) (lf 1474728) (lf 1474728)) (node (lf 100344827939109294114947140) (lf 1098987168514752562) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104933028021) (lf 927848737299611694)) (node (node (lf 11879686313) (lf 1157559254183215118) (lf 11879686313) (lf 11879686313)) (lf 1761367) (lf 9372081034554964132026) (lf 9298239962830412316700))) (node (node (node (lf 1216014783430656015) (lf 7600959373956556062766) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 9298010295745849426076) (lf 1157559260491448428) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 17114587295) (lf 3522847)) (node (node (lf 102814874558603) (lf 9150566947541339553850) (lf 102814874558603) (lf 102814874558603)) (node (lf 57729259987013) (lf 1098956382189010958) (lf 57729259987013) (lf 57729259987013)) (lf 1135039063399416012) (lf 3228009)) (node (node (lf 12416524455) (lf 141300398063649) (lf 12416524455) (lf 12416524455)) (node (lf 5436465227) (lf 135253084520516) (lf 5436465227) (lf 5436465227)) (lf 13798732086116386258998) (lf 7600842263873569800208)) (node (node (lf 1387172460931514421) (lf 909818394999078950) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 8120901657) (lf 139105067180253) (lf 8043735266125826129950))) (node (node (node (lf 26939175854089) (lf 9150548926545760272430) (lf 26939175854089) (lf 26939175854089)) (node (lf 17114325151) (lf 882780298319118344) (lf 17114325151) (lf 17114325151)) (lf 1777873) (lf 3391797)) (node (node (lf 10478164998020239958028) (lf 9150548940839411433544) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 114912455598217) (lf 91269800181786) (lf 114912455598217) (lf 114912455598217)) (lf 7584161873) (lf 3506545)) (node (node (lf 1417261) (lf 1157559253780561928) (lf 1417261) (lf 1417261)) (node (lf 999913480378728590) (lf 134155988795496) (lf 999913480378728590) (lf 999913480378728590)) (lf 66528306077785) (lf 9372080975723843518480)) (node (node (lf 3825655833) (lf 141302814277682) (lf 3825655833) (lf 3825655833)) (lf 138003542139035) (lf 9445881521099733975230) (lf 9297942731852075089960)))) (node (node (node (node (lf 1188989886728896521) (lf 9372026945722454507560) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8254906427) (lf 13288611910) (lf 8254906427) (lf 8254906427)) (lf 14832853197) (lf 3514795)) (node (node (lf 12282224793) (lf 9372080995515052818484) (lf 12282224793) (lf 12282224793)) (node (lf 1450145) (lf 1098956382188716044) (lf 1450145) (lf 1450145)) (lf 136905372803273) (lf 3457353)) (node (node (lf 1318945) (lf 9150548944137946316878) (lf 1318945) (lf 1318945)) (node (lf 129206509461643) (lf 111061815083046) (lf 129206509461643) (lf 129206509461643)) (lf 137455464251635) (lf 3359103)) (node (node (lf 104465417232526) (lf 141304022384652) (lf 104465417232526) (lf 104465417232526)) (lf 16174948553) (lf 69827243696187) (lf 9371729701549977747484))) (node (node (node (lf 42333143965709) (lf 7822230230848925761582) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107765) (lf 15839010924) (lf 8389107765) (lf 8389107765)) (lf 8523604047) (lf 3490065)) (node (node (lf 2080612379) (lf 8043681238323460374586) (lf 2080612379) (lf 2080612379)) (node (lf 116561655931074) (lf 15570108428) (lf 116561655931074) (lf 116561655931074)) (lf 68726792233005) (lf 3473761)) (node (node (lf 161631833489447) (lf 9372062999808240975958) (lf 161631833489447) (lf 161631833489447)) (node (lf 130305886871749) (lf 1062960569982206002) (lf 130305886871749) (lf 130305886871749)) (lf 1135043461982863540) (lf 1135017070347386952)) (node (node (lf 16174686377) (lf 1157532866709061658) (lf 16174686377) (lf 16174686377)) (lf 14967038151) (lf 68727732084845) (lf 8043537107742221467678))) (node (node (node (lf 96217938911371) (lf 8043699246124900122670) (lf 96217938911371) (lf 96217938911371)) (node (lf 8523341883) (lf 1126035157578367094) (lf 8523341883) (lf 8523341883)) (lf 778321) (lf 3260711)) (node (node (lf 120407194820747) (lf 9298239979323086733370) (lf 120407194820747) (lf 120407194820747)) (node (lf 57729796874309) (lf 107761669537806) (lf 57729796874309) (lf 57729796874309)) (lf 1135039063399170220) (lf 3244397)) (node (node (lf 128104447402121) (lf 141303619682337) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989323) (lf 127556637229126) (lf 6375989323) (lf 6375989323)) (lf 135805995245751) (lf 9371756716550672252944)) (node (node (lf 16443220149) (lf 11141128230) (lf 16443220149) (lf 16443220149)) (lf 14564384921) (lf 9445872510601273245884) (lf 9150566932148176764958))) (node (node (node (lf 82209907429036952849055752) (lf 9150666020136072118318) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 499769) (lf 1044909887320375304) (lf 499769) (lf 499769)) (lf 1712289) (lf 3440961)) (node (node (lf 14832607389) (lf 9372062992111659581512) (lf 14832607389) (lf 14832607389)) (node (lf 7969930299079227113608) (lf 111061009776666) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 111225898279994892218925104) (lf 3252619)) (node (node (lf 7315234829) (lf 1157562552315494408) (lf 7315234829) (lf 7315234829)) (node (lf 5436465225) (lf 137455329034356) (lf 5436465225) (lf 5436465225)) (lf 113643749955258445950812216) (lf 9371765728147973521432)) (node (node (lf 3825541145) (lf 141304022384690) (lf 3825541145) (lf 3825541145)) (lf 999920078253801626) (lf 1056895) (lf 9150404808059149271080)))) (node (node (node (node (lf 110512261243017) (lf 8855220876281263800364) (lf 110512261243017) (lf 110512261243017)) (node (lf 138001394393243) (lf 1157559257941311558) (lf 138001394393243) (lf 138001394393243)) (lf 16980353237) (lf 3211529)) (node (node (lf 12215107736) (lf 9150485880549023481910) (lf 12215107736) (lf 12215107736)) (node (lf 1614019) (lf 891803990382395404) (lf 1614019) (lf 1614019)) (lf 136355549880520) (lf 3195211)) (node (node (lf 270353) (lf 9150666037728258162766) (lf 270353) (lf 270353)) (node (lf 8634058124478159274122) (lf 135251071254566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727597867061) (lf 1135014318145765392)) (node (node (lf 3288702993) (lf 891801246435426318) (lf 3288702993) (lf 3288702993)) (lf 1531274456747122756) (lf 13946306040905085960250) (lf 9371783744745506291740))) (node (node (node (lf 1207006483456327693) (lf 7896026214343152943150) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12685107381) (lf 16510099574) (lf 12685107381) (lf 12685107381)) (lf 14967070927) (lf 3490073)) (node (node (lf 6107144219) (lf 9298077849736501100602) (lf 6107144219) (lf 6107144219)) (node (lf 179225630408775) (lf 16778215436) (lf 179225630408775) (lf 179225630408775)) (lf 1639378441399271468) (lf 3162467)) (node (node (lf 11678318759) (lf 9298276025712291807322) (lf 11678318759) (lf 11678318759)) (node (lf 8707854109071898132676) (lf 16509747250) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023543) (lf 1135020368882270286)) (node (node (lf 3959857203) (lf 17248239642) (lf 3959857203) (lf 3959857203)) (lf 5973401685) (lf 68727732019261) (lf 8043600158137004769310))) (node (node (node (lf 927828394321764490) (lf 8043708253324154880046) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8523341855) (lf 1098953083653816328) (lf 8523341855) (lf 8523341855)) (lf 1827037) (lf 3457321)) (node (node (lf 981886983952629915) (lf 9372080998813587701818) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 99135754527527676485861384) (lf 111060204470286) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8523472943) (lf 3285391)) (node (node (lf 15637881001) (lf 1157509775756574728) (lf 15637881001) (lf 15637881001)) (node (lf 114912858300615) (lf 137452242026566) (lf 114912858300615) (lf 114912858300615)) (lf 1144050661371592886) (lf 9297996761853464100880)) (node (node (lf 12416639143) (lf 1157559255793827878) (lf 12416639143) (lf 12416639143)) (lf 14564270233) (lf 8523833439) (lf 9372026940224896368670))) (node (node (node (lf 936845490254913678) (lf 9372080992216517935150) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 96718788214909369626001440) (lf 7453367386077380771848) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1925315) (lf 3547567)) (node (node (lf 10551960966121102983182) (lf 9371900864724097204300) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 8560262142083443753096) (lf 135250265948186) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1153054011328954544) (lf 3449251)) (node (node (lf 1433647) (lf 141298384551948) (lf 1433647) (lf 1433647)) (lf 7583965261) (lf 136905775554777) (lf 9371900836136794882072)) (node (node (lf 12416639145) (lf 13154656324) (lf 12416639145) (lf 12416639145)) (lf 1126021967331803290) (lf 2105599) (lf 9371783751342576058408)))) (node (node (node (node (lf 109962438312073) (lf 8043618180232095678508) (lf 109962438312073) (lf 109962438312073)) (node (lf 1126004373065261210) (lf 17248632906) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16980353181) (lf 3244301)) (node (node (lf 1253401) (lf 9150512902146787754038) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 409612) (lf 46734412161093) (lf 46734412161093)) (lf 1117024664621220008) (lf 3391821)) (node (node (lf 1319057) (lf 9372081009808703979598) (lf 1319057) (lf 1319057)) (node (lf 42336231399437) (lf 1044942872669356082) (lf 42336231399437) (lf 42336231399437)) (lf 13724918087124272185396) (lf 1135014318951071772)) (node (node (lf 7583703057) (lf 10805690382) (lf 7583703057) (lf 7583703057)) (lf 16443449557) (lf 138005018534075) (lf 8855419025868775440412))) (node (node (node (lf 25840603766799) (lf 8043618181331607306286) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091061) (lf 1157554862176436328) (lf 16980091061) (lf 16980091061)) (lf 17114587351) (lf 3490077)) (node (node (lf 50031738740763) (lf 9298086856935755857978) (lf 50031738740763) (lf 50031738740763)) (node (lf 113263121064130) (lf 909805195020877838) (lf 113263121064130) (lf 113263121064130)) (lf 139104396091597) (lf 3309923)) (node (node (lf 57727112241161) (lf 9372063014101892137072) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464516) (lf 111063828348996) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 66528440148023) (lf 9371648630159615164432)) (node (node (lf 11289920815357227335731) (lf 1157560354500165658) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 8120901717) (lf 114852675792886373586534460) (lf 8043681222930297585694))) (node (node (node (lf 1187857) (lf 9371873826633658515502) (lf 1187857) (lf 1187857)) (node (lf 12819292319) (lf 8559928836122088685576) (lf 12819292319) (lf 12819292319)) (lf 1826977) (lf 3244331)) (node (node (lf 33537051025421) (lf 9150512912042392404040) (lf 33537051025421) (lf 33537051025421)) (node (lf 110514274869385) (lf 134149948997646) (lf 110514274869385) (lf 110514274869385)) (lf 201219084238894) (lf 3408241)) (node (node (lf 163831125229612) (lf 1157536164036034568) (lf 163831125229612) (lf 163831125229612)) (node (lf 122609439662223) (lf 134153975529546) (lf 122609439662223) (lf 122609439662223)) (lf 66528440393817) (lf 9371873810140984098832)) (node (node (lf 16577454263) (lf 141300532297778) (lf 16577454263) (lf 16577454263)) (lf 67626341195851) (lf 115457138711704186634616894) (lf 7600842277067709333544))) (node (node (node (lf 12147990681) (lf 9371864822732938641460) (lf 12147990681) (lf 12147990681)) (node (lf 1564833) (lf 9002920909869565952008) (lf 1564833) (lf 1564833)) (lf 66528037642313) (lf 3293509)) (node (node (lf 10671579279) (lf 9371927886321861476428) (lf 10671579279) (lf 10671579279)) (node (lf 181425459003467) (lf 9076897047244492931098) (lf 181425459003467) (lf 181425459003467)) (lf 8255348851) (lf 3219847)) (node (node (lf 516143) (lf 141300532297740) (lf 516143) (lf 516143)) (lf 7583965201) (lf 2056315) (lf 9372080980121890029592)) (node (node (lf 12416622745) (lf 1157554859760517188) (lf 12416622745) (lf 12416622745)) (lf 8389369947) (lf 3187075) (lf 9371864816135868874792))))))
set_option maxRecDepth 524288 in
private def p21028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30343f8848103e207142fc88ad0bda11b423188a30a2a0efc20185730de61824350839b18730a741a04c0d981a07145184c3785560d02606c1c508da118c1a085f70bf222b460685fb115617b414e82ab114614541df8403186e11f42b986f30c121a841cd4c378bf217dc45682ab114617ec45585150bfa22a4255881d024214d42718a40986b03c4619c029000530be0378c2b8c56182c31980a2981b17dc2fe88a90bf222b4255881d0bf622ac0f881ed0fe2048443c48a5824212623c8cb9d0d0509ce1a0889a838b071460684a70bee17ec45585fd115217e445685ed08d2118c263827308a2114c1df83c3078e228c44c876f05560e9428880810f2208d42df8705014e18242dc86df0ea2183e0cf84ee84e717f42fc8c0d098e129c2fb85fb115622b42f6846908c6117413985110a2a145c4518879074a020c042832f0ede1e4408a840b046a183c30486390e0a038c2de80ad07de2294449c3e3143d183e2fb85fb115607cc08a8631014109ce0e284a70bee17ec45585fd115217e445685ed08da0a4c148860f0f22102c11a88930b7e09cc0f881f30e0a1fc43b786090dbe13bc1bd837f11321d4400b807a8c1f17f40e284a70bee17ec45588a90bda30ac2b986f30dea1bec304860b0c1e1c143708637185e1dbc08a80a5000a16e43a88c31833e0dfc2774c2f8bf217dc45685ed010201fc4518879080630b611785be985707cc0f6876f00fe21e2449c235081615cc2df86f30e0f1c1c382467f970a058a2dcc46d05260a4403d420b8d4e19fa0e2c1c50bee17f445485fb115611fc44c84810fe2303425385f9115a17b426484c7024221e428b822f04160a7415588a3077e100c2df87090c161a8c1cd420b8bee17ec45585fd115211fc44c84810fe211f4236846908c60e9417b8017011507162fb8c0d094e1ca4615847b0bee17ec45585fd115211fc44c84810fe211b423e846905ee005c3b783c703e600543a8819f022e001428885f9115a17b42318293050e30b42918879045e029431886330c12182c33387050cde07142df85b904ee102c1ff820b0f22229444980cb01e130b62fb85fb11560f1c0f981170a2217e445688a30806029431886090d420e62615c5fd0bf2303426384c90bee22a42fd88ab08fe226424087f1184f0aac0908534981b129c2fb85fb115617e445685ed181a21e40948517045e07b425e81c7113619a4203860b0e1216fa606cc270942128c2fb85fb115617f445485f9115a11b41438281043a224c6118515114630ac60684cf02421fc424c8481185130ae2fb8281050e087444985fb115617f44548899092e11fc614c9e704262912613c4750825309605c858b1381308e526821313d530861528c1f88e619e437e86b698370d2c50d4bc9804a036a5d4c21d01b51c3e18f8ba88c93003c32486158dfa1852329c65317920ae2210c0250005104e2fd85f903a214ba064c413019203c2200c4010842306a2b8c5f30772108422a4251877217cc0f482510a7e09dc2b8870f0cdd307614c82c2981f0e246074c1b872e039a60cc28108ba0432063c0c70005305e22a85df03861aa260ac667038d304e285847a982306840ba4c0f85560bba4bcc97912f60a52606c2ab082a0ce227cc5fd09f1302e206840f056130263368276970711cc5c18160980f138c26e4c05852e0aba601c5090aa5300614c800297ff184435a470f8c161bd21cbc4550c721c1c355424987f610841cb41b3849206ca358c11b083a03c21cbc3b708aa089e1cb86ab0e0e1a820f2c60f0d6211520e1c7110e1d06ce11381e5036609dc0e186670e0e19b25fec3d50af52fee1df839a97f312842664bf7892a15f25fac4a109952fce07381c70c761bdc3344bf18a1a11ea5f7c2ab05ed2fb6250847a97d7096410d4be983922f9e0a38126977311cc5dc812c97cb0124313868697c71934313c6ef0c4d2f86383863897bf09dc37186e50ce12f7637787008d4b115435287110d512f6e32d86cd8dfa1b325ecc1d102512f5e2fe85f90bee247c269891897ab17e440c885297a711b4149829100ed1a2e353868a97a30e9c04e4bcf82ee05925e0c17b02c9198e2fe85fb1781181e3038662979b198c15286070d012e9e1808ba702c92e8e5d182b69797181c3294bc98c0e1a32312c6ff0c492f1e2fe85fb092e1264162813d056e04b45e2c68b0d4e19425e1c2c5058e0ab450148a78bfa17ec2418485114d2f06241848512552e665cc84728d331bbc34c4bb78bfa17e45db4b7596ea27925dfc2dd092d2ef60be8160977711cc5dcc64b0dfe1ae25dbc32f098d2ed60c1813097670d2c50c4bb180fa26ca5d7c6fd0c39181630282fe97032e0434c4bad8a8221d25d5c53f12392e6635f8ba5060120662fe85f9173220625c8c6bb17212ea617f8b9f973e0a925d3c661174b1a9c34d46058d3611cc30286be972b05f45ca8b7897472e3434b4ba185fe0aa45cfc695173b1bf433c4b9b827a04b25ccc5fd0bf212b42578870972f14144f04819903212a440b4b958cba1804325812c97270c741544b9189fa11ca5c7c6b9171b1bfc3424b8b88e62e0c0b2465f8dde197a301c60317131aec2394b8796f22e162398b838cbe2e0637786ba96ff19745bec6ff0c952dee51a850113c92de60be816496ef05f40984b7580fa26da5b9c17d13a1) (ReplayFast.packedGroup 6 0xa40784051872a17ec2fb846d05260a4414b82af04e2014408a81170efa1d94009807a80a317ec2fb8271052e0e541578051089a114c1db83c1125e1df421380ad0bee17ec2fe893f0bda11b423482930522029c049809100f60bd40cc87d90eca11f41298402884f17dc13885fb00a20edc49783c10efa114c2268297072a0abc0a7832f08c61174149828701e21eac1f785fb0bee24e42fb85fb0bfa24fc2f6846d08d20a4c14880a70126024403d82f503321f643b2847d04a602cc201c19f09de03e41b8c6dd044f1c4432140518bf617dc13885fd127e053c197829d052e100c2f6846d08ba089c028837108a901460a78297053a0cbc138846305260a1c227805101e2184a028c5fb0bee11b422e80511272109c3ec84310c3b0d8448e4427819e000a028c5fb0bee11b422e8423084e24743ec836300a2000a309c5fb0bee118c22e861307de24e2309c3950bf617dc2f68249084e24bc3ec809101110dc61b8837f123a1d941b1804d0005089e2018226868b115435486130c8603e2138c395029e0cbc14e8319080617ec2fc85ed0a2a0efc1cd86a10d46182430586ab0e1216fc138823504660d141a4c1d10a690d162f68a17144a26341a282fd0d2a17fc30e803a868b0d141a48454829f0e540a7888d852e0ac235bc6b708e5053e43c85f90bfa133c0da85fb0bee11b422e84c709460d840a785150a36247444688a5117227c41a589f2914b17f42fd88a4829f11b422e83610bee11a450b8a01144a0a7c1a588e105da0bbc0a789d702fa2f1a45cc5fb0bee11b4234829d053e0bb447743998e12182c35183988ddb1bfc37648ab852604ec04b804f115522b61498c1d01320144455c0c3183122a62fd85f908f214b244dc5fb0bee226a451c5fb0bee0a3414081e30a12226e1d985509133029c04d4879836a21e4347877314611cd614b87348f3709cc169879a8fff17f42fd84968ee717f42fc85f70ee61ffc4a0487f890a203a43cc1d10e512156501831d144d1ff624087fc904b17ec2fc808100fe14d240ec5f90bee17ec4a185fd128211b423482f711e211fc00489648fff12b441647738bfa17dc3b9479b8592284a24fc5fd0bf6127c2fb893f0ef6203c4768485001a25923b9c4a9095e20aa3aec5fd0bf611b423482ef092d1cd61d182b0829f17f42fd814f09311a165c784728cb3044c5f941b58bf617dc48485fd120a06d423f848111b61ffc325875d0cb2045c342812110fe17ec2fb890903da17e4485822f0bfa241424087ff08fe236c37c8735038e199c30486310f36001400b87730fe30f1c052479b88fa11b423482f705620e8c2718a468d0b19642fb85fd120a1be42fc890b104a12ac5ec8a468cb317dc2fd89090bfa24140da847f11b612043ff864b0eba1be42fc890b0a2e145443f88f70242209432c80850f35192e23682930522005403d41b58df217ec2fb89090bf2242c2fe8905036a21fc34287f10242192c412879b0956291c042851511ed1fc637c8291050e05d409246858bee06d40e8887e8c9717dc0da887f0fe21be42fc890b0bfa24142368293052204840ac882500f619643ae42518bfa17ec0a58498836b17ec2fc81c10fe217f4146828104a214bc27d85090932125c0a581e3033211cc16281c10bf217ec29a83950d6e17fc33c82a1036a0e8c4ee425184a22dec239460183aa0662128c6b90c021a1432586b70bfe19e42fd85f7121217e44858517129e08bc3f885fd120a11b414982910932125c09e815902960b1403d89d70eba04b4097819f054a094450082b905ba285a3f8c2870df20a442fb85fd120a17e44858a3f095605d4412475188e62e0417e46f98bf617dc48485fd120a17e41438281099e1be426384a1024212643ff821d090230a445c46f98bf217f42fb87350bf62424485846d05260a4443f87290a2e263426381270942128c52686f90ea2052403d89670eba1dbe0308421134d1d462fb82910502062c4eb817d10a91ca62fe85fb0bf214bc23a84c68df315fc2fb85f91216118c22e8287050208841f988b90b1623fa347c291050e05d232cc4ab005a262a139c95d12b60b1c4b241c58dca1a3a0ccc5f70bfa22a4606889906f617ec455847f0bf222b40e2881d095617b40cc84ef0dc2182c31982730ede07cc08a83c3014107162fb85fd115217ec4558c0d113211fc0e285f9115a1be428b88790cb2226c2548a3f0d2717f42fd8121093d19663a885f70bf622ac2fc88ad0df2145c43c82730ede07cc2fe88a9181a226423f83c306f60714236846306820a7409082d70fe21a4c0ce81430c22196237cc5f70bf622ac139876f03e61ca42fe88a9181a226423f83c306f607142fc88ad0bda11b42318a470ae612a437c889b0c1a1a3c3a88c3905ad1d462fb82730ede303444c8005001216e43a8427384e617dc2fe88a90bf622ac606889908fe0f0c2fc88ad0bda228c0418879045e07b42b986f30c123052451c2730bee17ec45585f9115a145c04188788e5317f42fd8c0d092e17dc2fe88a90bf622ac606889908fe07142fc88ad08da118c51f84a911360d041d182738bee303439482af0bee228c231846d038a17dc2fc88ad0bfa22a4606889904e612a414f89fe981b07142fb85fd115217e44568c0d113612a45184c0d838a11b42318c370bee17f445485fb1156)) (q (ReplayFast.packedGroup 6 0x9dc07e803d00ee1d8c03385fd0bee09b403180fd01221f5a033c5f70bfa17ec49f837d078623b41dc892d089a18c4349877b03da19b432285f9128208d408985ed0122024c3eb819904a609dc07e819b00ce203c00b895487c31aac32285f90bee17f44a0840b022617ec49f85ed08da0a4c148853f0332023c3eb842d08aa03dc01e806500ee1d8a1bec5f70bf617f449f81ed0bf2250428b85ed0de615cc31886930ef61aac32c847d0bee17ec2fe893f03da17e44a08517038208d4205811301ba17b4236846308ba0a4c14880a700f61d8c01781b50d3e23b41be8455038e19a4305863b0e12038c2dd80ad07c215c234fc46d08d20bdc155808c8cb317dc2fd85fd127e07b42fc89410a2e08d420586588d2707b408983c7014119be05888d08caf26e42ae89be8c8718d437286568c3b17ec2fb8c028c1f09dc051866f0c1b1bdc31945b98cde09da2b8c57f07e224d22b6c58b126915ae08a8c2e88a72494042888a886317e42fb85fd128217ec49f85150a2e2494041888a872f0e5c07244298bfa17dc236846305260a4414383390612009c0148305126a01dc0788c1912361d8c3d487d7008202cc4c844278d6618da0cac19509dd0db613a814f058e0c9e0be89d2829f05f44e240cb8bfa17ec236846901960bbc24b814e84eb05f44e1414f88c6032c0a784690bee014423682ef03660e94471426f804e000a065c5fb0bee11b4234829701960bd4156832f04de23bc516827512ba17ec2fb846d08ba0c9c30e4275859a2842137c29708da11a406582f5055a0cbc22e8361029e032c236846905ea0a5c157829105260ab403d8275065e17f42fd85f90bee0a34137815b05f60db447684d5109a04cc214834b142e145c2ae887d084e2862214c5fd0bf617e42fb8a250a2e157443e8a27084f0484229855286db17f42fb847f0ec60c9c2fe85f7142e257428b80091116020c3bd4327859a0d2c4af42fb94260d2c51042758bfa17dc470891b0ebe11fc4b28a410012145c3ba8083110509be236846905ea17dc2278a1312ca28841a588e1100a002c3af40cb8bfa17ec24b80510bfa17ec2fc85f708da11a4231845d0196249c60781b5098e1284251836107da247449c82fb143d032e23e80510bfa17dc2f6846d08d20a4c14880cb04ea1be4607807b124a24843b0811706fe067c27786df0dc21b8c304860b0c1a1c1431986f50ce20c9c442826f084e0db40f981e90eee024c0cc436d8bee17b4050836c884f17dc2f683c70ad60db63bb807f0122024c3ce87c9033208d4129827684df17dc2f68327110a109c2df826f046a15cc3ce83c706d9109e2fb85ed08a2102c2b9879d03e60db603f8776864f145c0f6827308a215ca13ac47d053a053c2fe85fb0bf211b4231845d05260a4418c84cf098e1284251836109320fb41b683270c121b7c03d812104a209d428b8a17144a275c0be834b178d09d62fe85f70bda1d3c307888a84e307842a9422f846a039a065c05104e211f414e85fd0bf617e4236846908c6117414982910196303c0da84cf098e101c25084a306c212641f6836d064e182435586df00f60ee42fe85f70bda08bc2148455022e09d42778762845f24543af8117045d0c9e1b684070bee17b434f870504e6109c19382fb0242220a1b6c5fd0bee0ddc1b6891a884f17dc090888881970a5c2fe85f90bee17b4236846308ba0a4c148892505620cbc03d8761022e0dfc0cf84ef0dbe1b8c304860d0c721abc117892307da0fbc25085a3015a032c3ce840b046a038a138c47d0bfa17ec2fc85f70bda11a423a8499098e132460785b9124a1d841bf819f09de1b8430586f5084e09c449044278bee17b4234845d076a14dc2a78121033222140f485170ad909ce28b8c2c84e317dc2f683b90242221428b81ed0ae508be1ff8570829f01442fe85fb0bf217dc2f6846d08d2118c22e8293052221e40a7829707460cbc1578925124e14b403d82f50a12142c3b0847d076a0fb408b837f033e13bc49089230dc60ffc30686af0ae1053e2fd85f708da11a4177875d0366053c47741b38f3609cc4f882cd13f9053e3ae846908da0bbc28885fd0bee17b4148828d050e0a04476814f02b60744209887d0a1616e40f6822f038e08743ad86671166045c0cf8609036619b40cc82770266092c426414f88d211b4177875d0c8501462fd85f908da11a41ca814f00a209c428a843105de109c29a875d0c260484321c44f1459109e234846d05de259c5008a17059217dc39885fd0bf2000c213864309920484349844f1481190e2fb828705021a8a218c2710a2a01440a783950bfa17e42fb846d08d20a1c140864305da10c45208a01142e113c16387310006109c09084c90d47128410e8c231165109e2368463050e023421386b0886311b423188a9014e10c2321c5fd0bf6056424c46138bfa17ec2fc852d08a711d4264444f8bfa17dc227847f10fd113e2fe85f70ffa23b2138c05104e2053c2fb85fb0e760e54236846308630ce42318293050e30d404443b78c661bdc35642718bf617dc39d8051029e11b423182710f56000c05383b6884f00a419c44038c1a18b21dbc3390bf617dc234846d05de23bc01483b7135e26c41648956876f02b42fd85f705260c240138939183202cc3ec42718bf617dc39d846d08c60a4c14380030672) (ReplayFast.packedGroup 6 0x17e443c873d004617ec2f6846908c611743ae829d074624a4309852d0a1614241da893114620c2449d894b09ca0922184c3ed0612000a139c8790bf217dc39e846d08c60d241d18341067212f400185f90bee0a4c231845d050e0a0401383090052086c08680f111ae169c13987ac869317ec2fc8348877f0e8c04440658bfa17e403281b487370a6416f82ac86fb11b423183390682128c07e405180a23002185c40b046a16fc071870b04db1acc31f41e98a1211ea05fc1e90f4a1e5c05f878683d307a43de80b3119503de1368215042227ba028c0f7004e0142034c5f90bee01a2151c46308ba0fba14fc6110c8d09ce2fb81e904db270410989ac84d7009c14c846d08c60a4c148833d036a03243b9807b009a288c4c582bf063e0b7c4ff40fd8bfa17e426440f788c60a1c14980f701e217f42fc846d05220a0403b80fd00560324182830b031e09b4264826a84db118c143829301e2008c2fc85f704da1eb4255878a84db0a4c236829100ee008c2fc85f704da12ac3b38877123e00b4021897284db008c2fb882909aa206a135c2910502063c236829300ee17dc4c589a503021d2c3c7802d103503262fe85f9036a133c3b980c8849b2f7c277422f804617ec2fb88d509021fda0f4c0b901621f4a07ec0f7053217f42fc846d08d20a441438281005605d42518bb7098e0c140c780fd04a20afc09b814905ed03f6143829101ee0a0410d85f702ea00ac25185fd0bf2131c18485a7060a063c231829301e203f418c8bb702ce0a642fd81d10a6a0e5415f82c503d103f62fb80fd0f1d07a613a82a30cf217fc32d817d13b626ac0e3c21502c503f62fc85f710ee21b4612884481ef00a402840c98bee0a44143898b02ea032439f80330e89032601780310f15019e4e98a4303aa279a028c5fb0bf211b4231887906720e8c1a440238bfa17dc236846305260a44143873900461ea407880670192209443c805100060094214807701970b7c00d4051850e118c14985f70bfa008c3d480c910f203c42fc89410e7211b4001804b005210a419e83a300a22492064c28708c60a4c2fb85fd00461ea406580f10bf2250439c8003018e012c06488d1148e24d42c58a4d00d312842d340678196019c07b898c80cf01a42fb85fd0bf21ce42fd81d10a6a0e8c03340f78bee17f42368291052601ec3b180cb12ce01844d385f70bfa0a4c231828700461ea407880250e72000a034c5f70bfa11b4148829300f61d8c0658463050e008c3d480f10e7221e403440cb8bee17f401187a90bf225042fd893f0a2a145c229406992ce1dbc4c64065899e1dcc4c54063894e032a011c0630c121c1431c85f90bee17f44a08235081617b403284a70b7a008c26384a30afe17e42fb85fd128208d4205811308c61174143828101c6087405688d107e615b2011c5fd0bee17e44a085fb127e08d403186090e0a102c2f68065094e16fc28a892500461ce415580678852000a032c02300c6182435085f90bee17f44a0840b0bf624fc236846300ca0d0414e82ab124a14545fd40658bee17f42fc894100c618240da86390816044c1488287045e00cc0ba882a8047018c30487050d4217e42fb85fd128208d420587390bf624fc2f6846d08c623b41e18023124a14542df84a7055e0d040da829f0735012e253846d08c60a44143802902ea0cf43b981b48047019403186090cce18e42fc85f70bfa250411a840b02261ce42fd893f08da0a4c1488287050208bc07180ad00ce222c011876300ee000c025821b0cde1f5a011c5fd0bee017c01680231055019e28b81ed038d008e09080830045019603186090c7217e42fb85fd1282102c08985fb127e11b4149829100f61d8c033892500d2145c445822f005a20ac09080650106127a032c5f70bfa11b4148829300f61d8c2fc89410816044c03186090c7208bc01781b500ce2494234806517dd01a62fe85f700c6182403389250e0a18e42fc8941046a102c2f685bf094e17dc2fe846d05220a4c03d87630bf22504205811308c608bc01781b506820e8c51a40678bee17f42368291052601ec3b187050d4218e42fc8941046a102c08985fb127e17b42318515077e16fc253822f073600bc14e8341036901962fb85fd08da0a44149807b0ec6018c30486390bf2250411a840b0226019415581b5005e03940568b7480cb17dc2fe846d05220a4c03d876300c6182438286390bf2250411a840b0bf624fc2f6846309320194016802f105606d409083411116129c13940658226039a031c5f70bfa044c2fd893f0c62018c3bd83c703e60282031c5f70bfa11b4149829100c61d8c053807a80c717dc2fd85fd127e09b449683b90d5619142fc89410816044c2f6806304d607a40cc808f014e1f5c216845501fa01a4032895480c71bcc2fb85fd00c6222c2fd893f04da24b41dc80670d5619b432285f9128208d420581130bda0a1c14082770862029c2b7853f0332023c3eb842d049a1154468821b015a0f8407b806912a9019e2fe85f700cd09b62fb85fd00c6222c33685f9128208d408985fb127e17b423682930522024404987d7033207a41298277014e01ec3b180678336065c40781211055018e33686450c6217e42fb85fd128208d408985fb127e17b42368293052207b4349877b06fa11341dc892d0122024c3eb819904a6))) (q (q (ReplayFast.packedGroup 6 0x14ac48a8585122516fe18c86048ae70d2c50a457186320bfa2b6c3490bee2f5c2c289148a5717e42fb88bb1182160c45f44ef8bf206d445b8583116913ae18e89ae893f17dc009886d0b162112229c46308ba0fb221fc81709a22052218c5f7086220a2216c42d05f910c62fe882709a62052216c69b0d4e1984200c18102c10f860c08164876f0b1c152437d89a623ca1a4c4d709aa008a1a0c8fd11f612ac411430988e62e3c15b42f3836a17f42fc88f309a2208425588f485e3211c47084d311b9029608981ef01490b0e0d480768563137417e8ba50db10a8e21c85ea852710fc1da427390722eb4433426b85e2119c17942498a56105c2e5419d8bf20804293857881cf06a40ba40cf846a16f2066c3cb087a0e0c2384091898a0ac2032c117005e10240734041822608c401680e6807f07cc1e38455076e0282009c46308da00fc03283390026009c020406d8a1a168a032c0130bf217dc39e829308c60a44143890b00da05d4416806500661eb421080f080db008c2fb85f912160ddc04885fb128617f41488281094e131c251806d0ece033400a8159029223c40c5847f064e21da066c03f0bf217dc2fd8943004617f4409849909020672036c091000a004c01e85f90bee17ec4a180230bda045c0cf806d0c5e18b435986e50dce18d4618847f09020df44784091807e17e42fb85fb1286008c2fe829308da11a4148828700f61d9c048890b019e05d406682f7098e23c4251847f033b28844fe831f1311033e2fb85f9121620b40188064819b11f42fb85f90122242c2368291052601ec3b38117007e004c01e80230bfa17b414084a71862131c373825109461acc0c5862f10ee09cc13a831f02fa2722048c46d05220a4c03d803f002617e42fb873d08d2118c14083390682009c048835d00b2062c15f825105ed024625380230bee17e42368291052601ec3b3837f033e045c01f8013007a17ec4a185ed08d20a0417788f108fe06cc61882510dce062c35988770c5e09d40a782c900d900fe2fb85f908c6004c0208025050e0a4c07887ad08da0a442fd85fd007e009c048807b0ece008c089803d0bda11f406784a718621b9c359862f04e600b4416802f121607c423480cd0932303c090808c819f11b42318291050e05d419e80c8819b1ffc01f409185d6125a025c653025d00fe01f80418bf217dc39e8002807f0104009803d0bf217dc2fd894300460a4c236846908c60a1c01280f10f5a044c01f847f090223c440982f5002a00140ce80170ece1dfc1bf81f3078e30ac0364041802617e42fb873d0526118c14882870502000c012802701e2086c46b80f7008205d41354041854601a201fc9e7002617e42fb82870502009410d89b90422235a009c5f90bee17ec4a18023052611b4148801300f21d9c1a4803f11e21ffc23f8040807f26842fe803f0bf610b424c82dd058a012c04f85f90bee0d2423682910526004c03c876700c204f412485f90bee17ec4a1897b131a004430d866b0d020a9415383190a320194090888e807f00fc2fc85f7069211b41488293002601e43b385fb1286008c146815b10261204020c9a300c2262201fc04b0bf217dc39e80030692008c23682910526004c03c876706fe045c21682490bf6250c2f6845d0502094402082bd12620ee401f810d0186033404780cf0f5a235c2ab893b04520c240308400807f09442fc85f7069211b41488293002601e43b382490bf6250c01187db013a07841848061007e21dc099881309022622020c251085a012c2fb85f908da0a44149801300f21d9c12485fb12861cf448f82c301220ecc3ed80410613269c4d1855d1351012e2fc85f70e7a000c1a4846d05220a4c00980790ece10b43bf8009000e23c4409804b0296207421882bd061204cc45583e0886311b4148829300f222b41f0c089010e0aac09080c8809717dc2fc846d05220a4c00980790ece045c2fd8943078e07cc05086330dee18ac31b86b30dce0d240038813001223c4011837f033e10b42f6828d0502056c23e82dd09de012c139819110ee060c4bb43498026258a0f8c2dd0ffd004e2fc85f70bf6250c011800508a606741a480150026204c3bf848103e2127c08a83c70c8602921a4c2490bf217dc2fd894300460a4414084310902204c0a483e113ae0d244d343e18bee17e422985fb1286008c21884811026005c3bf81490ece045c1f0819d000a0a4414085690ace029431986f70c5601b40c8818110ed012e2fc85f70e7a11b423184a700960d043d6802f12150df6409801706fa1dfa24fc1f1028510c6216845305c610c40a480a7003110c64d185f90bee0a44140843088a717e42fb85fb1286008c148828111e211fc3ff89a317a600740a4843193a60d260c18348885b0a44140846d08ba0da40c7830888530d2c4cc404b8526118c14380f10096000a1f0c5f90bee008c149846d05220dfc03b876686fb07cc3f8419d804617e42fb819d033e204c00a87668693064443b43098bf217dc48f802309aa21da139c19f06fe01aa051c11501450926139887906fa0d24139805110f217e42fb873d004617ec2f6846908c6117414e83a31252184c29682af0a1614241758309076a24ec4988a31129628b42758248869301442fc85f70e7a11b4234834905ea23c40d983a3055d0d2613980510bee) (ReplayFast.packedGroup 6 0x1ace18c888d0746000c0128a8f0d662a323edc0dd00751f660b780388faf0564171849a8e7b05bc39e45a58b4a1a722d3c2fd095a137226cc31d0c161afc5c486930566138c3558489058a0f0c15f85a70686176c26c47c98686135c3d6cc1d074e151a3d5c1610db7181c36d47618ec21dda3d4c20915762c341a58301160a0f6c108864515cd1e9611f85ce8f3b07ec2bc4691869a16b634882b68a3b16b428e479b874e0ae2353c2c50d4d1e5e36686b68f1f0b74156478b961205ec5674787858a0afa3bfc34b0ea11bfe09e86ab89c6122a150c2c5054117461a182c50dfd136e271860b08e62e243178ba50cbe1b0c26d82ff02ca12c42e883db041216b418d45a78c162e2435f862f0cbe1b0c0a045a58c0e0582203c2df18090c8616c82be8637169c23a85a485ab2e2432f8bbc838b06045c1414189c60714125816902da0c840a0424b82fe177426d41c589c6058c0b084b3096a092c0bc84070456050618d86750d5615940e284870912050416a44d585fa135425a477d96fe05823bdc2dd05811dde18e87508eeb0f342bc4773814e007a3b7c13f17711d9e162839518091d9632f81608ec70b3415c4761868619b615f82c50cd91d6e0b3875b0ebf04f4092475d83a604f409c475b863212b415682c509151ace18c888d055a0e5416286b28a3f157428f474f842e1d3a0e5c1cb17cd1d3e10c82948e970f640454745839a04a22ccc59908f51cfe0a281368e7b018401c46a78d4e0afa39dc1d302751ce61a18c1c8e63188433047118486173a2e1c50b0b8616a237fcb9f05f91bf60bb81368ddf0a5c00146eb852e304a374c55d0c161bb42a244ed89da05a425a46d78b5a138425846cf82de0c8c25b46b38aba147425484868d4f0d0c17e469185fa19de1628319055904561a682ba807f045401f430b82260c2a052c3c10149024614b8090819f17c406741958bea0652031c063002517be2fd8bf681cb044c07240e38226038a2efc5ef0bbd15be2f9856e80df045c037406b822e01aa050c115014116ee2f885ba8b7b17c42de46418cee1902335c6b30d21199633586648c431a9c31046198d4e1862362c6d70dd51b0e37786ce8c3f1bbc30f46bf8dfe1b1230bc6ff0c2d1ad637e86e88d5f1bf436144738d7e11ca22ac6b508a91aae35784548d531aac22a46738d52115213bc67304ed19c6338827681f3044407c40fb822203ea316c4a50c590a8e2fb82a2849317e412447098bf62ff2161c11f05851c162fa8c308e030a5c60546f986922f5a03dc11f00f501d608f807480e7047c0394079823e01e2156c297055901de08f807681e3046c078431385360c4a27bc5fd09ed13d62fe84f489e717f427942c185320b0215fc299057d0c4614d8310862f0a6c18b431585360c5237bc4a3176d173e2fc85ce8afb17ec2be45eb8bee17aa2bdc5fb0af515e62fd8578821b046408645e98bee17a22f3c5f70bcd17362fc85cc8b9717e42e546b184821ac232ac6f70ca919d613b845517fe19d2318c2770cee19d21b5c0250c610d961b28b710a0e2cda1b2c5050a062ce20c9c36b08b60d920c6c18d04fa064a336c31d054906660cc834904e506660cc85fb0bee19b237ac5fb0bee008c48e847f11c1198e331834b13391bce3c882b88de3141c4f246e58f220a922ffc0970a9e0262036c5f90bee01b2295c52b0b1e17fa371c0230bfa17e437145ff8bf217dc2ff46e3917a161448c456d8b1e15b2370ca191426286c31c86df8ba6008a322c0ff179118b62fc85f707d614342d046298d4e18a2227c62d089d150607b86530c8d06662fd85f70a822eac0cc45418a76150444f463f8bfa17dc322463989c62852242c55d0a89120e2fe86390906121424088dc890717f42fd89170906237a316c63f0c591b7609f812e8db3145443246d58dae1bc231fc5410c7d1b4e2fe85fb0fbe216c24088588cdb19b448846598bf6196231cc5fd0bf618e2360c21b07d6168235ec13d1771199e5c28bc08cb3196433387e508fe1f72356c5fd0bf22164255885c8c5b17ec31686ac8d770aec35ccb8d0cb9198e1a88353141118de18e86048c5b17ec31b86630c591ab631b88e709021fea351c893136d1a862fd85f7004624e4240880c8d3f17f42fc802312661614462469b8576137434986868b2b13fc2d784730b2a2f7435d42f18bfa17dc17846938dde1b52340c5030ba6180a33dcb7d0cf50aa660f82a88cf30f8c18046038b2e180c38046598bfa17ec32c466f923a216c26989168cdb227429e890e8c6f17f431b46698d160aea31bc8070cc62392227c5fb0bee008c2278637090623ba333c4810906212a32dc5f90bee1fa43f385830fc1196643787e3090a2122329c3490bfa17dc45e84d31181191e2fe85f7107a191642284d11081190e35e84728c7f17f42fd863f114e225424088968c7f17f42fd87ed0fde11fc3f5463b8bf217dc42f885d0b0a160c5d346399002200c23f87f88c6f17ec2fb844f102118d62e984de84e717ec2fb82728c6717f42fd885b10b211fc423427384e618cc29e853b106d18ce2fb85fb04e6066429f88688c6303fc02e462f8dfe1b4a033c28d0502078c03381988c5b11fc404462b93a207544f2461b977604c2308c6c108e5182e35c84728c13140c28389ec8b1f16442c580128b13163c2c480128bff)) (q (ReplayFast.packedGroup 6 0x45c25e8125094228a414b846905ea0aac00a80d30c260164512802509fe26cc5c482151035045e13a81b300c61284514847514422824236845d06c217f42fd85f90bee11a42678167055a0b1417a8117026e27240be86d302c2204432e8b8d16fa0ae409883a70a7e154451341178bfa17e4267813d0242052439489c9144a05f427f8bb881a728a4504899d0cc6060406940c787b6082418d406383660a5c031835106920d2c4cc800304ea118c22e8287050200944d8881718360fcc11083e3042a20fa031c46d08d2117413a836100c60bc417a80c702fa1cec4e840c7836611b4234845d04ea0d8403182f105ea001414b85fd0bf617e42fb85ed10be216442e885b032a1b4c2748015002e1d1c3b6811703e60f1c40b80d3018e20f4115824f0c1d031e14b8287050208241108165018e19843c68ba5131e00bc17e40d38bf221742fb885f050e0a042c28583107a215c11080d300050656236845d04ea0d840ca406384ea11b422e8361058a20841a580630c66065631d88171489018e410834b03660a74236845d04ea0d8437c8483064e04dc03180230dd6208a031c4a70bf617dc1bd84d3032a247437383c30cd60b5c00280629047291414382811045120e236845d04ea0d8437c882106960b140d98483059a1bd426986eb104e20a62c085831731209e4b7817d0292276a412c3190ea11bae2fd85fd122e0a5c2fc846908ba128426486eb08f6143409083b51102243428b853b1495208616281b3052e11b422e827506c217f42fd8a13104218cc37a84d3122e209425086eb08f6285c286855d1431209614382811436208e10e86e2904317f42fc8349102211fc0118871102e286c40ec5810b0a2e2a40dc65f02c9205e2fe85f90942131c264831902ce204e40d816090230d242fe85fb0bee21bc2688874836711b422e827506c211a417682f1036619665108a09058e27ca0d9c5fd0bf2204418c8817069606cc4fe8659148a128426341b388d211b4176845d04ea0d8417881b30906204c319481788d211b4176845d04ea0d8417889f1063e1fb2408c46908da0bb422e827506c20bc440888150942205a40dc5f90bee198432f8ba517120bfc27d83db0b41205e23682750bfa17e42318339098d205650d8a05058e2912408c46d08ba09d41b085fd08c6204432c88150c760ce40da84d110a12056234846d05da117413a83611426120c17881b3102705241b6465988d211b4176845d04ea0d8417881b306960b1c31d832702921962408c46908da0bb44f889fd069618cc37a82fd0df2163634c85811711161e2c3858d002510fe37b843f10351fb6148828d050e0a044c4897f058e25e237bc3490bfa17dc41384d31051196609b836c84eb20443f6846908da1bdc17684a3053617f42fc84c9098e059c18c847b09f609d4178813706da13ec5c144838cb20d24241427582ce11a423682ed04ea06cc178c5fd0bee0bc41a4884909a2213213ac149027a09d44e983270ef909d60a4813d04ea0d245c148118dee1fee2fe85fb08da11a424b849902b20bba3f6c45d08da0da43e4c0270536000a13ac275029e2e0a13ac27506da0b1c4e1877d8efa04b213ac2b70d061a345ce8bcb0f920a9413a47c9825a0a944e146e5858e1b923c8c791056d1b9637282b68f5307ec2bd476180ee01d40d6801e8d8703c411e808a8d7b09040ba46b3831a063c0d181388cdb098c08645a785b6301226cc4e30f2e12d20b4c3510302169a0a0c14109b205a22f9c2c50935169e5c4865f0d321a4c2d344d982961f740bb87fa82d311cc10581690eee0d0c1a584d50cda2c320b4c169161213560be86bc828305a43598141063a1ddc1a584d509b6136226ac77706960c7430586ed17121b0c34c84d502de17cc555456380fa2c7226cc761169d050635981690c161afc5c486930d86197c5a089f913ea138c26c84dd09b60d0c1a5834f02822cf42b18787090d13664fa89f908e61a2c0bb84d9167a0d2c3f6873b829204da26cc1770c161bb45c48699027604dc0e9813d0f92136417e46b382d22e2436186990cbe1acc18e873b09b605840b78aae8e770c740be84d502de2a62359cb41161205f426d8323155117ce3e4834782ee1cea0b6c34b05f90176082818700b905a60b4834702ce05bc092813d029605b454c43479712203c36186990cbe058c0b0817702fa13543ee8319055a0b743d4416d82fa2ee20b4c16902da092e0b78a9e82db05a45c486c30d32197c0b084d506462a7a0b4c29700061acc5c4807d101e182c35f86930d861a640b3816902de05b4092813d1022138c3ad848904960bf417f84b10be615942b1834f068e0ffc4c1867490232a340128a928d672e2432f807d0d861a640b084d506462a445c486c30d32197c0b084d5101e1adc35a860b0d7e0c8c359480f8d261a6432f83510302169e2d38160901b05ec35e4809892a14c23afc1670ebd201e0d38174900b08ec0d082948ec311cc10587611681200e4c38985052920064db89b505291ffe0b081671736049235ec6bd0ff51ff616f815a8ff704943fcc16717051fde1da80988fe306ac27a47ef971211cc34c868b0d21193e36a864e8fdb1ddc53c82cd056d1fae35283e48fcf059c0b147e5869a0bf23f1c0a700351ace14b86b28fc301f457547df870a0afa3eec14b026d) (q (ReplayFast.packedGroup 6 0x63a01cc067094600e4031843f853211ea1bbc4fd09090d3e0c1812c860b05f4096406780ce10fa178c349060109ce1438281012a2ea2107c167099d05e638386a882bb307c15340678afe0a1c140821d00ce0d3c4f68a270c12084c178817880cf174c29b806700c60a34140815d03c609442bf8287050208742fb846d08d2118c22e813702920bdc15f82c106ce02541f68bc901ee1a8c465415d80c60a6401c847b0afe0a1c140821d0ba6140c231845d02760fb4107849e80cf0ddc21f827303a6019c2e9806302ba0144512427382760ddc21f8503060a018c14c803908f6174c139820f869205f4107443f80c60a6401c847b094228f2033c3770a6e019a0bcc63f02f10dde51c834f8072226c031430580c607c451642f1869205e2107c4a113b605e44e4417f902217f42fd85f70cdd05762e9850300c605e432183430daa1eb2033c063053200e423d84a103e2019c0bf8a2702ba28a20bfc063053200e423d84a10bfa17e40bf8a5109fa157430886430d6e204430386d50d5e1d442a18319099e059c0b084d3090e0b14156417f8bfa17e427f815d12a218443038179069220441a781650ad2159c107817f0b0a0b56268887082ff17b4011801309d2139c2d885b30ce905e62398ba50c22181c2fe85f90ea20c0418c858f0fce133a0aec4ff0aba174c2a180698daa190a033c5ed129a28845218a450a06174c321802300261b542d885b30a86151c2b0855f074e1ce42818b890d2611cc5d28751060218d41bb83df02fe05e433a4039807217e42fe8475098e01a41978349063213ec033815d0ea227820aec3490ea206044ce80251761019e6008062807305742fc85fd08ea131c0348067026e13242fd8039184e09d61d18c04807317e42fe8475098e01a4031832f00ce04dc09d84c9053211b4231845d050e048401c82bf05820d9c049842101e2021a01cc5f90bfa11d42638069065e28944c6806300ce04dc09d84c902ce0c6416f864b12ce05843308621174a00e417e80610686269c02dc05b18390576034806300ce04dc09d85fd0bf211d426484c70bf609d42a7812105820aac0ae887310661464431415d82ba0bc443042758bf217f423a84c700d2018c033813b03a604dc26484fb024228e40f885fb0bf209d416a887284eb07c413a82d58aba28b213ac5fb02ba2184155864305821b541d3854482bb14540ae406980d227ea0aec51b1061019e03485fb0bee11a4231815d002621d4033850904ea018c0f88a2d04e707c42fd85f710ea008c148828d05a9019e2fd85f702ba21d4011806900c60a441468067140607c416a8a4280cf17ec2fb815d10ea008c034806305220a3413981f100ce0b56240847f0fd21ff4426427594020e9436c427393860a3414081e30c0227720aec0690bfa17ec2fc846908c60a3414082730a1614340f182751386277450183a5140207540ae88390a2a20ea13ac5f90bfa11d4263806303e20cbc286850b0632132427d8275102e289213ac28d0502078c16a89d913a609d44e442d582ce17ec40989e1144e28840ea855d107109d62ae88110ea109ce03484fb00c609cc4518305183a0b0413a89fb0bf217f423a84c700c60a64236846308ba0a1c140832f06ce0fb4210821f0d4620fc2c2886a84eb28144ed81f105be29143b7896e84e7018c13a806300d217e42fe8475098e0a642fd85f708da118c22e8291051a307413985570582280c52889d905be0cbc0f8896b02b60d9c521813f08420fcc32d427587660b5a0aec8a109a620d2034c5fd0bf211d4263806305320b54127815d04ea0b5423a8287050201a410d859f00520c5a034c06907d6191c4f28211136d0dee1d98c1c82bb17e42fe8475098e0b540ae806306f6143a214c3b305810dee14c83b3049e3072182c54f0a1d09d603182d50bf217f423a84c7060a0dec14e829908da11a40d9814904a209d21bdc02706ba016432582be860b04dc16a8063053209bc0d942f18a2e20ba16bca390ba628f216ac29d0bfa17e423a84c708da118c19c415d853a17f42fc8475098e11b423183390bf217f423a84c70a160574031427585ee0afc127c3050005065652285d3148505761438281043a0a640018029060a1502098c60b0d7e123202dc09500b5018e03182510261053e1a58ba305f904c603185fd0bf6125c13a87fb05d604c424c813d058a11b422e8361049e053c0ae817d0bfa17e44bb8959056e1a0c34386150cbe1a6400782fd06020c6401883db098e058c250856d13b505760a780630bfa17ec24b82c5093204f409882750ff60bac127846d08ba0d845e3815c829f018c2fe85fb092e0b1424c813d026209d43fd82eb049e11b422e8361029e205c0ca424f8bfa17e41a4834b138a25744bf812d0ca2193430c8ba50cbe003c0b0816502ce00c426482ff0942163c60d422b86a210a20d9c18102fa26520cac14f0c76286a0aec63b102e276a098c275143d045e2fe85f7087d034e0b3816080c709d4236845d06c217f42fc81b3052e018c06984c908f6059c27d81170e760b544e4411794122884236846912be0bd416682f081a709d4236845d06c20a1c14084a1022e12f406986f702ba087432940d384ea018c2508a29144211b422e83610bfa17e406982f10c66204423f8023103a21c2069c27508da11741b081b300c6) (ReplayFast.packedGroup 6 0x2ddc4e441138bf617dc27d8270818f08240f681130bf617dc236845d05220a041b0817f0316031c2868270818f07b4089846d08ba0d8401c820908fa118c063833d06e9031e0bf8177007217f42fd85f9018e15cc5d9834b09c6277c49e85051712136c32f84af02c1031e0bf8177007217f42fd891709c629244f48505018d07b650f806702260b140f684fb13ca141444d8a3883db138c07e8b890c161a6434986bf180e12240bb813d026e05f417e81bf864625da063c5f90bee18442398607174a05940638300822706fc16282bf08da11741b381bf053207b41ed81130bf217dc51e831b050e0a04210821a837f11f423f85fb0bee06fc104850d0aa6089c01c846d08c6078419e82910502062c16280390bfa0ab41b6868f10322142104c113147906fe08982c508fa06fc40a8a51180a15741d18a4c837f06fc23c850b04aa157451a41bf8bf207b41ed85f70636082423f80230bf6168423b82550aba14f429c8221142e14bc0e086110cca06fc4ef422188ee0954165847f004614e42b285f903da0f6c2fb831b04120f0c162847d0c221adc23986070d9a2e941a2822102c60ab40b787ec86eb0b141568658868b008c21280390bda0c640b68a23129212c427684b50bba0ffc119867484ab11b422e836108fe008c0f684250786044c2fe85f90bda25445138a1917660b2c5e1891906320ffc15881e504aa1c4c2ef42f1867a0ab20f6c1ed09f6104c5bd4227807211b42318a15067a08820f6c03903da288c162822708e62e9407e8300844f00e450a85bf044107b623f82c505220a34143828103da1adc36684b109660c64156816f143e0c744bc41ed83da12bc50f861108e6181c5d282f102c107b63028a1e82270b1401c85fd08da118c22e857f00da008c03381130b0616042d781ed044e0cdc1f688fa844f30141d18605144907b6089806d004616142bf85fd0bf607b424088cc83db044c03680230b0615fc231845d050e0a040f680ad07e6087c34f41ed858a01b418c8113055a008c0f6842f044e008c41489f2844f019c18e8325130107b603382c50632044c1568345072e0f0c1ba85b50bda1aa40f68be1044d0e5e4a3831d12910d1627589b2844f118c2bf845d058a01b403380230226160c2da85b707da0c642fe879f055a0394192832313e507b603381130b6a0f0c2f683750ce6089c0f283190b5e01b401185830afe0b142fe846308ba07b41f6869f055a031442a87cd0baa03e20f6c6fb0afe118c22e85370ade07cc0f683ed0bfa1de403f88868227019c03680230afe17f42fd85f90bda118c22e893d07860fb449985870b1e109435186b7119e02b436684b109660dd41fe81130f4e03141a287d48227044c1188033072d0d16088825706890a7e14f845489030a1c140821c84430b1401c82c7055a27fa07ec343057d01b62718067807228c2031c6b50d6d00e60318039143d014627f8066807301b401c805108da018c22e836700a63002028c78700a101b601c8177044201b440b8a1a80db088428c806d142613fc2818a1701fa2862110c34b0441114e0a48124844300e40bb85fd0bf2114c01c82910502146c0c7806d00a20b140bb828708ee12842408167097a05841568661102a2e9418083db0a5610841104481894211d428b851b00da014401c81770bfa17ec2fc85f7099e0c6417e86970c5e04940a481330aa615042408a448a830b1416686f512de174c4b5451b80c611b422e8360890318d4521405180a201b451644538992153c263406d84a2145a028c48100a2114c28d854100da28f428385188a83018c1438281043a150450f451b850e0a0428d821d00c615044f0451b88a6014403180390bf617dc148828100da27bc28d818b0266154c4f084fb0a31146e036806308c611741f6822e88a7014401c85fb0bee0a4414084750aa607840c540fd80c600e414882870502187407e84a1031604cc10e84530ac103f62fd85f90a1214bc031846308ba03f4090856707da018c28d8a1e8acf17e428485f7050e0a042d0821d0ac308bc51e455f97961b2a028c051147a12042a0c03902ee205a28dc4a1007205dc2fe85f90bee142c07e84c70b42059c18c83db0b4a0bfa240c063143d014628d8051090208243048b85179e00e2240c60900c6150428c8a270aba174c240454f8632059c2a1c5a505f915063048063007205dc30885190c0e289406985fd0bf2133c15586128903018c2fd85f711aa084c2c4851913c10146028851a845f1204117405188d211b423e82ed0a2e00e414c82f70afe018c231845d05220a1c1408003031e0094027822107e603c40a4848100a1145e28b8038845f08bc2c786a0890317f42fd85f90a82163c2c188cf11a612043fa45418bf21a7c2a08481101616143f945418bf617e449b8585118d014602885410bee035c05f8657137915062fd85f71272163c46a453f970a057a28dc57f00c6118c22e828705020fb428d821d0a7d146e2bf8287050208742c785f90bee146a29fc5f90bee22bc475858511d1146e4598583116114662398611174a181c01c81770bfa17e40b0816502ce163c2b884ce8a2f0a44140818a8a2b17ec2fb879b0aa1139e143828109cd13a636085a289cf01b4316821a893f059c242c1771705120e163830880cf141c4f54063853600e4148828104de))))) (q (q (q (ReplayFast.packedGroup 6 0x8e18c83430625004e0098a3d0072014408980310bfa17e41488287050228c416b8509146a08744f285af04261654467847307b6134c268806d0d1614ac4218a2d031e0d7423b8a108027004c0118a3d0072044c0648a310956279410986110c0e09445b9815e819328b4036802281670fcc3e8409581661e52028c0950072014451e8287050227a410e82130ca600e40288a3d13d2084c0898b8a812b00e4028803105360a1c14089e9043a11ec18680950302269403e864513750256018829b08f60c3c186834300a200e403e89bb147a084c2fd85f702ca1974317863514921544139855280a300c414d847b147a01442c7811300620a1c14080950b06008c06484ab06060874329853e812b28f4028858f022600c41488281033203dc0c5809506062f540b3853e81ef28f4028858f0bf617dc07b8271032903de2fe85f9050e0a0407b41958026138c1288194833328f400980510b1e17f42fc82870502134c07bc21d119d025637c82d480a328f4028859504262792028c2870502087451e85fb0bee02542a8805113da084c16b8031053617dc06488cb060e11ea028c5f70bf61544018829b05220a3414080510ba6032407b81e303160664181847a81ef00c414d85f708f60c1c465821304a2279a04ac5fb0bf2025407b852d072a28f40df81b5042606ca0dac46908ba27b44ee8051036a279a0dfca3d022617f42fd81b308e6084c10589ed00a2174c4f382cb0542125a0dac1f1076906ce0898a3d17122f7416b859681ef28f45258c230d01025651a85fb0bee154c1438281043a17e4231845d052214b429782f3031602545b981b307e203dc41f41b3806200a404280d482271bc451e406789c6122c3af84b48063019c0188a3c81f7138c25a406782260a640018067004a117414085f90bee118c14380fa832310cc12b8c1682ff07b430541178f321f0405888b480cf0a44143803902ea019c236845d05020d9c0c7817f12e605bc08b417f80ce287c1a8817e82231e043d980b90f6103ee10d83ef0635031e201863c80ab1afc376848d0eba1512018c067022600c40f88a1f06ea031c23684630072044c01881f1066e15fc22e805507da06ca02ac0c708da118c01c8113006207c419b80c90bb2175c2fe85fb092e287c2fc85ed05220a041ee83e30b06240c48384d309ca134442988f50322015415e803d0f8623e408880fb07720a7a0d9c0c90bfa0a4414088fb09a6062c42740c9859606d2063c2510061014627186de806301442c3858f018e2e2432f816300a200e42368463067a044c1cd81b3052201ec1438175025222340188085019100c6143803908da118c19e858f0afe0a042c1821d007217f42fc8757119e00c4110898a83670a1c2c783db0afe0a0410e84ee818f01442c38a1f007217f42fc846d08c60cdc1ba81b50b060db448140518afe118c22e83ed143e00e42fc846d08c6014419b80c705fe06d42c688fc818f01441ba8a1e80a306cc01c8291050e019c02881750681014651681bf018e0aac02840c7818e287c08985f9057e23a41a1839680a3287c30285fb0bf201420dfca2d018e287c2fd85f90bee06d447582ab0c0a014627d852d00a106ce0338a1f05220a3414382810646200a0c4c21502c9044e08981bf16ea04ac236845d05220a041b0818b06d5044e0df8a1f08da11741b18113045604ac1488281031200e42fe85f903662f1c42c885d142a12ac212422b8456287a089c1bf02560a44140818908da11741b18113143e00e451f82fb064e1ab421741bf88da11741b08113037e274c23f848105e20df2217c039147e0a4414089a3031e10ba1bec039022628fc50f85fd08da118c19b89fd063a06d41be85428903044c17d42f180720a4414382f102ea114a178c03908da11a423182f505e111fe01c8113147e05bc4c4442f830210ba0dfc251143e00e44ea81bf04a227142fd85fd143e125c162814e88ef17f42fd849708630b1415b442f8bfa17e442e84258a8612a442c441384262e2a1ffc2130a0e199a1fec3b303c50fce46480b10f450f0e1f18215174d0d062fe85f906810e5e2c0875086eb0a44146828705020dd41918979063a0dd601c89ff063e262a08bc46d08ba0a441408367031e045a1b6c4d10ea10d2618f8750868b1e5c25b42f38bf617dc13842d5802617f42fc82d510b90b2e01184a9002509564f28505147108be5dd8bb4844f160c3de4221895a12ac45b4209810602620f6c6bf0d5505fe01c8291050e05d421881810d59044e0f68067022600e4236846308ba0d8419e817f04120c8c4bf417f85220a1c01c817506960bcc2fe85fb0bf2138c1a58917123212bc2898b890d2605fc6034209807217f42fd85f90c72240448188f30b5e144c1a484db183507b6089806703da00e42fe846d08c6117450b820906c2138c1a5833d11e50826236811303da285c03385fd0bf211741b084e306962464257817f0f56301a0f6c0391462044c209828705021424285821d08ba11f401c846d06c21b84271834b0dc628f20bfc03905220a1c0ba86f68227044c5138b971412044c513860b171a1afc01c8a23018e138c01184870a760ae2089ca090072288c063846308ba0a1c14081130a2a13ec286860b145208741f686bf0dfe08ba089c5fb0bee1a345c68bcb0c1613ec2a981d30226) (ReplayFast.packedGroup 6 0x11f4116403d814a02bc05881190f7e00f408c80a5015e02c4390803f08be046c237827f06aa1f141b3836909460af43e5842b017e17a42f5850d03de16a2035c10f015e08a460480e50c621c343388403023e046405280b10e8200fc253845f023609fc070806b089600b40178111022e131405985bd0afe0282072c11f0232029405780b10e8208a401f84a702360de41bf8117001a12fc26180b3022200b407240e18ce219d420180e100d502be0528119015e1ee2116c19f06fe0932006c11902361e7c05887cc800f046408d80a508be09fc2f380bf08d60a2c2bd846d023e0474248848f004208c41168007001a1d62118c11902361e2405887ae845b25b42e98968844f029411388c68167029408c811b0165089e08c811b08ed01562ae805483df12842cc419b851e09fc0c741918ba6151a0bcc3b306e9031e2828b8880df031c037403f807e02920a1c1590249029608c811b01ae029207ac575092d037e2ba8498816b0d4421640a584fe0a14145828f100102862f48095812a162c2c287d2812b089c3dc403f812a030401f4095807e046408d8095016e1e0a04ac0bd007f02d4237828f014a047405a8771012a231c1e381f30286046c3c9811f0eaa04643dc810f050a11940cf837f007e0fcc2e685cf01ea0284116823101be21ec40f856b000e04843f940f58e5604643dc811b04ae120405f40a1833e0db201fc19f078e07cc11a803f01ea0db201fc40b06fe00fa04ac143016a04743b8811b0f26047c3aa81190f720254235828b021e0a1423284a9014207bc0f381eb0fe6224443d8469090e231405f837f086605e42e78579025e0fcc29b88af08160f140c84179823a1dc408d879302321ee408785110a52149c46183f3080a0f040bc4143816a11bc14785f5014b13d446240a1816a094c254819b023a1dc408d8793023e1d5408c87b9012a11ac145810f04ee30242dc84270e0e195405087f3000e029446184b10afa11f40a140a1816a094c254819b012a0282129c1190f72046c12b8253017e121c44844a9823602d43c981190f720a14232822d046a21ec25483f2814304743b8811b0f26047c3aa81190f7211ac08782771812109c3838009115e04bc25888c307820282004c427078a0022258c5110a4a0fcc20585ba8337047c3aa819b033e1fcc23488c4895b11ac08c81ef03d61ebc3da8529025d11fe235828b02321c5438685df0a6e15e4288852508fd12ae22f827f0a9217aa254c5270b9d122608c811b0162121c05f811f0e820dfc114846b021e06743ce84710fa20c6c2888a4f0b761c2c2ed81e4890f117c13f854b0bd511fe2dd87d08013002405140b5816a11fa240c45f04fe166c0f485ea88ff046408d80bb81761e1204ac57f08be09fc2f4809488ef1e8405887ce88e302c420587d088db046408d811d0ed602c43b4446988de0a3c24884f8812b046408d80bf08ca0a142bf85cd08c6025408c87b9023602bc3c944638232046c2c885850165025608c811b0b0602543dd445d881e170a16ac38305a9113e0c084dc87070b041c18c1c885f143425085aa884b128428585c10b510a8616f82c0852b103c6028389054100d60308047052a00d220ac2dd09350ff60a5849a87a70a2c08c827f023a025c1fe809880af047c08c80568773046408e81e1012d0e5e4b082cd14550e16162801a86fb15d429743458b5e13fc1a243758232047404c436d814218342dc43638aea12721a0c11f023a04f4003802112a50cfe0e9809683f307e409c433d83fa07d409c42c385c60afa00fc019003e0e44161433b83ea049a19bc29905360e141b0432787a20f24160430f88ae11841b3430d82e605c401c4249847e0922157c299065e128c156888d08f6131c26582db05b2105c290817300da172c1ad859d0621032614c82bd01920ab420a82ae860f0a343ef84f686070afc60e83cb05ed06ce0d281b3051a0afa17dc0910a690bce0ed813a85e305243ee812708a60b5e09c825d03ea004a16ac2f705810b2e165835106a62c82165cabd06962afa15ac3d507a60aba150c43500da0f2c1e482ae8193032421e82af079201b214fc31f054905e60bc85ba852b2ebc311415582aa049a148c2d30549003e030800e851b0e3c27b4287829208ea140cb2505922c7a139c41500d908ee092823b024d09c61d9809a84ab052c09c425187020d9a11cc33f08c20cea115c5530ab20f342be4225888617a2111c6150c45088616482a483e3103c19c41ed865a0b6c03641bf834e08e401c41b5823e04740a4801883670e140d284f6833313342648195871613da0afc54d0f3904be10285ee81cb102c3838be10b7a08540724113848613142e640fd87960f5c04d40f782de1f6439881608027004c40240cd80261d3a064c013019901b600984708073004c14a4031844609e411240138062004c25280fd1422117423484e7076a03242858a35007228c412a860b0c5e1afc51c80f7145a15742fe85fb051a0a040368489090e24ac09e82c5056a113c60386fd03c503f60188013094a03242858a35007228c427382550c1618bc35f8a3901ee28b42ae806d090e0b1415f80fd06ba301c0c089a081ef17ec2fe8499027a00c400984a509ce28e412a860b16fa09444e8862b025d03260188013094a17e42fb8287050213a2028c6b9056d)) (q (ReplayFast.packedGroup 6 0x28ba08fc99f12c22734159846b0516047c237828f14560e5c17a815b027e1d0c03089848233047c08c811d012e026400c81d3074e05640c540c182ea0302025c50d08de0a3c5f684f4800b044415984a90232047404b80990a9a0e9c0e983b902220acc08d89cd009600144b0417982220acc254417588120cea088c119023a283419f8179146e0a641a0811b023a05d410e80890222148c23d8361000d08762358465074a046c08e808882eb0f4c0bc8a3705320d04145811902360a14147827f023a01f404c8801074e0224210844b074628cc0ba812502961ba451540078182046408d828504fe001c10e802901a90d8620284a5145e050450e40c188be03021a0c505068228dc4b0804b8232047404b809903a607841d383b3139a283408f811d0032006c09e82c500950d062808a330a0a28dc08c811b023a025c04c81d303c20e9c1d9854d139a00161df8a0d000a11ac23782ef13ee0b24025813d027e1274515419b8a1a2fb2017c175067600940178489000505d6017819b090e04da017c02f00020a2c08c8285051e09fc08e809703c617fc0ba800683170a2c08f828f023a04f40ad83850095015e5bf8bb4805f117c23783d306c2015c147827f0316059c24083ed051e09fc0c5811f023612441a0899312e205f43c6802f0e8d0d06147827f0316047c08d811d030205843c6876d0e8e19740178b8d16fa25d44be812d08620d02240c45f08de0d8450389c713360d4c0c1872700050fb624080b5132d001e22f828508ca09fc10e83ed000d0cee22f828508ca09fc19d417597da05d2254c46b08be046408e87f689230d2c1a889968677086c19d448988d6117c08c811d0532025c04c81e10769121e0908110890302d44c9817d0696150a23fc39d074201b223bc2050353069c0ad4151834604ec1318038804305440d4802088e30c7c5d0446d824e06fc09441a38272068c09d43cf879e0272234c25f0135118e11f85ca88970a6c61943938726112a0fac1a70d7906a60d48124825f07d40974451830a1cfa129c25302c10a9e30c820b00220a9c04f83950115007e053801e8833021c045841901e111363178634883f107c078444b836201da20bc25d034a00e2121c4cb098e090c20b85ca888710341e4843500d910be3a5853085ff0c7c17f442d84be078a139cc05055a0f2413942e185c21f7c24b4369888a0da2215c17d0c35109e0e8812688170d740f3440985360cda05fc0bf111908b6014822c83cf00a40f344058a16128421f44038b8216821e0c38f0fe10df6284837c87530ea41e043f78b822fe21fac17702690f065c68b7d056e0f04096422d894a08b20f3c4a503cd0fce0ee83f1830e04ea1e3c49d035e13d21e2c5090aea14b20d6c5c1098d01e60d68078869f04f41a743c1827a17ca1ddc2670bd50ea627084dc86ff142c5f6437982ce132a1bac5c10a650db60ea8bb486ab1294609433b87de001a10fc14b0249030613f8465050a087c06041b58a0a2c5a032c6430daa01920d0c1b503410c5e2848316866f12945f843178aea14c2187c1d1061e2f6218ac34306f50c3e0938167027a1df2185c17d0ffd0bc62ba855083430a1c39d814908a604e409381a104ba0cf401c42d78fba052c09382d702490af61c48302856b2b2c27f8ac680270cf4009429586a20bf213bcb3709fa2cd2136c2650449094e5ed84b4849b0d7c1ac806c846b0eb41af8c1c8463082c5d286a7054908b61f5831484530d44158422787520b02110c16f02c507be0f786b6841b0c941db41f397ca0ada0f7cb9d076d07b6280850716dd07ae2808b0483cf0fac18b419f8592067a0f2c18106a61a6a0e1c21102c5067e3c88220833b0b2415b41919582141c571415f858a0e9c16040e5858e0392097c2590071045e12c825b0275044e230830f0605044608e811b010d043e0f0813881cb0b2452f40e1842a2de2067c64f06ed03061f8800680ab13f402a40bf852e0a5205ec2d903d902ee27e851e816f07dc19d40b38be20c2a058c16f02c102be2218336814b06d417840a387aa04ba050c297056902561e6815e80d7106c08940658a06064201fc3f708ae0fd201ec1e10275003620885ca80132b541a58ad8800f029400380c1000e029405b80a5000e046408d80bd0f05001e08d80070f26029408c80ba800f02940578009001a0834003400d823e046405280af01621d0401f85f50be200343e884bf0f8200bc4a24009823e046405280af01621d0401f845f023609fc0cb819f0222003425c84c1001217a42f5850d0b51002608f8119014a02bc0588741033e003401f811b032e044426187c1098211c40598229094e0254067870b04da0192003c119014a02bc058822908da043c08d828508ca001c226845107760f041e383c50f961f1c11387bf095612b405f863108fe15fc23185250b95001e08c80a5015e02c4236803f094e046c00481e703e607ac3db82270f6a121c05f803d016611c418d8463019e1c2c38181c300d610ac3e5854d000e1224006406b823e046405280af01621d0408781e506fe177c0068537000d00f601f846b050a11940ce8527085e172a004c11f0232029405780b10e8208a4236803f094e11ac087811b08de302413b842700121efc072806b007a19d42388409080a045c05187c7097e0014155800d05ee) (q (ReplayFast.packedGroup 6 0xcf412d406389fa018a016c197005907de23983530cd1020e16082bf05c6020a0f9c13d024d008601082a08317061c179413182a60492097c34d104a2232084c0f317a1032e11b812e81130f542bc4083887a09ca03bc2590252049c0fb818a80e30d3415b405188020d4c028406f89fa04c2013c5050a022db200dc20302b5004e03e801315d6006c602888d058a009c20e808d0112074404f80a715ea2984280842a804f01f40098aeb0036301444682c5086e027c0538a61082608f4008808d0c3207442368af48037006c03e80130dde2baa00dc071003601f40098aeb14c22bb416683a315ea14040378071003601f40098aeb14c22bb41d18af50a02020c0138ab9152201841a984730c52011a038c07d003629840098aeb07462bd4280841301960ab416c82af075e30742228099013e0aaa034c2c100430ebc1a382be803701f40098aeb00362bb4038839a803701f40098aeb07462bd428080830566006c17382af00422ae41a982c5056607cc15b80f30d120c3436a83448043042418680690689006e03e801315d60a5c00180a7055a006c010838d00ee009c14e8aee868b0f2c1d3847d08ae116c1d882f515ee029c1a281d306ee2bd41d18436868f0ab46028381055d0aae305861705820b14008408380fa004c575834715da0aac44682ad05b20abc1d7835d010602642228c1c86bb01f40098aeb068e2bb4155888d055a0b6415783af073605dc23e81270252069c1ae8af706f600f4222815b015202621aec07d00262bac1a38aed05560e6c5308413111a0e8c57a8501055a0b14098c55d02610aae03e801315d60d1c576835d01970aac15f82c107020322038c2ab014e032c010838d00ee0abc1d7807086bb01f40098aeb068e2bb46028407058a29841ae8af50a0210c411ec6b1083a08f409444318112027c215c41308620042209c13d027e0014573435d86ba0744046435d8d622f621a3c07d03022ae41a387c915dd0d1e0bb807d03022ae414e850515ee00f40be8ae6853b0a742374071814e0c3400d810900e20aba14ec07d00262bac16282cd04ea30145308af5014e140400d8071055e042404b830d03a60e9c1d886e915ed09be3058b8d02e901be2378aee80ab0604032401380fa0154576848f00de12942518af915e6141c009806509062e240f7867f09ae2f74257859280df01f402a8aed00de0d0c16382b70d160a74247829b17e22bdc2828472847b08f4078406f80fa123c14d806f04de2ae208ec5050d6d01be03e805515da01bc247829b023a0c4e27d847a823b01f4247831906262a441928af3004e2ae402a8aed023a2e2214ec07d00aa2bb42478af90a0e120c1a1835303de2ae418c80270625015603e848f00aa0d0c1ab835d1572060403e806515f2123c14e847d0812124c57b8af50912031c3058b8b0c4e1bb40dc804906ee03cc1d382f680cb141c209405580fa123c1bd8af70a0a182c2158ae7183a0afc1d382c500aa2bd42498af9002601941a38b8a89271294285843e88571414215448f80fa2bbc24e8aed0926123c57b850504610bde17b82c0892701f42498aee8857075421542f7861a026405582f68953078401e866d01390156376807d06ee01540ea8ae6893b01f42408493863e2a42248c34b056d123e21485d106f503f607e82d4891314142808afe890f0bcc0ed8263012d02ee19282a880c7018c05d404185920102240c34b0dc911fe1a88ad288df0d2c184446d8a0211ca235c1e7045a0d0c18c86e480471a2c10582b700460a9222fc2c708bd11a6342819c88cb083452a445f85a629ea221c32309b1110616386f3076d10de36180888863185c3054417863e08c61188472882b05dc0b0406f86a61b92020c2a50cfa1a640b6400d801a118c122808c805b0104016806e87db2efc20a820507a71dd43bd43bf835e124c14643b9891e1c22174c2e918090eb61d78c1c87330e2403640a3892a028c2bd85090a650e5e0c08aba84b708dc12d8038800b04dc09c8127024a0974002416382de1b3c2c58162870b0eb460e437994ce0b1c53442818502299c53482c714dd0a061408361859a0b4c58d43458882025a1a0c46902190cfe1cc85ba867730741c1843700d90906053808704821062136c0c104da155a186c0a701310b8e1c082d785ca0ab200ec2e3003907f614181fd0831004e57c821315d10016002801284e7001413942af800a11fa147c005082d0a2e0028442825f00140974285800a11b20a8c00502a109fe00282d6849b0014126421d800a0c3205fc005017d032600280c8837f0014157418b800a06fa05ec0050179033600280cc80db00140364039800a00e20bcc2d906520ab2096c125055a130c24d411f82e206bc092411d8d26197c1a98181089e0584270837882370cbc25184c68233063c09d4111974a05b2060c50d0aa9015e19182b0809701843a3402f80ae2f02002c00513c5001e19782ac800b044400281790772273410e8297023225840608421133e047c0258005043a0a5c08881790772273408c80c10842267c4b0811d0236022416282ab025a0494017822d000d05d61a982b6825b0a2c142828f04fe04f40bd8803025a0184324404b85160a1414b8a33051e09fc156804b027a200c030817b06a6011c5f1812c80970c64092849b02ce012c2618a3b068a) (ReplayFast.packedGroup 6 0x9c605387e304e20afa129c0b504a509c61c3876084a7068458740b5804202d2117c1d10761060e14c819a816b094c05a805f0532000c0c1822f0532000c20b850706ba00bc0128ae2845f2a4455b802507fe2a2a0c1c299000600740c1827115e2009456d802f02f60a641178b8516d202c40cd8b6484e30c7c14c8003082e14141388025005e2b840cd833b15b900be0de81bb005d09c614c8af703360cec57941838532000c00e8a91155e0094545822f156a066c0c18ab084a702d41298271169204ac14c84210f160192138c27104a602d414c839301da066c5a182d10436203c0b3864d069e04921c9c299101a0b462108ace84e300745a0425380be2baa05ac05f034209c41c98253016a2c6428382cf882e2a6205ac29915320c7c286847b09422c4c0b780b506b22aea129c1b515320b3c58c831f036a01943a8817706860dac12942cf939e272c2bf82cf003a2c42167c31f055211cc302875104160fec211829f07ca0b3c16886a48727068402f8ae684e3068458440eb81d6035a00bc429021e078400b827080bf017c1c943e1852a2e94185405f8042017a129cabb079a03861a8875080bf01f42b181a1160a05f400e8b31153e0c7c05c8b3300be0bfc238870f0c0a1a741ca82c50c0e038459c84290016075202fc07d003a2cc42b181a1160a05f454f831f01722ccc14c823700be13ec5f640b989c6094a02fc31f02fa11cc5c58621041602e414f8037058a017c3f14183863a138c0c143d980fa2c121e6c1b5160903b65a385051639036607680d885cf0b9c36e43cb863e30821e4c16f08850ac609e82b0878f0f8c30143c594de1aac53843c1810a07d21ddc07d15dd0ee65c4865f01c102260448498876b084c5c3430b8ca2198418541a9824e06a409443b183ea02320f9c1c103e507d609381f502510ea60e48126874b141c2808ae487070e5428e434582de086a0e9c13b026e074c09e815e803b0a6400e800285ef0e0c17b41fd840607f211fc41b047d01360268426840b0cbc1a240a3840a028a1cdc35105c50d6614c842086430d641904305860a157c355436180fa0d821b6c0250ddd0d8e2828b5484ef0d8c1e080de833b0d2c0ce830483ab009c13b40cf83aa033c1b6437d8b820df21ccc2c506c506765e2819c872701f459543918a1a0bea011c2c900450e362808ade864b2a2c1928adc87130b4c0bf438180fa2c8a1bcc3a300150dde166846e845f14140ea822e80a70a640f0805286eb0b241534373869a06721b0c01315e10d7657c850715d10d060be834b0c5e0ea2175c2eb0ee50bee14b8bec80a704ec1bd83b30682000c029844509510b0e0e88bd907460bea026c1d104ea005c124401d82b20b0c3eb801d009a0e4a008c13d00210d5e0a4842682ab07240aa400980120d4c1a88b4c86930d2c1a4434797ea05321a2c4a30999088e111804686830ecc04e433f871e001a121c4a304850cee271817d04a508fe03585cd047e04a2145c435017e0f24145825b05b20ab2198c2dd01ed096e196825a864f10d421e831085e32c14176c07d15cd0b0619282c085cf19ec14841c382de070a16fc331065601b2160cbcd016104c6098803885470afc60e83af073107ee3f08b1c836305140a38038812b02540fd80890581057e037815f03610a7628585c50a5d099e246855b0f361552130c3530d760f8212cc02907d6036a03ac38d00e9094e0b7825284930e8c04542458b92132211ec13f0609089e16d822683f3080c0fc423796720f8c59542338a022daa114c5010a0a2d6210dc351053903d618e8b93054a0e5416280f48307060c114420183c202720efc40d064e0cea006c411001906ce1cf842e836313f437441ab86c20de20a6c14d0251031622d80c480430b7c01040798a120bc200ac391002a01e20d2c1b3026d0536092888d055a09241df84ce821b0e4403a40f7878e125a068c061064a03da062c46703be0ed2059c245083d02be1f4806c81330e94046405980fe025a016c1ab09ed002e12c800b0242109a005c50b0b8214b425083f709920e2c1bf829b013203442238267001616a422e806d0aee0a8a005c09907ee0dfc14d80d104ce111c25085c1099202bc285852d07160a6414b800104b2080425385110afe08dc01c84f1035e06940d882e7077601642bb810d00da02b406283f900161c7438c871f0e360ef4119833e801702cc39787370e4a1c8c38b8373001600b2068c4a10b82142c2d1823d081e10ec06883ee8133142c2e0852d07ee1284264838b06fe0a641768259071612842e0850b013a02641ec814d0b4608f411b80cb081e13c410d414d840209842a583b9029a17aa176c3cd05da08f42a4829285db103c21a806c85cf0f54176421b80da0fa427b827d0435053625085c10a1605341f484390b4608dc5f5414d8402116411e842504c2178406587a903c613c40a6849a81eb0f1436b80f4818310a41d981e1007a043c04e849504c603020ecc1dd03b200e2171c3e10302113432e42b1858a05fa155c6c70eb60ac2112c15905d604b2060c37b07660304112855685430e241ea82ee817b0d6c1ab82af068e02f4446408385ba020a14ec18108021b6c603427386820262103c3d9040e15ea12dc32900d909662858374847b142c2508402834707445ec842708ee14c20cbc1a30276)))) (q (q (ReplayFast.packedGroup 6 0x2b4c072802d15c22b0413f8adb058e141408e80c70d5e197c086813d00de122c56f84e103de0c640d6410d824a059c0a983f502c100b65678ae104fe0de456f84fd15b6157432186c5021a2b5c197802d07062232086cadf09fa0ddc52e801f8292007a072c4a117e2102413f81a1052e09ac0c980e514b62b340dd834b0e59039614b826b03260394086872c826305e416e8007026106ee16482cd15a1058e03482db000a051c16c816303ca04040ed806d075e02720d1c18f09e21262087c14b021d049e093812902e606c20cec35b075906360b1812482fb0f3c04b417b81560eac1394165828a049206ac0cd0072076c080809701aa01fc09440e98b9205cc0e680e9048d030e0ff8203024d02a605b81c90152021c061809682a702dc0a94163836208743a2415383b608720a6c21d028504fe1ae8b0882630fb419884f505120f4a026c7110f4a04a200dc04d003504b6031876700dd046e56184d9158903d636680f48223178c115410b8536128c23d40f986461adc5c486050d9a197c0b140f7842a13fc33f40e78d72002615c82bb00120b1c3b18a5b06a229da051c15904ee050a03cc3b314d90066092823b01ce0062017cb230a0e2d5a010c02109aa028c0f640218146008426a840903a90086051807909aa008407c80f701fe00bc54f830b174a082c18f86a7053d00be280802f00fa01d41ac8af481ff2cac2808b5e80f3028c03c84d5004203dc088802101ee14041f18b5f16ce0c7c01781bb06c2110403a82e701fe0e9c18683b280f3008426a82b30216044401082b3023601e42138159027a1354085850516c20674543411b80421354159810b023604465958111063e2a7a08dc4d500420acc085850107c62d7c18f811182220c2a085c0ed01ee01e60e8837d00f103de1f08b1c818b007453540a382fa0c3a03cc42702a605640e881570a160c5c2ba839f053a00e42f180790aa6031407b402189aa028c010812b00a2075407c810b081200741c8811b16622cac536823d061619345d283d700ea00fc1d0888d06320c5417e411b804204ac02884d503aa028c07c839108120074085850107662d7c5b38b6b027e08f4182864d058a203c6028075074200fa085c0a309aa00840958051010603e61bf8b2281e30e742d340a3852e008426a812b00a2075407880a3066e2caa078c2970a02028c19b8b5e81470d2c185868b174a16b203ac38d15810146285805100e9007e00f812480eb0e8c02681a280a30e8c13a842703a22022025c21d026100c602880f8804309240108030807f08d4113832100d900c6025803100d600ce1978007111a05341218171051900c6025829701461084018803307762caa019c297084207940958075039a03c40358361007e07b459c8a9f15d208dc5c482150c0a1e4c32f8033038d028e03581ed0216203403581ed076a2b0203ac129052e108412081fc80a30ccc16b404b8146012c14b80510842083403a821302fa059403e865d06822bba03acb2b15d205f419d4051844a04ac0c680750216084c1858b950d1604f4092812d02ce0b1415b8051021b0d2c56b410b82f62b8a03ac193059605f4185868b174a0adc16282ad063201d40b68747157e2a740308a6a8147055c03584a3065e001c08d888d029a090c193821d077e042c104812680d70e8c5ec8275084e1cd40e882c300d6028a025c22502560a5c5ab8b4b14f62c8c555821302fa01f45ca8aed027a10840968ad3032611fc0c6810d0095046e08d82ad111a0b941574021852e020c0108283056a1084095801b03da0d841dc8ae8856b04ac00d81ed076a182c4068b7d14b208f45614283852e0a0c210820c850704ac0418021003607b44068ae283fb07f40934249825609240f684d48443084c1104249809a08fc00d41fd83fa06a20d3c15905d5006e5ec84270492069c00d40a1814215f211fc3a304ea109c39a81d1092a08fc29a417b82f60c3c0f6880c81b30a0c06c41ad894206b212bc3a505690176012805c84930744124405f85f2017a0abc1570751028e1ea80a283cb0cd41d0888c82370ca419680f9855e0ba4036404783020794023804909be1c14219825706e203e2016c11b067e00b21f2c507156d0f8e2808ab287c314045a243d7901e2cca1e1c44b15ad0ece2808a8487630884398873c8727037406b438787ae0bd2060c1e11591005e00b80c08173060405c437f8a022d4a1aec32f045903f603e8aec8183030407e434f863e1202102caa106ee294a0afcb6116be057c5ad40d987ce033406c40fb97b603ea016c205005a046a106caf900fa2ce20f4c29b03d10226044849a83db07b459c84ff166908065988b1d1666083454f41af843a132a0d2c1a5035e0c1a0fcc1e103f1053e164831f029d07e6100809b03f2054219dc34b07850b8e1a982e285df0b241374261874e09820f4c4a303d103de17780f686130604030804705ef189c31286870d2e1a42168c16f08010b062718353089d09c6166830881fb10a41d981e101f9094e3ed80d4819f0db4545401d803a2cac02fc021019e007402f829900062ba458e8025153e2b0418f83e0819f007405ac1a11609007601080b504a6017c57782990006009456b817b003a2d6c59f8aad00ca2d8c0958271058a0b045ae818306fe05545b08b5f019e0e9c17b842d1131) (ReplayFast.packedGroup 6 0xf8c54f404b84f6063a023c37900d501160108b0e80772e3435f82668063066c051402d838e2a92014c00b15f5008e40786c6803b073c14e400b80d20ac400240018016007413f8000803b008c1598021001600745828b1d014a00a45368a9f029e2caa011c00b04fe008a014c00b0296029400e822d008e130c0924023804200a414d81e7049e08b2005c0230566002c000c02100022c12011c00b0046008458640238042002c00e802316022c1c0168b0f069e2a52016c01d08d62c02011c00b004200a4116831903ce0d0c09f86e51621002e00581e7045a0cac011803b17d21f24066836904b1002e0168bd902e20204005402d806205cc01681d500762fa40448038806300c4229802d03aa01141598041001a182c5c682ef14fa2a0422f8070808b00b4229803103aa007459f8a7906ee2d02018c453005a04ac00e84a1000200c426581a5164a2c9c54d8b2916362c840d584fd079500c60958001003a0c640118b25164e2ca458d81ab09fa3082016c03b003a12840cd850d005a0a6c01840418316048a018c1730b92085c018403b82e20592014ca99161e00a455d803b01e600041a6801d16120c7c3f286e50d2e18940228061162229940808157029900ee587802915762a640208001069a0074584831f0fca1b9434a8b11175e055c01d81a3072501065878029157600041a683db06021a5c5c6801d16120aec1b983a7061a299201dc03b006e059c030814314c900a654c8b0f003a2c24000831f02da1a545d78b9d076e2c44014804114c900a60128155028605340d18167020a094a000c4a100020a645f88001053230cc0008029036a2c3c16780010052007458440298096008e0c18405003a00a40a5825502f20254012840b08a212641708339098603640728022805300740d08299000600a4012810c80970a645f684fb03060684202801d045a000c091802504fa086413f8005001a01cc09e804b02ce048402c8085012201fc063865f012e10540e9409794fe105c52b409195022d6c557831f00c21d340db8752810b09fc5438b6900ff0b4c153847280b309fc5a08b47168a074c5c881770ec9012e13f81a517e900060008b0c808f052c1fe82a10931002e5f481230942142c00585c103a20e7c13f804680031284000850b0016170413f812317d207441cf8219008f14bc2d185e30af50006000817302e2059c091821904fe00b411481530202025c04e80ab05261214134402d83b204e40a3803503610006091821f043200b409484a1000211ec2ce8101090e01fc06b400197d209f413c800101a900d628681dd022100c60be85a8805b09f42508198803b00841ae8297005a2c3c1bc8b15003a07ac3f7811c803b00b40108b0d03ca03c40ae806d020600d4010802d06ba0de40c18359161e128400e8217006200e408f81af06322aec0ea80e0806307940ae80f100da02dc0618194803b057407880af01b602a40ae80f1015e035c01a802d03060d7400e80310352078c02c403583ca0574078806d015e0d7400e8031005a09ec13e82190bca06ec0d4815b0636021404881248063020c010802d02ae068c0f2803107d203a4025810717922aec14b84a106260d745878035025e2c3201ac02d02ae068c074804b03ca00c42f2810707d22f241ae819308920e9c0108abb01ee069c0dd80dd08fa2c3c05684a7010a04a40b38047152e298c0c08034808f0bdc08a86870d26011a0d1c2170432012a0cac103012d00b613f802c81032fa4066402d800a0514040819503460ccc0a380cd005a068415981ef180a0e1c24341ef86660abc1f481bb0bca021418d84c50251020617d8005028a051c06684a1111a0ab41df81a3098e063c2ce80d70102121a0e4c7ef14f900b60b1802c838f2a9c0378aa0831f09e412f8150805b0d745a5827f052e0bec27d81a10c222e243038699084200b414a8319111a0ab41e882f5071e2fd40c6c167080105f626684c9071607c20aec2d906660ab2093c34b061102be38080ae823b108455d405180a208fa019c033161d03de1a98351161500ce18e8b128047052c12a80230fb90036006803315a500360068adf080a06440918bd90113127c1794033801a2b7c01982b3005a2b04044829b00fa30cc55c408980d62a2c52e8acf029e2b5a019c00d06ae2b7a008c0110269003608e82b3005a007c006827f0a22095c0198ad714ba0ddc56d400d803e00345674023851e0222006c511023a0acc016825708e6082c52e8ae315160b24234829f184205741a18ad706320e542518023062200a40068ab9099a059c07b411d95a6049c085817d031a144408e41798296063a093c18d15a605f4288829902f2068413f81a51712197c0868113031e071c094812702ce076c20a813a838f118c09084ce831f063c09c410d821a094421e845905a90636569818d158106ee08380d6835b058c015418d84fe058c1b0417d8a22128414c8bf1031a06940bc81ad027204ec0d1817704c605f43fc8bf482fb02741d7817d034206ec16f825108c2079418141bb813a05f41d782a305be09420d6c0050a22128414c8bf1031a06940ed81a3828e12840d8821d0489063e09b825d031e05c4092418d829609543ee809504ba068a0bcc4fb17da095a091cbe9043a063208ec0170a1d043615e82be81cb051c19e8122805b)) (q (ReplayFast.packedGroup 6 0x5241438070802b1dfc33b8490801711cc314800503020d4c0fb8109009100160f08047002a004c034800b034200140998451064201ec02d82db049a0d7c02881cd01de0abc046401583aa002c13f87c9002a022459583771661005614b800b084209fc1b0400b808e002c0f08027000a05140288015039a2e24094865f0319005600b8005028a300402a800d00a207340fa8087011a024c04781df183a035c05e802a8017005c002813d00d20b1413f800b1586011c56f806f0181002e00b800b000a04cc034801504fe30040c083bf005600cc00e8b2d153a01843a484e302c62cba00ec033002e0604002813d00d20b1413f8351003a00ec5518aa100461aaa01dc0610446003a019c0171802002c13f81a1018a29bc5298345035a29c200fca6f14e601bc53a401d802e002c0d68c008017001409e8069058a09fc0d083bf037e002c00e8b3305f205bc550817f00620214035400b800a01a41df81bf04fe2b14561800b00ea02140c8401d8802197430b86bf078a003c55186ab1541005e00f801d0026078413f804715822cc453681d5002d00c60ea81ed081203fa00ec013008e09fc1b081e103b6112c0ea812300322e2432f80310fde00745ad403195ba033c5708ad704420504571401d83aa072400bc2cd04dd002601a821d02ca0462001c0330062068400e812304f209fc0048bd902ce0104001803d002e07e40f4817700260e9c0738160800700740048bd902ce048c0ed800300020d94242813a800700740048041001a2f640e8812304fe09e420c820700760d9400180b309760234290843f0085000e091827903a21064055804117b2059c0ed827f04fa14bc23a847905e6012c0018177013a00ac0b083a70cba2e3402f8307033a0b7c263405f80260ae41b0828080771704285852e8013007409181db07e200740048001024609fc01a800d0076010c250800104fe048c13e8005060e06740bd82df17ea131c09080b30b8e026201dc01d001a0024000812304fe00d4021802b1801002600e812304fe00d40ed827d04f2010401d844b1712182c32f8b8d00be0024009405f82760c1c086811302ee172c10781608077007401d8041001a143c091827f006a010c600810b0055010e3058b8d00260d84140817480770074091827f006a09e400b81f907e6004c1d381f7001900d60ea803503d9007613f808102ee068401d8013002e00745c48b8b0cbe05840b38bd900860d840dc8125089604f40af841715622abc1c48a54807702040bb827f00be30445ec80e50075017e0e681290476059c09e81610cc2082c03c403b82ee00e401d86b7173a017c164808b0549020613f803d0032007435b8b9d0102004c100805f06c20b2423482a506860dac045c2ef0649020600c8137027602040a28051039a022c1e08086810302ac04982d480f30dd402fca8308ca2a0200cc149014e006200ec4fb03aa0d942138bd903a2072c0d988070af60072021c16104962cca01dc03700f201d40688058806f08cc5994033806200cc58e803709f60f84076842717b2043c09e814902ce2d0453c8017007a07840098177059a058401d865c806f2d0c01b827f15520f245a04033806600de59f8b1d08961f82019c03103f6048c020800d000200cc5a48b1d0426005c1cd8b4680670104006800116922c74009821303b60404130809c80630084584803700422c640218021161e00c418f8a988063008401981eb162a2c140da8b0f010219f4018805f03060c545328b1305fa0a4434a80f5162100c60108b0f00662c140da81eb162a020433e801300620d0c0cf8a650026008458783b716222a640ac8399053d00c60108b0f00662c140da81eb162a020433e834b033e29941db8b110286056401880a301be130c39940818d320bf418a816d002500ce0108b0f01022c1411880210066000417640818042004c1a48a98806f00dc0228043889600841784037804200dc2838b04806f00844e789cb171211cc34c820b01022a6418f82ff053e0aa43a883dd07be0ef41b784550c8200dc1098b04806f008454c8751068602b45c4861f171619fc0bb816b01c600dc021836b157502065c486990cbe00845738215078e062426b867880e300e409a405d80d20b64064826d027501560028147028a045c03881970509009603482d905b602f41c2807680272aac5918025002602440108b0d1696015459e831f0ea20d0c091807d15da017423f405580422c34591802501fa0a5c000842116ae0154006402596a2009404a80810026283c5058aab167a05bc19180bb0c6e1ddc33f8c2101f20fec211821106de0ef43f5409581222d2a040c0911696009414b808115a6108407e4081802605a2012c0211606020454d809116420f24009c021161a2c8c1b1810f169e0094009402f82de0c8c07d81c2804b00845918b0d06c6043c5a781a114f600bc5558091169600045a88323012a2b4c22880250dde13cc59e826b0472138c22f88d8812b06f41d840918702112c5764089804202d4536408585360d52040c27f1649011e1d18047045d01fe029806905b20d9c1bd4053852e10840294077855e096c4464073840a2a7201cc185030e00e2004c27f0246002408081db17a101c6065807680a3075c0ed80388037014400d403584f600d2028c04700a101ae1f28a9e80b3) (q (ReplayFast.packedGroup 5 0x600180830001001e0108003000a00040d38a6507b22b9c0038045052e049c08e40018042000c00280010026001c022801b162a2c140f587ef00fa2aec1b68ae680030084001800500022c1400483911632079401f839700c900260108003000a2c4c5888007008a138c004880f043606041a882aa80130084001800516262c44003804515760d6454c8ae7005e2c12003c44b0012000a000c0010026001c00180050042002c3e48047162a04c45888021000a2aec0e28167025204940e0813d025a2c5a005c003000a006c00180050002004c0108b1500160ab4446878f058a0e540108005162e2c4403181f300dd002e001800100260c640038021000a002c55d83590011002e00280e1008900060038003004200140048a9900022c4c5c4865f01620084002829708420e5a000c009000a008458b829700022c64582821308420b8c55d40098042001417840078006001401083cc800b011c0028be904fe1bbc0058007002e003c0098a6d00120034091803508e5003e0038be9000a04ec00a8177007218440e681290c0e034a004c00517d2001c00b87c900161bbc13f800914da00343648473166200dc07f82cd06461b44033400d9662186434582cd0ec60e9c04d809d013e013c008400980b201ca003c00b04fe003c00980070012197432f862f17122cc400680748013001c0078013001609fc0028009058a0ab418c801d003e2cec166801914e1007e00f8b310172016200fcb890d260b441608aa0803b01d45448ac502de046a004c00900ea2a245618ac502fe02c409e83f48013004c0048687171a1a4c3058b31001b0b0401b400982ea004a003c00f001609fc5f480050246002413e86110c0e11cc3458013001a1fbc13f8005034204ec0bb816102ce00740038b2d059609c4535401d80260b1414682b7068e0cbc165400f80162fa413f80a1000a068409c813b00d2005400e813d02ee0b142398611005a007c30c86070162003c0068ac480171bbc13f8be9000a002c0098139027601a402a82db05b205dc032801500fa18443038161034a059c09481cd036200e41328023005602f403b81bf183a115c026828b063600a457e402397d200140058013027605dc00a86110c0e05840b38129039a054401c806905b20b6c02a844b00460d9c157806d183a02fc075402397d2002c0098005027605dc00a86110c0e05840b38129039a054404e800b075e004a00ec005004a01741c2807e802b001409d827f03aa00d402986b2801709fc0028297001607540f68501033600dc5b3813b0062138c1a5805902ee015a005c00b08e61a2c13f829706c2005421083c2802f) (ReplayFast.packedGroup 0 0x108003000a2a6400080070025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21028 : (runProg 6 (evenMask 217) (s21028,get4 s21028 0) p21028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h41 h50 h51 h55 h66 h67 h70 h74 h75 h82 h85 h89 h105 h114 h115 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s21028 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z5393,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1452 96),Z6560,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2352 48),Z3320⟩,⟨⟨(R u74 Z498 74),Z5628,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1647 96),(R (R Z6863 u41 41) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2646,Z3641⟩,⟨⟨(R u75 Z762 75),Z5811,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7578 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u49 Z2902 49),Z3869⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R Z6072 u70 70),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,(R u112 Z2058 112),Z3106,Z5058⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5473,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1516 u85 85),Z6608,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u48 Z2402 48),Z3378⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5689,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6986 u70 70) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u113 Z2712 113),Z3708⟩,⟨⟨(R u82 Z920 82),Z5842,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1932,(R Z7697 u89 89),Z1932,Z1932⟩,Z2978,Z4236⟩,⟨⟨(R u96 Z1229 96),(R (R Z6144 u41 41) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u74 Z2180 74),Z3152,Z5184⟩⟩,⟨⟨⟨Z309,Z5538,Z309,Z309⟩,⟨(R u96 Z1559 96),Z6664,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2434 112),Z3458⟩,⟨⟨(R u9 Z637 9),Z5731,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z7121 u41 41) u89 89) u105 105),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2775,Z3774⟩,⟨⟨Z1009,Z5871,Z1009,Z1009⟩,⟨(R Z1976 u70 70),(R (R Z7748 u41 41) u105 105),(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z3018,Z4779⟩,⟨⟨Z1307,Z6348,Z1307,Z1307⟩,(R u48 Z2255 48),Z3189,Z5280⟩⟩,⟨⟨⟨Z354,Z5569,Z354,Z354⟩,⟨(R u96 Z1605 96),(R (R Z6786 u41 41) u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2478 112),Z3524⟩,⟨⟨Z680,Z5767,Z680,Z680⟩,⟨Z1850,(R (R Z7156 u41 41) u105 105),Z1850,Z1850⟩,Z2840,Z3828⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R Z6002 u41 41) u105 105),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z2024 u119 119),(R (R Z7801 u41 41) u105 105),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3056,Z4888⟩,⟨⟨(R u75 Z1406 75),(R Z6504 u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,Z2311,Z3249,Z5335⟩⟩⟩,⟨⟨⟨⟨Z159,Z5405,Z159,Z159⟩,⟨Z1466,Z6572,Z1466,Z1466⟩,(R u48 Z2363 48),Z3331⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5646,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1652 96),(R (R Z6890 u70 70) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2650 u50 50) u51 51),Z3647⟩,⟨⟨(R u75 Z768 75),Z5815,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1906,(R (R Z7590 u41 41) u105 105),Z1906,Z1906⟩,(R u113 Z2921 113),Z3876⟩,⟨⟨(R Z1195 u85 85),(R Z6080 u70 70),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u112 Z2067 112),Z3112,Z5083⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5487,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1522 32),Z6628,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2406 48),Z3388⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5704,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z6994 u41 41) u70 70) u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2748,Z3758⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5852,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1951,(R Z7703 u89 89),Z1951,Z1951⟩,Z2988,Z4512⟩,⟨⟨(R u96 Z1241 96),Z6164,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2223,Z3156,Z5189⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5547,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1573 32),Z6684,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2453,Z3498⟩,⟨⟨Z653,Z5745,Z653,Z653⟩,⟨Z1822,(R Z7126 u89 89),Z1822,Z1822⟩,(R Z2782 u114 114),Z3799⟩,⟨⟨(R u82 Z1018 82),Z5922,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1988,(R (R Z7753 u41 41) u105 105),Z1988,Z1988⟩,Z3031,Z4822⟩,⟨⟨(R u82 (R u74 Z1347 74) 82),Z6420,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,(R u112 Z2269 112),Z3193,Z5297⟩⟩,⟨⟨⟨Z360,Z5576,Z360,Z360⟩,⟨Z1624,(R Z6830 u89 89),Z1624,Z1624⟩,(R u112 Z2482 112),Z3566⟩,⟨⟨(R u74 Z703 74),Z5781,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1858,(R (R (R Z7437 u41 41) u89 89) u105 105),Z1858,Z1858⟩,(R u55 Z2847 55),Z3842⟩,⟨⟨(R u21 Z1099 21),Z6022,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2028 u119 119),(R (R Z7821 u41 41) u105 105),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3067,Z4916⟩,⟨⟨(R u32 Z1420 32),(R Z6516 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2337,(R Z3261 u119 119),Z5339⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5416,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1483 21),(R (R Z6576 u41 41) u105 105),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u112 Z2377 112),Z3339⟩,⟨⟨(R u75 Z545 75),Z5658,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1656 96),(R (R (R Z6939 u41 41) u70 70) u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2672,Z3658⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5827,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1918,(R (R Z7612 u41 41) u105 105),Z1918,Z1918⟩,Z2946,Z3881⟩,⟨⟨(R Z1199 u119 119),Z6112,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u112 Z2074 112),Z3121,Z5137⟩⟩,⟨⟨⟨Z263,Z5518,Z263,Z263⟩,⟨(R u32 Z1533 32),(R (R Z6636 u41 41) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2410 48),Z3433⟩,⟨⟨Z621,Z5715,Z621,Z621⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R (R Z7017 u41 41) u70 70) u105 105),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R (R Z2755 u50 50) u53 53),Z3762⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5862,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1958,(R (R (R Z7712 u41 41) u89 89) u105 105),Z1958,Z1958⟩,(R Z2996 u114 114),Z4588⟩,⟨⟨(R u96 Z1247 96),Z6316,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u75 Z2234 75),Z3164,Z5211⟩⟩,⟨⟨⟨Z341,Z5555,Z341,Z341⟩,⟨(R u32 Z1577 32),Z6712,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2461 48),Z3505⟩,⟨⟨Z660,Z5749,Z660,Z660⟩,⟨Z1832,Z7131,Z1832,Z1832⟩,(R u55 Z2795 55),Z3816⟩,⟨⟨(R u82 Z1027 82),Z5946,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u55 Z1993 55),(R (R Z7777 u41 41) u105 105),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R Z3046 u115 115),Z4848⟩,⟨⟨(R u82 (R u74 Z1353 74) 82),(R (R Z6424 u41 41) u105 105),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,(R u112 Z2279 112),Z3211,Z5305⟩⟩,⟨⟨⟨Z386,Z5582,Z386,Z386⟩,⟨(R u32 Z1634 32),(R Z6834 u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u112 Z2487 112),Z3617⟩,⟨⟨(R Z721 u70 70),Z5788,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1867,(R (R Z7468 u41 41) u105 105),Z1867,Z1867⟩,Z2879,Z3855⟩,⟨⟨(R u82 Z1134 82),(R Z6030 u70 70),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u48 Z2038 48),(R (R Z7832 u41 41) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3077,Z5007⟩,⟨⟨(R u32 Z1431 32),Z6536,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R Z2344 u105 105),(R u48 (R u32 Z3280 32) 48),Z5362⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5429,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1508,Z6596,Z1508,Z1508⟩,(R u112 Z2387 112),Z3357⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5671,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6964 u41 41) u70 70) u105 105),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2676 u114 114) u115 115),Z3665⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5833,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1924,(R (R Z7617 u41 41) u105 105),Z1924,Z1924⟩,Z2962,Z4132⟩,⟨⟨(R u32 Z1216 32),Z6136,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R Z2159 u10 10) u41 41),Z3132,Z5160⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5529,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1547 96),(R (R Z6648 u41 41) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2430 112),Z3452⟩,⟨⟨Z628,Z5724,Z628,Z628⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7075 u41 41) u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2764,Z3767⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5867,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1972 u70 70),(R (R (R Z7717 u41 41) u89 89) u105 105),(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z3000,Z4720⟩,⟨⟨(R u9 Z1266 9),Z6328,(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u48 Z2248 48),Z3180,Z5263⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5562,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1599 96),(R Z6737 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2473 112),Z3515⟩,⟨⟨(R Z669 u73 73),Z5757,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1845,Z7146,Z1845,Z1845⟩,(R u55 (R (R Z2808 u51 51) u53 53) 55),Z3824⟩,⟨⟨(R u82 Z1031 82),Z5980,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2010,Z7794,Z2010,Z2010⟩,(R Z3051 u115 115),Z4863⟩,⟨⟨Z1395,Z6444,Z1395,Z1395⟩,(R u112 Z2287 112),(R u55 Z3226 55),Z5311⟩⟩,⟨⟨⟨Z404,Z5597,Z404,Z404⟩,⟨(R u96 Z1643 96),(R (R Z6841 u41 41) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2518 113),Z3632⟩,⟨⟨(R Z747 u11 11),Z5805,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1871,(R (R Z7473 u41 41) u105 105),Z1871,Z1871⟩,Z2892,Z3862⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),(R Z6062 u70 70),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,(R u48 Z2045 48),Z3101,Z5047⟩,⟨⟨(R u96 Z1445 96),(R (R Z6543 u41 41) u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2348,(R u112 (R u96 Z3306 96) 112),Z5374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5394,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u96 Z1456 96),Z6564,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2360 48),Z3322⟩,⟨⟨(R u74 Z501 74),Z5631,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1648 96),(R (R Z6864 u41 41) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2647,Z3642⟩,⟨⟨(R u75 Z763 75),Z5812,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1900,(R Z7579 u89 89),Z1900,Z1900⟩,(R u49 Z2904 49),Z3873⟩,⟨⟨(R u55 Z1167 55),(R (R (R Z6073 u41 41) u70 70) u105 105),(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u112 Z2061 112),Z3108,Z5062⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5476,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6612,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u48 Z2403 48),Z3382⟩,⟨⟨(R Z590 u11 11),Z5692,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6987 u70 70) u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u113 Z2713 113),Z3710⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5846,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1934,(R (R (R Z7698 u41 41) u89 89) u105 105),Z1934,Z1934⟩,Z2982,Z4308⟩,⟨⟨(R u96 Z1232 96),Z6148,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u74 Z2182 74),Z3153,Z5185⟩⟩,⟨⟨⟨Z310,Z5540,Z310,Z310⟩,⟨(R u96 Z1560 96),Z6668,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2435 112),Z3460⟩,⟨⟨Z646,Z5733,Z646,Z646⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7122 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2776,Z3793⟩,⟨⟨(R Z1015 u18 18),Z5872,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1977,(R (R Z7749 u41 41) u105 105),Z1977,Z1977⟩,(R Z3021 u51 51),Z4789⟩,⟨⟨(R (R Z1328 u10 10) u18 18),Z6412,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,(R u48 Z2259 48),Z3190,Z5283⟩⟩,⟨⟨⟨Z356,Z5570,Z356,Z356⟩,⟨(R u96 Z1606 96),Z6809,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2479 112),Z3525⟩,⟨⟨(R Z694 u10 10),Z5773,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1854,(R (R Z7157 u41 41) u105 105),Z1854,Z1854⟩,(R u55 Z2841 55),Z3829⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R Z6004 u41 41) u105 105),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2025,(R (R Z7802 u41 41) u105 105),Z2025,Z2025⟩,Z3060,Z4900⟩,⟨⟨(R Z1408 u89 89),(R (R (R Z6506 u41 41) u89 89) u105 105),(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2315,Z3250,Z5336⟩⟩⟩,⟨⟨⟨⟨Z160,Z5410,Z160,Z160⟩,⟨Z1479,(R (R Z6573 u41 41) u105 105),Z1479,Z1479⟩,(R u48 Z2364 48),Z3333⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5649,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1653 96),(R (R (R Z6894 u41 41) u70 70) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2651 u50 50) u51 51),Z3649⟩,⟨⟨(R u75 Z769 75),Z5816,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1907,Z7597,Z1907,Z1907⟩,(R u113 Z2924 113),Z3878⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z6084 u70 70),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u112 Z2070 112),Z3115,Z5101⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z5505,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u32 Z1523 32),(R (R Z6630 u41 41) u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2407 48),Z3394⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5706,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1749,(R (R (R Z7002 u41 41) u70 70) u105 105),Z1749,Z1749⟩,Z2749,Z3759⟩,⟨⟨Z936,Z5857,Z936,Z936⟩,⟨Z1953,(R (R (R Z7705 u41 41) u89 89) u105 105),Z1953,Z1953⟩,Z2991,Z4536⟩,⟨⟨(R u96 Z1242 96),Z6300,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u75 Z2224 75),Z3157,Z5191⟩⟩,⟨⟨⟨Z328,Z5548,Z328,Z328⟩,⟨(R u32 Z1574 32),Z6704,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2456 48),Z3500⟩,⟨⟨Z654,Z5746,Z654,Z654⟩,⟨Z1824,(R Z7127 u89 89),Z1824,Z1824⟩,(R Z2783 u114 114),Z3800⟩,⟨⟨(R u82 Z1019 82),(R (R Z5926 u41 41) u105 105),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u55 Z1989 55),(R (R Z7769 u41 41) u105 105),(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z3032,Z4825⟩,⟨⟨(R u82 Z1348 82),(R (R Z6421 u41 41) u105 105),(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u112 Z2273 112),Z3207,Z5298⟩⟩,⟨⟨⟨Z377,Z5579,Z377,Z377⟩,⟨(R u32 Z1628 32),(R Z6831 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2483 112),Z3613⟩,⟨⟨(R u74 Z704 74),Z5782,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1860,(R (R Z7446 u41 41) u105 105),Z1860,Z1860⟩,Z2852,Z3847⟩,⟨⟨(R u21 Z1103 21),Z6024,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2029 u119 119),(R (R Z7824 u41 41) u105 105),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3068,Z4932⟩,⟨⟨(R u32 Z1425 32),(R Z6524 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2341,(R Z3262 u119 119),Z5353⟩⟩⟩,⟨⟨⟨⟨Z185,Z5417,Z185,Z185⟩,⟨(R u21 Z1484 21),Z6580,(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2378 112),Z3341⟩,⟨⟨(R u75 Z548 75),Z5662,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1657 96),(R Z6940 u70 70),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2673,Z3660⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5830,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1920,(R (R Z7613 u41 41) u105 105),Z1920,Z1920⟩,Z2947,Z3885⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z6118,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u112 Z2076 112),(R Z3127 u53 53),Z5143⟩⟩,⟨⟨⟨Z267,Z5519,Z267,Z267⟩,⟨(R u32 Z1534 32),(R (R Z6642 u41 41) u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2411 48),Z3434⟩,⟨⟨Z622,Z5716,Z622,Z622⟩,⟨Z1765,(R (R (R Z7019 u41 41) u70 70) u105 105),Z1765,Z1765⟩,(R (R Z2756 u50 50) u53 53),Z3763⟩,⟨⟨Z967,Z5864,Z967,Z967⟩,⟨Z1962,(R (R (R Z7713 u41 41) u89 89) u105 105),Z1962,Z1962⟩,(R Z2997 u114 114),Z4592⟩,⟨⟨Z1255,Z6320,Z1255,Z1255⟩,(R u75 Z2235 75),Z3165,Z5217⟩⟩,⟨⟨⟨Z342,Z5557,Z342,Z342⟩,⟨(R u32 Z1578 32),(R (R Z6720 u70 70) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2465 48),Z3506⟩,⟨⟨Z664,Z5750,Z664,Z664⟩,⟨Z1834,(R (R Z7138 u41 41) u105 105),Z1834,Z1834⟩,(R u55 Z2796 55),Z3820⟩,⟨⟨(R u82 Z1028 82),(R Z5954 u70 70),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u55 Z1996 55),(R (R Z7779 u41 41) u105 105),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R Z3047 u115 115),Z4850⟩,⟨⟨Z1360,Z6428,Z1360,Z1360⟩,(R u112 Z2280 112),(R u55 Z3222 55),Z5306⟩⟩,⟨⟨⟨(R Z400 u70 70),Z5584,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u32 Z1636 32),(R Z6836 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3618⟩,⟨⟨Z724,Z5792,Z724,Z724⟩,⟨Z1868,(R (R Z7469 u41 41) u105 105),Z1868,Z1868⟩,(R Z2888 u119 119),Z3859⟩,⟨⟨(R u82 Z1139 82),(R Z6032 u70 70),(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R u48 Z2039 48),Z3078,Z5028⟩,⟨⟨(R u32 Z1432 32),Z6540,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2345,(R u48 (R u32 Z3283 32) 48),Z5368⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5430,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6600,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2388 112),Z3359⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5679,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6983 u70 70) u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2677 u114 114) u115 115),Z3668⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5834,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1927,(R Z7688 u89 89),Z1927,Z1927⟩,Z2965,Z4152⟩,⟨⟨(R u32 Z1218 32),Z6138,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R Z2162 u10 10),Z3133,Z5164⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5530,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1556 96),(R (R Z6650 u41 41) u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2431 112),Z3454⟩,⟨⟨(R u9 Z630 9),Z5727,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7100 u41 41) u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2769,Z3769⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5868,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1973 u70 70),(R Z7718 u89 89),(R Z1973 u70 70),(R Z1973 u70 70)⟩,Z3005,Z4728⟩,⟨⟨(R u9 Z1270 9),Z6332,(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u48 Z2249 48),Z3181,Z5266⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5563,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1600 96),Z6738,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2474 112),Z3517⟩,⟨⟨(R Z670 u73 73),Z5760,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1846,(R (R Z7152 u41 41) u105 105),Z1846,Z1846⟩,(R u55 (R (R Z2809 u51 51) u53 53) 55),Z3825⟩,⟨⟨Z1040,Z5992,Z1040,Z1040⟩,⟨Z2014,(R (R Z7797 u41 41) u105 105),Z2014,Z2014⟩,Z3052,Z4867⟩,⟨⟨(R u75 Z1403 75),Z6448,(R u75 Z1403 75),(R u75 Z1403 75)⟩,Z2295,(R u55 Z3228 55),Z5312⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5603,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1644 96),(R (R Z6849 u41 41) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3633⟩,⟨⟨Z748,Z5807,Z748,Z748⟩,⟨Z1873,Z7478,Z1873,Z1873⟩,Z2893,Z3863⟩,⟨⟨(R u21 Z1160 21),(R Z6064 u70 70),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2047 48),Z3103,Z5053⟩,⟨⟨(R u96 Z1446 96),(R (R Z6544 u41 41) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2349 48),(R u112 (R u96 Z3309 96) 112),Z5376⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5396,Z141,Z141⟩,⟨(R u96 Z1457 96),Z6568,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2361 48),Z3326⟩,⟨⟨(R u74 Z504 74),Z5637,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1650 96),(R (R Z6866 u41 41) u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2648,Z3644⟩,⟨⟨Z764,Z5813,Z764,Z764⟩,⟨Z1901,(R (R (R Z7581 u41 41) u89 89) u105 105),Z1901,Z1901⟩,(R u49 Z2908 49),Z3874⟩,⟨⟨Z1180,(R (R (R Z6074 u41 41) u70 70) u105 105),Z1180,Z1180⟩,(R u112 Z2064 112),Z3109,Z5068⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5480,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6620,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u48 Z2404 48),Z3384⟩,⟨⟨(R Z591 u10 10),Z5701,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6989 u70 70) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2724 113),Z3733⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5849,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1943,(R Z7699 u89 89),Z1943,Z1943⟩,Z2984,Z4364⟩,⟨⟨(R u96 Z1236 96),Z6152,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2183 u105 105),Z3154,Z5186⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5541,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1561 96),Z6672,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2436 112),Z3462⟩,⟨⟨Z647,Z5743,Z647,Z647⟩,⟨Z1818,(R Z7123 u89 89),Z1818,Z1818⟩,Z2780,Z3794⟩,⟨⟨(R u82 Z1016 82),(R Z5879 u70 70),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1978,(R (R Z7751 u41 41) u105 105),Z1978,Z1978⟩,(R Z3023 u51 51),Z4812⟩,⟨⟨(R Z1330 u10 10),Z6416,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u48 Z2260 48),Z3191,Z5287⟩⟩,⟨⟨⟨Z357,Z5571,Z357,Z357⟩,⟨(R u96 Z1607 96),(R (R Z6811 u41 41) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2480 112),Z3561⟩,⟨⟨Z695,Z5775,Z695,Z695⟩,⟨Z1856,Z7171,Z1856,Z1856⟩,(R u55 Z2843 55),Z3830⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z6008,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z2026 u119 119),(R (R Z7818 u41 41) u105 105),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3061,Z4902⟩,⟨⟨(R u32 Z1414 32),(R (R (R Z6508 u41 41) u89 89) u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R Z2318 u41 41),Z3253,Z5337⟩⟩⟩,⟨⟨⟨⟨Z161,Z5411,Z161,Z161⟩,⟨(R u21 Z1480 21),(R (R Z6574 u41 41) u105 105),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2375 112),Z3335⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5651,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1654 96),(R Z6895 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2652 u50 50) u51 51),Z3651⟩,⟨⟨Z774,Z5824,Z774,Z774⟩,⟨Z1911,(R (R Z7598 u41 41) u105 105),Z1911,Z1911⟩,(R u113 Z2930 113),Z3879⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R Z6092 u70 70),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u112 Z2071 112),Z3117,Z5107⟩⟩,⟨⟨⟨Z261,Z5508,Z261,Z261⟩,⟨(R u32 Z1531 32),(R (R Z6632 u41 41) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2408 48),Z3395⟩,⟨⟨Z618,Z5707,Z618,Z618⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R (R Z7009 u41 41) u70 70) u105 105),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z2750,Z3760⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5859,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1955,(R Z7706 u89 89),Z1955,Z1955⟩,(R Z2993 u114 114),Z4560⟩,⟨⟨(R u96 Z1244 96),(R Z6308 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2232,Z3158,Z5192⟩⟩,⟨⟨⟨Z330,Z5550,Z330,Z330⟩,⟨(R u32 Z1575 32),Z6708,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2457 48),Z3501⟩,⟨⟨Z658,Z5747,Z658,Z658⟩,⟨Z1828,Z7129,Z1828,Z1828⟩,(R Z2785 u114 114),Z3810⟩,⟨⟨Z1022,Z5930,Z1022,Z1022⟩,⟨Z1990,Z7770,Z1990,Z1990⟩,Z3035,Z4829⟩,⟨⟨(R u82 (R u74 Z1350 74) 82),(R (R Z6422 u41 41) u105 105),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,(R u112 Z2274 112),Z3208,Z5303⟩⟩,⟨⟨⟨Z378,Z5580,Z378,Z378⟩,⟨(R u32 Z1629 32),(R (R (R Z6832 u41 41) u89 89) u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2484 112),Z3615⟩,⟨⟨Z707,Z5785,Z707,Z707⟩,⟨Z1865,(R (R Z7454 u41 41) u105 105),Z1865,Z1865⟩,Z2853,Z3852⟩,⟨⟨(R u21 Z1104 21),Z6026,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u48 Z2032 48),(R (R Z7830 u41 41) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3074,Z4971⟩,⟨⟨(R u32 Z1426 32),(R Z6528 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R Z2342 u105 105),Z3264,Z5359⟩⟩⟩,⟨⟨⟨⟨Z186,Z5423,Z186,Z186⟩,⟨(R u21 Z1486 21),Z6584,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2385 112),Z3351⟩,⟨⟨(R u75 Z557 75),Z5668,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1658 96),(R (R Z6960 u70 70) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2674,Z3661⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5831,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1922,(R (R Z7615 u41 41) u105 105),Z1922,Z1922⟩,Z2958,Z3886⟩,⟨⟨(R u32 Z1210 32),Z6120,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2136,(R Z3130 u53 53),Z5146⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5525,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1535 32),(R (R Z6644 u41 41) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2428 112),Z3436⟩,⟨⟨(R u9 Z624 9),Z5720,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1770,(R (R (R Z7020 u41 41) u70 70) u105 105),Z1770,Z1770⟩,(R (R Z2757 u50 50) u53 53),Z3764⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5865,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1967,(R (R (R Z7715 u41 41) u89 89) u105 105),Z1967,Z1967⟩,(R Z2998 u114 114),Z4620⟩,⟨⟨(R u9 Z1257 9),(R (R Z6322 u41 41) u105 105),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R Z2236 u105 105),Z3166,Z5242⟩⟩,⟨⟨⟨Z346,Z5558,Z346,Z346⟩,⟨(R u32 Z1581 32),(R (R (R Z6724 u41 41) u70 70) u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2471 48),Z3510⟩,⟨⟨(R Z665 u73 73),Z5751,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1840,Z7139,Z1840,Z1840⟩,(R u55 Z2797 55),Z3821⟩,⟨⟨(R u82 Z1029 82),(R Z5956 u70 70),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u55 Z1997 55),(R (R Z7780 u41 41) u105 105),(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R Z3049 u115 115),Z4854⟩,⟨⟨Z1375,Z6432,Z1375,Z1375⟩,(R u112 Z2285 112),Z3224,Z5308⟩⟩,⟨⟨⟨(R Z401 u70 70),Z5585,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u32 Z1639 32),(R Z6837 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u113 Z2515 113),Z3619⟩,⟨⟨Z740,Z5794,Z740,Z740⟩,⟨Z1869,(R (R Z7471 u41 41) u105 105),Z1869,Z1869⟩,(R Z2890 u119 119),Z3860⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z6050 u70 70),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u48 Z2041 48),Z3080,Z5035⟩,⟨⟨(R u96 Z1440 96),(R (R Z6541 u41 41) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R Z2346 u105 105),(R u48 (R u32 Z3284 32) 48),Z5371⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5453,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6602 u41 41) u105 105),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2389 112),Z3372⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5681,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1712,(R (R Z6984 u70 70) u89 89),Z1712,Z1712⟩,(R (R Z2678 u114 114) u115 115),Z3670⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5836,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1930,(R (R (R Z7690 u41 41) u89 89) u105 105),Z1930,Z1930⟩,(R Z2967 u50 50),Z4164⟩,⟨⟨(R u32 Z1219 32),Z6140,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u74 Z2177 74),Z3137,Z5177⟩⟩,⟨⟨⟨Z300,Z5534,Z300,Z300⟩,⟨(R u96 Z1557 96),(R (R Z6652 u41 41) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2432 112),Z3455⟩,⟨⟨(R u9 Z631 9),Z5728,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1796,(R Z7119 u89 89),Z1796,Z1796⟩,Z2770,Z3771⟩,⟨⟨Z989,Z5869,Z989,Z989⟩,⟨(R Z1974 u70 70),(R (R Z7734 u41 41) u105 105),(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z3006,Z4732⟩,⟨⟨(R u9 Z1273 9),Z6340,(R u9 Z1273 9),(R u9 Z1273 9)⟩,(R u48 Z2253 48),Z3182,Z5267⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5564,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1603 96),(R (R Z6741 u41 41) u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2475 112),Z3519⟩,⟨⟨Z671,Z5764,Z671,Z671⟩,⟨Z1847,(R (R Z7153 u41 41) u105 105),Z1847,Z1847⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z3826⟩,⟨⟨(R u21 Z1044 21),Z5996,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2016,(R (R Z7798 u41 41) u105 105),Z2016,Z2016⟩,Z3054,Z4875⟩,⟨⟨Z1404,(R Z6496 u89 89),Z1404,Z1404⟩,Z2303,(R u55 Z3229 55),Z5330⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5616,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1645 96),(R (R Z6856 u41 41) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2628,Z3635⟩,⟨⟨(R Z749 u11 11),Z5809,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7482,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u49 Z2895 49),Z3866⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),(R Z6066 u70 70),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,(R u48 Z2048 48),Z3104,Z5055⟩,⟨⟨(R u96 Z1450 96),Z6548,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2350 48),(R u112 (R u96 Z3310 96) 112),Z5381⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5404,Z158,Z158⟩,⟨(R u96 Z1458 96),Z6570,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2362 48),Z3328⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5643,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1651 96),(R (R Z6867 u41 41) u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2649 u50 50) u51 51),Z3645⟩,⟨⟨Z766,Z5814,Z766,Z766⟩,⟨Z1905,(R Z7582 u89 89),Z1905,Z1905⟩,(R u49 Z2911 49),Z3875⟩,⟨⟨Z1191,(R (R (R Z6076 u41 41) u70 70) u105 105),Z1191,Z1191⟩,(R u112 Z2065 112),Z3111,Z5072⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5484,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1520 32),Z6624,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2405 48),Z3385⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5702,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6990 u70 70) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2734,Z3756⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5851,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1945,(R Z7702 u89 89),Z1945,Z1945⟩,Z2985,Z4392⟩,⟨⟨(R u96 Z1238 96),Z6160,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2189,Z3155,Z5188⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5543,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1570,Z6680,Z1570,Z1570⟩,(R u112 Z2437 112),Z3467⟩,⟨⟨Z652,Z5744,Z652,Z652⟩,⟨Z1821,(R Z7125 u89 89),Z1821,Z1821⟩,(R Z2781 u114 114),Z3795⟩,⟨⟨(R u82 Z1017 82),Z5914,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u55 Z1980 55),(R (R Z7752 u41 41) u105 105),(R u55 Z1980 55),(R u55 Z1980 55)⟩,(R Z3025 u51 51),Z4818⟩,⟨⟨(R (R Z1333 u10 10) u18 18),Z6418,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,(R u48 Z2261 48),Z3192,Z5293⟩⟩,⟨⟨⟨Z359,Z5574,Z359,Z359⟩,⟨(R u96 Z1608 96),(R Z6829 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2481 112),Z3564⟩,⟨⟨(R Z697 u10 10),Z5776,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1857,(R (R Z7416 u41 41) u105 105),Z1857,Z1857⟩,(R u55 Z2846 55),Z3831⟩,⟨⟨Z1095,Z6020,Z1095,Z1095⟩,⟨(R Z2027 u119 119),(R (R Z7820 u41 41) u105 105),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3066,Z4903⟩,⟨⟨(R u32 Z1419 32),(R Z6512 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2331,Z3260,Z5338⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5414,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1481 21),(R (R Z6575 u41 41) u105 105),(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R u112 Z2376 112),Z3337⟩,⟨⟨(R u75 Z544 75),Z5652,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1655 96),(R Z6898 u70 70),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2671,Z3656⟩,⟨⟨Z777,Z5825,Z777,Z777⟩,⟨Z1913,(R (R Z7605 u41 41) u105 105),Z1913,Z1913⟩,(R (R Z2942 u89 89) u105 105),Z3880⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z6100 u70 70),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u112 Z2073 112),Z3118,Z5114⟩⟩,⟨⟨⟨Z262,Z5514,Z262,Z262⟩,⟨(R u32 Z1532 32),(R (R Z6634 u41 41) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2409 48),Z3397⟩,⟨⟨(R u9 Z619 9),Z5712,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R (R Z7016 u41 41) u70 70) u105 105),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z2754,Z3761⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5861,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1956,(R Z7707 u89 89),Z1956,Z1956⟩,(R Z2994 u114 114),Z4584⟩,⟨⟨(R u96 Z1245 96),Z6312,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u75 Z2233 75),Z3163,Z5203⟩⟩,⟨⟨⟨Z340,Z5554,Z340,Z340⟩,⟨(R u32 Z1576 32),Z6710,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2458 48),Z3503⟩,⟨⟨Z659,Z5748,Z659,Z659⟩,⟨Z1830,(R (R Z7130 u41 41) u105 105),Z1830,Z1830⟩,(R Z2786 u114 114),Z3813⟩,⟨⟨Z1025,Z5942,Z1025,Z1025⟩,⟨(R u55 Z1991 55),(R (R Z7776 u41 41) u105 105),(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z3041,Z4837⟩,⟨⟨(R u82 Z1351 82),(R (R Z6423 u41 41) u105 105),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u112 Z2275 112),Z3210,Z5304⟩⟩,⟨⟨⟨Z379,Z5581,Z379,Z379⟩,⟨(R u32 Z1632 32),(R Z6833 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2485 112),Z3616⟩,⟨⟨(R u74 Z716 74),Z5787,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1866,(R (R Z7461 u41 41) u105 105),Z1866,Z1866⟩,Z2866,Z3854⟩,⟨⟨(R u21 Z1105 21),Z6028,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2035 48),(R (R Z7831 u41 41) u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3075,Z5001⟩,⟨⟨(R u32 Z1430 32),(R Z6532 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R Z2343 u105 105),(R u48 (R u32 Z3274 32) 48),Z5360⟩⟩⟩,⟨⟨⟨⟨Z187,Z5427,Z187,Z187⟩,⟨Z1502,Z6592,Z1502,Z1502⟩,(R u112 Z2386 112),Z3352⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5669,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6962 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2675 u114 114) u115 115),Z3663⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5832,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1923,(R (R Z7616 u41 41) u105 105),Z1923,Z1923⟩,Z2959,Z4044⟩,⟨⟨(R u32 Z1215 32),Z6134,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2158 u10 10) u41 41),(R Z3131 u53 53),Z5147⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5526,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1546 96),(R (R Z6646 u41 41) u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2429 112),Z3437⟩,⟨⟨(R u9 Z625 9),Z5723,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z7021 u41 41) u70 70) u105 105),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z2759 u50 50) u53 53),Z3765⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5866,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1971,(R (R (R Z7716 u41 41) u89 89) u105 105),Z1971,Z1971⟩,Z2999,Z4644⟩,⟨⟨(R u9 Z1260 9),(R (R Z6324 u41 41) u105 105),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u48 Z2243 48),Z3167,Z5253⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5561,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1582 32),(R Z6728 u70 70),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2472 112),Z3512⟩,⟨⟨(R Z667 u73 73),Z5752,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1844,(R (R Z7145 u41 41) u105 105),Z1844,Z1844⟩,(R u55 Z2807 55),Z3823⟩,⟨⟨(R u82 Z1030 82),Z5972,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2004,(R (R Z7781 u41 41) u105 105),Z2004,Z2004⟩,(R Z3050 u115 115),Z4857⟩,⟨⟨(R u75 Z1394 75),Z6440,(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 Z2286 112),(R u55 Z3225 55),Z5309⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5586,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1642 32),Z6840,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2516 113),Z3620⟩,⟨⟨(R Z746 u11 11),Z5801,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1870,(R (R Z7472 u41 41) u105 105),Z1870,Z1870⟩,(R Z2891 u119 119),Z3861⟩,⟨⟨Z1148,(R Z6052 u70 70),Z1148,Z1148⟩,(R u48 Z2044 48),Z3081,Z5041⟩,⟨⟨(R u96 Z1444 96),(R (R Z6542 u41 41) u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R Z2347 u105 105),(R u112 (R u96 Z3300 96) 112),Z5372⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5459,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1515 u89 89),(R (R Z6604 u41 41) u105 105),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2390 112),Z3375⟩,⟨⟨Z565,Z5684,Z565,Z565⟩,⟨Z1723,(R (R (R (R Z6985 u41 41) u70 70) u89 89) u105 105),Z1723,Z1723⟩,(R Z2680 u114 114),Z3672⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5837,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1931,(R Z7691 u89 89),Z1931,Z1931⟩,(R Z2970 u50 50),Z4184⟩,⟨⟨(R u32 Z1221 32),(R (R Z6142 u41 41) u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u74 Z2178 74),Z3150,Z5183⟩⟩,⟨⟨⟨Z308,Z5537,Z308,Z308⟩,⟨(R u96 Z1558 96),Z6656,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2433 112),Z3456⟩,⟨⟨Z634,Z5730,Z634,Z634⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7120 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2774,Z3773⟩,⟨⟨Z999,Z5870,Z999,Z999⟩,⟨(R Z1975 u70 70),(R (R Z7741 u41 41) u105 105),(R Z1975 u70 70),(R Z1975 u70 70)⟩,Z3009,Z4767⟩,⟨⟨(R Z1276 u17 17),Z6344,(R Z1276 u17 17),(R Z1276 u17 17)⟩,(R u48 Z2254 48),Z3184,Z5272⟩⟩,⟨⟨⟨Z353,Z5565,Z353,Z353⟩,⟨(R u96 Z1604 96),Z6742,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2476 112),Z3521⟩,⟨⟨Z679,Z5765,Z679,Z679⟩,⟨Z1848,(R (R Z7155 u41 41) u105 105),Z1848,Z1848⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3827⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6000,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2021,(R (R Z7800 u41 41) u105 105),Z2021,Z2021⟩,Z3055,Z4882⟩,⟨⟨(R u75 Z1405 75),(R Z6500 u89 89),(R u75 Z1405 75),(R u75 Z1405 75)⟩,Z2309,Z3234,Z5332⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5624,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1646 96),Z6860,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2645,Z3639⟩,⟨⟨(R u75 Z761 75),Z5810,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7486,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u49 Z2898 49),Z3868⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),(R Z6068 u70 70),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,(R u48 Z2050 48),Z3105,Z5056⟩,⟨⟨(R u96 Z1451 96),Z6552,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2351 48),Z3318,Z5389⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21028 ok21028)
