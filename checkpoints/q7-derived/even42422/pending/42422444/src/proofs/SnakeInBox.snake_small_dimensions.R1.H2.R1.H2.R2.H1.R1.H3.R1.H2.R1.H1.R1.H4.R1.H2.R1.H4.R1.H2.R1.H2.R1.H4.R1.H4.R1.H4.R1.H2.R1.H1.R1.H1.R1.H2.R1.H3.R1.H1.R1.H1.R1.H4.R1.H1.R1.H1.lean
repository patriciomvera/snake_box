import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s11427 : Store4 := (node (node (node (node (node (lf 90117) (lf 14027448463) (lf 107763280150566) (lf 90117)) (node (lf 10404368998033204142090) (lf 16980353229) (lf 9002758783581515202574) (lf 10404368998033204142090)) (node (lf 855780697969049742) (lf 1121531562716496056) (lf 134154512400466) (lf 855780697969049742)) (node (lf 12685058205) (lf 3162451) (lf 12685058205) (lf 12685058205))) (node (node (lf 13356032135) (lf 185823505596499) (lf 115462009143366) (lf 13356032135)) (node (lf 1351717) (lf 122060556402896) (lf 9076842997451894620174) (lf 1351717)) (node (lf 133053390700723) (lf 3227907) (lf 133053390700723) (lf 133053390700723)) (node (lf 1548473) (lf 3187075) (lf 1548473) (lf 1548473))) (node (node (lf 113811198697607) (lf 16443416773) (lf 7748272099076415275020) (lf 113811198697607)) (node (lf 1035927981531660455) (lf 15503777959) (lf 7305793448880598712356) (lf 1035927981531660455)) (node (lf 135802102669479) (lf 3522841) (lf 135802102669479) (lf 135802102669479)) (node (lf 179225630408775) (lf 90169349013516) (lf 179225630408775) (lf 179225630408775))) (node (node (lf 3691241497) (lf 14564368537) (lf 9076842996352382992396) (lf 3691241497)) (node (lf 1523886) (lf 2023667) (lf 108863597101106) (lf 1523886)) (node (lf 12416524441) (lf 3277107) (lf 12416524441) (lf 12416524441)) (node (lf 128107668906181) (lf 1163278) (lf 128107668906181) (lf 128107668906181)))) (node (node (node (lf 1089541) (lf 999913480378695822) (lf 134151559610406) (lf 1089541)) (node (lf 119859250954395) (lf 17114587355) (lf 97866064740366) (lf 119859250954395)) (node (lf 11879702697) (lf 138554707230906) (lf 11879702697) (lf 11879702697)) (node (lf 1564735) (lf 3293523) (lf 1564735) (lf 1564735))) (node (node (lf 95117487743109) (lf 133055538446547) (lf 135253218738246) (lf 95117487743109)) (node (lf 1315079681447600132) (lf 16242229476) (lf 7748434236359582302234) (lf 1315079681447600132)) (node (lf 12148170917) (lf 3326211) (lf 12148170917) (lf 12148170917)) (node (lf 1613893) (lf 6641539518842936737816) (lf 1613893) (lf 1613893))) (node (node (lf 927837190414786694) (lf 5839151175) (lf 7231817308207136849932) (lf 927837190414786694)) (node (lf 1384489) (lf 136904835915945) (lf 9076689887159191650340) (lf 1384489)) (node (lf 1107986675685277862) (lf 3195173) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 963883583378350214) (lf 127552744914956) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 152837887868952) (lf 52232909905947) (lf 7748326143371455447054) (lf 152837887868952)) (node (lf 12684992677) (lf 9150688575524852891828) (lf 8560181070686570725444) (lf 12684992677)) (node (lf 33539064487963) (lf 3391797) (lf 33539064487963) (lf 33539064487963)) (node (lf 1786060) (lf 108861986488346) (lf 1786060) (lf 1786060)))) (node (node (node (lf 1155205) (lf 14027448465) (lf 127555295051826) (lf 1155205)) (node (lf 12684861581) (lf 14966972575) (lf 7748524301755060109326) (lf 12684861581)) (node (lf 16174686377) (lf 2089087) (lf 16174686377) (lf 16174686377)) (node (lf 17114325179) (lf 3539297) (lf 17114325179) (lf 17114325179))) (node (node (lf 918820095555379332) (lf 64327135158341) (lf 134155988795496) (lf 918820095555379332)) (node (lf 1026915284316102788) (lf 16443547845) (lf 8560235090792355086362) (lf 1026915284316102788)) (node (lf 16443154597) (lf 3244303) (lf 16443154597) (lf 16443154597)) (node (lf 1459212463588810756) (lf 7896026205547059920926) (lf 1459212463588810756) (lf 1459212463588810756))) (node (node (lf 114361021636748) (lf 1108004270019068102) (lf 9076545758776975998988) (lf 114361021636748)) (node (lf 128104447402149) (lf 9150666052578913616040) (lf 108862791794726) (lf 128104447402149)) (node (lf 3825639465) (lf 3211559) (lf 3825639465) (lf 3825639465)) (node (lf 1646665) (lf 84671925010446) (lf 1646665) (lf 1646665))) (node (node (lf 153937533927449) (lf 1827035) (lf 7305649321597894688782) (lf 153937533927449)) (node (lf 1433647) (lf 9372063017957968232630) (lf 9076743947946906239044) (lf 1433647)) (node (lf 1564859) (lf 3293509) (lf 1564859) (lf 1564859)) (node (lf 14027432077) (lf 134150754304026) (lf 14027432077) (lf 14027432077)))) (node (node (node (lf 1613957) (lf 50033618231379) (lf 115461874925636) (lf 1613957)) (node (lf 122056462254222) (lf 1827033) (lf 9076689875064563744782) (lf 122056462254222)) (node (lf 168229171789875) (lf 3162371) (lf 168229171789875) (lf 168229171789875)) (node (lf 17114325151) (lf 3252619) (lf 17114325151) (lf 17114325151))) (node (node (lf 9961593097067841052682) (lf 14295916741) (lf 135256305746036) (lf 9961593097067841052682)) (node (lf 161631296618535) (lf 15638257863) (lf 134150754304026) (lf 161631296618535)) (node (lf 3691405351) (lf 3293463) (lf 3691405351) (lf 3691405351)) (node (lf 1026932878649892996) (lf 7896161326730020814902) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 116558702772356) (lf 16711885015) (lf 9076689873965052117004) (lf 116558702772356)) (node (lf 1044936280432255142) (lf 16175136944) (lf 134151559610406) (lf 1044936280432255142)) (node (lf 12416639129) (lf 3408169) (lf 12416639129) (lf 12416639129)) (node (lf 114912455614661) (lf 107761669537806) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 50029859659787) (lf 14832853197) (lf 9002749776382260445198) (lf 50029859659787)) (node (lf 12819226791) (lf 66528440393833) (lf 9076843028238220197958) (lf 12819226791)) (node (lf 4094124085) (lf 3227975) (lf 4094124085) (lf 4094124085)) (node (lf 990906280989720716) (lf 127554355527716) (lf 990906280989720716) (lf 990906280989720716))))) (node (node (node (node (lf 17314168836) (lf 14966972615) (lf 108862791794726) (lf 17314168836)) (node (lf 10404369013426501148682) (lf 14832738461) (lf 9076545759876487626766) (lf 10404369013426501148682)) (node (lf 3288719401) (lf 16980336827) (lf 135254024044626) (lf 3288719401)) (node (lf 16980091061) (lf 3195219) (lf 16980091061) (lf 16980091061))) (node (node (lf 1006739467) (lf 119861130461395) (lf 127556637229126) (lf 1006739467)) (node (lf 29139809902597) (lf 1892581) (lf 134149948997646) (lf 29139809902597)) (node (lf 1482805) (lf 3260675) (lf 1482805) (lf 1482805)) (node (lf 1548465) (lf 3219847) (lf 1548465) (lf 1548465))) (node (node (lf 113811198828687) (lf 9003002018649834406084) (lf 78074720927756) (lf 113811198828687)) (node (lf 1035923583082487942) (lf 1908841) (lf 8560181053094384680996) (lf 1035923583082487942)) (node (lf 135802505322663) (lf 3244315) (lf 135802505322663) (lf 135802505322663)) (node (lf 179226167279687) (lf 91268860657676) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 5838921753) (lf 16711885001) (lf 134149814779916) (lf 5838921753)) (node (lf 1417261) (lf 1990867) (lf 9002902918560800620594) (lf 1417261)) (node (lf 16711622825) (lf 3309875) (lf 16711622825) (lf 16711622825)) (node (lf 1044953874766045382) (lf 134149948997646) (lf 1044953874766045382) (lf 1044953874766045382)))) (node (node (node (lf 2483134469) (lf 7583965201) (lf 135251071254566) (lf 2483134469)) (node (lf 119859250970779) (lf 14967070879) (lf 7305793436785970806798) (lf 119859250970779)) (node (lf 11879702673) (lf 139654218858682) (lf 11879702673) (lf 11879702673)) (node (lf 12819325111) (lf 3342675) (lf 12819325111) (lf 12819325111))) (node (node (lf 112711552835717) (lf 1744981) (lf 127557442535506) (lf 112711552835717)) (node (lf 125906229502117) (lf 16443580645) (lf 97866870046746) (lf 125906229502117)) (node (lf 12416622757) (lf 3350935) (lf 12416622757) (lf 12416622757)) (node (lf 42336097181701) (lf 7896017195049270280216) (lf 42336097181701) (lf 42336097181701))) (node (node (lf 927837191354310790) (lf 7986667603) (lf 7748326142271943819276) (lf 927837191354310790)) (node (lf 57727112241189) (lf 9150666052579048063176) (lf 115459727441956) (lf 57727112241189)) (node (lf 1107989974220161190) (lf 3309861) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1035941177416278150) (lf 1146892) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 152837888065560) (lf 14832853203) (lf 84671925010446) (lf 152837888065560)) (node (lf 11611185293) (lf 9298262528114529304756) (lf 108864805060676) (lf 11611185293)) (node (lf 1414164371881811994) (lf 3359035) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1786062) (lf 115459056353306) (lf 1786062) (lf 1786062)))) (node (node (node (lf 11074117765) (lf 14027432137) (lf 1458226) (lf 11074117765)) (node (lf 990895282651873420) (lf 17114587295) (lf 8560181040999756775438) (lf 990895282651873420)) (node (lf 1466419) (lf 17114783967) (lf 1466419) (lf 1466419)) (node (lf 12819292335) (lf 3178857) (lf 12819292335) (lf 12819292335))) (node (node (lf 918828891648401540) (lf 119311307530437) (lf 135255500439656) (lf 918828891648401540)) (node (lf 1026919682362613892) (lf 16443547813) (lf 115459056353306) (lf 1026919682362613892)) (node (lf 9002857885867424759972) (lf 3440913) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1459212463857246212) (lf 8855256897381701435422) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 14295474329) (lf 1108007568553951430) (lf 7748524300655548481548) (lf 14295474329)) (node (lf 128105521160359) (lf 925775) (lf 9076743931454231822374) (lf 128105521160359)) (node (lf 8120639513) (lf 3260711) (lf 8120639513) (lf 8120639513)) (node (lf 44535120453701) (lf 90169483231246) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 1269787) (lf 1794259) (lf 7748371179367729233934) (lf 1269787)) (node (lf 3154436111) (lf 9150697582724241866934) (lf 115462009143366) (lf 3154436111)) (node (lf 12550824091) (lf 3342661) (lf 12550824091) (lf 12550824091)) (node (lf 14832738501) (lf 91270471270436) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 13221798021) (lf 1522266157846528083) (lf 127556503011396) (lf 13221798021)) (node (lf 122058542669978) (lf 1827025) (lf 115458251046926) (lf 122058542669978)) (node (lf 168229171806259) (lf 3187075) (lf 168229171806259) (lf 168229171806259)) (node (lf 1564861) (lf 3277175) (lf 1564861) (lf 1564861))) (node (node (lf 9961593105864873598986) (lf 134704738771141) (lf 6051171644292049518604) (lf 9961593105864873598986)) (node (lf 161631833489447) (lf 15638257831) (lf 91270471270436) (lf 161631833489447)) (node (lf 65424633258023) (lf 3326231) (lf 65424633258023) (lf 65424633258023)) (node (lf 1026937276696404100) (lf 8043744286519220420662) (lf 1026937276696404100) (lf 1026937276696404100))) (node (node (lf 116560313417880) (lf 14564384921) (lf 8560235083095773691916) (lf 116560313417880)) (node (lf 12550791341) (lf 16174940336) (lf 9076897053841562697766) (lf 12550791341)) (node (lf 12416622761) (lf 3506473) (lf 12416622761) (lf 12416622761)) (node (lf 119310502125765) (lf 108861181181966) (lf 119310502125765) (lf 119310502125765))) (node (node (lf 50031738740763) (lf 16980353243) (lf 9076536752677232869390) (lf 50031738740763)) (node (lf 11745419407) (lf 13872496543863466033208) (lf 134153707094086) (lf 11745419407)) (node (lf 12685107381) (lf 3260743) (lf 12685107381) (lf 12685107381)) (node (lf 1695823) (lf 1343524) (lf 1695823) (lf 1695823))))) (node (node (node (node (lf 1106053) (lf 13893165199) (lf 127554489745446) (lf 1106053)) (node (lf 119857371906203) (lf 14967070935) (lf 7231925395697705566222) (lf 119857371906203)) (node (lf 3288719377) (lf 139654890143930) (lf 9076897090125446414440) (lf 3288719377)) (node (lf 12684992669) (lf 3227987) (lf 12684992669) (lf 12684992669))) (node (node (lf 1812045835) (lf 133055269994707) (lf 1622086) (lf 1812045835)) (node (lf 1315075283132653572) (lf 1990885) (lf 135249460641806) (lf 1315075283132653572)) (node (lf 64324987412517) (lf 3293443) (lf 64324987412517) (lf 64324987412517)) (node (lf 1515697) (lf 3416479) (lf 1515697) (lf 1515697))) (node (node (lf 783713206245908614) (lf 1761367) (lf 9002650696090946486284) (lf 783713206245908614)) (node (lf 1035927981128999046) (lf 66527500509225) (lf 108862657576996) (lf 1035927981128999046)) (node (lf 855785096552530086) (lf 3277083) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 179226167328839) (lf 108861046964236) (lf 179226167328839) (lf 179226167328839))) (node (node (lf 5838921759) (lf 14564270233) (lf 135249326424076) (lf 5838921759)) (node (lf 11879686309) (lf 1990835) (lf 9003056040948131495986) (lf 11879686309)) (node (lf 16711622809) (lf 3326259) (lf 16711622809) (lf 16711622809)) (node (lf 14698537165) (lf 135249460641806) (lf 14698537165) (lf 14698537165)))) (node (node (node (lf 4630618117) (lf 14027448525) (lf 107764085456946) (lf 4630618117)) (node (lf 1286173) (lf 14967038159) (lf 107761669537806) (lf 1286173)) (node (lf 11879686313) (lf 16980549853) (lf 11879686313) (lf 11879686313)) (node (lf 12819325103) (lf 3318163) (lf 12819325103) (lf 12819325103))) (node (node (lf 112711552966797) (lf 48933972369477) (lf 1720402) (lf 112711552966797)) (node (lf 810742502202318980) (lf 15638241477) (lf 7748524308352129875994) (lf 810742502202318980)) (node (lf 134702591025317) (lf 3449251) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734143692805) (lf 7896026204447548293148) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 1225023082331250700) (lf 135804250415303) (lf 84671790792716) (lf 1225023082331250700)) (node (lf 10920940896786848227364) (lf 9150634525732254580904) (lf 9003056033251550101540) (lf 10920940896786848227364)) (node (lf 1515577) (lf 3326245) (lf 1515577) (lf 1515577)) (node (lf 1035945575462789254) (lf 134149814779916) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 152837888065566) (lf 1810651) (lf 9002704740385986658318) (lf 152837888065566)) (node (lf 12684992653) (lf 1684412239320891446) (lf 9002902928456405270596) (lf 12684992653)) (node (lf 1548475) (lf 3350935) (lf 1548475) (lf 1548475)) (node (lf 1679437) (lf 127553684439066) (lf 1679437) (lf 1679437)))) (node (node (node (lf 13221601413) (lf 14027432081) (lf 134152364916786) (lf 13221601413)) (node (lf 2080595983) (lf 1585318752055656528) (lf 108861181181966) (lf 2080595983)) (node (lf 32439284441139) (lf 17114783935) (lf 32439284441139) (lf 32439284441139)) (node (lf 12819226783) (lf 3285391) (lf 12819226783) (lf 12819226783))) (node (node (lf 918828892453707908) (lf 121510330785989) (lf 1998964) (lf 918828892453707908)) (node (lf 1026919682631049348) (lf 15369543845) (lf 9002956948562189631514) (lf 1026919682631049348)) (node (lf 1499191) (lf 3211543) (lf 1499191) (lf 1499191)) (node (lf 117111747322053) (lf 7896107283534492270646) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 14295670941) (lf 14564384981) (lf 108861046964236) (lf 14295670941)) (node (lf 128104984289445) (lf 1040463) (lf 127554489745446) (lf 128104984289445)) (node (lf 12416639157) (lf 3309863) (lf 12416639157) (lf 12416639157)) (node (lf 48933166964805) (lf 91268994875406) (lf 48933166964805) (lf 48933166964805))) (node (node (lf 32437673631771) (lf 1794203) (lf 8560027918612425900046) (lf 32437673631771)) (node (lf 11879702695) (lf 9372063017957162926262) (lf 127556637229126) (lf 11879702695)) (node (lf 1532083) (lf 3162439) (lf 1532083) (lf 1532083)) (node (lf 13758931085) (lf 107763145932836) (lf 13758931085) (lf 13758931085)))) (node (node (node (lf 11208351879) (lf 185823237144659) (lf 1605700) (lf 11208351879)) (node (lf 999903581552459918) (lf 1810649) (lf 127552879132686) (lf 999903581552459918)) (node (lf 102266796671155) (lf 3195139) (lf 102266796671155) (lf 102266796671155)) (node (lf 1564857) (lf 3309943) (lf 1564857) (lf 1564857))) (node (node (lf 113809185431687) (lf 14564368581) (lf 6124958620587021942796) (lf 113809185431687)) (node (lf 161631833538599) (lf 16577781959) (lf 9076545771971115532324) (lf 161631833538599)) (node (lf 7986405427) (lf 3424537) (lf 7986405427) (lf 7986405427)) (node (lf 1026937276964839556) (lf 78074720927756) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 116560313385092) (lf 14564368585) (lf 115458116829196) (lf 116560313385092)) (node (lf 1425580) (lf 16577896691) (lf 7305793456577180106802) (lf 1425580)) (node (lf 12416622745) (lf 3162419) (lf 12416622745) (lf 12416622745)) (node (lf 128106595147973) (lf 115458251046926) (lf 128106595147973) (lf 128106595147973))) (node (node (lf 50031738707979) (lf 14832804045) (lf 8560036925811680657422) (lf 50031738707979)) (node (lf 12819226767) (lf 136905775554793) (lf 135253218738246) (lf 12819226767)) (node (lf 12685107373) (lf 3293511) (lf 12685107373) (lf 12685107373)) (node (lf 5302181903) (lf 134151425392676) (lf 5302181903) (lf 5302181903))))) (node (node (node (node (lf 1097860) (lf 14966972559) (lf 1359910) (lf 1097860)) (node (lf 981886983952629915) (lf 14967070927) (lf 7305712371992677990414) (lf 981886983952629915)) (node (lf 11879702701) (lf 139654889947322) (lf 135256305746036) (lf 11879702701)) (node (lf 16980091053) (lf 3277139) (lf 16980091053) (lf 16980091053))) (node (node (lf 1812062219) (lf 133055538430163) (lf 134153707094086) (lf 1812062219)) (node (lf 1315079681179164676) (lf 1990887) (lf 9076897040647423164430) (lf 1315079681179164676)) (node (lf 11363716799950966136868) (lf 3318163) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 104466222612656) (lf 3383707) (lf 104466222612656) (lf 104466222612656))) (node (node (lf 927828394321764486) (lf 65426781003847) (lf 9076437672385918910476) (lf 927828394321764486)) (node (lf 1035927981531652230) (lf 1621361844068098120) (lf 9002902910864219226148) (lf 1035927981531652230)) (node (lf 1107989974287311026) (lf 3178789) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 118211393151111) (lf 115458116829196) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 152835740385304) (lf 1794139) (lf 7231817309306648477710) (lf 152835740385304)) (node (lf 11879686285) (lf 9298276040563618513108) (lf 7748524331441874059332) (lf 11879686285)) (node (lf 1531963) (lf 3375413) (lf 1531963) (lf 1531963)) (node (lf 1687756) (lf 107762474844186) (lf 1687756) (lf 1687756)))) (node (node (node (lf 4630814725) (lf 14027448521) (lf 108863597101106) (lf 4630814725)) (node (lf 10537361549) (lf 17114587343) (lf 9076680867865308987406) (lf 10537361549)) (node (lf 11879686289) (lf 139104597278908) (lf 11879686289) (lf 11879686289)) (node (lf 12819325087) (lf 3514795) (lf 12819325087) (lf 12819325087))) (node (node (lf 774704907479523460) (lf 51132995625029) (lf 1900648) (lf 774704907479523460)) (node (lf 1026919682631073957) (lf 15638241445) (lf 108861986488346) (lf 1026919682631073957)) (node (lf 12685058213) (lf 3547567) (lf 12685058213) (lf 12685058213)) (node (lf 1459208065542299652) (lf 7896017198347805163550) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 114361021636750) (lf 999917878962176198) (lf 7305649320498383061004) (lf 114361021636750)) (node (lf 101716168335525) (lf 9150666052579047833768) (lf 9076897052742051069988) (lf 101716168335525)) (node (lf 3825655833) (lf 3162407) (lf 3825655833) (lf 3825655833)) (node (lf 1035945575865442438) (lf 135249326424076) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 1253401) (lf 14967070931) (lf 6125057700878335901710) (lf 1253401)) (node (lf 846773498580074636) (lf 1684415537855774774) (lf 115461874925636) (lf 846773498580074636)) (node (lf 12819325107) (lf 3178821) (lf 12819325107) (lf 12819325107)) (node (lf 14027432133) (lf 1261594) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 1351813) (lf 1728595) (lf 108864805060676) (lf 1351813)) (node (lf 104464276209806) (lf 1827037) (lf 9002902898769591320590) (lf 104464276209806)) (node (lf 168228903354419) (lf 140204243140798) (lf 168228903354419) (lf 168228903354419)) (node (lf 17114325167) (lf 3211639) (lf 17114325167) (lf 17114325167))) (node (node (lf 43433863667727) (lf 14832804051) (lf 2015350) (lf 43433863667727)) (node (lf 1368103) (lf 16577798375) (lf 9076743924857162055706) (lf 1368103)) (node (lf 3825655859) (lf 3277079) (lf 3825655859) (lf 3825655859)) (node (lf 954875284611965060) (lf 7896125297933001785398) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 98966516727940) (lf 14564384969) (lf 9002902897670079692812) (lf 98966516727940)) (node (lf 128105521160357) (lf 1040431) (lf 9076843010646034153510) (lf 128105521160357)) (node (lf 12416639145) (lf 3326247) (lf 12416639145) (lf 12416639145)) (node (lf 57729259987013) (lf 97866064740366) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 32437673615371) (lf 14832853205) (lf 90169483231246) (lf 32437673615371)) (node (lf 11879702671) (lf 2039929) (lf 9003056051943247773766) (lf 11879702671)) (node (lf 1532059) (lf 3211591) (lf 1532059) (lf 1532059)) (node (lf 14832738445) (lf 108862657576996) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 13355835527) (lf 185823505580115) (lf 135253084520516) (lf 13355835527)) (node (lf 122058542669966) (lf 1777873) (lf 9003056021156922195982) (lf 122058542669966)) (node (lf 133053390684339) (lf 3219847) (lf 133053390684339) (lf 133053390684339)) (node (lf 1564849) (lf 3506553) (lf 1564849) (lf 1564849))) (node (node (lf 113810124955783) (lf 14832804037) (lf 7231763265011608305676) (lf 113810124955783)) (node (lf 96218610196615) (lf 16577781927) (lf 97867541135396) (lf 96218610196615)) (node (lf 7986405415) (lf 3490073) (lf 7986405415) (lf 7986405415)) (node (lf 1630279) (lf 84671790792716) (lf 1630279) (lf 1630279))) (node (node (lf 116560313417860) (lf 16711885013) (lf 127552744914956) (lf 116560313417860)) (node (lf 1523884) (lf 2007283) (lf 8560181060790966075442) (lf 1523884)) (node (lf 16711622837) (lf 3195187) (lf 16711622837) (lf 16711622837)) (node (lf 128107668906183) (lf 127552879132686) (lf 128107668906183) (lf 128107668906183))) (node (node (lf 10404224882845128286218) (lf 14832803997) (lf 91268994875406) (lf 10404224882845128286218)) (node (lf 105015105872015) (lf 136905775456473) (lf 9076897071433748742214) (lf 105015105872015)) (node (lf 12685058221) (lf 3342663) (lf 12685058221) (lf 12685058221)) (node (lf 14027448519) (lf 135250937036836) (lf 14027448519) (lf 14027448519))))))
set_option maxRecDepth 524288 in
private def p11427 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc1c170828e82d70dac0b545bf85ea06e2077c10701dd16de01380028ae707a410681ea82e705cc00b8129023a047c152857301be02cc083819301d21712171c0fd01ee069a054c0a90aea0462114c1db0375089e10682e30b6e0b8c11485bf044d15de15b85768bdf066c0b881910b250c7e18f83828bdb0d942d8c0bd023603c42d8435d84961492195c32b01710d3e1a780a484a700041ae81188307060c08d412f81d204ba128c25305320942149c293013d144e0fa85128bd708140f345e9857e152a2f3c2490439178e07580de874b004c09580ac81b70ad41d240af81ea036c05740c581be038407480e501f2069a057c0d1055e037406f80c5015e03e40aa85e285f703ac17d45e5855e177615b854a8abf0acc2af42fb81ba037c2dc82fa8bb70a5c0fc4191832e0644070454d832615322ecc197051d164e183830b05be0c3a1c8c01b056a176a0e7c1cf03cd095e14282a104ae09541c7428d8ace0a341c782550541073e00d82b5072207a42c9825d050e09dc2b241cb83ce07ac0e581cf0b9f0a142e742fb802603ac17d85d90bba02d22f1c17b034d177e00285db81be037405880b50bb605ec2ef45dd82f617722f0c1770111177e0c685dd8212069a2edc0b502b602c22ecc0eb00260bec0ad80b48baf04ac0d345c180421702062c0d1057602c400280c48bab00840e7428f851e0c5a2e9c2bb0afd1746070817d01b9173e12b85688b9b05b406f45cb83e6076c15040c385820084061418b81ba062c0ab85c68187030c0ab80e10316172607080dd0b8f04340be81a68b8b055c0d345c381ca0372295c1b30a56087a2e0c2c1039516fe12a810f851a0a82014c10f00510c0612c8300815f0abc05745bd83c20b322ddc27303d116e606e818d01bd16de13c827d044d013e01a8031021e013a2dac0d3028203122d9c1ed03f6079a2d8c16701c116be01183268b5b00ac0fc45ab819202ca2d4c17701bd169e09c81168b4b004401945a3801e06ba047c0f101b902160fc808f010916860fa81e68b3f003c0d9459d819602e22c3c0c90b0d166e0f681ae8b3315e40f5459781e602e228bc00f01490d2628b834886e30dc40e045958126060402e409d81c2079c021809c831f0b940c74593803606e204ec19501390dde1bb81c08b23005c058410b821601422c7c13501891636171853a8b1704f408d404b8136012a0bfc17f020e069a0a5c30b060a09ec0a545898276045a2c3c1230165160609d80bb01921604059413f849604fa2c2c2470385160e133821e833b08740e882450399060e1b083228297060c1874149829606740a44237846e089a114c2e304510c6e18d81ae8b03048c08b457f85be0aac154413f827e01b22bdc2b90af50e7609f80bc87370cd4036431187360c421c6c38d073915f600c81b88af707740e6457984ce08822bbc2ad05511576298821c8a870c9c1b18116828f055c0a3412d825a033c29343a1842a013a097c12f01690c3616f830d06110e5608b835d86ba02a21c9c2df0ab90e4615a81bc871b0e2410e437d843a14ac0d9436d85be0df2188c2ef04420c44133830a80070db4001436586da0d9219dc36d06750ce61c68338868b0e541a2432987420e4a14ac3910529000e1948002863b0c74001438f80360e3a1d2c0170a8506160c283a48663009c198457582ce038c06f457382e603822b8c0fb003a031a2b7c17701c10be617c82ec8adb03ac0fc439b872a0e6a014c02901dd0c96001832506a915ae0788350874707141bbc00306ee0e8c18e4513854600540dc4331812a00ec0018513066115a610982790541159e12b828d0acb083c1504541802e150229cc0030a7201fa2b1c0fb01c1158616e82ab056e0aa22afc2dd0551157615882a88ab708140f5439f8032001a1c7c2b503750bee00880eb0161054e0a982fb00e20e7c19fc38f067d156600e80068aaf0d7c1cbc3a3072d0c8e19180028a4f0acc059433d81f6030a168c2b30262149a167c2d105460b3a199c01903790cb60088006809b0134199832d067a01c21b8c50f06e90d061c68370865f0cbc1a0455584420e1e0018387072a0c8a2a9c13906a1154615a80b28a830abc05942f5841e0a1c17a82a103ca09740de42f584ee09e40de42f185e20a9c17a43a5850600b4049433587460cd21b4c3a506d10e66010854086870e641a1454f855a06ea2a6c18b01c1152e17082a88a930b7c154454785020c3a2a2c021000d150e09580cf0165150616080c6831f04a408f4097831e025a29fc379074f0e64198436b874e0daa29ec17501c114ee11c822686fb0acc1544337872a0cda1abc38d06f90c86190800286570d5c110832b07150d3e1a3834e8a73144c1a1432780060c9619383248a6f0cac1ab431f863e0ddc0e2435186a202f229ac1c50a670884298c37707460e0a1b7c1b306370dbc18d83198632000a297c0eb01690d36195834c8a5b00540fa81bc8a57143c1c0450d800614340544389871a0e22294c395070d149e00b80b48a4b088408d852387120e341b1452181e602f228fc015000d0d461a8831f06be046a28ec01700bd146e00b80068a3314241af4517863e0d4405d45158276046a1aec35d068f0e841a34361872a0d82289c3990641144600f80068a1f0e841b7450d868e0e8418c450b87460dda284c3a306a1) (ReplayFast.packedGroup 6 0x8c41fe41df8b0600d41e041cb8c2a00d417640f9856e0b840e580210b6a073414980c3040607fc07a80f90542069c13685cd02da182a0a2c29f049a077c17f82f30be215340a282db02ae0b3a0e5c1cb001e0adc17782ab05860e5c11884d5027208ac00284a3004e02541cc8321064608641a183610102045c046812300bd072e00782b705de0aac17082c3039a0e5c11884d505de00d40e5820303fe0a8413681e905020c240b3818306020d221cbc00f063f18540c984a2861b0b0c2ee82af061a08c42fc430d8bf213140c9c00f03250c06006802503050bde012844485df007c30b42ed8b0610ea175c37b06fe0d8429b858081ff091c07f40d381f6158c19e80dd02e2034c2e341c3848e04ec2f685f680e301c42fd41ad82ee16a4186856c80fb092409e8079035a18b429981c306c60dec2c5833700f601b203cc249027a1484175807d00f20e6c2c542eb849214ac11042e78a460e0a0f8c31f0bce0e0c1cb8249027a07c216ac2eb05ce048c17b81170aae0bb2166c4c705f6115a0a1c5250c0d03fe07f821d07060e2c2848365028616220f8c2d505dd050e0918115060103fe12381f10a29031e0a180ff018d0446166811105b518b61ab8389038606b42f3459f86e60e2c2cf462b8c5612f2302c00d0c0915c617d845886d70b741b541478ae20cf42a6814686bb04f41ae462986de160c01384468b37166c2b74583801a160a292c525064d0e361c680de8a4b092c19c83890a490b5e1a8835f072e0b5c1774587804a1486125813d0646155419b836100da01ec2c543118b0e0c42192c3250a41161e09c85868693009c22240a586920292269c139027a134a292c525027d0e6601380950c520c8a18dc3990635020e013809501060c8a315c2fb08a1161e1c1838b0a120d9405d85870b1117f600685fc8c530cdc036443d85f610f217cc23105f10f0e17d83c28c4f092c0f8858a85fb0b7417e82e88b5703ac168406b848a01aa180c5ab0175057e17582e702be0c02261c4c305660abc27b4625804a188e19386068a8704e42a1462181d60e342f1407f811a01fa0c1c1390305187e1b185a68c3b127415584a28bf313d415584fa8b2f0c942cb41b183620a4a2ecc27503d11706091808d0432016c03780688b37176413a85f8832717042cd4035806a09c413681928c37009c0474619804e121a041c345010515ae07585e302720e3606e81670ad50be6125813d071a0be201ac1eb006a07a22c7c341071206ce2c781b28c2f08140e545f3839606c62f980c2833b0e2c1b9819d03611856013836e8b830d041c4859f8b1e167a2d1c1390a410a4e0f5829303cd149603c82208987130c15584c68703019c02d42c5849604f4110852507060e040b38397068e143c06f82ed0b46038c16285168aeb15d408d429383ca17042e78292839b077c12681cc8b9717ac10285c10b960a4a04bc2a5012d06660b880e0812f018c04b81990615184e036807b023518460eb81c289ab135415584d88c1f092409c85ed0b620e2c19c8327044201e403644b988c6009425c45ed8a6e17b2306c0270895026e148809a8b3b0c9c2cd40a9864e02a21a7c0cb069e1672305c1870611182611885e68a63070c29885e68abb0924118855d03850ebe15982a504ea16a40bb81e901d20eba2ccc5990c0f04e42d8c35506c616c2302c0250005160e012836e87330e642aa436f86de000c0f6838b0b0607a2300c2490c0117f601283268a33169c28c82948be703c40fd833080cf01bc033459b824a02a21a5c27503d502a61a58363015107160eb837f06e607042d985f28073009c0e280950071023e19380cb06960d54052808f0b390a5606582948b3309242fe439b87360d7a01bc1c500da00dc05e457980da0cdc19a837b07061662294c1d703860dec29483750a1e09240d781ed0af207a229fc1fd063d0cbe0f481d70b3500e629f8038852b04e405d414f852a01a4036832f029d05060a080c6829f053c0384603804e180600185f786fe0e2c2cc4533849214cc0e1454783ae10ba0c5c2a301f615c419e818b0ac50e8611883a08a6b075c1fc452b87061494291c33500ee01b2248c17501bd0dc60eb83710be50ebe2a38308838b09240e243ab849214d218fc249063e179a1d4c19501350e860f581e704ce07b429543878a6a07a21a6c3870bcd070e12481c285170a5c14e824e81cf039c06f419381320a840ff81e68303064c070403584060262017c02f074200d2099c133030201620f8c523043904d60c9817e821f125c1188490813307c42fb406583d615cc087406385160262030c063075e01841d5406380ca018c1d4409f832a027a060c0c9026a0302053c34d06ca029a2c7c399043d029e05380c90b1e045a239c479046211ca2ddc26d03d109f613b827d03d1086e2dd821a8bff004402e453584ce14d22fec357071216660e281fb0b3116ee1c0850f0b3d023e071808e844f09cc2dd822703d517ee19a806a8b4f04942d345f982ee0c2a076c0ed0b9917de0fb82a08b97173c0f5439984ce07b40f441d983b2172a061c0c3073116f615685bc8b8703d42e1433d803a0cf22eac2b1003209040dd45b5856e16d2149c2c10ba906660cc82928beb0a7c0fc45f383ae168a2f8c19f034a05122e2c2a303de06e410781e686d70afc154428f8612)) (q (ReplayFast.packedGroup 6 0x92c09e862706ba08ac13382d503d215cc14085ac815f020421440a7810200ac03a80af0182156400e80750ac6059c05380c705f2005c26340c789fe132411880130b061162053c4f9014e189a060c02b010206cc068858709fd02be24c849305f2125a041c0810056044c0a38494810300ac0408083057e00842f940a78462146c26640838042020c2e58007002e0f4a033c027063a0cd41158095015e048c08a80668107172c0418097804a009c010808d865a110a041c5cb057e0c64191834706c2025c07883e1066207ec1494081805601dc041802b0102023430a823109f60dac15984c4811b01dc10b847106de043c159836a810300ac03b80810107009c24a4081805601dc15f836f06420c6418e832304560d0c1a3833506c2025c0788495012a0cc40fd81eb04ce020c0408167011a037c071850d024604541c0409781c203740b380e30236030428b4077857e007407d8141018d00ae03b802b012e01d405380f9019a009c012847d08de120c21e82f90566120207cc0a7040a0bbc0f582a304ce033401280f90c55029e0538103019b148420540a7803e08140f58267014e009406680f9849604f41ae82e7044103361968450814f08140f582670bd607b403a80a7058a102a053c52109ad025e268802b80ee01d40a18097028604e401582a305de029c31180cd0719019e033805c8057050c053802b0292059c06f8623019b009c012847b01d6111a015c139003e17ac0038623071a00940158464814f050c09c8075014e188c1c6802701c6029425040a78272189400f85eb000e0e3401580e308c2029606580a4812f04e4311838d004a116405380eb099101de04b82bd01f20bbc066807709760acc23f86150462136207cc09701a70af42a540cd812e01dc09c82bd05de188c1c68027004a11dc0758442812f134409c80770c460e3401284c501d6115203bc077019a034c03982a305de025c07c8103804e11fa07cc07505460bbc23f80950c2a0c841d380af02ce037c07080e301e2041c286803b05b2040408a82d30a9a0eca057c02706460d8419b822b012a02ba069c139054601d41778623004e127414a80cb06a602941b0857480ef0b8403b80cd89a201d405340c3824617fa053c139014e046c0b380df01c2038c078834f0845029e1af8509052a108a03bc2bd055101d60668077001e003400480a700ea1564124813f018604f404a8578819b01dc00785e507f5030e1de81cd07a501de05385d300ee01d403c80a70186009c06983e481870d34118843880ef1794053856100ea17a40c5807707fa08c40614077863e08b411781b304920f8c01380950646155418d833704d201da061c61507a5029e161807500e2029c06180cd055e00341e140cd801e12f403e81f08187029c03a82c300e201e4205407180e2183a03fc06900de01fa053c2c300ea029c038800f001a030a03fc0090002048c08a807f00ad01c60078249027218b41aa8363017a02ec08d8117020605a40a880cd06b60d6419f8369024e18242ae838303aa01c2053c56100ea183c05382310b06064c061c3f3055e0f0a053c0750c1e102203dc5b3035d01de0e9814e80eb01d403b80090a8a01dc007800d00ea03e421485d3049604f416181ab012a01b419a8383043a08c426182cc80ef01d415d857f00ea01ec2e580a70576092c09e83990042001c2908025018608c4313819d00ee0cec03640c380221112057c0830a72170408c40a780ea0aec2bf807b00ea008415d80f90be60aec17784a70462029c061862908f602bc2f1407b80ea01ec2e9818281a70aec06941ab884e08c431381670ac60f6a0c1c24b027a0e64290802501a208c431382e70439034624b8457003a0cb203dc075057603e403d857f09fd01ee1188075057603e40c986150992034424c407581f201d403d8009001a003c0c182ab035613440e5816701c20b7c09e824b01e20e74262831106a5072e09e824b05ae162a0d5c4590b56132203dc07500f6060e15c857e8293060c180802708f60bec223407b80f6050c268407b81f213f203ac0f9039601d403d800d001e08c415c82ef027e092c09e8627043a059c1c180e1066a1424078806d012a0e741ea413f87fe07341e7409d8462169c1b2859e80f701d40e5823101f201ec125813d0c4e08741cc8383066a04fc15c82ef08fd01ee11881b305721854177847b055e0bec3144075839608c408980f902920274007800d042e094403981a903be092c09e8627043a0ee40b38383066a01b403d807507760eb413b824304ba0ed406f81ab030a0eda0efc4c908b2073615782fa827f077c09f409d81f2072c0d9821704a208c4089814900e60734125813d0c4e0df40b381ed03d209c404e83b103bf01dc29041cd81f2132415785830ae1072e07c842703960734004800d000e0ff41e682af01d6177a0e6c1cb05720bbc0e6824b027a0e6423c82af05f60bdc29041cd89b6133c2538139004e025430a83990646150c1158219068a048c040808d0a39072e15c800f05de10e4125813d0732050c24041b38462064a068c0d10679029e010800f04620494053819c818f0cf407d80c70b9103e618680f90bb905161c58373036503e615582af056e085c17780f9028a00840e680070012072c0d88472828b0b8415b8113028a03e415582af03be) (ReplayFast.packedGroup 6 0x5d40b54097815a025c005845482fb122c30d84e882f704840bd4097815a05d40a680ad054e0adc04b816a82f707a42dd81b904e207841504175804a11520a6c08f09e902b607f80a7015904de00a82a30a2614b42d085c5029902b615180ad09c204dc0bc40ad82ea002400784eb054602b20bac2b702ea13840bd85bb03ce04f40bc81e10a2505ee0fa8179800213aa0bac495004e05ae2078133085102b628981f50159053e101814482930024003409782ea124429e8151012d04de289852d002a171409b4147804e0c92099c327029d03fe113842c812f05241828147062d01fe15a82dd02620904099807e8037006c15a82eb00360ad407f80970b09041600c810482d30ac411d852c82b7068c080413d840204f209bc25d03c5047e05681b881a309ac0684111803208e408f410b8af601c40028136813b005400381c70b41014614581f5002a168402881e8808f027400f855b040a0a1413a85a1008d03be010839e80e30ae40ee82ad0221019604e825905420a1403240518ace01c40db401180221442025c0ef01c1011e02380510216067c025412f83e604ba0a1c1e7028607a207ec5eb04f2156a07bc00d0779016e0ad816100b502fe07b80fd02fe02fc06f4155848e17da045c2750115054e21a82ab085d05460c380ee829f04ec2d8414d84fa097409ec207054101b6125813d00d9044608882ca821f09ec18740e981d2043a099c2ab05f901c609980708293065c0c68304828f0c241448304828b09c40f540cb87ea106c065840082870a1c13681ff054105060e781ef03e6095c14681ea827f0ccc2be820f010104de12f80c0808f011c1d48048826b09c42b4413385360a7c127412f83de0a8204ec1ff013901fe09882d100ea01fc174412785460a9c17441218402079a04fc2910086027a08fc1bb054a089208dc3dd07ae045600083d0814f0b94053410f81ca06440d34109821206940cf85c8814f05d408f80a70241025e115809680d3001411c853b054a07a40dd81b500d2088a053c155014e0382086c017007e02cc05a810d034d01d600b8074820b01740aa8104820f0fa40eb83ec820b04cc02e407b86ae0d0403d81c0820709d42f040598b2a016207cc00503ca06dc0de82a5044a09ac2b340f58b4a024a068c23506660a9411b40cd82fa031e0b881a6818307842a740bf82f606340d340af869609d40bb828e815b079c17a81e880f30014119826500f20a940dd40a984c61592053c13501bd02960d0815b00ad02760f781e6813709241d1409783a20e3a048c2e105e5020611e823f054101fe0b1807d821a036203cc25b04c2089202bc05700ba09fc049407782ea063a027c01b0aa10116022809b009100c60188211007a013a038c27704aa0a1415040698b9e07cc2b381ea8077008c192402f820e00ea015c02b001a00bc09c838d01d60f2a017c081005700ac294802f0c4500e61188144805f01a401780a100560b0c09c8001035202dc1c685b101ca03ac2c78231002e144403880390046053423180d900eb04c42934071894611ac2ec8275069608340d64069827200ac1c680e3014a0fea015c599005501362b9828303f100ae026802b005f000409c838d095e188c0758069005e146a034c45500461252026c1390b6200ac2c78231009a019e00b8510809b04e41c680eb0c46019c0118463009a117a033c49d0946013615c836c805702dc2cc802a807f005c097403b81160654080403982720e3400080f30b460d441a9816706c2038408b8107020205e4093818902d60d9a017c275069605dc01f808a805700ac1f984d1080a0ae40d9857f081100ae1fd802b085e027415c857f086900ae04e800107d2108c213856106960b7c2cd40018056092401d802f03ae1844298855d0a660dd41bd837f045a01f4133850f066e0d84302832f0c26000400481370ab20134308837b066e0de41d383750652075c0f581fb00720ef42d583e2809b00ac01d802f03ae1574298822d00fa14cc133861106fe181412483750a1e0cbc000800f06f60cdc1b08613026e00242ac861106f60cdc1bc83a706ea0ca40eb81eb03f600e41e9402f807601340048559001a00bc015824900ea0f241ef85e3012a16ac0b3843100fe1822026c03b009a007403a8067004e0f7a033c6010055013628d802f80ea00bc00783f8805f013401d801d0056092403a8067004e0c6c017853480cf01d41ef404d8076001c0158079049201d40268603094211d40d9849f0c3a0daa026c0770bee18140088460807700ac124807100ce075c30885330aba0dec1bf833706c218143098139012100e61248095007200ec034810502a6013410582c681230f0c159840880ff0e0c1c2838b066a0d0c1b2806d00fe0462038c02b0492019c0eb86110a660dec133833706c207ac0f481fb03da0dc4309813907e5019e015807500e21012017c00f000a009c30a8067015100ae017802b00121514015800d01020f2c07585e301ba059c0788553080d020600783fa805f00ac007800d00120204003855907ee0f1407585b901ba03d405f802f015a02442eb408382720e32040c40307ee15ac1e2402b8056020404181b105820bbc05380970a41029e16082ef0949020e0408083004e148427e4083892a00ac04180a7054e0a8c0d4855901f6158c06e8167015e))) (q (q (ReplayFast.packedGroup 6 0x104c0008003001601f404381f50b42010c0f481fb07560f72005c2270006003c20e8001001600c4124842c806307f41e5842d03ea0e1a001c3e10006000401883ef044e009c0fe859d011a16dc0198153038a1072019c36b0ba60282018c1fd00f200c42ea824105620744296808906ed00c60df804303fa001404d808903ea168402881e90062018c1438209041e08440db80330456014c02a80e300c2049429f84b480c301841ca407983fa009c04b807903a209142ea811101371674046c09b0a010226011844c800705240008089000611ac011832d0899000e1138003073e07f40df83e707d606cc1f883770ba6041a044c089004a009c046408980020224001c39f0b3a123400181c507be174c1f140898002089c2ce8089057e0aec050c5b7012e074405080a30856055421940a3838a028c0aa841e8143175405040898b3a16dc04b808900f1028e0e284188113089c04482c30ba6054c2a580a18a02055428340898112151c20e408987260924280404d88d20094220400984ca078a003c2750bb201340444001800213840008489006a0084003800909550116011860c8003000407784248003089c0008021008a00d4003848d00120f9a022c021006a001c02281150935011600483ee8003105c01a842100020fa2014c01d01f603742e88559005215bc2b18171008902760f481eb0ae6176c1044099802212ea020c19b034604042e84035808200d203cc1fd074501a609e8144808708e400c839f00d2010c07c826f0b42079c02c8079025d025e0fe802706ed004e009852e80130b0400280090be5023e07b83d8810f0f4c00783d880fb0f4c00583bc80e70f9c00683be80e3107c00683ce80cb02cc03e80b480bb04ac2a04051813a0142025c01700b9011e0b080a480630014018404383e6034201ec0a1002100be0bb856f005e16a2016c199034d005608783048023089c00880150995004601e802d044e004400a84b2805b09d42ec834b005a00d201ec227002a004401e80b7008e12ca01ec0350022005401e8227089611a400580230b3a04cc04784b5096e1584258403d8022005411380a70951005601e80150bb20d2c13a804b005b05dc2b785a9008600b4043404b816e011e2ec81f704ea05dc2b785ef01ce0402020c5d9020600b42d44037849204e42fb85b1067614dc1ab8036807b00d400ac01507dd00d613a81770ade16a40a880af032e0c1a00ac01100ca005400083f4802b085c01a804b007a0a6414f829d00ca044c00881f5008e00542d081370a3e05a404081e903f6010409f81b704ce014415281d104ca02a42ff810505e6048c070816702320d7c1b1850b07120704110824b0991012e0258035002201c402384c480e3004401a807100120194288809680e300d4032801100e2011c312844e80e300d40328011012e01c4039409780021302039c01107fe00440998025078101c615e82ee806b00d4025c59900c900d603280710096004426280ad0069012e0088139009603cc1e94049829e0122025c0b706a20e340b3804b01c2066c0ad407180220fd400080658022029c25f4049825e050a008c227002210b201ec03d03ce07ac1388098807b081c09e80990b750046008803d014e104a01ec60f027209242fb853706ca02ec0518116803f09cc2c64011807a007c008803d003e00d40568065009212340388009012e1072032c0ff014e012401e806500021222032c0a70241012600f8183083a00f415c80a70afe03fc07683e0803f00f407f80b700ca0bbc00f85eb040a156c02382b904ce01cc06580c3042608540e4804901e2091419540c3808e03f40fc85ea80e700f4032855b04ce17ac0f682ef014e0ae415e82a70546011c07e8205003e053c07f800f074217d41508135042a07240248245043608ac061815f023601cc25c40c382a20c0c06f406580ca00f40a78143025e03d420e406581ea00f4053806500160f2a032c06500e2051c01283ca80e3186c217406580ca030c21f86250909019614f829d00ca01c2061c02705720a7c14e80c3019205342de806580ca042a0a6c623081903d601e80a701fe03d4090814d004a110a0a6c00f028f023c1ef411b801e023c08d4121801e009c30d80030072046c0a9854b0a92141409984e48237003c15e84330266104207ac21700e60ae42bf811b01db003c01380030072051c09c84148187009c2cb40ad802a025e0fa81db047a06da023c55b04e208142f5801f008e07640e4403d812e00f4007800b014e0f1420b840f072607d42d0842703d209c409f82ad0a32108a01ec0ff00e602b4053816b029a03b40ba801503ea168428f84e10b7604840188207008200f409e808101ea038427a81b701c6059c04782650186094a0bac17909c105360568175029905ae0568097014e03fc0bd816b02fe009c2498519090d05ee053839302fa05ec30d8001090d05fe04783270c3e137a0bdc00109bd05ae24b861b09ed02b604b80ff015a029c0b5817f02f613ac0d984e082f700540fa82ad02f505fe2bf84fa82d7029c0b5818302fe122c26e8027024a150a0bfc1b30c3205fa0b5c0a70afe138c24b802702d60b842bb800109d9060e00a81f50b4207a415685be82ff000c01c416b89fe04cc27140ad812e15fc07f80a7015a0b842bb84eb09c206cc27d40ad814e) (ReplayFast.packedGroup 4 0x64407082a9061603c4164812704ce02e411583550712087c279400f855e00fc17d80250012004c01481a702e2179400c80e101e2003c27584fd0276115405e83550a6e13cc00680390b5e17f42364019804a0abc01f8029034e17940b8801305f6002407080f1001e006400d81c3027602f41aa83eb0bfa0f1a00dc02b0a0500660048019038613ba00cc009091e00dc278400f84ea17641a5857304120a4414b80848013007c00882b50012012400c823d04510026212803d07f60ad400781bf0026073c0f981ef0722006c0728081071e0024025812b017e0334070401b853201a2009c03f004a00a4171802c801f003c05b8275005d003e01e8023001e004c209400f801e10b401e8023003610da007c03d004602dc007807f05c20ad400c81cf072205040f781850066013c032816302ae016c1788313010100ce09580330162042406c403381ca03a4066814a801f00f401182b5007e00940e781f30722003c07280e904e203342c9403183420164049815d00bd00a607280d50b21009e022804c801f0064156800f023d004e15a803f003204a405a80e502e6013c0098047034e05bc0c0811c804b035c02e400180520002011c0010131003e00c81ef03e6020406082a0801700942334001814e00041fd4003804e008c2244001806a)) (q (ReplayFast.packedGroup 3 0xc1d780270c450026004800309dd001e00683c68007003c033802b0272188400780b7027216c419c80830082004c00481390b620e2419c80b7002a188c0038003001610fa00ac071011e092c0368221012a099c01780728027039400b82bd01a6157c00983af0156069c02b816500de05640358090801f003c00a800909ce04e431085b108a617f400384ac802b003c015800909d5003e2b58015001e075c2cc845d0272003403d85b0801f003c2cc8009027218842d8845b0bfa001c25840158b320024277400782ee001a009c2e102e20c5400a830a801f0abc012800f05be0b4403a813101ca0334064810d0032) (q (ReplayFast.packedGroup 2 0x4b400e8021044e068404e826d006204ac121826100ad00262e180088007101c0018010801303140b680c6800f0d2c0bb856f013e022a001c22700ee104c003800b000602dc07584d30719001e00780030012005c288800b016e001c269845d0076126a005c56b0012000c003800f002e144415e82e10552) (ReplayFast.packedGroup 1 0x6000400280030012033c07583a4800b000c00480db0006146c0038009000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11427 : (runProg 5 (evenMask 217) (s11427,get4 s11427 0) p11427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [63] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h53 h55 h57 h68 h69 h73 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u54 := (R u55 (R u53 (R u49 Z2682 49) 53) 55)
  have u61 := (R u55 (R u53 (R u49 Z2692 49) 53) 55)
  have u37 := (R u55 (R u53 (R u49 Z2693 49) 53) 55)
  have u16 := (R (R (R (R Z6009 u4 4) u54 54) u68 68) u118 118)
  have u80 := (R (R (R (R Z6010 u4 4) u54 54) u68 68) u118 118)
  have u64 := (R (R (R (R Z6011 u4 4) u54 54) u68 68) u118 118)
  have u128 := (R (R (R (R Z6012 u4 4) u54 54) u68 68) u118 118)
  have u11 := (R (R (R (R (R Z6774 u4 4) u54 54) u68 68) u75 75) u118 118)
  have u101 := (R (R (R (R (R Z6858 u4 4) u37 37) u54 54) u68 68) u118 118)
  have u125 := (R (R (R (R (R Z6877 u4 4) u54 54) u61 61) u68 68) u118 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s11427 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u101 Z2007 101),(R (R Z6808 u4 4) u68 68),(R u1 Z4 1)⟩,⟨(R Z640 u9 9),(R u112 Z2388 112),Z7104,(R Z640 u9 9)⟩,⟨(R Z1199 u119 119),(R Z3103 u128 128),(R (R Z7824 u54 54) u118 118),(R Z1199 u119 119)⟩,⟨(R u96 Z1557 96),Z3697,(R u96 Z1557 96),(R u96 Z1557 96)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6849 u4 4) u68 68),(R u65 Z130 65)⟩,⟨Z883,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z7161,Z883⟩,⟨(R (R Z1306 u73 73) u81 81),Z3321,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u96 Z1648 96),Z3866,(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨Z345,(R u74 Z2182 74),Z6894,Z345⟩,⟨(R Z984 u81 81),(R u113 Z2617 113),Z7522,(R Z984 u81 81)⟩,⟨Z1395,Z3439,Z1395,Z1395⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6717 u4 4) u68 68),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u11 Z518 11),(R u112 Z2281 112),Z7025,(R u11 Z518 11)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u125 (R u113 Z2930 113) 125),(R (R Z7700 u54 54) u118 118),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1456 96),Z3559,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z1858,(R (R (R (R Z6743 u4 4) u54 54) u68 68) u118 118),Z1858,Z1858⟩⟩⟩,⟨⟨⟨Z35,(R Z2028 u119 119),(R (R Z6815 u4 4) u68 68),Z35⟩,⟨(R (R Z669 u69 69) u73 73),(R u112 Z2430 112),(R (R Z7123 u54 54) u118 118),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1232 96),(R u125 (R Z3156 u117 117) 125),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1572,Z3704,Z1572,Z1572⟩⟩,⟨⟨Z285,(R (R Z2135 u73 73) u97 97),(R (R Z6854 u4 4) u68 68),Z285⟩,⟨(R (R Z908 u17 17) u50 50),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z7437,(R (R Z908 u17 17) u50 50)⟩,⟨(R u74 Z1341 74),Z3327,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z1712,Z4924,Z1712,Z1712⟩⟩,⟨⟨(R Z349 u69 69),(R u11 Z2204 11),Z6936,(R Z349 u69 69)⟩,⟨Z989,Z2663,Z7537,Z989⟩,⟨(R Z1410 u75 75),Z3489,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R Z1813 u97 97),(R (R Z6725 u4 4) u68 68),(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z2308,Z7075,(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u85 Z1126 85),Z2996,Z7735,(R u85 Z1126 85)⟩,⟨Z1472,Z3564,Z1472,Z1472⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R Z6784 u4 4) u68 68),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u112 Z2065 112),(R (R Z6833 u4 4) u68 68),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u74 Z714 74),(R u112 Z2436 112),Z7138,(R u74 Z714 74)⟩,⟨(R u96 Z1245 96),Z3211,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u96 Z1602 96),Z3764,(R u96 Z1602 96),(R u96 Z1602 96)⟩⟩,⟨⟨(R Z295 u69 69),Z2144,(R (R Z6871 u4 4) u68 68),(R Z295 u69 69)⟩,⟨(R Z932 u81 81),(R u113 Z2556 113),Z7468,(R Z932 u81 81)⟩,⟨(R u74 Z1353 74),Z3385,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5252,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R Z2239 u75 75),Z6969,(R (R Z405 u68 68) u80 80)⟩,⟨Z1019,Z2680,(R (R Z7600 u54 54) u118 118),Z1019⟩,⟨(R u32 Z1424 32),Z3500,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z1818,(R (R Z6733 u4 4) u68 68),Z1818,Z1818⟩⟩,⟨⟨(R (R (R Z591 u4 4) u10 10) u16 16),(R u125 (R u101 Z2335 101) 125),Z7086,(R (R (R Z591 u4 4) u10 10) u16 16)⟩,⟨Z1148,Z3048,Z7752,Z1148⟩,⟨(R u125 (R u85 Z1507 85) 125),Z3639,(R u125 (R u85 Z1507 85) 125),(R u125 (R u85 Z1507 85) 125)⟩,⟨(R u101 Z1954 101),(R (R Z6790 u4 4) u68 68),(R u101 Z1954 101),(R u101 Z1954 101)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z2084,(R (R Z6841 u4 4) u68 68),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z772 u75 75) u80 80),(R u112 Z2473 112),Z7143,(R (R Z772 u75 75) u80 80)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z3317,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1608 96),Z3854,(R u96 Z1608 96),(R u96 Z1608 96)⟩⟩,⟨⟨(R Z322 u3 3),(R u74 Z2171 74),(R (R Z6881 u4 4) u68 68),(R Z322 u3 3)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u113 Z2604 113),(R (R Z7480 u54 54) u118 118),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u11 Z1374 11),Z3428,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R Z1761 u97 97),Z5687,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R u112 Z2274 112),Z7007,(R u74 (R Z507 u73 73) 74)⟩,⟨(R Z1040 u68 68),(R (R (R Z2888 u118 118) u119 119) u128 128),(R (R Z7624 u54 54) u118 118),(R Z1040 u68 68)⟩,⟨(R u96 Z1445 96),Z3509,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z1845,(R (R Z6738 u4 4) u68 68),Z1845,Z1845⟩⟩,⟨⟨Z633,(R u112 Z2376 112),Z7092,Z633⟩,⟨(R u85 Z1185 85),Z3054,Z7785,(R u85 Z1185 85)⟩,⟨(R u32 Z1520 32),Z3645,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z1976 u118 118),(R (R Z6800 u4 4) u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R u101 Z2014 101),(R (R Z6809 u4 4) u68 68),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R Z644 u9 9),(R u112 Z2389 112),Z7105,(R Z644 u9 9)⟩,⟨(R u32 Z1206 32),(R u125 Z3141 125),(R (R Z7825 u54 54) u118 118),(R u32 Z1206 32)⟩,⟨(R u96 Z1558 96),Z3699,(R u96 Z1558 96),(R u96 Z1558 96)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z2131 u73 73) u97 97),(R (R Z6850 u4 4) u68 68),(R u1 Z195 1)⟩,⟨Z897,(R u113 Z2506 113),(R (R Z7164 u54 54) u118 118),Z897⟩,⟨Z1307,Z3323,Z1307,Z1307⟩,⟨(R u96 Z1649 96),Z3868,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨Z346,Z2183,(R (R Z6896 u54 54) u118 118),Z346⟩,⟨(R Z985 u81 81),Z2628,Z7533,(R Z985 u81 81)⟩,⟨Z1404,Z3445,Z1404,Z1404⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6718 u4 4) u68 68),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u11 Z522 11),(R u112 Z2285 112),(R (R Z7028 u54 54) u118 118),(R u11 Z522 11)⟩,⟨Z1095,(R u125 (R u113 Z2936 113) 125),Z7702,Z1095⟩,⟨(R u96 Z1457 96),Z3560,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z1869 u68 68),(R (R Z6745 u4 4) u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u48 Z2050 48),(R (R Z6816 u4 4) u68 68),(R u1 Z41 1)⟩,⟨(R (R Z670 u69 69) u73 73),(R u112 Z2431 112),Z7128,(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1235 96),(R u125 (R Z3157 u117 117) 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u96 Z1599 96),Z3706,(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩,⟨⟨Z292,Z2136,(R (R Z6863 u4 4) u68 68),Z292⟩,⟨Z927,(R u113 Z2550 113),(R (R Z7439 u54 54) u118 118),Z927⟩,⟨(R u74 Z1347 74),Z3328,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z1725,Z4985,Z1725,Z1725⟩⟩,⟨⟨(R Z352 u69 69),(R u11 Z2205 11),Z6939,(R Z352 u69 69)⟩,⟨Z993,Z2675,(R (R Z7547 u54 54) u118 118),Z993⟩,⟨(R Z1412 u75 75),Z3495,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z1814 u97 97),(R (R (R (R Z6726 u4 4) u54 54) u68 68) u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),(R u101 Z2326 101),(R (R Z7077 u54 54) u118 118),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u85 Z1127 85),Z2997,(R (R Z7736 u54 54) u118 118),(R u85 Z1127 85)⟩,⟨(R (R Z1490 u21 21) u61 61),Z3589,(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R Z6786 u4 4) u68 68),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u112 Z2067 112),(R (R (R (R Z6834 u4 4) u54 54) u68 68) u118 118),(R u65 Z67 65)⟩,⟨(R Z721 u80 80),(R u112 Z2437 112),Z7139,(R Z721 u80 80)⟩,⟨Z1254,(R u125 Z3249 125),Z1254,Z1254⟩,⟨(R u96 Z1603 96),Z3793,(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩,⟨⟨(R Z296 u69 69),Z2164,(R (R Z6872 u4 4) u68 68),(R Z296 u69 69)⟩,⟨(R Z933 u81 81),(R u113 Z2557 113),(R (R Z7469 u54 54) u118 118),(R Z933 u81 81)⟩,⟨Z1355,Z3394,Z1355,Z1355⟩,⟨(R (R Z1737 u33 33) u50 50),Z5254,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩,⟨⟨(R u74 Z498 74),(R Z2241 u75 75),Z7002,(R u74 Z498 74)⟩,⟨Z1024,(R u55 (R u53 Z2790 53) 55),Z7616,Z1024⟩,⟨(R u32 Z1432 32),Z3503,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z1819,(R (R Z6734 u4 4) u68 68),Z1819,Z1819⟩⟩,⟨⟨Z618,(R u125 (R u101 Z2338 101) 125),Z7088,Z618⟩,⟨(R u55 Z1167 55),Z3049,(R (R Z7777 u54 54) u118 118),(R u55 Z1167 55)⟩,⟨(R u85 Z1509 85),Z3641,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u101 Z1955 101),(R (R Z6793 u4 4) u68 68),(R u101 Z1955 101),(R u101 Z1955 101)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2105 u9 9) u33 33),(R (R Z6842 u4 4) u68 68),(R u65 Z71 65)⟩,⟨(R (R Z773 u75 75) u80 80),(R u112 Z2474 112),(R (R Z7153 u54 54) u118 118),(R (R Z773 u75 75) u80 80)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z3318,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1643 96),Z3855,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R Z326 u3 3),Z2176,Z6887,(R Z326 u3 3)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u113 Z2605 113),(R (R Z7496 u54 54) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1375,Z3430,Z1375,Z1375⟩,⟨(R Z1762 u97 97),Z5693,(R Z1762 u97 97),(R Z1762 u97 97)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R u112 Z2275 112),Z7016,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u85 Z1070 85),(R (R (R Z2890 u118 118) u119 119) u128 128),Z7630,(R u85 Z1070 85)⟩,⟨(R u96 Z1450 96),Z3514,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z1846,(R (R Z6739 u4 4) u68 68),Z1846,Z1846⟩⟩,⟨⟨Z634,(R u112 Z2377 112),Z7093,Z634⟩,⟨(R u85 Z1186 85),(R Z3075 u64 64),(R (R Z7788 u54 54) u118 118),(R u85 Z1186 85)⟩,⟨(R u96 Z1546 96),Z3647,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z1977,(R (R (R (R Z6801 u4 4) u54 54) u68 68) u118 118),Z1977,Z1977⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z2016 101),(R (R Z6812 u4 4) u68 68),(R u65 Z19 65)⟩,⟨(R (R Z666 u69 69) u73 73),(R u112 Z2428 112),Z7118,(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1209 32),(R u125 (R Z3153 u117 117) 125),Z7840,(R u32 Z1209 32)⟩,⟨(R u96 Z1559 96),Z3701,(R u96 Z1559 96),(R u96 Z1559 96)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z2133 u73 73) u97 97),(R (R (R (R Z6851 u4 4) u54 54) u68 68) u118 118),(R u1 Z199 1)⟩,⟨(R (R Z906 u17 17) u50 50),(R u113 Z2508 113),(R (R Z7165 u54 54) u118 118),(R (R Z906 u17 17) u50 50)⟩,⟨Z1316,Z3325,Z1316,Z1316⟩,⟨(R u96 Z1652 96),Z3875,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨(R Z347 u69 69),Z2189,Z6898,(R Z347 u69 69)⟩,⟨(R Z986 u81 81),Z2648,(R (R Z7534 u54 54) u118 118),(R Z986 u81 81)⟩,⟨(R Z1407 u75 75),Z3446,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6722 u4 4) u68 68),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u11 Z531 11),(R u112 Z2286 112),(R (R Z7029 u54 54) u118 118),(R u11 Z531 11)⟩,⟨(R u85 Z1122 85),(R u125 (R u113 Z2937 113) 125),Z7720,(R u85 Z1122 85)⟩,⟨(R u96 Z1458 96),Z3561,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u101 Z1899 101),(R (R Z6746 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u112 Z2058 112),(R (R Z6829 u4 4) u68 68),(R u1 Z42 1)⟩,⟨Z671,(R u112 Z2432 112),(R (R Z7132 u54 54) u118 118),Z671⟩,⟨(R u96 Z1238 96),(R u125 Z3190 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u96 Z1600 96),Z3756,(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩,⟨⟨Z293,Z2138,(R (R (R (R Z6864 u4 4) u54 54) u68 68) u118 118),Z293⟩,⟨(R Z930 u81 81),(R u113 Z2551 113),Z7454,(R Z930 u81 81)⟩,⟨Z1348,Z3333,Z1348,Z1348⟩,⟨Z1727,Z5132,Z1727,Z1727⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z2223,(R (R Z6941 u54 54) u118 118),(R (R Z379 u4 4) u16 16)⟩,⟨(R Z1015 u4 4),Z2678,Z7554,(R Z1015 u4 4)⟩,⟨Z1413,Z3496,Z1413,Z1413⟩,⟨(R Z1815 u97 97),(R (R Z6728 u4 4) u68 68),(R Z1815 u97 97),(R Z1815 u97 97)⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),(R u125 (R u101 Z2329 101) 125),Z7079,(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u85 Z1129 85),(R (R Z3023 u51 51) u57 57),Z7738,(R u85 Z1129 85)⟩,⟨(R u125 (R u85 Z1501 85) 125),Z3613,(R u125 (R u85 Z1501 85) 125),(R u125 (R u85 Z1501 85) 125)⟩,⟨Z1924,(R (R Z6787 u4 4) u68 68),Z1924,Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u112 Z2071 112),(R (R Z6836 u4 4) u68 68),(R u65 Z68 65)⟩,⟨(R u11 Z735 11),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7140 u54 54) u118 118),(R u11 Z735 11)⟩,⟨Z1255,(R u125 Z3250 125),Z1255,Z1255⟩,⟨(R u96 Z1606 96),Z3823,(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩,⟨⟨(R Z298 u69 69),Z2167,(R (R (R (R Z6875 u4 4) u54 54) u68 68) u118 118),(R Z298 u69 69)⟩,⟨(R Z934 u81 81),(R u113 Z2558 113),Z7471,(R Z934 u81 81)⟩,⟨Z1360,Z3424,Z1360,Z1360⟩,⟨Z1749,Z5666,Z1749,Z1749⟩⟩,⟨⟨(R u74 Z504 74),(R u112 Z2269 112),(R (R Z7004 u54 54) u118 118),(R u74 Z504 74)⟩,⟨Z1028,(R u55 (R u53 Z2801 53) 55),(R (R Z7618 u54 54) u118 118),Z1028⟩,⟨(R u96 Z1440 96),Z3505,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z1820,(R (R Z6735 u4 4) u68 68),Z1820,Z1820⟩⟩,⟨⟨Z621,(R u125 (R u101 Z2341 101) 125),Z7089,Z621⟩,⟨(R u85 Z1175 85),Z3050,(R (R Z7782 u54 54) u118 118),(R u85 Z1175 85)⟩,⟨(R u125 (R u85 Z1510 85) 125),Z3642,(R u125 (R u85 Z1510 85) 125),(R u125 (R u85 Z1510 85) 125)⟩,⟨(R u101 Z1957 101),(R (R Z6796 u4 4) u68 68),(R u101 Z1957 101),(R u101 Z1957 101)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R (R Z6843 u4 4) u54 54) u68 68) u118 118),(R u65 Z126 65)⟩,⟨(R Z774 u80 80),(R u112 Z2477 112),(R (R Z7158 u54 54) u118 118),(R Z774 u80 80)⟩,⟨(R (R Z1301 u73 73) u81 81),Z3319,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u96 Z1644 96),Z3856,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨Z333,(R u74 Z2177 74),Z6888,Z333⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u113 Z2615 113),Z7499,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u11 Z1376 11),Z3434,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R Z1763 u97 97),(R (R Z6713 u4 4) u68 68),(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R u112 Z2279 112),(R (R Z7017 u54 54) u118 118),(R u74 (R Z509 u73 73) 74)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u113 Z2921 113),Z7688,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1451 96),Z3553,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z1847,(R (R Z6741 u4 4) u68 68),Z1847,Z1847⟩⟩,⟨⟨Z638,(R u112 Z2385 112),Z7101,Z638⟩,⟨(R u85 Z1188 85),Z3080,(R (R Z7789 u54 54) u118 118),(R u85 Z1188 85)⟩,⟨(R u96 Z1547 96),Z3649,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u55 Z1996 55),(R (R Z6803 u4 4) u68 68),(R u55 Z1996 55),(R u55 Z1996 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R u101 Z2018 101),(R (R (R (R Z6813 u4 4) u54 54) u68 68) u118 118),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R Z668 u69 69),(R u112 Z2429 112),Z7119,(R Z668 u69 69)⟩,⟨(R u96 Z1229 96),(R u125 (R Z3155 u117 117) 125),(R (R Z7846 u54 54) u118 118),(R u96 Z1229 96)⟩,⟨(R u96 Z1560 96),Z3703,(R u96 Z1560 96),(R u96 Z1560 96)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z2134 u73 73) u97 97),(R (R Z6853 u4 4) u68 68),(R u1 Z205 1)⟩,⟨(R (R Z907 u17 17) u50 50),(R u113 Z2512 113),Z7170,(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1333 u10 10),Z3326,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3881,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R Z348 u69 69),Z2203,Z6899,(R Z348 u69 69)⟩,⟨(R Z988 u81 81),(R (R Z2649 u50 50) u51 51),Z7536,(R Z988 u81 81)⟩,⟨(R Z1409 u75 75),Z3488,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z1809,(R (R Z6724 u4 4) u68 68),Z1809,Z1809⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z2295,Z7072,(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u85 Z1124 85),Z2993,Z7734,(R u85 Z1124 85)⟩,⟨Z1466,Z3563,Z1466,Z1466⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R Z6783 u4 4) u68 68),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u112 Z2061 112),(R (R Z6830 u4 4) u68 68),(R u1 Z45 1)⟩,⟨(R u74 Z702 74),(R u112 Z2435 112),Z7135,(R u74 Z702 74)⟩,⟨(R u96 Z1241 96),(R (R Z3210 u118 118) u128 128),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u96 Z1601 96),Z3763,(R u96 Z1601 96),(R u96 Z1601 96)⟩⟩,⟨⟨(R Z294 u69 69),Z2141,(R (R (R (R Z6869 u4 4) u54 54) u68 68) u118 118),(R Z294 u69 69)⟩,⟨(R Z931 u81 81),(R u113 Z2552 113),(R (R Z7456 u54 54) u118 118),(R Z931 u81 81)⟩,⟨(R u74 Z1350 74),Z3339,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5241,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R Z2237 u75 75),Z6950,(R (R Z404 u68 68) u80 80)⟩,⟨Z1017,Z2679,Z7564,Z1017⟩,⟨(R u32 Z1419 32),Z3498,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z1817 u97 97),(R (R Z6729 u4 4) u68 68),(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩,⟨⟨Z565,(R u101 Z2332 101),Z7082,Z565⟩,⟨(R Z1147 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z7749 u54 54) u118 118),(R Z1147 u118 118)⟩,⟨(R u85 Z1503 85),Z3632,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u101 Z1951 101),(R (R (R (R Z6788 u4 4) u54 54) u68 68) u118 118),(R u101 Z1951 101),(R u101 Z1951 101)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z2083,(R (R Z6839 u4 4) u68 68),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z771 u75 75) u80 80),(R u112 Z2472 112),Z7142,(R (R Z771 u75 75) u80 80)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z3262 u119 119) u128 128),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1607 96),Z3852,(R u96 Z1607 96),(R u96 Z1607 96)⟩⟩,⟨⟨Z320,(R u74 Z2169 74),(R (R (R (R Z6876 u4 4) u54 54) u68 68) u118 118),Z320⟩,⟨Z936,(R u113 Z2603 113),Z7472,Z936⟩,⟨(R u11 Z1363 11),Z3427,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R Z1760 u97 97),Z5674,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R u112 Z2273 112),Z7006,(R u74 (R Z506 u73 73) 74)⟩,⟨Z1030,(R u55 (R u53 Z2802 53) 55),Z7621,Z1030⟩,⟨(R u96 Z1444 96),Z3506,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z1821,(R (R Z6737 u4 4) u68 68),Z1821,Z1821⟩⟩,⟨⟨Z632,(R u112 Z2375 112),(R (R Z7090 u54 54) u118 118),Z632⟩,⟨(R u85 Z1177 85),Z3052,Z7784,(R u85 Z1177 85)⟩,⟨(R u125 (R u85 Z1512 85) 125),Z3644,(R u125 (R u85 Z1512 85) 125),(R u125 (R u85 Z1512 85) 125)⟩,⟨(R u101 Z1959 101),(R (R Z6797 u4 4) u68 68),(R u101 Z1959 101),(R u101 Z1959 101)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6846 u4 4) u68 68),(R u65 Z127 65)⟩,⟨(R (R Z775 u75 75) u80 80),(R u112 Z2481 112),Z7160,(R (R Z775 u75 75) u80 80)⟩,⟨(R (R Z1305 u73 73) u81 81),Z3320,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u96 Z1645 96),Z3863,(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨Z344,(R u74 Z2180 74),Z6891,Z344⟩,⟨Z968,(R u113 Z2616 113),(R (R Z7517 u54 54) u118 118),Z968⟩,⟨(R u11 Z1380 11),Z3437,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z1765,(R (R Z6716 u4 4) u68 68),Z1765,Z1765⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R u112 Z2280 112),(R (R Z7022 u54 54) u118 118),(R u74 (R Z510 u73 73) 74)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u125 (R u113 Z2924 113) 125),Z7699,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1452 96),Z3555,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z1852,(R (R Z6742 u4 4) u68 68),Z1852,Z1852⟩⟩,⟨⟨(R Z639 u9 9),(R u112 Z2387 112),(R (R Z7102 u54 54) u118 118),(R Z639 u9 9)⟩,⟨Z1191,Z3086,Z7794,Z1191⟩,⟨(R u96 Z1556 96),Z3651,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u101 Z2004 101),(R (R Z6804 u4 4) u68 68),(R u101 Z2004 101),(R u101 Z2004 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11427 ok11427)
