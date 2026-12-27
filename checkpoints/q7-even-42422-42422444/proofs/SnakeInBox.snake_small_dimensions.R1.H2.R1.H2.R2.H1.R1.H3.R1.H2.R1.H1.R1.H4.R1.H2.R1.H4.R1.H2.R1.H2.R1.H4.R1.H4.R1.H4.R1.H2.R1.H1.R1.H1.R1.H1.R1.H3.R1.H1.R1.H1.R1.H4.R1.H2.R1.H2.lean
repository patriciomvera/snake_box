import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s32144 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 8043537104443686584344) (lf 1138823) (lf 1138823)) (node (lf 7315234829) (lf 1098966829294845966) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472097464460) (lf 909804095509250060) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8456355886) (lf 9224254827052323602458) (lf 8456355886) (lf 8456355886))) (node (node (lf 96217938911371) (lf 6862900449926877265948) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107859607) (lf 945863682545041476) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573217476) (lf 7453232281387094294542) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1121531562716496056) (lf 1126010965704917042) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 118757994471574) (lf 8043600158137004769310) (lf 118757994471574) (lf 118757994471574)) (node (lf 1548469) (lf 747680004065902600) (lf 1548469) (lf 1548469)) (node (lf 104576584825608357357961242) (lf 1044926379994693652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391789)) (node (node (lf 105014031999119) (lf 981884782781349942) (lf 105014031999119) (lf 105014031999119)) (node (lf 127007486173319) (lf 1098993765584617480) (lf 127007486173319) (lf 127007486173319)) (node (lf 1826977) (lf 8707610882799672016918) (lf 1826977) (lf 1826977)) (lf 8043465042451602014224))) (node (node (node (lf 13355835527) (lf 8855220865286147522584) (lf 13355835527) (lf 13355835527)) (node (lf 105015105872015) (lf 725164212468531222) (lf 105015105872015) (lf 105015105872015)) (node (lf 122059683872966) (lf 7748524300655548481548) (lf 122059683872966) (lf 122059683872966)) (node (lf 16577880275) (lf 9224416956638909235226) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072136) (lf 6862972507520915324956) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 1107996569813041226) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 8560172033800502018062) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846332125) (lf 9076689904751377694788) (lf 16846332125) (lf 16846332125))) (node (node (lf 120407060603027) (lf 8043708244528061857822) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 945840589646282760) (lf 12819325087) (lf 12819325087)) (node (lf 138003407790235) (lf 945863679390810132) (lf 138003407790235) (lf 138003407790235)) (lf 3457353)) (node (node (lf 1319065) (lf 1080973870188331080) (lf 1319065) (lf 1319065)) (node (lf 128106595147973) (lf 7305550241306580729868) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 9002893895968383074326) (lf 16577781927) (lf 16577781927)) (lf 7379481334988652527632))) (node (node (node (lf 13624254603) (lf 819738703521300504) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 909815645750247450) (lf 16174686381) (lf 16174686381)) (node (lf 120410953392339) (lf 882783596853755918) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 8560172046994641551398) (lf 2023543) (lf 2023543))) (node (node (lf 5704491029) (lf 7600959364060951412764) (lf 5704491029) (lf 5704491029)) (node (lf 4094124059) (lf 945832893064773640) (lf 4094124059) (lf 4094124059)) (node (lf 8191327264458147414166) (lf 9076842997451894620174) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3391749) (lf 9224434994127162933316) (lf 3391749) (lf 3391749))) (node (node (lf 33537051025429) (lf 7822320299542938452008) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515681) (lf 107756703334408) (lf 1515681) (lf 1515681)) (node (lf 1810651) (lf 1107996566926999572) (lf 1810651) (lf 1810651)) (lf 3514795)) (node (node (lf 127005338443943) (lf 107756703195144) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314784459) (lf 1098955282677137420) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835670185) (lf 8560235088593331830806) (lf 136904835670185) (lf 136904835670185)) (lf 5829873772398985314328))) (node (node (node (lf 918820095555379338) (lf 7896134288639582126104) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16443187381) (lf 107756703334433) (lf 16443187381) (lf 16443187381)) (node (lf 64327135158341) (lf 8559964868217642598414) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 891820483057057842) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782210711) (lf 6715398556030482104350) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004373065261210) (lf 1107963581577674760) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 747682203089190932) (lf 16711885015) (lf 16711885015)) (node (lf 3473689) (lf 9076843030437243453514) (lf 3473689) (lf 3473689))) (node (node (lf 1302559) (lf 7896134300734210031662) (lf 1302559) (lf 1302559)) (node (lf 116561924366530) (lf 1126007667169984520) (lf 116561924366530) (lf 116561924366530)) (node (lf 8523603999) (lf 6125012669280108625942) (lf 8523603999) (lf 8523603999)) (lf 878294296514854936)) (node (node (lf 10920940896786848227336) (lf 88520081686540) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 59928551661581) (lf 7231817308207136849932) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 9224119719063502241818) (lf 132507057873101) (lf 132507057873101)) (lf 7600770210677578252312)))) (node (node (node (node (lf 1597579) (lf 6420241640352802766872) (lf 1597579) (lf 1597579)) (node (lf 12684992653) (lf 84671052595220) (lf 12684992653) (lf 12684992653)) (node (lf 5436465223) (lf 1098955282677383180) (lf 5436465223) (lf 5436465223)) (node (lf 62129722695729) (lf 8707755000186771390490) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6420178585566483398790) (lf 7822131141761518780444) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802505322647) (lf 1107993271278157892) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587207) (lf 9224119712466432475150) (lf 48934106587207) (lf 48934106587207)) (node (lf 8456724538) (lf 1126015363751493682) (lf 8456724538) (lf 8456724538))) (node (node (lf 32437673631771) (lf 7822257243650597011486) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 909809593067159560) (lf 1564735) (lf 1564735)) (node (lf 121510733439131) (lf 1125991174495322132) (lf 121510733439131) (lf 121510733439131)) (lf 3359031)) (node (node (lf 7010483411371519295630) (lf 9150485882748046737466) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8486466154191170060422) (lf 1108013059601661960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 122060556402848) (lf 891795194289471510) (lf 122060556402848) (lf 122060556402848)) (lf 7600761199080276983824))) (node (node (node (lf 891803995751956615) (lf 7379508360984463310872) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 104465417232526) (lf 891801246972297238) (lf 104465417232526) (lf 104465417232526)) (node (lf 122059683840142) (lf 7748542315054057996300) (lf 122059683840142) (lf 122059683840142)) (node (lf 8054022228) (lf 9224470999834437779482) (lf 8054022228) (lf 8054022228))) (node (node (lf 792721505079378060) (lf 8043591149838238384156) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12416639157) (lf 1108013062487457896) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415255) (lf 9224254820455253835790) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443613373) (lf 8707773037675025088580) (lf 16443613373) (lf 16443613373))) (node (node (lf 102815008776339) (lf 8855419026968287068190) (lf 102815008776339) (lf 102815008776339)) (node (lf 860289795624386718) (lf 1107970178647539720) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9224371956933029609626) (lf 1107993268392067092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391829)) (node (node (lf 12081004712) (lf 10805583892) (lf 12081004712) (lf 12081004712)) (node (lf 118760746303684) (lf 8707502790911056789516) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642313) (lf 7748524306153106620438) (lf 66528037642313) (lf 66528037642313)) (lf 7600878292670588829712))) (node (node (node (lf 909811796654784651) (lf 7822257240352062128152) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 31889461510195) (lf 1062938033081122842) (lf 31889461510195) (lf 31889461510195)) (node (lf 133605361377491) (lf 1044913185855012878) (lf 133605361377491) (lf 133605361377491)) (node (lf 69826975031351) (lf 9224254833649393369126) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650343447) (lf 9150566931048665137180) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341787) (lf 1125976880843948040) (lf 4228341787) (lf 4228341787)) (node (lf 9076798001593970114710) (lf 693636807732150292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 8707773038774536716358) (lf 3482023) (lf 3482023))) (node (node (lf 85835946946058649289785356) (lf 8043618180232095678508) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 127550328553480) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 1098993765584617492) (lf 14832803997) (lf 14832803997)) (lf 3506545)) (node (node (lf 100617059360903) (lf 111061479538696) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 6124994649384040972300) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117020816129196200) (lf 9224317875248083648534) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 7379400274593406222360))) (node (node (node (lf 1171471) (lf 927825094578389016) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 111061479538738) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 6125012664882062114830) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440393833) (lf 1062957271447273522) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7896026202252887867526) (lf 8043564129339985739806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094124085) (lf 91262015406088) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 909811792090447892) (lf 14564368537) (lf 14564368537)) (node (lf 3391773) (lf 9076843034835289964626) (lf 3391773) (lf 3391773))) (node (node (lf 52228882915343) (lf 981880384734838830) (lf 52228882915343) (lf 52228882915343)) (node (lf 47284235075655) (lf 1062958370958917640) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038159) (lf 7748326147769501958166) (lf 14967038159) (lf 14967038159)) (lf 963877532842246168)) (node (node (lf 128104984289447) (lf 1125988426924900364) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793849541) (lf 9076491715581447454732) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 945840589646479386) (lf 16175177933) (lf 16175177933)) (lf 8855148807692109463576)))) (node (node (node (node (lf 172041) (lf 6715398552731947221016) (lf 172041) (lf 172041)) (node (lf 1433647) (lf 108862456250388) (lf 1433647) (lf 1433647)) (node (lf 5302214671) (lf 7453367388276404027404) (lf 5302214671) (lf 5302214671)) (node (lf 132506990739632) (lf 7748542322750639390746) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 7600842271574581174406) (lf 9150296715071022415900) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1107989974287310998) (lf 1062958374515998790) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 52232641470487) (lf 945833992576712718) (lf 52232641470487) (lf 52232641470487)) (node (lf 16846315707) (lf 1099008059235991602) (lf 16846315707) (lf 16846315707))) (node (node (lf 31887850700827) (lf 9150422816960100646942) (lf 31887850700827) (lf 31887850700827)) (node (lf 8523341883) (lf 1098960780235292680) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356819) (lf 115454224252948) (lf 138003676356819) (lf 138003676356819)) (lf 3375425)) (node (node (lf 8191210140627843072142) (lf 8855419042361449857082) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 40136939708425) (lf 1126029657402867720) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 1062931982679687190) (lf 1990891) (lf 1990891)) (lf 8043492064049366286352))) (node (node (node (lf 2751668233) (lf 6863008534118911098904) (lf 2751668233) (lf 2751668233)) (node (lf 3288670225) (lf 1107974029086474262) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 9002956940865608237068) (lf 5436448785) (lf 5436448785)) (node (lf 136905641320629) (lf 909818389160411174) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161207443) (lf 7379535384781250838556) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 76967156219912) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 8707754993589701623822) (lf 135804116164807) (lf 135804116164807)) (node (lf 134156258083004) (lf 8560235113882099269700) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 6862900449933387776138) (lf 7379481348182792060968) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564861) (lf 891803990382395400) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 1044943972181000212) (lf 6241869909) (lf 6241869909)) (lf 3359067)) (node (node (lf 1368103) (lf 88520081375240) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 747674506507747340) (lf 1663051) (lf 1663051)) (node (lf 65978214719528) (lf 9076689879462610255894) (lf 65978214719528) (lf 65978214719528)) (lf 7822257235954015617040))) (node (node (node (lf 24740957921293) (lf 7600959361861928157208) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 882796790993436705) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 1125977980355641358) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69277219209270) (lf 8707755006783841157158) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 29688827412503) (lf 6862945487022662680606) (lf 29688827412503) (lf 29688827412503)) (node (lf 67623924949019) (lf 747675606019325960) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385289) (lf 891795194289242132) (lf 5973385289) (lf 5973385289)) (node (lf 3375377) (lf 8707809067571555745862) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736230924) (lf 7600878309163263246382) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5704851525) (lf 137447141163016) (lf 5704851525) (lf 5704851525)) (node (lf 1826911) (lf 1099005860212703252) (lf 1826911) (lf 1826911)) (lf 3449251)) (node (node (lf 1035927981531660455) (lf 134151224066056) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8634058123378647646346) (lf 7453160222693544607756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250187) (lf 747682203894595610) (lf 16846250187) (lf 16846250187)) (lf 6198817661073102192664))) (node (node (node (lf 43433863667727) (lf 963853891597418520) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307680279) (lf 134151224066098) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307530437) (lf 8559982882616152113166) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445145505848) (lf 909835981346619442) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759301653) (lf 6862999530218191224862) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074909) (lf 111055640625160) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 1098962979258581012) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 9076897078030818508882) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614550798358) (lf 8043618184630142189620) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 118211393167559) (lf 945866977925742600) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 9076491721079005593622) (lf 778329) (lf 778329)) (lf 927851487487967304)) (node (node (lf 1044936280432255142) (lf 747686058359308302) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 121509793849485) (lf 7305658327697637818380) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080994218401956012) (lf 1107970178647736346) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 6641584554839210524696)))) (node (node (node (node (lf 565269) (lf 7600842268271616311320) (lf 565269) (lf 565269)) (node (lf 516143) (lf 129753177489428) (lf 516143) (lf 516143)) (node (lf 122609439695047) (lf 9002893890470824935436) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577896691) (lf 9076743924857162055706) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 7600815248872875294748) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 945866983227408458) (lf 1515577) (lf 1515577)) (node (lf 65427317907479) (lf 1125977980355887118) (lf 65427317907479) (lf 65427317907479)) (node (lf 138005018534075) (lf 7453376426261984362564) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 87421711769739) (lf 8043681222930297585694) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341871) (lf 84665750994952) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356763) (lf 135247849472020) (lf 138003676356763) (lf 138003676356763)) (lf 3506497)) (node (node (lf 270361) (lf 8855365006862502707272) (lf 270361) (lf 270361)) (node (lf 99135164195684672269221896) (lf 639588114242846732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 7305793441184017317910) (lf 16577798375) (lf 16577798375)) (lf 6862963493724590800912))) (node (node (node (lf 40133852274697) (lf 7822239225953552613400) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702673) (lf 882794047985975322) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 675618010907705358) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114357) (lf 1107976775717503014) (lf 16712114357) (lf 16712114357))) (node (node (lf 29139004497941) (lf 8043618171436002656284) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622825) (lf 76969169485832) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 9224281842053018107918) (lf 122609976533143) (lf 122609976533143)) (node (lf 115457138711704186634616894) (lf 9003056050843736145988) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8043618171440365453450) (lf 7600896320263237877800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548473) (lf 1062940778772611080) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 945866977925742612) (lf 6241820701) (lf 6241820701)) (lf 3408225)) (node (node (lf 3624206375) (lf 88521021014024) (lf 3624206375) (lf 3624206375)) (node (lf 6040436811) (lf 909804095509004300) (lf 6040436811) (lf 6040436811)) (node (lf 128108608430249) (lf 8707773012386257649686) (lf 128108608430249) (lf 128108608430249)) (lf 7896134284241535614992))) (node (node (node (lf 112711552835723) (lf 9150485864056349065240) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363464596172608782356) (lf 909818394999078950) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 48933972369477) (lf 7231799294908138962958) (lf 48933972369477) (lf 48933972369477)) (node (lf 135805189939383) (lf 9076743931454231822374) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47282624118807) (lf 6862963501421172195358) (lf 47282624118807) (lf 47282624118807)) (node (lf 138001528610971) (lf 909805195020582920) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973286937) (lf 1062931982679457812) (lf 5973286937) (lf 5973286937)) (node (lf 3522833) (lf 9076861042636729712710) (lf 3522833) (lf 3522833))) (node (node (lf 121508719730829) (lf 837765196658720814) (lf 121508719730829) (lf 121508719730829)) (node (lf 954875284611965122) (lf 1044942872669356040) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376087583) (lf 1108015258624950292) (lf 6376087583) (lf 6376087583)) (lf 3359103)) (node (node (lf 1384489) (lf 88520081440780) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 9076473701182937939980) (lf 59928551710789) (lf 59928551710789)) (node (lf 7517085772) (lf 8560036932408750424090) (lf 7517085772) (lf 7517085772)) (lf 6715326495137909162008))) (node (node (node (lf 96216999387271) (lf 6346391615862070296604) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633258007) (lf 891820487016497220) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 9224065669270903930894) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775456473) (lf 945866977925742642) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84628054252200188107210772) (lf 6863008537417445982238) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 134148203380744) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 882796790993436692) (lf 67626072694859) (lf 67626072694859)) (lf 3522847)) (node (node (lf 105014032031895) (lf 7896107283534492270646) (lf 105014032031895) (lf 105014032031895)) (node (lf 118210990497927) (lf 1107996566926999560) (lf 118210990497927) (lf 118210990497927)) (node (lf 1056857) (lf 7305658333195195957270) (lf 1056857) (lf 1056857)) (lf 6346364587667236257808)) (node (node (lf 475182) (lf 909815644944941070) (lf 475182) (lf 475182)) (node (lf 130305886822541) (lf 9076545758776975998988) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523472943) (lf 8560172040397571784730) (lf 8523472943) (lf 8523472943)) (lf 7527028270378879615000))))) (node (node (node (node (node (lf 1204359) (lf 8855193843688383250456) (lf 1204359) (lf 1204359)) (node (lf 11068532865974057410572) (lf 1107974028549603342) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1062970472097415308) (lf 945832893065084940) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 7453376403172240179226) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955787) (lf 7379409283991684235292) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802102669479) (lf 1044942876494856260) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716114) (lf 7748380186566983991310) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1121530463204868280) (lf 1044950569250865202) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 972878685320454294) (lf 7379535385880762466334) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12684992669) (lf 82466727706632) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357895706) (lf 1062940778772611092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375413)) (node (node (lf 122606218043535) (lf 7600959380553625829434) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486466157489772093634) (lf 1108000964973576200) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810649) (lf 9076545764274534137878) (lf 1810649) (lf 1810649)) (lf 5829873768000938803216))) (node (node (node (lf 11208417415) (lf 9150368770466037219352) (lf 11208417415) (lf 11208417415)) (node (lf 855780697969049742) (lf 747686058896179222) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999912930287337614) (lf 8560181039900245147660) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 9003074042152501477402) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 8043564128240474112028) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 1044950573076250706) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 8707745986390446866446) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846332093) (lf 9224263857341322543172) (lf 16846332093) (lf 16846332093))) (node (node (lf 102814874558603) (lf 8855364983772758523934) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292335) (lf 1044919782924828680) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675210) (lf 1044942872669356052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490121)) (node (node (lf 1319057) (lf 1080983765792981082) (lf 1319057) (lf 1319057)) (node (lf 128107668906183) (lf 7453124193896525578252) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 9076680872263355498518) (lf 15503777959) (lf 15503777959)) (lf 7600842263873569800208))) (node (node (node (lf 10403045515) (lf 7379535382582227583000) (lf 10403045515) (lf 10403045515)) (node (lf 11879653521) (lf 945844442769276954) (lf 11879653521) (lf 11879653521)) (node (lf 133605092925651) (lf 891790796242714638) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827109511255) (lf 8707745999584586399782) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46732801187861) (lf 8043699236229295472668) (lf 46732801187861) (lf 46732801187861)) (node (lf 8254890043) (lf 1044912086343319560) (lf 8254890043) (lf 8254890043)) (node (lf 9076798002144061571222) (lf 9224416950041839468558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3416479) (lf 9076897070334237114436) (lf 3416479) (lf 3416479))) (node (node (lf 51129237069845) (lf 7896107275837910876200) (lf 51129237069845) (lf 51129237069845)) (node (lf 1450145) (lf 108856349179912) (lf 1450145) (lf 1450145)) (node (lf 14832853149) (lf 1126010965704917012) (lf 14832853149) (lf 14832853149)) (lf 3539297)) (node (node (lf 100616656707719) (lf 107762944606216) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410282221707) (lf 1107962482066096140) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117024664621465800) (lf 8707809041183276679190) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 6198808653873847435288))) (node (node (node (lf 918828891648401546) (lf 8043708241229526974488) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443220149) (lf 107762944606258) (lf 16443220149) (lf 16443220149)) (node (lf 46734814781461) (lf 8707538820807587446798) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117028512710705334) (lf 909834881834975282) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6715326495144419672198) (lf 6862972508620426952734) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 137451571470490) (lf 1125977980355592200) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384921) (lf 84665750994964) (lf 14564384921) (lf 14564384921)) (node (lf 3490073) (lf 9076861044835752968266) (lf 3490073) (lf 3490073))) (node (node (lf 17044242358287) (lf 8043708253324154880046) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 909835981346619400) (lf 1630279) (lf 1630279)) (node (lf 14967070935) (lf 693636809342795798) (lf 14967070935) (lf 14967070935)) (lf 878297595049787416)) (node (node (lf 11879653543) (lf 891801246301208588) (lf 11879653543) (lf 11879653543)) (node (lf 100344237589254090412032012) (lf 7305604284502109274124) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 882790193923768346) (lf 132507057873069) (lf 132507057873069)) (lf 7822131139562495524888)))) (node (node (node (node (lf 1597587) (lf 7379472332187444281368) (lf 1597587) (lf 1597587)) (node (lf 15906349229) (lf 10804936724) (lf 15906349229) (lf 15906349229)) (node (lf 5302214727) (lf 1107962482066341900) (lf 5302214727) (lf 5302214727)) (node (lf 111225898279994892218925104) (lf 9002902905366661087258) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7600770206283894702214) (lf 7895918118056491204636) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135801968320663) (lf 909835987185123398) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254355) (lf 882783596854001678) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255127610) (lf 1062977062656868402) (lf 8255127610) (lf 8255127610))) (node (node (lf 50029859676187) (lf 7896044219945569435678) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 945838390622994440) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139083) (lf 107756703334420) (lf 138003542139083) (lf 138003542139083)) (lf 3359035)) (node (node (lf 8191075032088930599054) (lf 8043699252721969889338) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486466157489704943750) (lf 1126027458379579400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 909809593067388950) (lf 1925351) (lf 1925351)) (lf 8043483056850111528976))) (node (node (node (lf 1677860873) (lf 7600869289869380583448) (lf 1677860873) (lf 1677860873)) (node (lf 855780697969049742) (lf 909815645481811990) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465229) (lf 8560199054298754662412) (lf 5436465229) (lf 5436465229)) (node (lf 8054022196) (lf 9224480007033692536858) (lf 8054022196) (lf 8054022196))) (node (node (lf 96767761850510) (lf 6863008536317934354460) (lf 96767761850510) (lf 96767761850510)) (node (lf 12416639145) (lf 1099008062255956076) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 7453376396575170412558) (lf 122609976631495) (lf 122609976631495)) (node (lf 137455329968348) (lf 9002920942854914785348) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 120407194820755) (lf 9150566932148176764958) (lf 120407194820755) (lf 120407194820755)) (node (lf 499769) (lf 1125984577425457160) (lf 499769) (lf 499769)) (node (lf 9224362949183415074970) (lf 1126007667169984532) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3424597)) (node (node (lf 1409192) (lf 88521021857818) (lf 1409192) (lf 1409192)) (node (lf 127556839325892) (lf 9076437672385918910476) (lf 127556839325892) (lf 127556839325892)) (node (lf 66528037642281) (lf 8560181045397803286550) (lf 66528037642281) (lf 66528037642281)) (lf 7896026197850478526480))) (node (node (node (lf 1155085) (lf 7896044216647034552344) (lf 1155085) (lf 1155085)) (node (lf 3624304691) (lf 1098966830100152346) (lf 3624304691) (lf 3624304691)) (node (lf 133605361344659) (lf 1062927584632930318) (lf 133605361344659) (lf 133605361344659)) (node (lf 69277286588502) (lf 7453376409769309945894) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 47830836387863) (lf 981870489130188828) (lf 47830836387863) (lf 47830836387863)) (node (lf 8254906427) (lf 78066667864072) (lf 8254906427) (lf 8254906427)) (node (lf 1777753) (lf 747680004065902612) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 9002920943954426413126) (lf 3514795) (lf 3514795))) (node (node (lf 85837127537679366701088780) (lf 837764097147093036) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 129749620244488) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 1108000964973576212) (lf 1810637) (lf 1810637)) (lf 3539313)) (node (node (lf 127005875364007) (lf 115459526115336) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456770) (lf 675616913275142156) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117024664621220008) (lf 9076843001849941131286) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 7600761203478323494936))) (node (node (node (lf 25840603766799) (lf 7896161310237346398232) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796951) (lf 115459526115378) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726248130400632852) (lf 693632411296284686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440295513) (lf 1098986069003108402) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7896026205551489900678) (lf 8855220868584682405918) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094124077) (lf 3355607048) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 945840589646282772) (lf 16711885001) (lf 16711885001)) (node (lf 3440925) (lf 9224416987425234813010) (lf 3440925) (lf 3440925))) (node (node (lf 52231030431771) (lf 7896026217641687826484) (lf 52231030431771) (lf 52231030431771)) (node (lf 5235081287) (lf 1098987168514752520) (lf 5235081287) (lf 5235081287)) (node (lf 14967038111) (lf 8559982887014198624278) (lf 14967038111) (lf 14967038111)) (lf 878304192522305566)) (node (node (lf 128105521160359) (lf 88520215658510) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871749) (lf 9224065668171392303116) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177901) (lf 1044919782925025306) (lf 16175177901) (lf 16175177901)) (lf 9150296712871999160344)))) (node (node (node (node (lf 565257) (lf 6862972505321892069400) (lf 565257) (lf 565257)) (node (lf 401455) (lf 111061479538708) (lf 401455) (lf 401455)) (node (lf 6375989319) (lf 7748515293456293724172) (lf 6375989319) (lf 6375989319)) (node (lf 16175169712) (lf 8560235090792355086362) (lf 16175169712) (lf 16175169712))) (node (node (lf 7600842271574514024582) (lf 711654511487467548) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1107986675685179542) (lf 1098987171535028294) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65426781003847) (lf 1044913185855258638) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250203) (lf 1108015258624950322) (lf 16846250203) (lf 16846250203))) (node (node (lf 49481915793435) (lf 837756400565698590) (lf 49481915793435) (lf 49481915793435)) (node (lf 4228309039) (lf 1107967979624251400) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066907) (lf 127550328553492) (lf 122610245066907) (lf 122610245066907)) (lf 3408193)) (node (node (lf 1318945) (lf 9150566947541339553850) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 1108019656671526920) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 1098960780235522070) (lf 1925315) (lf 1925315)) (lf 711647914417700880))) (node (node (node (lf 4899151881) (lf 7379517368183718068248) (lf 4899151881) (lf 4899151881)) (node (lf 7583703057) (lf 747686059164614682) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 9076743917160580661260) (lf 5436416017) (lf 5436416017)) (node (lf 16443662549) (lf 945847186716246054) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161240211) (lf 7527109337371195686940) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 675616911396012040) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 7748542316153569624078) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523833463) (lf 9002956971651933814852) (lf 8523833463) (lf 8523833463))) (node (node (lf 8043492070650799079562) (lf 7600842277067709333544) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564857) (lf 909818389160312840) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 1062958370958917652) (lf 6241869901) (lf 6241869901)) (lf 3391835)) (node (node (lf 29689901285415) (lf 88520215609352) (lf 29689901285415) (lf 29689901285415)) (node (lf 50033081294923) (lf 76969169551372) (lf 50033081294923) (lf 50033081294923)) (node (lf 61579698176040) (lf 9224263832052555104278) (lf 61579698176040) (lf 61579698176040)) (lf 8043618164838932889616))) (node (node (node (lf 42333143965709) (lf 7822320290746845429784) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 882796797234806822) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206032956583854226) (lf 5682272792713718054926) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775538359) (lf 9224263840848648126502) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47281013456919) (lf 7379454321087469649950) (lf 47281013456919) (lf 47281013456919)) (node (lf 8254873627) (lf 78068681129992) (lf 8254873627) (lf 8254873627)) (node (lf 8120901717) (lf 909809593067159572) (lf 8120901717) (lf 8120901717)) (node (lf 3440913) (lf 9076843028238220197958) (lf 3440913) (lf 3440913))) (node (node (lf 103914386186381) (lf 819750798149206062) (lf 103914386186381) (lf 103914386186381)) (node (lf 5704884293) (lf 891820483057057800) (lf 5704884293) (lf 5704884293)) (node (lf 6376087639) (lf 1108013059601661972) (lf 6376087639) (lf 6376087639)) (lf 3506553)) (node (node (lf 1035923583082487942) (lf 135250735710216) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8634058124478159274122) (lf 7748308127873434304524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 137454793089226) (lf 7231871359099246788634) (lf 137454793089226) (lf 137454793089226)) (lf 6346391613663047041048))) (node (node (node (lf 42884040622095) (lf 981868290106933272) (lf 42884040622095) (lf 42884040622095)) (node (lf 65425170161715) (lf 135250735710258) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704738771155) (lf 8707556835206096961550) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955257345633878072) (lf 945864778902454322) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48929945346069) (lf 7822230222052832739358) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094009373) (lf 115454224007176) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278219) (lf 1107970178647539732) (lf 51133398278219) (lf 51133398278219)) (node (lf 3359007) (lf 9224480037820018114642) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614550798350) (lf 8855392017465150701620) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 127007486189767) (lf 1044946171204288520) (lf 127007486189767) (lf 127007486189767)) (node (lf 761945) (lf 9224065673668950442006) (lf 761945) (lf 761945)) (lf 1080973874818842696)) (node (node (lf 3959808045) (lf 88520215904270) (lf 3959808045) (lf 3959808045)) (node (lf 130305886871693) (lf 7453232280287582666764) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523751503) (lf 1125984577425653786) (lf 8523751503) (lf 8523751503)) (lf 6715371531134182948888)))) (node (node (node (node (lf 1170973287853948936) (lf 7822203197156533583896) (lf 1170973287853948936) (lf 1170973287853948936)) (node (lf 385039) (lf 134151224066068) (lf 385039) (lf 385039)) (node (lf 113813078204559) (lf 9076680866765797359628) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 8707908122574102265882) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361898505) (lf 8043537106642709839900) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655861) (lf 1044946175029739594) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 7305793436785970806798) (lf 65426780905495) (lf 65426780905495)) (node (lf 138004481663163) (lf 7748524331441874059332) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 102815008792731) (lf 8043699237328807100446) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 882790193923571720) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 137447141163028) (lf 138003407855819) (lf 138003407855819)) (lf 3522881)) (node (node (lf 270353) (lf 927851482857455688) (lf 270353) (lf 270353)) (node (lf 99135754527527676485877768) (lf 6124958620587021942796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 7453367393773962166294) (lf 15638257863) (lf 15638257863)) (lf 7527046280379342618640))) (node (node (node (lf 40134926082057) (lf 7896026202248525037592) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686383) (lf 882790198017556506) (lf 16174686383) (lf 16174686383)) (node (lf 5772050515) (lf 693632409685622798) (lf 5772050515) (lf 5772050515)) (node (lf 136905641074869) (lf 1125991174495420454) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190542357) (lf 8855274910680699322396) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622809) (lf 882782497342062600) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 8560235084195285319694) (lf 135804653068439) (lf 135804653068439)) (node (lf 1056895) (lf 9076843027138708570180) (lf 1056895) (lf 1056895))) (node (node (lf 8043618172539877081226) (lf 8043618178033072422952) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548465) (lf 1098969576328445960) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 1044946171204288532) (lf 6241755165) (lf 6241755165)) (lf 3440993)) (node (node (lf 3624255527) (lf 91262015512584) (lf 3624255527) (lf 3624255527)) (node (lf 120410416455883) (lf 945832893064839180) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 9002920917566147346454) (lf 136905372803273) (lf 136905372803273)) (lf 8043708236831480463376))) (node (node (node (lf 112711552868493) (lf 900803496814116888) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 945847192018108454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369429) (lf 7305586271203111387150) (lf 48933972369429) (lf 48933972369429)) (node (lf 1117028513516142806) (lf 9224317884044176670758) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 100615985488019) (lf 8043555122140730982430) (lf 100615985488019) (lf 100615985488019)) (node (lf 104466222637210) (lf 945833992576417800) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901657) (lf 1098960780235292692) (lf 8120901657) (lf 8120901657)) (node (lf 3375385) (lf 9224434995226674561094) (lf 3375385) (lf 3375385))) (node (node (lf 990895282853224602) (lf 7600959373956556062766) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 954875284611965122) (lf 1062957271447273480) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604055) (lf 1126029657402867732) (lf 8523604055) (lf 8523604055)) (lf 3383707)) (node (node (lf 57727112241161) (lf 76974471151628) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 9224047653772882788364) (lf 42336231399437) (lf 42336231399437)) (node (lf 7517085740) (lf 8707610884998695272474) (lf 7517085740) (lf 7517085740)) (lf 6862900447727854010392))) (node (node (node (lf 113809185431687) (lf 6420178592157042720796) (lf 113809185431687) (lf 113809185431687)) (node (lf 65425170161687) (lf 909834887673495620) (lf 65425170161687) (lf 65425170161687)) (node (lf 134704738771141) (lf 747675606824828942) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775456441) (lf 1044946171204288562) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84628054252200188107210760) (lf 7379517371482252951582) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548475) (lf 135247849226248) (lf 1548475) (lf 1548475)) (node (lf 50033349713947) (lf 891803990382395412) (lf 50033349713947) (lf 50033349713947)) (lf 3424553)) (node (node (lf 105014032031887) (lf 7896125297933001785398) (lf 105014032031887) (lf 105014032031887)) (node (lf 127007083520135) (lf 1126010965704917000) (lf 127007083520135) (lf 127007083520135)) (node (lf 106390194915959185433296928) (lf 7453232285785140805654) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 6862873421732043227152)) (node (node (lf 1417261) (lf 945844441963970574) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 9224119711366920847372) (lf 130306960629901) (lf 130306960629901)) (node (lf 8456634446) (lf 8707745992987516633114) (lf 8456634446) (lf 8456634446)) (lf 7600815246673852039192))))) (node (node (node (node (node (lf 1597575) (lf 9150341748868272947224) (lf 1597575) (lf 1597575)) (node (lf 11879686285) (lf 88520752545812) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 1044912086343630860) (lf 1695823) (lf 1695823)) (node (lf 7584194665) (lf 7748524308352129875994) (lf 7584194665) (lf 7584194665))) (node (node (lf 113811198697611) (lf 7526983236581629083676) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015642742935) (lf 1062957275004371012) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269854716100) (lf 9002758783581515202574) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2056315) (lf 1098993765584617522) (lf 2056315) (lf 2056315))) (node (node (lf 118759605141657) (lf 7527109338470707314718) (lf 118759605141657) (lf 118759605141657)) (node (lf 1548461) (lf 882787994900283400) (lf 1548461) (lf 1548461)) (node (lf 121510733439179) (lf 1098969576328445972) (lf 121510733439179) (lf 121510733439179)) (lf 3391797)) (node (node (lf 122608365592727) (lf 7822320309438543102010) (lf 122608365592727) (lf 122608365592727)) (node (lf 7896134315035445444742) (lf 1126015363751493640) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810593) (lf 9224119716864478986262) (lf 1810593) (lf 1810593)) (lf 6346382602065745772560))) (node (node (node (lf 13355901063) (lf 783709906502271000) (lf 13355901063) (lf 13355901063)) (node (lf 104465417232550) (lf 88520752775190) (lf 104465417232550) (lf 104465417232550)) (node (lf 113813011087502) (lf 8707754992490189996044) (lf 113813011087502) (lf 113813011087502)) (node (lf 2007157) (lf 9076861018447473901594) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015053) (lf 6862999529118679597084) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825541145) (lf 1126015366369067090) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 9002893891570336563214) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846266557) (lf 7748542345840383574084) (lf 16846266557) (lf 16846266557))) (node (node (lf 120407060603019) (lf 8043735266125826129950) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819292319) (lf 1062934181702746120) (lf 12819292319) (lf 12819292319)) (node (lf 8191345281055680184474) (lf 1062957271447273492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391821)) (node (node (lf 12148121769) (lf 10805583880) (lf 12148121769) (lf 12148121769)) (node (lf 128107668906181) (lf 7748272099076415275020) (lf 128107668906181) (lf 128107668906181)) (node (lf 1108013067185733798) (lf 9224254824853300346902) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 8855220860888101011472))) (node (node (node (lf 13624270987) (lf 7527109335172172431384) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 1044919782924886042) (lf 16174686377) (lf 16174686377)) (node (lf 118211795902611) (lf 909805195020632078) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827109511223) (lf 9002893904764476096550) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5704687637) (lf 8043735265026314502172) (lf 5704687637) (lf 5704687637)) (node (lf 67624059232283) (lf 1098955282677071880) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076770979996205891734) (lf 9076861011850404134926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3449251) (lf 9224480030123436720196) (lf 3449251) (lf 3449251))) (node (node (lf 33537051025421) (lf 8855337967672552390696) (lf 33537051025421) (lf 33537051025421)) (node (lf 855787295642878112) (lf 111055640870920) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14832804045) (lf 1044950569250865172) (lf 14832804045) (lf 14832804045)) (lf 3457393)) (node (node (lf 127005875314855) (lf 107760797122568) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206375243915) (lf 1125976880844013580) (lf 129206375243915) (lf 129206375243915)) (node (lf 1117024664621465768) (lf 9002956946363166375958) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 6420169582758764707864))) (node (node (node (lf 918828892453707914) (lf 8855364980474223640600) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134153036562613) (lf 107760797122610) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135158293) (lf 9076473702282449567758) (lf 64327135158293) (lf 64327135158293)) (node (lf 1112522164304265398) (lf 945863679390810162) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7895918115861830975622) (lf 7379481342685233922078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 137451705688218) (lf 82464848642056) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368585) (lf 882790193923571732) (lf 14564368585) (lf 14564368585)) (node (lf 3522841) (lf 9224471026222716846154) (lf 3522841) (lf 3522841))) (node (node (lf 34636696870935) (lf 8855364992568851546158) (lf 34636696870935) (lf 34636696870935)) (node (lf 47834058006599) (lf 945864778902454280) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070927) (lf 7231817313704694988822) (lf 14967070927) (lf 14967070927)) (lf 878301993096364056)) (node (node (lf 12416524455) (lf 1098966829160628236) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 8559982881516640485388) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726061) (lf 891797393312727066) (lf 15906726061) (lf 15906726061)) (lf 7895918115857467949080)))) (node (node (node (node (lf 106662426919046) (lf 7600833261072361553944) (lf 106662426919046) (lf 106662426919046)) (node (lf 15906218125) (lf 8657453076) (lf 15906218125) (lf 15906218125)) (node (lf 43435743043599) (lf 1125976880844259340) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057856689) (lf 9076689881661633511450) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7600842263877932630150) (lf 8043492070646436053020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855785096552431766) (lf 945864784204152902) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48934106587159) (lf 891790796242960398) (lf 48934106587159) (lf 48934106587159)) (node (lf 69277487677498) (lf 1108013059601662002) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 50031738724379) (lf 8043618172535514284062) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 1044917583901540360) (lf 4228341807) (lf 4228341807)) (node (lf 121510733373595) (lf 108856349179924) (lf 121510733373595) (lf 121510733373595)) (lf 3391803)) (node (node (lf 8191210140627843104918) (lf 8043708259921224646714) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 1099008059235991560) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 945838390623223830) (lf 1990887) (lf 1990887)) (lf 6862900443329807499280))) (node (node (node (lf 2751602697) (lf 7822230218754297856024) (lf 2751602697) (lf 2751602697)) (node (lf 104465350049934) (lf 1044923634303172630) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436465225) (lf 9002920912068589207564) (lf 5436465225) (lf 5436465225)) (node (lf 65978550091828) (lf 882796790993535014) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 96767761850508) (lf 7896026204447548293148) (lf 96767761850508) (lf 96767761850508)) (node (lf 12416639129) (lf 1108019659557224564) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 7748524301755060109326) (lf 135804653068499) (lf 135804653068499)) (node (lf 137455329837244) (lf 9076707919149887209540) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 102815008776331) (lf 981871588641816606) (lf 102815008776331) (lf 102815008776331)) (node (lf 499761) (lf 91262820859912) (lf 499761) (lf 499761)) (node (lf 9224371956382669815962) (lf 909835981346619412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3539285)) (node (node (lf 1474728) (lf 134151224172660) (lf 1474728) (lf 1474728)) (node (lf 127557845983430) (lf 675616911396077580) (lf 127557845983430) (lf 127557845983430)) (node (lf 62129453998121) (lf 8707754997987748134934) (lf 62129453998121) (lf 62129453998121)) (lf 7379535378184181071888))) (node (node (node (lf 3020038157) (lf 8043618169236979400728) (lf 3020038157) (lf 3020038157)) (node (lf 3892740147) (lf 1107974029354909722) (lf 3892740147) (lf 3892740147)) (node (lf 8929206034056162730178) (lf 1098956382188765198) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69277286588470) (lf 7748524314949199642662) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 47832447000599) (lf 6641584558137745408030) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840795) (lf 675618010907656200) (lf 3959840795) (lf 3959840795)) (node (lf 5973401685) (lf 82466727706644) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 9076707920249398837318) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280084) (lf 8043681230626878980140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 134148203626504) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 1126015363751493652) (lf 14832738461) (lf 14832738461)) (lf 3408249)) (node (node (lf 127005338427527) (lf 127554154201096) (lf 127005338427527) (lf 127005338427527)) (node (lf 8043708269824413548682) (lf 7231799293808627335180) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846266603) (lf 9076861016248450646038) (lf 16846266603) (lf 16846266603)) (lf 7822122132363240767512))) (node (node (node (lf 43432789811215) (lf 8043744270026546003992) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508531) (lf 127550328553505) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726246480931749908) (lf 7231817309306648477710) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528440295481) (lf 1107993268392067122) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7896026205551422750854) (lf 783713205037154334) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124061) (lf 107756703088648) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 1044919782924828692) (lf 14564270233) (lf 14564270233)) (node (lf 3473693) (lf 9003074072938827055186) (lf 3473693) (lf 3473693))) (node (node (lf 34636696838159) (lf 7379535397975390371892) (lf 34636696838159) (lf 34636696838159)) (node (lf 5771952199) (lf 1107994367903711240) (lf 5771952199) (lf 5771952199)) (node (lf 14966972575) (lf 8707556839604143472662) (lf 14966972575) (lf 14966972575)) (lf 900827139535339566)) (node (node (lf 15637815465) (lf 725162012908371982) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 747674507313201164) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 1062934181702942746) (lf 132507057627309) (lf 132507057627309)) (lf 711652312464211992)))) (node (node (node (node (lf 172045) (lf 7379481339386699038744) (lf 172045) (lf 172045)) (node (lf 3154436111) (lf 115459526115348) (lf 3154436111) (lf 3154436111)) (node (lf 5302181903) (lf 8560172032700990390284) (lf 5302181903) (lf 5302181903)) (node (lf 16175136944) (lf 8707809043382299934746) (lf 16175136944) (lf 16175136944))) (node (node (lf 1187857) (lf 6862945485923151052828) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 1107994370789785670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 1062927584633176078) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250171) (lf 1126029657402867762) (lf 16846250171) (lf 16846250171))) (node (node (lf 49481915809819) (lf 7600959365160463040542) (lf 49481915809819) (lf 49481915809819)) (node (lf 8523341879) (lf 1125982378402168840) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356811) (lf 129749620244500) (lf 138003676356811) (lf 138003676356811)) (lf 3440961)) (node (node (lf 270367) (lf 981886981804605498) (lf 270367) (lf 270367)) (node (lf 57729259970569) (lf 1126034055449444360) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 1107967979624480790) (lf 1990851) (lf 1990851)) (lf 6420223621556246741008))) (node (node (node (lf 4899282953) (lf 7527091320773662916632) (lf 4899282953) (lf 4899282953)) (node (lf 11879702701) (lf 88521021210650) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 9076842996352382992396) (lf 7583965201) (lf 7583965201)) (node (lf 134706483601589) (lf 1044926379994791974) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 115459056910483) (lf 7600896313666168111132) (lf 115459056910483) (lf 115459056910483)) (node (lf 16711622837) (lf 693631310173929480) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 8560199055398266290190) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800671) (lf 9076743947946906239044) (lf 8523800671) (lf 8523800671))) (node (node (lf 8043618172539944263826) (lf 7379508369780556333096) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564849) (lf 945847186716147720) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 1107994367903711252) (lf 6241869853) (lf 6241869853)) (lf 3539291)) (node (node (lf 29689901285415) (lf 10804690952) (lf 29689901285415) (lf 29689901285415)) (node (lf 5235114059) (lf 882782497342128140) (lf 5235114059) (lf 5235114059)) (node (lf 65977744687144) (lf 7748542320551616135190) (lf 65977744687144) (lf 65977744687144)) (lf 7527172381168909221904))) (node (node (node (lf 42334217707533) (lf 7896107267041817853976) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538661834773) (lf 882796795087323174) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 6124994650483552600078) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775440055) (lf 9076707902657212792870) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 387339256781275159) (lf 7600815249972386922526) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 94905178124558541550665754) (lf 882783596853706760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 945838390622994452) (lf 5973385241) (lf 5973385241)) (node (lf 3457297) (lf 9224416980828165046342) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230797) (lf 7896044228741662457902) (lf 121506572230797) (lf 121506572230797)) (node (lf 46184589230149) (lf 909834881834975240) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376087631) (lf 1126027458379579412) (lf 6376087631) (lf 6376087631)) (lf 3539321)) (node (node (lf 1035927981128999046) (lf 137449758998536) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1679437) (lf 8559964867118130970636) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7305658335394219212826) (lf 1941613) (lf 1941613)) (lf 6420178589958019465240))) (node (node (node (lf 42884040736783) (lf 1116976278928293912) (lf 42884040736783) (lf 42884040736783)) (node (lf 30239992635415) (lf 891820483057057825) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 9002704740385986658318) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554793) (lf 1044943972181000242) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 48929945346057) (lf 7896017198347805163550) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107381) (lf 127550328307720) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 1125984577425457172) (lf 67626206978075) (lf 67626206978075)) (lf 3473695)) (node (node (lf 86441664369572614550765582) (lf 9150539922645040398388) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113812943986823) (lf 1062960569982205960) (lf 113812943986823) (lf 113812943986823)) (node (lf 761937) (lf 747680004871340054) (lf 761937) (lf 761937)) (lf 5756068777307456864272)) (node (node (lf 376876) (lf 882794047180668942) (lf 376876) (lf 376876)) (node (lf 130306960629957) (lf 7748380185467472363532) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523751471) (lf 7305793443383040573466) (lf 8523751471) (lf 8523751471)) (lf 6862945483724127797272)))) (node (node (node (node (lf 10134610055) (lf 7895990173451506008088) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 135250735710228) (lf 3154436111) (lf 3154436111)) (node (lf 122609439694991) (lf 9224254819355742208012) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443662547) (lf 9003056027753991962650) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 6862963500321660567580) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655833) (lf 1062960573539254346) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038389123694614) (lf 7453367389375915655182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1130536563082215610) (lf 8560181070686570725444) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 120407194837147) (lf 8855355976573503766558) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 891797393312530440) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 891820483057057812) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 1319071) (lf 8855401035659521736776) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485861384) (lf 639588116256112652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 7748515298953851863062) (lf 15638257831) (lf 15638257831)) (lf 7822194185559232315408))) (node (node (node (lf 9597722763) (lf 8043600154838469885976) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 891797393312587802) (lf 11879686313) (lf 11879686313)) (node (lf 6040485971) (lf 747675606019375118) (lf 6040485971) (lf 6040485971)) (node (lf 16443416757) (lf 7305793449980110340134) (lf 16443416757) (lf 16443416757))) (node (node (lf 3556974613) (lf 9150422815860589019164) (lf 3556974613) (lf 3556974613)) (node (lf 1531963) (lf 891789696731021320) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 9076743918260092289038) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056889) (lf 9224416979728653418564) (lf 1056889) (lf 1056889))) (node (node (lf 1286173) (lf 7527172394363048755240) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 1107976775717404680) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 1062960569982205972) (lf 14832853205) (lf 14832853205)) (lf 3473761)) (node (node (lf 100617059377319) (lf 91270269943816) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509478091) (lf 1044912086343385100) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803241) (lf 9076707893861119770646) (lf 136905372803241) (lf 136905372803241)) (lf 9150512881256066826256))) (node (node (node (lf 112711552966797) (lf 8043699234030272217112) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716799950764785684) (lf 1044926383820439590) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 51132995625029) (lf 7453160223793056235534) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117028513516142774) (lf 8707908129171172032550) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 118209782145171) (lf 8855211861385427648542) (lf 118209782145171) (lf 118209782145171)) (node (lf 137451705696443) (lf 1044913185854963720) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384981) (lf 1107967979624251412) (lf 14564384981) (lf 14564384981)) (node (lf 3408153) (lf 9002956974950468698186) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615939724) (lf 8855337970971087274030) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 112163609419970) (lf 1098986069003108360) (lf 112163609419970) (lf 112163609419970)) (node (lf 8523604047) (lf 1126034055449444372) (lf 8523604047) (lf 8523604047)) (lf 3539327)) (node (node (lf 57728185999369) (lf 725162012774154252) (lf 57728185999369) (lf 57728185999369)) (node (lf 59929625469003) (lf 6125012663782550487052) (lf 59929625469003) (lf 59929625469003)) (node (lf 61579966644268) (lf 9002758790178584969242) (lf 61579966644268) (lf 61579966644268)) (lf 7379409281792660979736))) (node (node (node (lf 113810124972175) (lf 6641539521041959993372) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424633159703) (lf 945863679390810145) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 7231871352502177021966) (lf 134705007206597) (lf 134705007206597)) (node (lf 1121531563521933528) (lf 1098989367538040882) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84628054252200188107194376) (lf 7600878300367170224158) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 137447140917256) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 909818389160312852) (lf 67626072694811) (lf 67626072694811)) (lf 3506473)) (node (node (lf 122606218076303) (lf 7896134305132256542774) (lf 122606218076303) (lf 122606218076303)) (node (lf 127008023109831) (lf 1044950569250865160) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827037) (lf 7748380190965030502422) (lf 1827037) (lf 1827037)) (lf 7600743184681767469072)) (node (node (lf 7315267629) (lf 1044923633766301710) (lf 7315267629) (lf 7315267629)) (node (lf 1062970472097464516) (lf 882782497342373900) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8456634414) (lf 9002893898167406329882) (lf 8456634414) (lf 8456634414)) (lf 7822176175558769311768))))) (node (node (node (node (node (lf 1204363) (lf 756688308737998872) (lf 1204363) (lf 1204363)) (node (lf 15906250925) (lf 88521021014036) (lf 15906250925) (lf 15906250925)) (node (lf 5436465227) (lf 1062926485121548300) (lf 5436465227) (lf 5436465227)) (node (lf 62129722695761) (lf 8560181047596826542106) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113811198828687) (lf 7600770212876601507868) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322663) (lf 1098986072023400516) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 9076545759876487626766) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 1108000964973576242) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1269787) (lf 7600896314765679738910) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 891795194289242120) (lf 1548445) (lf 1548445)) (node (lf 138003542139091) (lf 1107976775717404692) (lf 138003542139091) (lf 138003542139091)) (lf 3424565)) (node (node (lf 122608365592719) (lf 8043681238323460374586) (lf 122608365592719) (lf 122608365592719)) (node (lf 8486430125394151096454) (lf 1062977062656868360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1777825) (lf 882787994900512790) (lf 1777825) (lf 1777825)) (lf 6862891436130552741904))) (node (node (node (lf 13356032135) (lf 6715425574329711493144) (lf 13356032135) (lf 13356032135)) (node (lf 96768768655502) (lf 882794047717539862) (lf 96768768655502) (lf 96768768655502)) (node (lf 122059683872910) (lf 9076689873965052117004) (lf 122059683872910) (lf 122059683872910)) (node (lf 66528305913909) (lf 9224434971037418749978) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87970662170764) (lf 7822230220953321111580) (lf 87970662170764) (lf 87970662170764)) (node (lf 8120639513) (lf 1099005863232700520) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 9076680867865308987406) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846135485) (lf 8560199085085080240196) (lf 16846135485) (lf 16846135485))) (node (node (lf 120409073885339) (lf 8043744273325080887326) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 1098962979258581000) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675162) (lf 1098986069003108372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457357)) (node (node (lf 12081004712) (lf 88520082333708) (lf 12081004712) (lf 12081004712)) (node (lf 1044953874296258756) (lf 8559928838321111941132) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 7453376400973216923670) (lf 1908841) (lf 1908841)) (lf 6862999522521609830416))) (node (node (node (lf 13624369291) (lf 7600896311467144855576) (lf 13624369291) (lf 13624369291)) (node (lf 32439284441139) (lf 1044923634571608090) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361361107) (lf 945833992576466958) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440148023) (lf 9076680881059448520742) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 8855419025868775440412) (lf 1237015) (lf 1237015)) (node (lf 4228341811) (lf 1107962482066030600) (lf 4228341811) (lf 4228341811)) (node (lf 9076798002144061472918) (lf 9224480000436622770190) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3457285) (lf 8560199086184591867974) (lf 3457285) (lf 3457285))) (node (node (lf 51129237069837) (lf 9150485872852442087464) (lf 51129237069837) (lf 51129237069837)) (node (lf 1614019) (lf 115454224252936) (lf 1614019) (lf 1614019)) (node (lf 1810645) (lf 1062964968028782612) (lf 1810645) (lf 1810645)) (lf 3482023)) (node (node (lf 127004935774343) (lf 108862456250376) (lf 127004935774343) (lf 127004935774343)) (node (lf 129207314800843) (lf 5682272791614206427148) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110232232) (lf 9076743922658138800150) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 6862891440528599253016))) (node (node (node (lf 918828892453732493) (lf 9150512885654113337368) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1499191) (lf 108862456250418) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9224047654872394416142) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 1044942872669356082) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551489900690) (lf 7600842271570151194654) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548349) (lf 84664140333064) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 891797393312530452) (lf 16711885013) (lf 16711885013)) (node (lf 3375389) (lf 9003056058540317540434) (lf 3375389) (lf 3375389))) (node (node (lf 52228882915351) (lf 8855419035764380090414) (lf 52228882915351) (lf 52228882915351)) (node (lf 47284235075655) (lf 1044943972181000200) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967070879) (lf 7305604289999667413014) (lf 14967070879) (lf 14967070879)) (lf 900827138058944536)) (node (node (lf 15637749927) (lf 1107974028415385612) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114897932) (lf 8707556834106585333772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 909811792090644506) (lf 130307900154029) (lf 130307900154029)) (lf 8043492068447412797464)))) (node (node (node (node (lf 106505) (lf 6641611576436974796824) (lf 106505) (lf 106505)) (node (lf 1062952877965025420) (lf 107762944606228) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989323) (lf 7305793435686459179020) (lf 6375989323) (lf 6375989323)) (node (lf 16175169768) (lf 9224263834251578359834) (lf 16175169768) (lf 16175169768))) (node (node (lf 7600842271574581174410) (lf 8855148809891132719132) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1107989974287311014) (lf 1044943976006484038) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65427317907539) (lf 909805195020877838) (lf 65427317907539) (lf 65427317907539)) (node (lf 16846315739) (lf 1126027458379579442) (lf 16846315739) (lf 16846315739))) (node (node (lf 50031738740763) (lf 8855274911780210950174) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 1062931982679457800) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066955) (lf 111055640870932) (lf 122610245066955) (lf 122610245066955)) (lf 3506491)) (node (node (lf 8191210140627843104910) (lf 8043735281518988918842) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259987013) (lf 1108015258624950280) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 1044917583901769750) (lf 1892547) (lf 1892547)) (lf 7379409277394614468624))) (node (node (node (lf 4899086345) (lf 7896017195049270280216) (lf 4899086345) (lf 4899086345)) (node (lf 3288702993) (lf 1062938032812687382) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 9076707888363561631756) (lf 5436465169) (lf 5436465169)) (node (lf 7852425268) (lf 891803990382493734) (lf 7852425268) (lf 7852425268))) (node (node (lf 10403111059) (lf 8043600157037493141532) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 639588113840177160) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 8560181040999756775438) (lf 122609976631447) (lf 122609976631447)) (node (lf 137454792966332) (lf 9224281871739832057924) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 120407194820747) (lf 1080950780444147742) (lf 120407194820747) (lf 120407194820747)) (node (lf 96718788214909369626001440) (lf 882796790993436680) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810525) (lf 945864778902454292) (lf 1810525) (lf 1810525)) (lf 3539287)) (node (node (lf 1474732) (lf 137449759055994) (lf 1474732) (lf 1474732)) (node (lf 127557845983428) (lf 693631310173995020) (lf 127557845983428) (lf 127557845983428)) (node (lf 65978214719560) (lf 9002902903167637831702) (lf 65978214719560) (lf 65978214719560)) (lf 7600896307069098344464))) (node (node (node (lf 5167521805) (lf 7527172385566955733016) (lf 5167521805) (lf 5167521805)) (node (lf 3892756531) (lf 1125988427864424474) (lf 3892756531) (lf 3892756531)) (node (lf 8043744303020015894674) (lf 1107963581577723918) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 65978684325942) (lf 8560181054193896308774) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 47832447049751) (lf 6715371534432717832222) (lf 47832447049751) (lf 47832447049751)) (node (lf 8254873651) (lf 693632409685573640) (lf 8254873651) (lf 8254873651)) (node (lf 8120901719) (lf 882787994900283412) (lf 8120901719) (lf 8120901719)) (node (lf 3383707) (lf 8560235114981610897478) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280076) (lf 6863008546213539004462) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 135247849472008) (lf 1613893) (lf 1613893)) (node (lf 1810589) (lf 1062977062656868372) (lf 1810589) (lf 1810589)) (lf 3424633)) (node (node (lf 819750800968704134) (lf 129753177489416) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8634004080183119200394) (lf 7305586270103599759372) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 9224434968838395494422) (lf 15906726091) (lf 15906726091)) (lf 8043483061248158040088))) (node (node (node (lf 43433863553039) (lf 9150548914451132366872) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508503) (lf 127554154201138) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400518164) (lf 7305604285601620901902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950812216) (lf 1126007667169984562) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13745439023113) (lf 6715425577628246376478) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 108856348934152) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 1062934181702746132) (lf 16711884953) (lf 16711884953)) (node (lf 3490077) (lf 9076861049233799479378) (lf 3490077) (lf 3490077))) (node (node (lf 52228882882575) (lf 7822257255745224917044) (lf 52228882882575) (lf 52228882882575)) (node (lf 5772001351) (lf 1126008766681628680) (lf 5772001351) (lf 5772001351)) (node (lf 778333) (lf 9002704744784033169430) (lf 778333) (lf 778333)) (lf 981891933633462330)) (node (node (lf 15637881001) (lf 725164211931660302) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629963) (lf 7231871351402665394188) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906480301) (lf 1098962979258777626) (lf 15906480301) (lf 15906480301)) (lf 6420223625954293252120)))) (node (node (node (node (lf 565261) (lf 7527055291976643887128) (lf 565261) (lf 565261)) (node (lf 385063) (lf 127554154201108) (lf 385063) (lf 385063)) (node (lf 6375989263) (lf 8707745985290935238668) (lf 6375989263) (lf 6375989263)) (node (lf 132506990739632) (lf 9002956948562189631514) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 9346855575561) (lf 7379454319987958022172) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220062870) (lf 1126008769299300422) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426781003799) (lf 1107963581577969678) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846119099) (lf 1126034055449444402) (lf 16846119099) (lf 16846119099))) (node (node (lf 87421711769747) (lf 7896107270340352737310) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228243487) (lf 747682203089190920) (lf 4228243487) (lf 4228243487)) (node (lf 122610245001371) (lf 134148203626516) (lf 122610245001371) (lf 122610245001371)) (lf 3473729)) (node (node (lf 270365) (lf 1080966173606936634) (lf 270365) (lf 270365)) (node (lf 57730333745161) (lf 1126035154961088520) (lf 57730333745161) (lf 57730333745161)) (node (lf 133056612319426) (lf 1125982378402398230) (lf 133056612319426) (lf 133056612319426)) (lf 6641602564839673528336))) (node (node (node (lf 22541666230281) (lf 7600878297068635340824) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702697) (lf 882790193923629082) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 9224416948942327840780) (lf 1728595) (lf 1728595)) (node (lf 16712114389) (lf 1062940778772709414) (lf 16712114389) (lf 16712114389))) (node (node (lf 1946361877) (lf 7822257242551085383708) (lf 1946361877) (lf 1946361877)) (node (lf 12416524441) (lf 747674506507681800) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 9076707889463073259534) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800639) (lf 8707908145663846449220) (lf 8523800639) (lf 8523800639))) (node (node (lf 8043618172539944263818) (lf 7379517376979811090472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564833) (lf 1044926379994693640) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 1126008766681628692) (lf 6241820749) (lf 6241820749)) (lf 3375457)) (node (node (lf 3087335463) (lf 88520752545800) (lf 3087335463) (lf 3087335463)) (node (lf 6040420427) (lf 891789696731086860) (lf 6040420427) (lf 6040420427)) (node (lf 132506789404873) (lf 8560199059796312801302) (lf 132506789404873) (lf 132506789404873)) (lf 7600959357463881646096))) (node (node (node (lf 112710479093899) (lf 8043681219631762702360) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412501) (lf 891803994342080550) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 675618012786769934) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 8560235097389424853030) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47282624069655) (lf 8043537107742221467678) (lf 47282624069655) (lf 47282624069655)) (node (lf 138001394393243) (lf 891790796242665480) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901705) (lf 1044917583901540372) (lf 8120901705) (lf 8120901705)) (node (lf 3490065) (lf 9003074066341757288518) (lf 3490065) (lf 3490065))) (node (node (lf 121508719730843) (lf 8043618181331607306286) (lf 121508719730843) (lf 121508719730843)) (node (lf 117111747322053) (lf 945863679390810120) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604059) (lf 1099008059235991572) (lf 8523604059) (lf 8523604059)) (lf 3416479)) (node (node (lf 1035927981531652230) (lf 725157614727577612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162635) (lf 8707538819708075819020) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722466349) (lf 7748380193164053757978) (lf 62129722466349) (lf 62129722466349)) (lf 6641539518842936737816))) (node (node (node (lf 87420906365063) (lf 6198817663272125448220) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633258023) (lf 891820489163980868) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 9076491716680959082510) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554745) (lf 1062958370958917682) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84626873552489231146975240) (lf 8043591150937750011934) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685107373) (lf 129749619998728) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 91262820859924) (lf 52232909905995) (lf 52232909905995)) (lf 3490079)) (node (node (lf 87421577519247) (lf 8043618185729653817398) (lf 87421577519247) (lf 87421577519247)) (node (lf 127008023060679) (lf 1098989367538040840) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056861) (lf 7231871356900223533078) (lf 1056861) (lf 1056861)) (lf 6198790635077291409424)) (node (node (lf 475180) (lf 891801246435426318) (lf 475180) (lf 475180)) (node (lf 121509793800333) (lf 8560036924712169029644) (lf 121509793800333) (lf 121509793800333)) (node (lf 7583948847) (lf 7748515301152875118618) (lf 7583948847) (lf 7583948847)) (lf 7379454317788934766616)))) (node (node (node (node (lf 11208351879) (lf 8043564126041450856472) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 137449758998548) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 7453376395475658784780) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846348531) (lf 9076843004048964386842) (lf 16846348531) (lf 16846348531))) (node (node (lf 82209907429036952849072140) (lf 8043555121041219354652) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 1098989370558283850) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 7748515294555805351950) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846332141) (lf 8707755023276515573828) (lf 16846332141) (lf 16846332141))) (node (node (lf 102814874558611) (lf 7896134291938117009438) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 909811792090447880) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855771) (lf 909834881834975252) (lf 138003407855771) (lf 138003407855771)) (lf 3424585)) (node (node (lf 1319069) (lf 963880279876485192) (lf 1319069) (lf 1319069)) (node (lf 119310502125765) (lf 7231763265011608305676) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 8560172038198548529174) (lf 16577781959) (lf 16577781959)) (lf 8043555114444149587984))) (node (node (node (lf 10403029131) (lf 9150404799263056248856) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 891801247240732698) (lf 11879686289) (lf 11879686289)) (node (lf 6040502355) (lf 78068681179150) (lf 6040502355) (lf 6040502355)) (node (lf 1117027414004367540) (lf 7748515307749944885286) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 46732801155093) (lf 837755301054070812) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124083) (lf 909804095508938760) (lf 4094124083) (lf 4094124083)) (node (lf 9076798002144061571270) (lf 9224317870850037137422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056881) (lf 9076861041537218084932) (lf 1056881) (lf 1056881))) (node (node (lf 15944730714125) (lf 7600959370658021179432) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 1125991174495322120) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 1098989367538040852) (lf 14832853197) (lf 14832853197)) (lf 3490145)) (node (node (lf 96218610196615) (lf 10804936712) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813212455051) (lf 1062926485121302540) (lf 113813212455051) (lf 113813212455051)) (node (lf 132506789159081) (lf 9224281846451064619030) (lf 132506789159081) (lf 132506789159081)) (lf 9150539902853831098384))) (node (node (node (lf 774704907479523466) (lf 7822347312344609701912) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11363716799950966136852) (lf 1098969579348983846) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51132995624981) (lf 7748308128972945932302) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117028513516011702) (lf 9076861025044543668262) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 118208171532423) (lf 774706005782396958) (lf 118208171532423) (lf 118208171532423)) (node (lf 1126004373065261210) (lf 1098956382188716040) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384969) (lf 1125982378402168852) (lf 14564384969) (lf 14564384969)) (node (lf 3424537) (lf 9076743951245441122378) (lf 3424537) (lf 3424537))) (node (node (lf 990895282853224588) (lf 9150485876150976970798) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 116561655931074) (lf 1107993268392067080) (lf 116561655931074) (lf 116561655931074)) (node (lf 6375989279) (lf 1126035154961088532) (lf 6375989279) (lf 6375989279)) (lf 878288798956634136)) (node (node (lf 89464347826477860678582280) (lf 725164211797442572) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710733) (lf 693631311784656908) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315488812) (lf 9076545766473557393434) (lf 7315488812) (lf 7315488812)) (lf 7526983234382605828120))) (node (node (node (lf 113811198713999) (lf 6715326497336932417564) (lf 113811198713999) (lf 113811198713999)) (node (lf 93696104730989123407757334) (lf 945863684692525124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 7305658328797149446158) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 1107996566926999602) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 101165808427158) (lf 7896026205547059920926) (lf 101165808427158) (lf 101165808427158)) (node (lf 12685058205) (lf 693636807732150280) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 945847186716147732) (lf 67626072629275) (lf 67626072629275)) (lf 3522857)) (node (node (lf 122608365592731) (lf 9150512902146787754038) (lf 122608365592731) (lf 122608365592731)) (node (lf 118211393151111) (lf 1062964968028782600) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827033) (lf 8560036930209727168534) (lf 1827033) (lf 1827033)) (lf 7895891089861657165840)) (node (node (lf 7315365933) (lf 1062938032275816462) (lf 7315365933) (lf 7315365933)) (node (lf 990904631520952460) (lf 891789696731332620) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7516831790) (lf 9076680874462378754074) (lf 7516831790) (lf 7516831790)) (lf 7895963151853741735960))))))
set_option maxRecDepth 524288 in
private def p32144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfe365873f0af53dfe18f87db06120c8c3ec87ed1efb1aec123418982c600ac08380d308da06243e0819f1efe0bfc7be4f8386ea00a27bfc02b020e058c069846d03121f047bf8f81860606ba7bfc19f1efb153c0ad4f7b8e223de63ad87589eef0eec29241898056041c069846d018e01a40ce818903160c9c198857d0ada056c4664f75902a01bc42844998c8a19244374057868e3ce402b8360848f0ba414d8247065e126412c4f718eae1c127b4c82500de21a27b0c81100de20da79cc347001a3ca40f8802707593ca60f3834707423ce2467c80f00de20aa466c7c500de1f2a348c25f065e126638287570e250b8635e846f0e521b0c39c874d0af6126433740d382c6041c063802b005a02640cd80690022003c06986850d220a6419983391ece23343e882b105561f5c3ec872b05c22172466c33906660adc46682e111a11a46069868502c6041c063802b0d2211b44678f289ebb13ac34048cf9eba06bc17a88ce9ebb0bdc4674f2985a60b8c3ed48cf85a61f6a069cf2902c6041c063802f005600b40348011001e034c46783331ece21143e881e5176121161a080c71089233e01580c70d22003c008802d005e034c79488cf1eba2ecc0b180c7059a3dc27aec33701ff031c07f48cf82c601a44674f578b821a0a7aac9d90689233e063846d0fa2233c0d78bb313b22ec40f1834505ea0b343ed4f4f8b9a17c2467c10717660b347a7446d818e3db2069cf2902c6041c063802f005600b404c819b00d20044009800f01a611b414c833306723d9c7ab87d105620aac3eb87d90e560b6c42e472b85e23dd2236c095027a001c030805f033601a434888cf066e03fc3e887dd0662041c05a8437034a1f5c178820d1eba1f8c29c81510dd61b14395846d0c4a3d527aec4e506ae3da467c48cf9eda233c3e84f598c3e165a7abc341108b0adc7a64691820e01a40ce8f570311034e0b18107018e00ac0168099033601a4008800f01a60a6419983391ece0b6c42e82ed119a1f4415882ab0fae3dd43ec40d3908a3ca40b180c7005e00ac016809500d200440098f5906620cdc07f8f570fa21f7434881af04ca186430d861d01a51a462ca813d020e1a443ed810d1ec21f9c7ae806100823de41b08f769ef31394223853d0a56186c2414f5d8b2a016400681c3037e0ca2348c3310d220b8a7abc1071eae04347b54f59820e031c7b38f6d0fa23d64467c1071e9e08f41048f5c919b0bb414c82b3056e0ab446688cf1eeb091c18585778aee09627b9c59d0b2d3d4617e823d06893d3e7b38f5105ee3d3a422cf2902c6041c063802f005600b403480110026003c4228f7306660ce47b382db10ba3d840f281a705661f427b9c13d012a019c0b18107018e066c0348f6d1eb20cc47b982ed021a3dac3ee81af04ca3dd47bbc2cd1a153dd631283570fc614e40a886eb0d8a1cac23784d30c721faa7b9c0c71eda058c0838f571ee31f6c18f821b1e893d667b681071ece3d647b087d103c63d747b7c301035d3db60d080fe9eb33d9c7ac833d01fe1f6c17a81ae9ed70cdc034818b064e15fc2b3856d1e82207c03788629ed3079c1d74f67833a06227b2c5cd0b2d3d5e19b806903160c84193857f0ada3d047a9c84700de204a7a8c2db1eae06247a7c7db0206240a422cf2902c6041c063802f005600b4034801104122114199834105b6062442e8f6103ca1f447a6c8d3141b13b4080485d91a20adc3ed4845840a08240b18107018e00ac0168069108a06947a88f5301fe1f440c583210ace1fd40868800908b00447a6820504123ca409e8163020e031c0158099033602540348013001e211415e82ed021a3d74184833701fe3d8478380610002002442e853b02a21ba437586c30d8a1c4c38382cd1a36342c506836106ba0cbc2728f4f0fae0a6c12e82a30fb218943f582870cfd3d3e19b818b064a0c9c2b381d70b161a7242ec7df1e9e21727b1c40d06d53d861668cf69ebb0b345058344908b0824083802b0132066c0348011001e3d64184833701fe3d7442287db0fbe1f5c18e853b05e21f643f6815105361aec7afc6ef065e1b2c38c4845866e062c19085670ada211442683b3108d3d761ea8f5b88220ed27acc2db1eae062407f87da9eaf06740d087da9eab152c3584f53868a3d460ce81a10fa13d3e2b3818a9e9b04f40b180950022004c7a68f51008201841f68f4f1a153d466878f4f859a04527a6c10d1e913d2e18e82da9e9307ec0fb4f478692009c0064f4591ca040c3ea40d39abe353424b80d29e87168c2cb4103834213b40814f418342040a79fc5a307153cf61a385969e77163c2d0859f1e7300a40064491801e00445d9448d892212342bd4f3784fa034279ac59f07150e0e1a483829e671d5c3744f31865e1d143a387169e5f1afc2ed4f2d800200241c54f2b842a07d2794c02d1e4f08540db45778e0a1c1c36186c50e261bac197857702a13c9620283b89e4712cc01280ec9e430e341b54f1f8162003278ec49306dd3c6e230843c9e330d2c1f683609e2f121c21f4f158742170a789c2cd1e153c46166824e9e1f08740dd424984ea0922786c26503593c2e13b824e9e13095c1264f0787aa0eda782c03d1e013c0e20583b89e0300840064eff803a003277ec03d00193bee2c985911df312cc22a4ef788160dba77ac21703f1) (ReplayFast.packedGroup 6 0x198a2cac65f1e7619742ca8621001a0de426046cb9786069403146638b1205547ca426b86f60c9c19283210612154c0ce80d3005e00ac01680990336004400786630fee1f0c40387f50fe61fbc35d82ed00de05243fd86e70dd215b436786c30e161c4c197829f04d6201416a84eb0d0e16242a088008cc70dec193832506420cd419883090aa606740b080d3018e00bc0158099033601a4008800f1f323e8c365856d0cc6062a365c327064a0c8418480c703363da47a988cd1f6e1aec1768f6b02923d7c34386ef05aa1b2c3874fa38f92216c42188330d760bb40a486e70dd21b3c361870b0e260cbc14f826b10b20b54342868710ae18e479fc5410d59198e33184df09d6197c7d180110026003c7dd8f379f6210a2331c0c7012a0044009800f0b123cdc3318f3f00063e3c13285b90b82186432e46638002011c7c784230b7217041b886629e6f031c01580950022004c0078fbd1e7e000c7c781a503ce3eb45d88f3717853ef60158013001e000401f80471f1e108c2dc83a103ae306c79b8bee9f6f02547b48f53119a1aec1768f5f034a3eb45d94faf90ce01bc4114f9986f60c9c1928321066a154c0ce80c7005e00ac04c819b012a01a40088013001e3cd47c8856d1f5e062c26f8371098216240598f989f233e4442d4faf818e06740c581610022004c0078faf09d6197c7dd8fb71f47000c214839f06e6075c7d14fbb807e011c5da8fb9873e108a7dbc4e5012a0044009800f02723ecc7d884229f670d2c1dd806106c22ed27d8c34906ea00327d7c0c7012a0044009800f0b123e640018f8f0b7217040eb865f1f463eae1d084289f4700ac008801319f23cdc6944f8f9f1e0eb27cccf3f000200fc0238bb508460e847c7c37303ae07c279fc1390a7e01847ca4f3583363d847a988cd119e1cae14d872a86f7154c0ce80c7005e00ac016809900d20044009800f1ece06442bf856b0ada3cfc08b811902363cd417f834506f6201c3fd806f0fde08ec2f9880286f70bfc1a280c700d208dc7ba837b1f320a4414681c31f463e3a7d2c00d1f3b0d241d64f8f9e76196a1bdc2371ed23d847d4849906f5197e32f858d0cc50dee0f181ed075a0d24006837b0cc634647c6c2751a0d3cd60cd8f350ec21fc440387fb0fea003435d806f048e1fbc3f981c905193cd67c686bb10ea3cd442d4f8d83363e747ba8f8f1f193e760cd80691e6a3e7411b88cf1ea6091c7b08291051a16840e1865b1f4716540064f9d868a054c7cacf3917693cd62e08f57075a1a0430c8f349e7f031c034819d032215ac2b3857d0aa2154c069802b005a026c0cd80110026003c79f8f950f86201c40087ff0d7614d421c814b0ffa1b9c37486cf0d861cc439c857b091a133c28088050d0a1a1c31d87f505ea1ab27cacf3f018e01a40ce81910ada15ac2bf8553005e00ac7ca86bb10ea3e6442d4f95812a01a40638f67033a064479f8f511f5a15b42b585670aa2154c069802f005600b404c819b0022003c7d18f951eea3e9410881bd04ce3eba7cacfab001e004404c802b005e031c06985531e7e3e8c0348f67033a06442b6856b0ace15fc0b08f951ea2066c7d882371ed223344068f6105e6052437486c30e263e727d8c0951ea23eb4034834505ce3ecc00080091f613ed624a840d10c13ece17380951f5a01a409c800300163ec65d98f931ebf066c7b488cd1ec2052418a826b1ebd3eae0078011013200ac01780c701a6154c79f8fa3012a01a47b3819d03223d447d6856d0ad6159c2bf8551005a066c7d582671f323dd410881bd1f5f06cc5d84fad807e017a7d5cfa51f5317047ab83ad0d0218c47d3c59f0cc93e9642a87c910ae216c42188330c9214d4188868702961ae47bc86e69f4701a40ce81910ada15ac2bf819b05ea0d1411e82371eea3da44668f99101a0bcc0a486e90d861c4c7ce8f6105220a3416e85a11f43187c32d4f9d862a0cbc10d829f10452036404806f10193e662e08f57075a1a043188f358692167c79a8665004e0a3279fc0c700d206740c8856b0ace15442a980d3005e00ac01680990136066c0088013001e3cfc43a8f990fe21f0c40288010ffe0bc47ce48758d761af443a4f9f859e093a7cec5350292133c3a64f9b8d9a1d0a7ccc19d035e08f47cbc30506893e5613380d09f27088c0f381c107160eb279fc0c700d206740c8856b0ace15f42a8819b1e7e1fc43e1880710021ffc17881490d7614d437386e908721b3c36187fd0e621ce424685010d0a1a1c3fa82fb1f1718dc3564f3f80d206740c8856d0ad6159c2bf857d1ece066c7c58f3f0006002c79a8f7510b63e3c7c8c6bb1f193e3e0de828c9e6b17041d68f350d013e364198829048e210a79fc1390002002401f8047035e2ed411e8345041610041ae85c103e23cfc1d64f8b833a3e260d78f87847a0bdc1a24553833a031c0348553066606442bf8100908b052c3a6c57b0dd21d5c39c4553833a03fa21cc531087106267af814881a7031c017802b005a02640cd80690022041c0b180d303120ccc7b388450fa20ac415582b90fae1f643f586bd048e0442297c52f0a8615243f387e30873154c21c470586ae018a123c30b048d13360df822284f71af412f87050d861c4c3a6832f04f619ba234c19f0a9a01740ae4439899a10e42bd84691f0b1ce4394c7570e51)) (q (ReplayFast.packedGroup 6 0x5240d7800b000e000c08b80c7005e00ac03486111866198c19b8f35176a24544674f3580d202540638117023a11b40a48007005600bc3088c3300c23cd404a8149000e018403480c7022e047423680030016004c00881af005600bc3088c330cc608f418e85531ea20fb4685827504f233e479c8d289ea301841ea801100263d44214837303ae07c41d083b51a3d3d46008857f0ad23e3c2e0865f076a350413c8d0e8cc708f40088013001e198c5da89d9068a0bdc467c1370aca133446785768cc708f403086631e6b04dc4edc565101b0eec213466387aa004400982f7076a0d1450783ed14251846037806d1e890526236811d022e034c01580990022004c00781490e0e0cdc034880d0002002401f804713b62ed433189150c2204d248ac31d1766154c13a827917623ce45e1480d866e02540348133101a3ec42b284230a1a233e7d988cd89ca1622406c6630d763da20a4c46d023a045c069802b01320044009800f02921c1e10881af062b07ec0fa4149818e01a40a48009007e011c5da81af13b22ee411e834504160bdc09a83150c2315942bb84cd8a7a14fc1b04315977e3cd414681e7177a18444064149826604c40d782f7047a3d54034823d012a018412e82f7041a052212ecfb104b315941dd8422829314fc063819b00d2233446782f102921bac362870704b20b7429083fd1ed20d1c79486bb001a07c40e18f5e84b3096412e82a30c4a3ebc2758f56823b11b408b80d3005e00ac04c819b012a004400784cd000e0c543ee806b102a047411b81af122a3cee18f83231f210c56266800701a60254008800f062a047608e8bae9e7316840eb4c338fc201ac40c4315862a1334003846d01a600ac04c80950022004c00781af03f633945d78a0900c20f541f68ce90e1e2394331c30903362334467866305e2052427586e91f5e1b0c1518c278e260cba48aca0704d62eba266c46d022e034c017802b0132066c008800f062a0c2419884cd0fba01ac40a8501863e0c8c7d18f90899b034c04a8011001e14045d781a500be019c02083d519d21334472c405076913360698011002633940078baf012a14040d2806707f233bc02f804119d20c5419a846d022e00bc015802d013213341088ce3036633840f3861519da2036208860510c906ce13a81b2899b069450480c7119a203426682f3063a3d7c671480b868e3ca400681bf03e1140618a8335066e11b406980c700d20044009800f19ca2ebc1a381af03f60834280880b06c23c641fb80590aee15fc79c480b8e1e202a408c6050bfd202e034801101a6004c67284e5018e0cd479c800f175e01040158069084a33bc19a83a119da185c10d860510411406069801108da0c5419a800f175e06bc0098ce5068e031c015806910160d8478c83f700b2140479c480b801e004404c802b08da0c5406981af03f6282427286630e1f08440fa470b819e20da331c3350612066c46688cf05e2052437486c30e260cbc14d82a31ec23ebc2e08681050e07c2246c23704510c56236811701a600bc01580950022003c18a848d080a281c5d78f5100be019c02083d5076a33a22bbcfb90b11154e3ec806b1021123618a80c700d2281c7a8848d068a0bd411484cc891b08dc0f18ce1042a1232280cce9068e15fc26f839f0252339c7da8cea899b20347a981f3091b3d140368818862b281c5d781af047a09ae10483448253113c22886230a5104760d2805e8237046c037806d11c9046e48a806b12b504661a3835e822f034c063802f005600b404c809b033601a40088013001e06742a9811d05320ccc7b381910aa2159c2b5856d0252046c08b811904d61fdc40388010ffe1fd435d83110d0e0c5415782a9100a1fc432182e906f71ae47bd832e862b201c35d87ff08721ff434383110fe6192412386b90fe21d6415a86cf100a197c6948737099e0d5c2bd85330ff109ae19f8333033601a415882ab05723e4443a826b06f615fc1a38349075109ae0cd88cf1ec2091c7a94129818e01a40ce8333032215ac2b3857d0aa20ce40cd81290f86201c40087ff0d7614d421c814b0ffa1b9c37486cf0d861cc439c857b091a133c2808805025b1a147c54129818e01a40ce8333032215b42b5857f1ece0cfc14c819b05620aac15c887504d60c543b38f91025204b41bdc4cd00190c5619f8333062a000c0058f92862b0cfc1998315000200247c94315867e0ccc266822303d63e92135c19b1ed223344678f6105e20c547af8576823b154c0ce80c7005e00ac016806906f60c9c135811d0fee1fbc03787fb0ada062c08b81191e6d0476135837b064a0c841848553033a031c017802b0132026c0cd80690022004c00786630ada062c08b8119023a3cdc3b3885b108620cc7c888570d761a1c2ab835b0b121c3c42c8645053e1ae43ac86cf0e220cbc175870a8e1f139c270885308722152385c1a510150d6e2a4854d02aa0d6c5da466384d60dec198819d0cc615f40bf815a80af015c6ff46638056154c1bd83270022066c04c83211ea60c947b08f690d76091c467802f1eea0cd4135819d02c2031c04a80690026003c0c581170232047433184df09d6139424c865f0d961c2c02e8d29101a0e7c78c8d351a8207cc20680748e17139426f8f5318360d1c1cf81a5089e309c4068c33092a07cc40e466380d2) (ReplayFast.packedGroup 6 0x17047ab86310d0207c40e086648537066c04a806904920a6c2bf858309be13ac27287e50fd61f8c35e84390d861f9a338c671024a0f240a546c382421d7c361412185fe067c090815a8d871b0c0928f368d870bfc0cf815d0296010479b429b8ebe1f543f2829b05ce1fac35e84cf0fc610e412e87e6899f0bfc0cf854902b6057c01f84cf0ce33ec400681c30051133e01f848d81660be624081a50e090b9e31c8f5685371f643ea87e51f521fac32386bd05fe067c12e87e708721f8c2a4815b02be069401f80630cbe0d5c694425d833e1b12101c00f0026004404d8099005600bc08b810301fe066c034825d02da05bc036820305f2132c26f84eb09ca19c418c852f046e067c267883b10de21ac14d86bd0c4e091c13d884b05ce1232267c0cf107e20e435e82a30c4e10e4170883d0a6e276c41a431990c214bc38542f9846e1b0c18c84cf0faa14bc0cf8701107621bc35e824710960be42464701819e20fc183819f068a0c7c42088310c860dec41e86c58a863cd2267c5c11f3a133a18cc2370a5e20dc18c831f10d23df442346c390561f54338c82f019e209c297c3230a5d133e11b85c11eae0c641898681075a18641918fa6840701ac0cf80c7033601a4124880f0406132c2bf858309be13ac272881d1046206c35e82a30c4e10e4170881f0a6e205c1dd857707fe01740d7420380d605bc0b6819b00d21f2441186bd0faa20740678553099e067c1018588899f150c2a4881f0872206a101c4cf05461af42b2881f104a190c1bd88130f8a08f4122880910420bbc19787130e2a1b0c36287010e9e080c302867086f70a8c35e837a8fab15a41b884288f9301ac3b1819f033601a42e08f5706260ebc40e88cd103e209435d84390c6e206a12ec0130022026c04c802b005e045c08180ff03361f5c12e82371efe0c62297c23706eb06f41154319833e3e041a2425d8fae067c063819b00d209247a283190996160c26f84eb09ca1f943f587e30d7a0a8c3138439060e0b843f3815b0a6e0484092825d0fbd0c663eb875f033e0c4c3f283750a5e1fac35e83188a5f17047ab83af119a1fb43f386bb087218dc3f143758ebe0c4c3f287d70fb20dd43f586bd048e1f6c297850185f2067c0ad811f02463ec41d68f2907510dd62e083ad06ea3e3c11e81ae88d311a43ef4319863214bc2c4431985461af42a885650fce1fb432183190a021f143ed837b85d21a1c1bd47c5833e0be43e1c31d0689140612285f50fd10c4e0cf856906e216241d48549031315341b040ff833e03fa0a5c1290a49040e08b80d3005e00ac016809903360044007810305320c4c0c487f711a6225c15982bb02da24d40a5894683130a6415882b7057220a43ee87c903122162189c103067e0ccc08b802b005a01a418985010fa201ac11487ee8eb30cfc35e86bf100a200c367c5bb0c2914061a0846d818e2832189c103067e0ccc14c811701a600ac04c80690022003c15882ab056e0ae418981e504450c4e0cd855308da01ac18987c10fae052c3f5446d8faa1f144078823031305b40a5c2f10d7a062208ec06f00da1f52081c11701a6031c017802b005a026c0cd8011001e047408187f711a6225c7a0816f099613a42778941128e14e435e88448207047408b80d3018e00ac016819b012a01a40088013001e040c3e887c300d605b40b7806d0fde1fec0a5846d176a27640d681ab119a0bf411a8135091b0c7c1a2446d801e004c00880c702061f443e187fb029600fc030846d066e0c7c19181350fe6159429f80cf0b12137c3ff446d9f5a08d411441b38c36165a0a5c0c7140e339450481ad0356233411a82fd10020d1429a831f0646052c40387f50fe61b9c34380cf0d9e1ffc3ac84df0ad20dc426386410d71052611a820e826f0d5c1d4411d822e034c017802b0132066c0348011001e11b408e87dd00d605b440a848d0662140208ec11d08da045c015809500d20044009800f029204dc19b8f39176a06cc4668135063e24540008003026506ce0a4800f0022025408b811d026e3ce423680c7005e00ac124831f026a06cc0988047177213c4467c411077106ce0088013001e2ed41a384cd005600bc06381170492084419b802d000602cc5d98bbb03662ec40f381c1119e137c1cf8bb7092a10544304f5189e2115c21e4f39834a3eb279ac5650b1104de0a4811d08da045c063802f00560254008800f026e06947d689d904923cd411b83449e6b00ac01780c7022e11b409b8249042205240078011012a04740d28fad00262ed401682f5026a2ecc0d98bb1037e07040f38f350a3e2f1416787db00da211a79ac347099a27645dd88cf09be0e7c5db84950fca01b443048cf8b120eb42b1838a8c23139424142498c2230ca09bc14904a2047408b809500d20044009800f026e0d0c11e8fad176a078c4668bb1026a0af41248bb2826f06947d68bb513b20d1417a88cd026b04dc0038134919b0d1c2b284cd0aee16241dd84e506c1202e2b185888e5708dc405466386ae15141ff4149823a11b408b802b0132066c04a80690022004c0078149000e002c33188cf066e0c7c19181371e6a01b4395856513b601845da8361099a2332467c663035e01a4467472b8f9620ac423872b106d3cd63e087d90fb61cac3eb48cf847a08a2331c00f0026004404a846d023a))) (q (q (ReplayFast.packedGroup 6 0x1b403788e88e2713fc1db470b92b6266c2fa89988e13046c3db4705832e02ec15280fc8e0300e4117805108711bfe31985968df317f42d5864c8de705cc379875b0da21b9c04f832d029d1bbe29f85888dd318f4372c5470d591b8e15a86390cfd057e0cf815e8dbf15f420046d989be1b5e2b4858888570074044435b832a10ac038857b06b605d236ac19705e601440a84313854e136c2bd831301f11b3e02083cc8d9b0fb402080608d9702cc24646c98e821b5a362c233086a027a2dcc5b90b2d1b0e25980e48ce31d0437746278c32165a2cac59b075d140628088cb117e043c44945018a02244c08589948abb0d5c2014553869202c430e8ef88a6f1b3437c452f9e62182a280c10d021224b2267c2d303ed132e2d181d285470a8c0cb84db017203e212ec19904b91266057848d807e0032236c32f01f61c54234c7510dbd111638a832e8873066407e80a307931b7c3a886d287171d6c384437f832e042c2ac874d029d0dee3a086e284070114101435b85de1cda18cc57b06271b7c3a8873a85f31b2436a42ef8eb61bca12ec0fd04ba0542173c2d1049d0b86243843a8533008c006427b8d9a1b6212ec6e90eae1b72124c6c90e89091e3a387208407007c00641a7873a0d3c242418983c21b3437f416f86ae12120b6c0470019057602c800c824f06942e24125846610d430541238d9a1b9208fc62305b90476021813a822f09d40dd41038966015a07fc02500ad026e05980998086003204ac5bd0d05015e1a4838a805b00bc015802d0132026c0cd80690022004c08b8103033e015c14c809501fe1f443fb806b02da05bc03687ef0ff61d6408e87fd0312132c2bf858309be13ac3ff8805019e10e43f9880105521fc431382e10a6e1fe41dd857707fe01740d3411d8ec2067c063854909ca162412e85691002201c3ff80cf0fe60abc15488050fe2190c1bd87f505f2047c09140ff80d2047407f41238a92049208fc123023e0032092c33902b5047619f8333045103fe155809500d204742a98c3301fe01ac06788150faa207207fc095023a30cc155855305720ac419c8299018e066c3ee87d70fd61af4123885d01fe1f8c269862704f60bbc3e9812509be1f9421c82e10fce14dc0938468824b1d7c189825d0fca10e43f340ff823a30cc034854909ca140204ac19f018e0adc15680ff012a24dc067894309c6040207fc2b7033e031c7a64095833e11b202bc103022e00bc015802d0136066c04a80690022004c02b80ff0fa21fdc035806d0fde1fec10182ff0ec2067c063824905ce1ff40c4857f0b06137c3ff80cf08721fcc400832302420d1411a815d024a003417cc1c91f0505760cf814b02ba0f241dd806285cf0bfc0cf854909ca16242b487ff019e1fcc1918345046a06aa101c7f10fee092410187fd0312132c2bf84df09d61ffc40284390546189c40082e10a6e20343fc41898ffa1d8412e8189100210e43ff42038fee139410142498d7a09244024189833e15a41b8858903120ea2124c6bf100608ec3674203833e15242c485690ffe033c3f983231f020d1411a81a681a700fc03140578206067c08b80d3018e00bc01580990136066c03480110026003c07f80570ece1f74035816d02de01b440a8851046e080c17f834504920c7c19184cb0b06216c4218833019e215426e84e110a62164322844510ae04841738125001a0dfc0df802885cf160c17f815b833e056a124c2ff046e067c1a2831f0646216c4218833019e21542b4824910b2191414d885309a6111412e88568537067c2a485888493067c3b3824905360d6c2c4429b86be3392124c2ff0c760992101c237033e3cec183834480af003c0098011013600ac0178117020603fc0cf80d3018e066c04a806904060bfc02b816d02de01b414d84cb0afe160c26f84eb09ca092411b8319068a0c7c191865f05f212343b4883b10e2212c24c844510da04844ed82e6891b0c8c32f887505fe031c06784cf0eca210441f812113b6190c173c55d024a1b2a124c06b018e066c03482490ec62074411881b019e1af42a98439103e0484338429b80da05bc0b6819b012a01a4173829a85f320e4067886a85cf08dc17f819f018e0d1418f832305ce12343ea8869108e20dc433864505f2217c26984450b2a218a246c2ff033e08dc1a2831f06460b9c43a831904ba1234267883b10de21c4425886b10da134c24c8444899f033c41c84391079123617f819f0a92056c0af803f091a04ea14dc06b018e066c04a806904921d8c3ea881d019e154c267829b103511be2bd8f8508dd0a6e12e881f08721af4173882280af0bfc0cd809500d21d7c14d852f0fb2015c2bf858309be13ac27287e50fd61f8c35e86470872197c3f381210e0a15760cf815d029637fc020872a80af14bc02b87e10faa3ea43ec87e50fd6191c35e825d0fce197c21c86c50fc5015e29787d9046e0bfc0cf834506120c7c3f687db0aba015c17387eb0c8a0be43f184d3088a1f9c2cac5431015111635d85310d0e15ec38086b885f30bfc0cf85490d8a056c0af803f05f216542b1813a85f300fc22282f880af08dc3f686bb0a5e1f643f286490d86197c36287e308721f9c2a1812100ae1c16092872b1a51015e17f819f00ae0572380cf790e6d1b1617f819f0a92056c0af8d29007e0d5c36546c3846e) (ReplayFast.packedGroup 6 0x30f27eaca09077213ec6fa4fd399a200445834fd194122d5c7e7c39306d53f367588fcb80262df27e4c01316693f1e5a380111a213f16709881d1d053f0e5fa84991af93f066fa801316393efe64d801918853ef6249836c8ea3166c3a84fbb83ce074a7dcc2b103e13ede2438384906b13ec41a4fb583de09840d64fb387be0f645f78efd18f93ebe1da85d70bfd3ea61ec83630c0a3cec2d8838d09ae0e1c24784050d6a17ea7d2c4050bf2015c24386509f470e3479d4f9d95ae00446214f9b80423e6656880111879393620587f09c6b38d46ec43999c9a102c3f88d7d015e0e626ebc2bd1906393420587f1077238cc6be84f1059a20046eb4f958c46114c228849f1ec10bee34e82fb0d613e4e18086b09f230abc33f4f8f96ce00446984f8b8162335a14bc40d0eb50a4e14b833305251d6e3ad836a9f0b09e41274f8384f23c427c0c47902313dfe31183a31ec20a0422984ab08ee16227bec1db03713dee23a83609eeb11d44254f6b84fa09dc62b4f69857219fa7b0c5070a2216227afc3a106b938d61668e349eab11e41b043999bae0b3471942818c461152137c38d070d03c62ce81eb0502075206ac3d707ba3d140fe81ff0bae13dc1cc843b087e116c1d987170e3617fc177826f01e2086c0b980d49073009c2d1836307b23d1427b88390cd6123a7a9c25104953d3620583b49e8b07d410881d704ce19442fa85da947b381c51e848e9e7718142d94f398266067c0aa85889e6f18142ec4f358b360e841c34f31842e07d42eb8a0d0bfd3ca632485fc8ec31d84400851908411d461d08387080a1d441da4c33843607d227bc4f7081e0ee235bc59b1865123e3028247073207f40ff81dd87ba07721ccc2190d6e17f2123c6050bb507761eb871b0e6e19b412385af0b6207741cc431783ea124c2458497091e086c63f8d79068e0c5a792c38d06d13bee20583689df30ed42fb85dc862f1e9418b8e2e9b3f08546ccc27d03751bde37b832e8e8737d464d8d9910021d0c3b04c3387420e2252bc83f10cf219c08c4a0d876610fa504c3d90769276e08c835d09ba15142c4470d8e1a309a4cdc4fb1ba525fe0ed81b692bf0e344adc4570231250e1c9836c926f13ec48ac3b7087a23fe1ea845706c1234e433836090df07ec43788bf83b206aa43ac26703b20752437c3d50bae0d741c685b290db19a4316486b881a0ed2434c83f06b9219e22b843a90c70aac148485f9d3a381c1ec885989f60eda16bc2d710b1217613081e50359216e12b824a90b30b641a24857876a0ee41ee83d709ee1c6a429c54f060e057a428c1e303a5212e1fb8360908f0c940c84845958621060088bbc907f0e341b6483d84a218fa41cc64f04ce07540ec85b50b620e342eb88e5070d20de13381d6906b1d04418c3b9090e101402b482b860a1ac2414c465087520961c68405070d208e3d28d9e904300fc1a3800c903f0d1c0d9481d859a205a40dc2f7041d0d6e30481fd0bb90c5e6ea8a5709f60b341db83b9022a07e41ee831706b5205e12681f704a207ec0d7481599f61fa60088b308f4b010c3d2475b876a1d5e1c6875187aa0d72062c0c504951cf61a4873c8e8f0f7c1da474389e23c923a0c4fb087d1cf601284988e7310341b7472b887e1bce278869c832f065c379470188661c0238ec5f90e550c4e0cc831286ff14d41bf4129869a04a2382c0470fd11ae626a87048ce71af4339414f832e053a0a6c197029905460cb81508cdf1aec35c419b8d7a19ba051c19b0145027e0cd809e8c171afc30540fd833203f207cc19901f103de0cc80f681f7066407d46f18e3a1bc2391c7410e451bde3a086f680371d1c00d47278e8e1c9a38fc7510e3d1b063ab86c08e671d5c39947258eae1c92386c7570e191cc63ad87308af71d0c2bd47378e7a15ea38cc7390af51c5e39b857a865f1c6419746c78e2e0cba00dc6c700351b06360801a901f0d1c77e4171832a05c20b9c19502e502860cd80a082eb06540ba46cf86961b3a362c19b0d89049635f81248207009408144cd868e133209bc4e5026d02b60d180ac814f068c05340ab834602aa1aec34706b902a60d180a8879f0d2c1e74191833a06420c6c19d03190d861a3836088a30d34228444f869a113a226c34d08990d661a3835887130d241c4438586920e121c3c349070d114e1a6845288ab0d3422a43cb86960f2a1e9c34b07a504160d081048203068408043cd86960f321e8c34b07a120360588efa831706740c5418f833a063a090c54302411bee3a886fa8e370cbc2bd8f9b0e35202627d83b88e231c441974807865e1c7438d480582ee022a401c02100ad2006057817702391d860218760845b393c3028e50844f089c19a822c8fff18742cb47fd892a0dba3fdc4151e391fe631185968feb008c07647f384a209321aac38f06a91fc624d836e8fdf23fc03687aa8fdb190c324897e8fd719a432747e98a3a0f4a3efc1d9036d1f66278843e8fab1acc34647d389fe0ee23e8c4fd087d1f1600e87c48f9308440fc45ad8b5616b44af47c5815e05dc07647a5815e3bfa3b4c5f503f11d9e133824e8ecb1acc3004763893609e44be4761803a05dc049475f83f606aa3acc2d303f11d3e2c7835c8e9b086c0fc474584360c5239dc10b12911cae2f987a500da23aa390c5a308411c561ea83b480df)) (q (ReplayFast.packedGroup 6 0xb34205885f1bea09ce1ec8f3684db07ec0f987f2843307740fa81f71df20af416683d9133637d42c5858d09261caa0eec4f70b4607740fe81ff045a07e47d782c7059a10142038057090e10ec21f85310766176479b86bf0be637e4522865108b209b438d41dd8b4607d40fb8f4504223be4166848703a60f641c481d91f4637e206ac1b5042609cc06a874303ba3ebc20582191e6e39d210cc3d91cc1077606a874303fe07f4108821903ba0ed42058fec85ab006468641dd87b207742058e6083bb0f640fd84f7077213c40ee858b0b1a06bc0d5869d0562078c53182d683bb074c0ec886f03b9035608386850b46122c0fe81ff01aa07e47d7840500ae121c5068f370bb21afc2f986510c960c2c14f82d514da1c3206ac48b0402168c1a4810720321754320821103e6074c0eb81e503c628f430b800d015e0a4416c80d5076a17e42fb899681ab0f646c38a6114ca342c24b80d484e706d427b90190426208c3a181fb03fa07fc0d581af03b20944125824d04f209cc15e81f31f5e102c0ee83b71e6e13c465788011b5507761ec85d714f23a7453a8b531e760e5c0ee4743820e40640fa81f71336084477c82bd0b1616341ec8f1d08160ecc3a18497087d3c7637983b8933740640fa81f71e8a084477c82bd0926125c1ec8742904706d410985a3091608b47d7840500ae0e1c3b0c4df075d122e2d18349203207d47a282111df2121c24b81d307b20e240ec838d1e76208c650422d842207cc80741b5842608b44cd848b042e07d40fd81ab03b206d43b083b71e6e13ec6f54761842e07d42eb8f291e61122e3b0840b1fb613dc27d8741076e122c1ec8a5114aa123c720499b9fc21d842058f2f03f606ac0d7881d03b209446ec824b049a18142d881f30c8a17f23b0ca0913360ee2116c22d04263fcc26bc2170fbd08b61098fb31fc217543b081d909ae102c71e822d07b2176226bc4f71e3a135a3b0d019076206ac0d681fb04a207d40fb824b04223be415e83d918fa1d847ec4fb384263f0c0ec8feb06920d8c27b901909ae3cbc0fd8201035e094412582791f6602bc7ec90078032332a7d9c107001a3ecc01f8f3720453cbe27b81f51e5e3be41ec83b314a239047f8c43f0916123a26bca09076a294452a8e410c0a3cec2d884d7091d3f0e7e182171fe207d412881fb03513f0e1a49019042606ac0d681fb04a207d41258ef907b23ecc0578fd89e93079c7dd81d5035a0aa4641c3230521215e7a481aa8ea328b41a2439982f60884049431789c60412109c21310ae0c5c0fd81ab03b2079c1cc8751200e3fe23a8c9370ea2401c4378dd487330c5c0fd81ab03ce06bc1288201068e02bc1cc8fc7049609dc13c8fc2873307ec0d581e703b206bc12887510732401c717886f89263bda1cccff1049a092c0f982791f5e102c6bc431783ee07d410882171df23eec1ea836106ba115c1d08399062e10ea42bc21320320d1c006885710de07ec10081ab03b2079c80e900717ea00f46414feb842e3faa80ec937200e375e5ee803d18d121be1a3800d10ae40640fb81f50422085c77c8fbb07aa0d741c683a11bae0c5c49b8efb1ba9215e80c803f0086215c0fd8201035607640f390071735215e0fa8211042e3be47dd83df1735084e109886f10ad401e10b81b690df21bc7e2cd1300222d2242bc857042607d477c8fc5200e0f541ae838d06c2115c49b843b087a0ecc8128dea9f8b0f541ae838d06c2115c0578fc5200f091c7414fc5887610f424b83b3204a363a42bc21320320d1c0068857040228f47e28c6b126e324251ec03f00862e7242bc347001a084c0fa8ef907be215c51e8fc5807a38d65ef8937180528f60fa8ef9203232441ea835d071a0d8422b9019126e10ec21e8c710766409242bc03f203d084e40e901d042607ec100886f035e0944126824b03e609dc13c8faf080a102c42b8be51f8a38d45238d6b1c0e168c02b8487094e12e421d858908ae212a42bc347001a02bc8104213868e407400681f51df2084c0579026842707d477c83d506ba0e341b084570426085c10881f71e5e20741a78857048e384a42bc2c7057e13dc21d843d0926122c1d98a3d204a38d48038a450b46215a815c4970875215e0eb885704ce094c125502787aa0d741c6836108ae409c1238d45205300445be5027887610f424b83b32042409630285af0c8617ea810ccd700222c3280ed021203a207480c820110de408e5d3804317c9408680e881d03ea3be41ef901f048e2f9280fc1f51df20f7c80c8043048e2e9a80ec81d203200fc01e8c71203718142ed886f90de3cda80cc411202f086c80acfaf03e9404e10a87dea02308040fb500f8ece075a3f9c7f3035d40360fd81af04a2402e1ea836108ae18ba804c51f01660a02803cced059a344a45fc1fb117d40160d4900386760cfc1325001847a083a365c34d0d95026e1a6809a9fff06340494ffd85fa08d41a24ffb837609dc73245418d3a15047c94ff9966a004467f4ff794860d127fac6690b693fce59680131c593fc613b824a9fdf19a43154fed9a1a00647304feb84ee06d23efc7df1fd30c540d54fe78b0a067c0d183fd00c13f9612086129fc709440d64fe184ee3f7e0dc81d91fb9295e2498a569fbb3d4c0d64fbb8b3a3eea7edcdd3003233827ecce2d04f235da7ebcc7d0032) (ReplayFast.packedGroup 6 0x424e2e6869ca12314fc81d4705869602cc382851d211f164422a508d87da0f322cac57f00ae16541c242fb8ba20bea7ecc6231f5e188c1408fd908a5422e2388118a11313dc2b283d0a10f166479e50858b360e842e3508383ce171a790cf2106b942060d1819f00c129f61a0819d066e068401280e314fa039283fc1a3033a0d0c19b808f0116007c112507d81c6039c01284be8fc306740d087e1019a247a83dc01d011541e60ce81a1004602bc14580e29547272c1c98aa2a0ef068c0ce80210836022a361c19d034202c4361507586da28fa839c469088941c60ea906f8b0e16042d085a3098d41b61ca838f138d41ae15681d4a0d30ac415481d49df308340d740918a7a158c77c408f811e00040484801808605dc40080af0262150c0af46318b8a0ad43188264a0cf296413e8a2a89930aa40d643c9854e136c07d83c901411316264857f0989419626f84bea0c70a9c0cd506189fa10f23a7c3ed0e9d417e27284dd07114176332865d094a1a0a82dc57d084d41661058207068909ae102826aa0af107c1af8589073e0e22070c0e100ad1a3e18086e88c670d241f585cf06ba0d842cb85f1073e151c319820b0b121ab420c868f07954156022841b079d0d7e1a4837120720d742a2835e8ec3168c0138fe90ec2015a829c5a11eb14146011828503ad413e24a843aa09b079c0d582050155412e2b28428a09316740ea504787e60834031504583aa0c8c1548ffca0870ebc1c4504183ce0ad40d6503f89d6139c1af503d8d3a186c358503b8ac6162426f84dd06bd40e636c856906be13742c4503786c20f441ae84e50aca14f42c45035870e015c377c5630ddd40ce2b58406a06313e41dc502f89f210f2816c54d02bd409e2a4815ea04b06bc15881aa9fd3009c7f4502383560bf40d6501f83ce06aa80ec02700ad403e32e866509c21a0a22cc5a308b10e5e27683969ff7146c14046ef89be1bba7f8c3e9073e1622346c4ff0d1921860f3859d0b9103ae2cf80ea8fcb0b74098477f834606740d088610efe01b43f24fed8be20c042a586ac9fd708ec30a4fe98b460e1a7f1c56b03153f6626e86d69fab146c1e84fd18606056a329cf910ca619547b24fcd8cae3e427e5c4e10d013d5e05884b50c42114215cc2b91ead0386048808d0ad603841928043031913de1f584f69f930c142f786ae89df13bc271865e9f87137c27680e89e8313bc7a045b79f86165c2db86149f87178c30940eb804a12f402b40e781ce000c0754fc18a36188c1e8800708a53ece1fc835c9f5f14fc2a2845285cb0194030823f01550b8e171833105c93ea617f82649f4b10141e74f45859e093245fc5b3117e1772798c41b07a53cbe232843c92eb119412b89749e5317cc5044f1d8d3604c256fc01115bd3c5e24388289187230c48d81091315236e059851f026521e643c88db021a236277cc4410a493a6e03683b49c7f083c0d74caf829e1b1417c86ec8c9f0af412745b58cd216d443a864e95030ee42028f1700ad2016021880494fb12f41474a798966115253ac5f3076929b601381d494cb008c0e94a63808e14741e8490b921623e406687da94c301040064a4580820fb41e749998c0a102c4cc4a3d892610ea1b3c64306cd28ee200835c946f009c1c44a0d84f2193a4ddc4830231266e1ea8f4c8c971acc3254997859e07e204cc01f0131217e0ec8fe2907319a4325483782c601d2411c38f06d51fce14881d48fbf118421d474381b60632395c02101351c3627c843e8d6b102c1b545fd842e07d22ecc5cd0365175e2e7804107e60f3a27bc5cf079d052e2c1857f09d2138c0a544d38a7a14a2247c0450019122e181820e88b3009c0eb440f844e08a4013823703a9101e193818e872f0adc082429f89ca13741c1426f873e0462136c6050bb907f6311851f0166114a06ac0d503fa08660f38fbb04223fa2109c093011607fe11c80ac83fb07f40ff84d71f9107fe0fe82131c7e085c7fd41fd81aa13dc10c83d914120064205840704da176435f85f303fa1f7c67d41fd83ea07fc0fe81f907b20edc2798a09080a166c02b848708761944325801308b20c2c14f871b0fbe26ea136c21907b228242fb85d88433084c10c81f51f5e102c13687df1c7909b610c81f51f5e101406a82130b36015c24381f51f5e101c0fc81ff03fa13dc50683b709e6176435f85f30ca2192c185829f0876134c38d8a5104ee298210cc213042e0776597801119f1035610980d503ba0f6479b8fcc83bb077410980d51d622a0453e8605043217fc79b84050816103c2478e9b0cd6168c13785ae843329f454082191d36102c7e842198422168c0eb81d304ce07647d28fa90769077610980d503ba0f6479b8fca83bb3ac45408a7d1c7e181410b85fd0bfe3cdc35a840b091e19ac2d881db16ad06d6108883681ab084c0da80d503ba08641da83b7081613ec7e0421984320f6427b840b0766217c53a8a791fe108664378fd483bb077410c85a304da3ebc2028057090e1d041cb8f371bf20064676439787b237e451b8a3b107109b62d1821103a6075c0ec82671f4a0ed42eb83d9077217ec27d86bb1bf228dc7d4421983ea3be41ec821904da102c123885e84db0ee427d8de2843307d477c83d90b463d142438057071210141c683b9204a13ec6fc41dd83ba086413681f91f5e)))) (q (q (q (ReplayFast.packedGroup 6 0x844044801f042e28ca46ec06b03e9224e01e804113de3a6c520487b8cea170a3c9c6750b89180e27c83b683e70d0419e826482d71da40f98127033a067c09a833d0b0a40f42e8816b122617d430188e282d706740cf8135024e29240f987690c0a291c19e8585207a17440b581a306860cdc17688930a6a21ec3c988dd045201a4657804b00a2083c46f48dd833a23b410d821713de28cc00f8fba90f7290443d8a488c0729041a183370452180c83f803d215e29d2301c343066e08945248605148e180c2c0842111ba079c84248dd948229247948a3891272924520819d125a21ee2fa85f320291da62c2833d0d5d1bde04789ee83e70cf42c281f30d5d0b0605d8a0683e70b04093819d033e04d42c081a3067a16141a1903d0c26174448789230842109c01086f711d602240f9803d041e237237bca410346067c04283b507aa018485742c1824e06740cf8135067a16141a18337080a40f430985d1125224bc2fc8a4111d60ecc11482c11239157605c8a068583100401e907e82d706740cf834302d6184c44741df804202220b5c19d033e04d40938a49067a16143578893207a17d42f985d1202a2902093c33d0b0a1ac40ef819f024e05ac08781a3033a04343c190bb111e10d411986bf03421f040c9855d0c7218f44488889054e136c298873f0a020c44160832e8abb161419e86af033e049c0b5810f0346067408687832176223c11986bf03421f040c98343066e21f417482a10a0240f418885d1065e1b242fa887b045201a4362804b0802083c442805510f1077e093819f033a1bea0b5c1a3033a0d0c0b5878d03be10d4309890e83bf0d0c30981270f8e077c85b84db032606740cf816b110214d42ae85010aae15ec15381a30f1a42e4015830b824609ec54e41df8aba06740b58127033e1bdc0ef830b0df7155c280455d833a067c186c6bb0a01077e0ce816b033e049c3e385870682135426c8909120614042ae81df0c6e1a0a0efc30d2172067448786f703461e341a183370b4e17044688037054a028c36986fb03be06c42fa822511c515760ce81a30f1a067c44085850096014c2ae8904861b0d0c18646f7833a068c3c68343086a10cc4878903061b16ec30b430b824e06740cf816b110214d40c9857b0246049c0b587c7033a068c3c6819f11020cf42c286b10c6e18e448488f1054242fa0b5c19f024e042c85d88bb033a1da4280414780560282093c12706861bdc0d08127109a0c2c4c984db054e24ac0cf88b903461ecc0ce890d032608cc21a907302860bc41798141028a25c44a48439006e069449d414382d610d4119871b065e050c0a386c906f61b140b180f882d708cc0b5816902ce0cbc364837b21690c2e49581270342213419e858506160a84186492b824e0d0c35f86f78c262642185c12720e624ac18581a1109a067c45c81a30f66161c1a08193065e11141bd86fb0dee24ec01b86b9131e18dc34185a703c11bde093907312560c2c0d187b321621bdc21a8990a0e70674486819f13530c6c280492b833e049c45c833d0b0a0bc4186c30d12e11bde0d0884d033e22e40d187b3033a24342c38193065e0dec3488987057218dc4c7853909aa02ec38d816701f11a461bd86c909b241ca185c1a30f6608c4119893b21622642093c6f7034606740c9819f0fce049c08482ed0f220c2c2b8857909aa136426d8925123224ac34885011192240440382310466235c85e89289203161c0ce82a50542235c47b863b057123262c383410eba19bc32086370cfd1a460ce819f06221402185c19d024e04240cf830b11ae14043f382a5034606740848791046200dc176819306861aec18888c9065e04fc36480a3086a26a2185c19d024e04243f3833d0b0a0c2c15382a1125623dc186c6390d610c2e0938109033a1a44186830b11d224040de8343066e0892348c1270212068c0ce879106861a4411989a98c2624a2348c1270212067434888f70fce068c3c8819313520bb42228469067a1614358863d217e2492348c193024e04244d482ed088a11a43f380b90d2203f285fc0bb005603f285ec3430b7e185a839c03908662a7607e813f014526a60ce86bf0d7a24a4858892a8d23049c0ce81090fce068c0158790824f1f9c0d1819d0326067c19e8585111a1e2c18786b10c4a049c31c86371152231417482a1017e13544d488c9113642c446382330d21232601b823120e603f2093c19f03461e2c1a187e711920a9c26d81270c2e231c11986bd0b0a0cf435786b10c3618940ce888d061e064c34e85010ba20b0440387550ce618142f983b91539049e0cf88c90d7a161419e86af0d62186c312819d111a0c3c0d1878b03260d0c2d386730c261d544638233100e0bac174889f11521a742c58126a1770d0c30950b9834606743c68233121d42de0ce819f1222042c45e47c7833a067c0d087c702161f6a85ac6c5027e03e2859c8c9021224aa3f3c19d033e06843f381090f9d42c61a185bd0c2d1bde2c2833d0d0a1aba0bac0c9053a1bdc0ba50af9482277c1ef8a48a15b0fb452283d120aa23341ae50ab892620a277dc119071a3bea854d05f0b11150e2a18fd0a14f158c26050a5871e0db2851c2b3214313a4082509f843617fa84ec05d2059426e15a863b0d0508fe11f80aca13311ec23e8588a12f0fac1e850958c3e) (ReplayFast.packedGroup 6 0x68c0ce8193033e1e1c44085590a021aec31b8639116e229429884d5054202fc04eca1f09fe13f4509846b0b9e053c396872913b2048c38c809d01f90c6e00d869f00de06740cf810d021e1404343819d0342067c3e086370c72222443e80bf143d096e0ce819f00de223418787e70c4a064c16282d10c6e18e446288a9054202fc6138f7104b50bbe0ce819f118e042449442cb833a067c44d810911ad0b06160858706821a040d187b3034221342de893b006e275435989d285830d0c33a861482eb01bc0ba8992832f161c1a0833d0b0a02ec05c8265090625ba0bac19d033e42ca0b9c06f033a067c4bb88f9021622aa093c04107a101be0ce819f026a006c03789df11d6068c0cf83f9041a019a037c19d033e04d4093819700de05d42c2804b07fe05cc311861f00361a7c2c68337067a0d041a18ff7149a161c33f82c1149626ec2c283ff071a0b2c013907485970e3416542c1946a16141ff8a4b06820cf424384970926288451f80230d6e0e245238663140e0994334897482eb006c037869f0b0e1614160862302ea120c1b042cb8b6a291c1d090748587124c4344175833a067c09a8174858305cc0374197833a067c09a801b00de1a7c2e6819707a20004003869d0b0e16041a081a3033a067c19e8343066e0684311861f146a3fdc52682c101c628842618279092e25ec45680530f550b0619b833d06820d0c7fb8a4b033a068414880e5090e20a45034197833a067c09a801b07d605d20b9d0930035049e093819d033e04d4519801b00de17341a1833702e6005c51c9097008a27bc1118215148e28cc1a081a3068626e40f881db12261e520b9c127033a067c09a801b00de05cc0bac017147105ce2e68581212e0fac02283cb1f560d72093c19d033e04d45208127076a06740cf81351482068c1a18337080a089420886f6824f06740cf8135148228cc1ea83db1472049c0b9835d0742102c51f417387aa0d741c683a106d628fa093c12703f617f2093c01b00de0f542e683430c2a17c207ac62109621152037c19d033e04d45278a35059e01bc0ce819f026a28d4525824d04ae281a079c1a3033a065a037c19d033e04d4527812700de186451a8a4d059e1acc4ca406f824e03cc0ce819f026a293c160806f042205d2037c19d033e04d42c080f500d201bc10d896912c61acc214859f149903d607a81a3033a067c09a89ef011e0b2c17788e912d20b0c17c85610dea05ca177c581042e237c3908a32858706740cf8135034627bc047858b0036161c2c083430d6629342d085990b3e28cc5238615147e108410b8967008a425c45186c507a228e41d380510bde0e3c4a64175833a067c09a8a4f01e6049c16080f505860b2c18d82ef06fe01a40ba856f0ac2232c4d18caf00a207d21bfc343066e08a2177c19d033e04d452782ef125905d60ba831b86860cdc30a859d044905d60ce819f026a26ac0c98343066e068418d8873134608cc0ba89810396089218dc19d033e04d452782ef86860cdc35982250b42293207ac01b0baa0d040ce83430342243442689950ac20c6c07a8991046610d417781730dea0be412480a10c1600dc2fa85a71276255c0e081f085df06744868343066e01a4035822912ad03d600d80f50bd6252207ac19f0036067409a85e901e90b06093801b01e606740cf813505de1dbc16085970bc2178c07a894885df06740cf8135149e06740cf81350de10b0600d819d033e04d44ca89910ede165c2e78a410be60ee2093c19d033e04d40938a34832f0024002808a829b1acc3284127833a067c09a8a4f01e6049c0a68015140d0536167801b033a067c09a89df041a05320b5c5cf029f01041f983d0829b277c0d1819d033e252c44e88d900ce158418d853507aa0fcc52083b51d3610bc0cb4127833a067c09a8a4f059e03cc00d80f5009a277c1fc88ea81eb07ec0d1819f00ce277c02a8051116503ce0ce819f026a293c0798a35034606740cf813503420b3c3bd87870aba1e9a079c33d033a067c09a8a4f034606843748a35059e1dec3c382c10f61006e079819f003607ec0a681a3033a04d4093805f0082290438a806681e706740cf8135024e053400d81fb0346017c01e89ef00821044520401b829a012c449816b033a067c09a8127149226ac0d18193034223b41ea9081008229041eb83dd00361e2c3c087b305da0c3c079814f0f761b9c799855f05de1c640b880f51371006e093819d033e04d40a688ed07aa42040208a41076629241ec83dd07ae012c449816b1356068c0d080f30f121df400d87ae81e723b40a683d52102010401e8581084d006e187855905da053c1bf86e70dda0bbc0b880f501e6006a378c2cf146905364498127033a067c09a8a4903460cf42c2834313be083c100814d080242bc3cd414d833a067c09a812711260d0c19e820f1492277c10081a30f321e7c3b486850f0a0bb429a816b0ab206843bc83410762140c39a86f1029a02e405d87970f3a18f41324893824e06740cf813502d6224c46e8a41123a244c4dc491d87aa0cf42c283d10ba21aba489c041008a277c04b89ee91bb0f540d1819f076242bc03381fb00c200f446e89ee912706740cf8135024e29240b581a311da07ec10089df1126017a476c127033a067c09a85df149123ae51c80131371237e02281a3033a)) (q (ReplayFast.packedGroup 6 0x68c0cf8787112a00dc118819d110215641a085870d06169c0c985850da61b2413d871f0e92182c45d85bb1162269426c839d0af60d3c2988485116d059e1a08587013e053c34185a700de068c0ce819f0342043c3c187c110ee0a94118803702ce223c2dd888302e61bf40f04173833e068c0ce8783086606843e084d90b021b2439180a1073601a41b184150852221a0b3c19d0342067c037809f021e1f040d18783006e08c4152801b0baa051e09281890e9503e6037809f028a0d042c3814f0d06169c00d85d501f20ae40b381a3033e1f1c3c388bb028e22c20b3c3410b0e027c0a786830b4e01bc00d85d5034606740cf81a1021e1e0c3e0888f1106051e1198435024a136401c87490d921c8c0518017073905160ce819f216e043c4484143813e161c1a0814f0cfd03e604f85870682067c07c88bd029e025207cc09f00de161c1a0819d033e043c448831b0129027e04f83dd01f105060b18169063203ea07cc19d033e027c44681a10f9e068c3c588b900de05040b1814506560bac174889f1152050c0ba84db01f203ec01b81a5113503e600d819f013e0504034819d111a068c3c5806b114622e40a282e91152050c0ba806f05d6227c2f582ef0a02051c0b480f9061e175436d86e11ef209240b3860b0b560b2a0a2c19d033e01bc04f8141111a140435d814702d2058c45c830f03421f3c2c38341032605cc12d8175028a1c442228f7908d219bc07d864109aa19fc31b88c484b7136c153846c82e7067c04f81a30f16068401587ce82cf067c1a183370cde19141ba88ae828f067c0d1809f0f160674446814100de058c45c830f03421f3c0c9833d0b0a1a1416286ad0a021aec12d817509b60a9c2228469005603ea0a0c0f9033e027c45c806f033a223418781a10f9e068c3c58193067a16140a08685058a1ab428086bb04b605d415386c705f2051a0a0c19f013e06843e781a30f1600ac07c819f013e22e40ce888d061e068c3c5801b0b0e0d040c980a10d9205040b381750cfe0514371869f115226bc174832e82cf067c0d1809f0f1603e40ce888d03421f3c1a083370792031c0648291115d05060cf81a3013e1e2c07c80a10da23de436488b9033a223418781a10f9e01bc320814102ea0f240b3866f0a0105060cf809f11720674446830f032605140b9832f05d205020b9c19f00de067418641458342067c04f87cf054205060a188a881f3067c04f88b9033a068c3c5806f0282006a04fc06f01f205140b982c9013d05ce0d1819d00de03e408487910036067c35f82ef0bd217ac48d806700a6269a0a2c1a3033a01bc07c81090f2208cc177801b033e04b611785eb10f1027e0ce806f01f2042417687e70326067c19e8585013e15c426a84db09b224940ba891912021404403812d1191027e0ce806f01f204243f3809f054e0a840ba88f70287006c2c3833d0b0a1b8c31c90950d59027e0d1819d00de03e4084879105da1f9c00d85d50b0e064c0cf832f0d2224640a1809f028a1c6c29d8539118624942f4835705de0ebc2d3846a828b01bc07c8109033a051448c41518b7e18520a2c069033a01bc07c81090b02067c20b892108520dc4493855b0a01027e0c980f905da050c36382f90346067403781090f22006c0cf809f00a2014c43c85ef1185050e0d1819d00de03e408487910036067c0a0c431086a230c2f482ee81f30684426815102ea136c35e81450282068c3d9819d121a01bc0c9819f01f226444d4814281f30674486806f033e26a407c41658c3e3d9207cc1a1109a05440ba84db028a03e40a081a30f66006c0c9834302ca169c30a41658d7a19cc3aa85eb100e08bc4a44151828a03e40a081a30f660684426806f003617542c38341032641cc0a889ad0d06169c2358991012a24ec01b89d082a301bc83981450282068c3d981a1109a06744868193033e140435d81511322050c26a8637131d05460ce819f00de006c34f82c10a0105160d0884d054e0a840ba89710c72068442682a702ea0a740b9876f0036161c19e85850ca61ab207cc1a1109a1dbc00d8587067a161431286ad01f20a7415381730ca605d207cc33d0c4a0684426834101f202e40a840f983461ecc0a28949045e0504037819301f215e42b986d50ce241cc19740f980360cf42c286250d5a17340d187b3028a2524028822f034221343b7806f0b0e06740cf8701130e03e42ba853b0a7210e4461898f006e0d5c49d83af08fe188c2dc40f983461ecc0d0884d028a2524380898700a208bc3128141033a2434037858703261b5412e86eb0ce200dc234893b01f20ae40b281750d7a0cba0a2c625028905461328970828b05040d187b30342213400d85eb0bde26444c580530a760514376815103e602e44b8414583461ecc21a801b0baa160417c87270d8a0f9403484110762109c4c6414180de006c195832d05e605141788141129225c42f589910a5e068c3d984350342213400d85d50b0e028c21c86c909aa136c3a4898f02ea182c2d3909a8a5f068c3d981a100562132235c233086a14ba1eec19f03461e2c45c806f003608bc119889f0bd60bba1ebc43100a61c6439283e4813b06740cf806f00361a7c18d814f021614042ab86bb03461e3429a87c70c4a064c31b8639121223c426a80bb054202720a7c06f06361f1c00d869f0c4a) (ReplayFast.packedGroup 6 0x106417744c9856a1a0a23fc19f0346017a18dc38f063511b619d82ff05fa11ae055805e88d31374242444580323112090c12100c907a619a833f03d21fca21cc4190956165221ac1d710c6074a219cfd100c50fc618e83f0886319a4506441785b63d2c1f8c31f08b10f9e13c824a87cb0b3412643dd87b23d321ebc6d707a50f2618f81d6873b15f42bf8484873725ac47780cb104d0e2e1c588f5019220ba1c5c0cf019a1f5a181c0610606018a1b3c45106ce11521bac327032108e611c80aa86cf14f4242432f893e0e8c092432d936600444f5432b826214a218dc39115b90c6616782cd18f10c4e1698ef4862300941d184a707110c3e29e854507a10c360588c3886170dbc17cc4050fb20f4a17bc51b02e63f641e942f3897a00941c442f1890e099c333866085df0fc42c442ed8a4e006a175c2d104990b2e37783d28593163431842c58b3e4172160c23b0b6d0aee01f8f388573010485640e180420382152c3472121029e82680a684ff0d1c81d427b868e40e212ed037079d096e35e831284930bdc01c423385561322118c3eb211108be2cc887a83c316643c941a78b9e425a0cbc3a52115064e0588a788313010484641758082411a0b9c5d11fa9059e10081f4829f17447e0406b804601aa0a3c30321390516273909a828700943614141808a41da096c5a3203904962d18a36821b13ac15c410b868e40fa07dc4e11f9903e615d8f4081e3152c7e440a3804603c2050c4f1090e115204fc3050a8e1aba04ec3491e850256296857d0a5501be24d836c80d7168414581d680cf0acc1324051841a06aa026c0fb04fe0e2c36d40398d360b7200dc19d033e01bc28080390622027c2ab868700a201bc086819d0342067c08787c1054e068c3c186bd003617542c38193009a14cc2988885111217a42f7888f10f208cc175846b100e169c2d4875d110619bc1ab85f30c860e9c44383711115013600d806f013e00e4086810f009a0c442ab868700a206740d0819f0f820a9c26d81a30f061af41a08193066e1c5c2bd8f79024619bc320864510fe00ac07d80c7052101360cf81a3033a1e0c2188435110a17a4447403980a21af404f806f0036068c0ce8193033e1f1c26d82a700d6042c29a878d0a02155c0268039013a04b404a404d813e06740cf806f0036013434f806b02161dac280855703461e3429a862500a21f1c26d86bd0baa064c48180a107aa10c402983d70e7e13fc27d83b30ea627a4552890720c6019c30e83670bca165c1b98a968143027c037806b021606740cf801b0a02155c29a80510f8e0a9c26d86bd120a02842f48095833a068c3c68193121e42e421a8094814306740d1802b0f1901ae037809f0f8e068c0cf8787005606740cf806f0036027c440855903461e1c02887c7054e136c35e819300d6028445d80a3045e17ac44e40a3833e064c3e381a30f0e06744408559014222ec0a3814e814308cc21a814e80d7067c037801b009a1a7c04f87c70a6213d445b863d114a02f450f404d80a201bc04f87c7054e136c35e801b0346064c0cf80f90ab2042c3c3806b117608cc21a804d113a02840a785330bde22ca050c19f013e01bc07c810b03461e1c01587c6809b027c03780f902161f1c092801b00de027c0a080f90216067c29988b30a6222dc0d1878700d622ec21a823300a21f1c15384db0baa02840b180fb0dc20be402680a2824b067c0d1802b0f0d02860d1819f0f0e10d411985870b0a02843648749024a16a42428357116105060d1819f013e01bc07c810b0f0e01ac45d84350466156402887c7054e136c35e81930af609ec0158141014101ae0cf809f00de03e4085855900a21f1c26d86bd003617540c98173028a2254035857b0e6e09ec39385eb113a050c0d1819f0f0e161c117805501460f9c01c834f116216fc1d7406b813e01bc07c810b033e051444a81a30f0e10cc45885bf00d5051600d806f013e042c0b981a3033e1e1c2ac80510f8e0a9c26d86bd032605140b34173833e14cc0a14167806e08c40a7c1410af609ec05041478346067c3c381458862050e2f488b281f306740d1878d003603e42188435120a17a448740f980de027c0ce819f0a02155c440853500a21f1c35e801b0b0e16041a0833d0b0a0cdc0d086ad0b9a425434e8623032e0c4c06382910986242a04ec03908660256185857a80d70d0c30a4051813e01bc00d85d50b0e0d040d1819d0326067c0d0806b021614d4086878d0fb62444028809d05721a0c04a89030b4e03e448784d90d7e04943a486fb0e7d0276035806f013e0434085819d013a2442028c09f00de01ac085819d021a2444468809d00de027c035810d0342067408587db03461e3401b82311222006c2ea85870682067c34180f90286028c028805310f217bc4824143833a068c3c683410b0e1a0c07c85a703421f6c01b82310b0a1b4c36484690e3e1d2435c860b1212243c2dd890309b2069a07cc4350866243c2dd890280d7027c037801b0baa161c1a081a3033e05140a781430d0603e40b387c70f0e01ac0a38435086622ec2dd88b0828f068c0cf8787112a00dc1188173014101ae0d1819f0f0e225401b8231054a067444083410b0e1a0c2d385d500d2058c035806d114222d40ba8147117505d62cc858106860cdc2dd822b085226dc25e8a3682e7))) (q (q (ReplayFast.packedGroup 6 0x21de07780d68b5300642d4878c90b3006442c48739b9602bc70f48598dc616a437b887306a713ec42c8353087921ce1398fe10c71213640e879c8def207435d45a980321b8c37b884d0b46031c41e85a8909b1bdc2d186e3109a21cc6a086fd0ed234fc34f8d4290e7004c43986fd15f521ce0058013104e2be42ec8afc909b004c418483d80063d2237bc0190ded1e7e292801a8def168c37b879e8dc70064378859f002620c4005883d0b2e186442686e310e521362cf8013001620f42cb861f109a2bf443b840520622bc243bc00305c2015a439c013002e001c558820d1df24094431c46d04c921362cf8013001620f42cb861908c22be2286c4190b120fbc28683d0907b004c2cf883105da2bf42e78af10b3e209e00184f9104d20c60db8af6905f167c32d482790621c32176c00b02c90b7e19b8585067a0b7c176473f8b3e000c057873e904b3fb40d7476b84f21daa3fcc2d30fa91fce6a680b319e91f9e6a580b119b91f6e61c80af18751f5e0578cf48f030e1c1658056836f00643c085a3036e0bae26b8cf6836f207400c81b684e733cc0578cdc836f0bac3c085a30b3e166c2c6858b04e606dc3ed87d70f0633da3ebc7810b46167c3eb47db8e92341c24b902b08ae11843ed41b78006001c2ba86390aba085c3028811036e101482a83d307aa13c445f843f071a3eda139c2eb0f02168c2cf858d086e000c13987d7092e40ac21f845708c21f6c68780d509f2346a3edc74904f22834682824b0ccf199c41e47d789ae341a139c7810b361aec139855c8f7715143d7c54905c91e0626b87af0f011ece2e883d28f5f00643c680190f5d1ec61bf8fba8f5f000c3d787851f760cdc1a1814104511ebe3b785a90006004c302877903b23cec1c68387080a106c84f8aca8f4f00642ba479f80261e7657280af15cd1e0626b85d50006001c1a780190f3a1e343c081e700260f6479b8af48f3b00640098af08ebb181445f45378a6e1d720dbc1b70376076413b81ab03f63cac63280af18ed1e6e6cb80af1be51e662e88f588597050420d82cb20a91e5e0aa82e48f2b19d432d42eb80320bac378479380222cd23c8c675035e027e04f863e8f1718fc350848085d70bac00c878b0b46166c68086d10e92344a3c6c01315d11e2e00c80b10f16004c572478b8032004c57580130032000c3c589b50f0a1d24574478b80320bac57a4787835a408c13247859f76079c0d69045035518be12b862e8e5b41a47fe42eb80320bac378c01315e50bae00c872d05d6168c05980030de2338c3bc860503b216cc1ca8ae68de31bc43b7c01315d51bc62d186f685d702cc3c380b105d61bc440e8ccc8de3167c40e878a85d702c400587550f0a000c30286f105d61b4c666876f19b90bae00186050de202c400587550f0a0bac0ec8f3b071a0e1c20285fb0d66341c3808d1885d706b412882eb0f1733dc68c8783842e3662396c0190f06168c05880030c0a1bc439681ad03aa074c8348c828e5b168c0ec8f3b071a0e541c3872d15e11e2627f82d102c604523c1c0b104e61e0a3c3c69119c61d2436247859a3634243a48cde8f07334c687874919f91e060d681ab204607540e99069046a083c1918fe704d51dee0ec86670b611d2613a8fde89ab174426a473f8e7e01ac3a480eb0ada101a3bcc1ad0df607523b7c2d11e151dae6b882751bbd1da613c8f9e8eab17443fc46f18c4212c4378474b8e9602bc0588e048e97359c0598da88e9303ac39f808700d51cfe14584bd05e607541cb80e68e6b0bd4132471588221c52398c01315dd1cb62028a088e530e2408686608e4b0b343a64723904a3cea390c41f0b111c7e25b841f00ad1c5e29083d08de31bc41c446e38006001c3714715843a2042388c3d90e21142e21b80d489ab135428a850b0b111c4621d848711ca015a380c2cd1de913561e984d507a11bf6334849714191b8e82a841b02821b8a37dc2671ea51bde001822d859a08b2374c3d30dd20f3a116c573045a07e237ac21703751bc61c686ed8b5e199c32d46eb832204d2374c3bb1fd21bbc09646e7894a0e22371d03507a51b866c780b11d051b6e6c580af1bcd15e608385788daf0abc341469b8d3602cc0588d628dab34440588ccc822700445ae40c18182044a369cccb016233fa368cf8b1a8918e631c8cca8d731ae40588d6e8d93041c05a46c7892a1d02362ccff01663382361cced0166351235fc6bf016602c46b546bf9c2602bc6e046918d7e1a440588cc88d7f041c05986908d7733a40578cd28d7337140578e168d3736340578de88d2333540578cea8ce7300c0588bca8ce30b3480846638cc6005c00a8cce8cc72f3400c8bac8ca7005469246458c8a005c00a8d2a8c8b307400c8bc48c7302bc6704631975a02bc5d7460b88ca413a2fac7310a0517ae1678f0887cb095c1f24117842a045a2f4cd4700222dfa2f2c01300322bca2dec605213d16ee29083d28b6f0f547d2836a8b6b10541b745ab9c020b3473745a980262bd22bcc0c7016915d666680af19c515ce16681f68ae3336c0578cf08adf33bc0578cd88abb335c0578cec8ab70a2c0ea45598afa10820c6c327031914ee24a836c8a6b017c031854d02b50fee1fd85888a671594269452f988a004456c452d890e04b2295c38d090e0492280c22908b113d6259838889ab) (ReplayFast.packedGroup 6 0xd0419e8343123a0a5430a8fe50b36178c2cb844b0c36188c26183830b7e3c32225c581033a067c19e8585066e0b7400d85230a52112c2248f2d026124760a18a7d0e3b160419e8585066e02bc3cf4295866e160410d8069084e0d0c1128341033a068414a871d1032239c4a880c91462288c13b8a248e3b0d0419b829503460674208871d1542419c4a9491b8346068440c87a3006e24ca47ec1630fc306743f088fc9213161c04e89089233068c0cf800700c1244e205841113ed244629288ec921f16042c2852911f124360088a128f3f0b6c3cf490b8046161c2c0819d03420d24005834d116a039414584be921316741d649078346067483d4905801e27621c0c581070210a2480c0131365046e0d1819d023523e600d833d066e0b723d0c9bd13721c044df45f98f1e0d0c30b834f0b0e0ea447c85f90e1627f420a8a8e8f1f41b44e68391151d1c260098019136917e61a78587075241b4302870b12ba17e44d0411b82361c243d080710f1d1c260d1819d0e1123e62c08429069e161c1d489ff139e2a441c884150e1523de2c081a3033a007c210808a91eb13c415e801a91e33d6c4f648ef9eb627ea195c581033a067c19e8585066e23b434c862305ba0caa34cc581033a067c2c285250a461a6409848ed8b0e16040ce833d066e006c15d82da88970cf419b80b3089623ae16d801a91d3000c54048e5847a07c2086c10b021a0e8426481ac91bf0e840f848dd8a8a120a46cc1ad035e078c7cb48d78ad2130a468c10b0d01232e46281d7064e0d12464c07d00ad231e7c481ac8c03105430048c583aa08dc0eb48c3848602b2399c32501d2062a38cc3010d5905b61a5816c8a071c643998502891708f424548bf8a92120a0afc2ff02bd22f617f902688ef11dc45247c385521f0a45dc01f0b42214610f885087370a2c01181d487170e2c1cd48b9a15210a245bc5a10b46131245ac02301c5223e187888e916714fc1dd85288a4f133429348af8566038a456c4c50986137c1c348ab8676056a454c61d0006223422848a58c3a114a451c6750c3216840e4865c84770c8c11d83449143079c0d6489b8be2225618286e49127187423c8450912316342c583d108a611542a2888f89ba0f5a405c53d09ba202a446c88d02311bbe37783e90db20f4a446c3610dde114a445c1310ace04e2444c3ed06b9221e1678b2a910b005c00980191561220e2a684029103008482b450d808e14320f4c59d03d11d561a587548597011416542f78ba20bda152c2a506c106562d081948e3f008438f42318b9e08c238bc0470e2d16ee02385ba8623166c18842f38b3e0bca3d5c0970f55123e1a58021091d21fe2318ae890f7168c116483d86923c12401c01917611e9e7a981ae8f330d2c3cc47818c36173404e4779847a0c14107473189be0ea2381c34b0b3a21f235dc0050ef10d46022841b00421e02175c7011911080e1a58202857f106c401427380320afc381835105d61cc435d886f04e50afe15f870306a20bac39880190d7615741eec40b10450afe00582bf0aea1cc417583510e060afc2e680190d760f742b7435186a21cc417587a687e71744005800307e516de6d580af1c0d0fce41e876e86a736c40578e0c86a30064175873106a60d4431c43538e620bac1f987d7057e005c31881210ade0d4c7f0827286a30bac398800b057e1744829827307e60d443eb43538ba2002c00385750aba0e3c2db42eb80320d4c00c887b00160afc17585d120a620741a88d1885d7006440e82ea86a720741a98d0e8243001c090487b903a0fcc16a483d8ef2079c2ce80a3067a06b40d982648b6f16dc3ae47318e621c0a38bc5d10e2d16ee2e885ba8aeb16647ac42bf8bb215d441e8019057d213670780af1b6520f6398883c8f0b27543c2483d87e61e342bac5d907e6006441885750e623432418c2cf102d0d46249836d06a210ea3efc1e7209106660d681af03ca09aa0cac2870442075a068c195033203423edc38d0a7517262e482450c251f5e67380af19a11e163c28b8a8f1b006469b45d9903a17623bcc59d0f091dbe2ce883c8e63125421d83510a751c0e00c83f30e611bc624a8ef68dc7102c40443f3886e1b8a0a6c497029904860b583f3041a048477c46e384be1762364c243015514362e7850c8bb300643b7425f8032097c37845a9859e3c2a2b8c00b0bb10afe3eb8cde84bf00642b882bf0b36168c2d483b10dc61d2406386c91a02097c683457180320afc2d486e30e061e340db85a30ef2162c003841b07a613c440e80af04e615bc13b8f9f1e3615c467a4703857e1b8c381878d8b461de440e827308ba1f6a381c1b70dc60afc2d187030ef2162c2d4800708360f4c27886c904e609dc7cf8f1b19be15c634f85708ef3207431c47039b023734789856e8beb16042c384c32085155e0b1821d11c1117613b8f0e857f21343a48019109a1de47c1884d0ef2125c13c80c70b520ec437181b704be0afc22e883d0f19117612782cf0fbe21ea15fcd03107a353a12fc49704f240ac37e8f8504963e7c506845d057e19b421f865104be155c2fa87028ef321342d486e3018e0d3c0018d07107a1de40f18761083602ac00b8013106205d4563487d8ba206ca426c0191099216651780af14912136009884c8b5316a43a4885890f7002c6aa85d91aa1)) (q (ReplayFast.packedGroup 6 0x161c7dd83ad0c2a03241c5859701e617f42f3835d06fe046c4fc89130e150e2e1a186150b0e0eb41a3837f0ee21db42fb877281e7077c01b85a10196160421080cf06860cdc1148fbb019203cc035833d1eca0034107891907aa1c7414687a103463d6c10d89c9005a1e8a146c3430c2a161c1d68581084227e44d989fd13fe27dc1c9899881e7161c1d68343066e08a400485971eca179c1ae837f023617e44fa40cf83be00dc2d081a3033a0cf41a1801f011603cc021803d121e059410740cb81960cf419b82dd069200dc06481df0b421a542cb40cb8036077c01b80cb096204b420284f107720a32065c349006e03240ef85a108960cf41a188f91eca083c01f84f1051a068c0cf8f0700c10326310861f11f1025e013819d03421cfc25e80e4806f077c04b801f071600dc04d890e806f0e2c311834d03be025c00f85810346067419e83430342130c003803d0efe083c7b285cd08421674484808f0bde072c0e0835d116a41c41bf80c9136e2774513803707b628aa064c19d0342032441987dd019e2152064c0c912f2032c47d40c9819a032448b44c38716188c1a681df012e0cf419b87e511ee0b6c2d1801b0d26165a1c5c1df012e007c2c385810682068c0ce819f067a0d0c19b88f90896010c47b808b0a020d242d184050522130c0ea8125034a079c00686810bea0e2c2b8861b0c7e083c1ab8060871716042c384c3066e0d04148819d0b0a0684241836107aa131c1c583b514d2284c12b8a9e806f068c0d0893d109e00dc3da477f803e0cf41a183490b463bf449047518b02108c0ce87a10efe25f4064891e8e3b23c4515437f8f3e1e3c53b409783be025c1bf890b00463c7c280c1df0046242c38e800c86ff077c1a08343066e0a44280837e898f0ed4515437f866e0d0c114833706820a440ef876306fe161c1d68581098e0cdc1a082910ea227b44d989f3140627f413c849b072625e23a8c751081a27243bec7ab15351d8e0f3859d03a11d462c084230b0e131c3a8833706820a443d58a6f145a1d8c5544751866e0d0414889bf136e1d8c4e9437f8b02108c19b83410522299c4fb8a9514521e8413c821b12a1025e0ef8341067a0d0c19b80010efa0dfc7dd8097136e0a444f6875108b21eac51440978002077c1bf8fbb000e067419e834303420394243809713f2272454d87ab1516050c48888f91532083c3c08a9f1052284a04bc0010342067400380e503be22d4133837f1f76025c2c38581067a16141a187e1122223e425f820f0f02120c3f78761080a093c15e801b09e20ee23f7c48706c20f54477843f11ea093a3f0c0010342067400380e5090e077c45a826706fe3eec04b85870b02050c21183ad0fc21fbc7c0891c8fdf161c0008fbb02860eb40d0819d000e0394243891d023200040d0819d000e039445a8341067a09940d681c50fdd24762c383ad0f3e046c4fe90a513e91fbe00485870b0a1214221835d0bce165a3f0c587075a27dc08d878f14ee046423c8a9310b628423dfc9b70022281204bc343066e08a453989f30efa28940ef89bf0002161c1a081a3067a16141a18fbb0d0229bc3d58a670286244447c8a6b041e27843c08097090629c450584650cd21efa3d5c5870b020d8c1c98423075a046a3bec341066e031c148877d0f5326fc0088a0a8efb077c3be87e10f561ea44fb47e193a6004450e47ab818e00040ef8343066e1eac837822903ad1eae13c81df0efa068c3d489c7049e0af416782cd00362a5c51f851f007e2a344f184970f551ea61a183370a011df606385870b02068c0ce83630846131c196877d081a2a8413c849b0fdd1df62c380c70b020d8c26381a303421f8447e876313a6293401f89e7012e1df406487a8921b00544d8479f8f1e2a0c1c989c283bf077c0fd8c330f3d1e8620a891315151e7e0d1819d0b0210841a18337044a023c1964699942200444e345e7867a0d0c02c85e7041d17f648787e511f116fe058871c86572a24542850b14fd0a3648689c883bf07ec146832b0896248c1a18337044a068c0ce81df0d31112e2c0833d0b0a0cdc3cf432b851a0d0c19b82250346067419587e503be16fa195c33706560a341a1822503f6068c0ce833d0d3200f4021808f041e0dcc2f7835d0f4217f40098a5286570a340fd891d0656248c3f2432b86560cf41a1820f123a0a341a481fb0896248e02186998bfa27c2225c44b0b0206740cf85850266148c34c8f64865724741468349007e1f9447c844b001a0cac2f1444b86860cdc11281a3033a000c22548f98b02161429188f88fcb06740cf833d066e02cc46d87e4923b0a341a18337044a0d242c081a3033a0cf42c282db003614a429286231eca083c2df803d03bd16fe4f889f30e0227ba225c08906590a563848a0f0022270a146c58100d2109c14a80eb0b3e0d0419e8585066e0a342df82dd0896199400d84b10a4516fe2c08069084e0a540758341066e0a342cf8349067a0d0c30f85bf0962247448889219eca083a488c0070b02161401f8910923b16040348427052a167c1a4861f01d60d0419b828d0b7e12c42f183870346067c19e83430b2e17341078fe700c2237c1ea8f5b14b228ac53482751fb9178e2cb8003000216040ce819f067a16141a185cd041e23b478e85248b7f187c7d342958b0201a421383490b0e) (q (ReplayFast.packedGroup 6 0x2a7a065c1a3033e1b341c540c3833a068414585a1019622d205dc09700da0d8c2c38581033a16140d084bf01ce099c19580af090602ec20280cf04e6030c5568a8709263c9408c40c38b0a161c2418581049e216c15e8a0f00363ddc1b040bb80da0d8c0ef80bb034206742c38581097e039c19580af01e60fcc0368363034206742c38581097e039c1958585015e099c29284c2817701b41b181a1033a161c2c084bf01ce0cac0578097018e0cf41a082650b0a161c241867f06c6068c0ce819f066e068416d828d074e0dfc05d8903130a260c45887ad1312210c4b6855f085e14e4061825a817702ec13982cd14710a362c2858709060d8c10ec3ad023102ee1668a42812f01b41b185870b0206740d08097015e16fc04b80af033a067c05d8001026204cc34b8097015e0b7205dc097015e0b7404b907900da02ec52d81a1033a02bc071826703460d0c19b82251e1e27ec021842a817706740d080af01c6039432c848720f218641b185810b0a0d0c2638009007e011c0218597084617343098401107e08bc1ae837f05c1025e03680f3017606840ce809701ce121c14680e306da032c2cc80070346067420b839306de1014045821c882f178c4e6428d8342067404b80e7090e02ec03683630b0e1604011801d090210a41d682e106de179c10ec4151365025e05d809700da0d8c2c3858106860cdc145828d003a120420b822b08520eb430a82e1043a0d92170c3430c2a0d040f883370a010a3605d8097033a0684146800701ca196420b428d86860b8430a80bb051a025a170c0bb012e01b41b18587051a0eb4170890704ce0d8c2c0842106ba0eec261c64f00350b8604b80bb05c20a36079859905190b861a080bb05160d0c0f8858700da0d8c1d68581066e08ac21484c300da0b841b2c9b3072627f2170c06d15460d8c2c0842906860cdc05d828b0456025c2c383ad01e6087406582e1023108761a0828b068607c42c38363075a19542da836506ee0e4c48d821d14b90dde1a0834303e227344de821d126616b44b240bb812e03cc30d806d06c6161c2c081a3033a0d0c0d084bf03be039c011832b082e001c05d858b03961854044890906ee2a8c2f389d30ff626ca2f3c3930bc7004450b437786c616042148587097e046c4fd8a0309261c2c4ce85f3133d025e079806d06c6161c2c0819d0342025c1bb85bf865641f21bbc06d06c6161c2c0834106860cdc24083a706ee008c00e837f03e2185421485018456130e08d89f1136627f40ed8945126217dc49f4377833a0684079809701c6039432c837689031664231c0f306ef1e64225409780da0d8c04b80bb03be166406541df8b0e16041a0819d066e068425f828f01cd02ee38185be812f161c036861b06c616041a0819d0342025c25f868101ce1bec3c5409786c606842c383a706fe16142408341033e0d0c06580cf0b4209cc0f88a0f1506270c52981db112e1fdc05d894080db033c0368097015e09cc079869903be167c17984bd051a15c41c68a8506ee07642318f3b1505118e33a8fa086ef167c00185870686410c30981e083bf1a640678097015e01b41a0819d066e06840ef828f01ce121c231841706ee219a231c27303be2a2451c8f1314a5077e079861b03be0272195c5870b020d040ce8337034212fc147802301c9025e34c806d019e06740d08349004a29f407285a3012e121c23184c305ba1e04280887d065629ea280c06d14fa00940ce81a101c6025c13382dd0f02006416e8a1d1432140406a8a128a0305b47888a06898f06740cf84c68987168c0ce819f082e208426184c78fb204ca261c5a3082e161416e804706c21e042004463804a033c170c45705c1105e14680f285c306740d082e101c901b6067858706820cf42c2848304ca01b45088a1b004a105c2318709141d118e4da834906c200340d780591209105e1a0834304e6283c08c81ad01720e340ec81f1142e025c7fa8a1c81730e8408c406d80da02e412b8a930e7a0e2e00a89e4817302bc067819d034202e4549802501c60506133824a817302bc0ce819f016e000409882bd049902de0ce81a11e2e0392036c33d068209942c285870906033c0cf81a100da292c12b8465114e02dc416406d8b0a161c24180cf033a0cf419b81a10716095c549806d0172030c3f1810905b62122036c2570b0a161c241819f034201b405e87cc80db0cf41a082650b0a161c2418581034606740cf83430342118c05f8a870eea1f041b08119035a237c20b87cf0a4a0eec0a087cb00da280220bc1a1033e06743e0833d021e105c3e3438b867a0d0413285850b0e120c16f84650022274216fc19d033e229c47981090499033e0678a1485bb03cc0ce819f067a0cdc47c82dd008e04c2146c81f03bf174422540f38b020b7a067c0111395032e3cc85be819306740d080e3000211fc008890c80a70f7c10085de806f032c0ef80370b4216040d1819f067a0d0c19b8421019e08a407980010006001402981e70ec603242fe85e31eca083c30980610b8a420c32b813708a1014e1a183370b02032c21080cf0452161c1d6805302360dfc1ae83d51eb627243be8a8a80a7161c06583ad0b02108406781a3033e27e44d989fd13ee0a344898393041a0ed43db88c100a6275a079c343066e16040658421019e08a40ef80370b42) (ReplayFast.packedGroup 6 0x1064227830f068113d627581f289b709e47c644d5a0323602263c4b700ad130e5a0838f16850b1e1c983951cc105c61638561059a0b3c0b885370cdd12fe399818e8903120460682cd17d5120616982cf17bd11fe1598f6c88c715942ca444b825a11262b281f28883159429e842f88e207ca211c0070002015c2c68450819f039407684e9019d105e00e817701c9047e00e811e87f7009427a43078a9e0c1c0ad43f388a214cc22a43d78c3a11e400d43a7869a188c7b2438b89ba12fa00dc451003622321c0c01b0e590dfe00d88d88477006c11d437b8036223a1bbc01b07ad0dce00d88a886df006c44843658036202a1afc01b0f850d1600d88c68687006c3774341803622e219ec01b11950cde00d86ba8333006c0cc432d80360fea195c01b0a190bde00d86e885df006c39042e18036135216fc01b05ed0b7600d82ee85b7006c84c42b980360ae216bc01b110109ae00d826a856b006c82c42a580360a92153c01b06bd0a8e00d86328533006c7c3427f803609fa13dc01b04f50a5600d8ff084bb006c12e428f80363ff2146c01b1efd096e00d89da84b3006c7ca424980363d82118c01b05ad08ae00d86d8844b006c4664223803615da0f9c01b0b11077e00d83448347006c20c85470b1106861f58001000613dc7d8835c833f0fac1b0419d835606b41ae81190bda171c2e5859909ce18ec15a867e833701141184143808605f4109411f82ee1f1408dc0e5019f0ab408240cb8b9a414a064c37306b9030e2589008817717447fd851b000e0f4a04bc623089901b620587d2806f12c4096401b81760a540cf81a30d9a00dc23f803d065a02ec14a819f03461b3401b847f007a3eb42c08343066e030c00d8223084e032200dc0bb0346067c14a86cd006e3eb423f8007007a030c06581ab012e006c2c08427019e071483785a30f421d4447e806d147d033e05d8295033e068c366803708fe000401e8fad000e030c065801b066e0d0c11481d706820a42065c2950346067c366890f068e16041a18337084e08a406490530d2623b2064c097033a2964519841102c6086c47340c381760a540cf81a30d9a00dc0d581d91e4d02ee05d800f002a26d205dc9d9002226c204bc01b0f7d024630f866080db006c510849b149900e6208880880371ea403681430d320a5403680b10122050c2c38341033a0cdc0d083ad00720cb404b801b0882039c072800100460a3c2238587075a421c1ab81a3033e018419e834108f209942c083430fca02ec26985cf1c7d02ee1c6851b0f420daa00dc06d0162067419e83370342006c15e82db0fca00043b380e2812f01b405880c300da02c47ab8587028602441d68039069a16041a0819d033e16141a183370342025c147836101ce038c12c844900021f9405d8529006e11ac20085cd0b7206aa05dc19d0342038c00081a3033e0cf41a186cd09ee083c06489051369025e2c3806d028602441d680230f6200e603680b1069a16041a0819d067a161419b81a1003a039407184b5051e167440780970186112405b8039100202ec02283610a523d942004039867a0cdc01c40c3867a0cdc00d811f08a5025e0ce806d034202c400e80e5066e0d3419e84410f4a23aa048c06d016202440d0819d000203940718267023211042614091833a0cf419b81a1012e032c06180e711d6024408c40c38196025c05d806d028602c42c083410346067419e8585066e068414784b50c42115444980e50a52007406180cf006e14d2067c5851475030e1a185810846161c1a085cd1f66421c34186150185032e05d806d016206740d080cb096a188422a889301ca007406780f387d60d72067c3410c42067c0d186cd0b0e0d0c1ae83bb0782421c30b86830185032e04b80bb00da0d040ce833d066e068414780e711d6110408c40c385c20d941a18337045610541bb8011120902ee03680b1069a0a6205bc59d1e79025e3f2806d819e02dc00e8023000a000c00080bb012e01b41b18341033a067c1a18337018604c409981f3035a06bc0f882490aea0b72061c5870b0a0d0c19b84630b320e0411583ad090604641bf811b120227d205bc0c30176025c0368363018e161c1a0833d0b0a0d0c05b80af04e6120c13284630b321854079846504ae0b7c4b98a39148e18141b080cb10b103ce2c285870906087450740cb87d6112a05bc0f3018602dc06580970b0e161424189b503460cf4384800f141e27641a3836102ba14d2079c0c3016e068c0cf89b50e12003c50789d90d9a2442065c19d0342038c13380e5090e131c02380370f4d030e06180af05ba01b41b1858701e60eb406180cb00da025c05d907906c6066a079c0cb00da025c05d80c320f219041b1819b01e5032e04b834701962a1a0cdc5990f322a7c30f8581034606741a183371eca2aac21082252032023c50040f394be031c2c38341033e0cf41a181a10d062a9c4e881f10726076c44b87f7128e136c153819b0ea60dec15182651269032e00c8a1a818701b404b80bb01e6032c06183630b0e16040ce8343066e0684225834b0ba2077c072801d0aea10a4500822b075a274455383930235077e225806d012e02ec07980cb0ba20d2c06183630b0e06740d087990aea196455380e3003a0e041d689d107260b82065c5870b0a09cc2418a1b150e0d841ea80cb1e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204242acd49016633c235cc6b9015e02cc6e2485187da1c5a427c01116a50f7e10083de8b93004456a44a584ea12922e1c5c90b85212610d821718f9210e28281f283df1aa40f781ed03bd1d0e000800701d116161928742826f15841ab8137004216123fac28b0fe91fbe29e905f08951e860f38a6c8a03127c22487a0880f008c203429d81621402026c29d00991dae2d1883488c31894230471d8ed61fba25dc599097517f602085fc853702cc14d44e189d61382261c2a90e390b1e16384c2823f02bc08f476b818e1daa347c68f035d05be272816e847302cc11c46338c3218ca30bc0250c2d16fe31185be882f02bc20b483f8016165a419c01f10a1112629f84488ac313942b0471f8b3e1c7a416c59903aa228c0e8481f815e03921fccfb307f208340288ef902a23d3c347480b9fd6132a347c68f06c12006001818d8b3606323fbc599045e19d42e444a584f2391a109c003000e084a1ddc53f0aca0eec29180b31165119e25281f288c3118423284671cc91fbe6b082771ae11f96686801116850a0612482808fc714640f9431f841a1c82147c31f051d1f8613181de8fbb14fc2b181f2861b316400c830c8fb3167c25883828f9f1e2c3d6c51303e5156e179859b004a0a2c2ad85c10f591f36143828303bd1f2e2e8851b0795195e1f580f309ca0d8227ac0030cae0e22273c4b10832167c0f984f509ce0e24001853287bf0f7c13647c78436265a3e1c62108a91f068038d768f7f0b6c1b0458789ce161a3dbc2b71ed91ed61c9806e8997009c26542418522077c12081e08a2f145c0c447b1804608623d6c4bd0cbd0a6e28e804714c60f342c8841908a6115409984dd053502e62cd83a10b86139c05c47538d3e1a84200458f852a0d820c6c3a10ea50236045818d01190f2600383d6800b00142c7831d07911eae005800911151ea65ac827316f911866888d1708c2342a3d1c4df095a152c0f9475b88161d6a2fec8890bfa3c623d0c47911491e7e0cd82da8f2b23140eb90690a711dce17a80270b460fc446287728f1f011416f478b88aa114c3bfc4ab0efb11d40f9477587d2106414a859f0dce07ca2a1c0610a86018a3b9d06903bd1db62c8863e8ecf163431f44c78b3e131a25dc6190cea198425484bb03e51d4e1c48657070d1d461c488d7070d0dd62b6808706e91cce29d838d12b6413a396c01d101d17962c685a783aa06b40e981c90355065600f819487bb0884828438f881a405a1aac2cf03ed0aee2d081e50506074203bc01900262bac00c801300ee20c457e40778032004c03b82730bca02cc39940df84d6077c048c1e3035501de15d801900260d3c390872d15d6037c03b8af5203e079c2ce821903f608240d6802704ca2bbc2b982a920822b9c430809120120e3457d8fbd0bc901de00c801301be2be41a787210b4e0f74577838f06d6101403b85e508c23c6c1aa84f107aa0ecc3678af080ef006400980df069e1c8403b881d15cd0f7615d872d069e1c840098019025a04942d180271f62410c020803f09ca2bc45738259106a179206fc2bb0032004c1a787210e5a0f7457d80df15ea20745739009007e17942ec8f4715dd17661c78fbc81bf1cb400980190432009c0118aef15ca126c06f43dd8c360aec3968013003216843cc8af107ba3d9457b8a09080a102c0968aee87bb1cb400c801306920cdc57783dd15e90aee00980190e5a0d3c39082bb004e0d242d185d90ea217922ecc01900260d3c3908273001a00fc2ec8ae68ea31b2c242cae7045a2baa15dc0190026121c57780df8032004c39690a515ea407c10c81fb003e30cc56540778c4602cc80481fd0d9600fc28f84dd073a037c24282bb1f5e1524030807702651cce573881d15d51cb600c801309ae2ba2390c8850e422bb40078bb48e4300540088aba8e3b0a44385c33104c91c262f28b5700223482377c0170dd32abc0088b988db3371c6da80d51b851b3670c8e1501aa384235dc52500ad1a660228f308d2b167c258845509d3114402b85650a7a417c0f943ff89da13a42c1811907fd1a060ef82b51edd0b8602082e086bf0bd41af466f89d619fa32cc59b0c26171232bc56904b519561d0859b096218841c48383000602e422084548c9f0cdc7b942ab80820b7a14cc31d035e06b415582988c6716643ca4617897210641c245fd8ba20b6c1ab851507a114ce310845308a2141425081f28473011c28e836f02da08e41ab8379089d08e61f4811908e207cc25584190705072e03f8238839307240e585328bf3168c536424385060a1c13540a9848602a22fbc2771ef917d67f482a70249179e2e8861b0139101e145806b080e03b22f1cfc32085172e701804117c510ae461842a864341441428327116904ce09983210271037e000900903fa128c06f84850a92236a2dfc51b08a516e60c483ed080a3c822d6c4df06e20eb2270c4e1024a10a22cac331067608a211ac149046a0cc411445898aca109a0a8c24502a1161e1d281188b0b0ea420f85948b03159c0c74577826204d402385228aeb04140f982ad0ad203b2190c321032115862a281f28abf188425684548a9f0c5c076453985ea0c7c0ef4537804e168c0e98a6d035a06ac299c323070113de27b81a7044a03ca292cf1906ca0622286c3ed04b90dce23c83728a030dbc25980250836) (ReplayFast.packedGroup 6 0x1134115811885c315a41be8428817702ec3e584a3095e231a112c2251111056e1f6804102b60cec055830282b701040ad82e09157167c3cc430b89260c2a34cc20104d9185e199818e88070b9445580aa811b15141f5851b0805016e02d808c82b7160c1f6815b05c90b2e2e886990a2a185c20d905500420b2c14a8384824f0fb45228127044a0d72448c38d1fe91d3e448874f07da29141128126912301043a788911e310d0e1a1890c8fbb3ebc3ee496b98460054698472d81621cb2479c0b111e52166013885892d312543864967859e3e7c0da81f892cb009c32a894492c724b4592495f99ea25760088b2a92b72c640088ce2901f007c40749579652004467949538c461302296d0310a5a1c32042c349051602124a6c467105d24f625a893c929700446704949881640c2496c40b202911ce49686210d2611ca4a3c8250962188446cc8d908a1251641284b10c42223436b494187261ad246cc4710dad0fce258862101ea0fcc22888d909a52416258863291ff180c47f902e8173421478a80b91ed1209648284488a670d1c7b244e989261c321c3c021070e0e22260c0250966064c05884e8880f038c81980e881d70ad4412408588b2009c39f80eb097a14cc00680850ada101a12dc4c104b524fe2d087cd0cb914b6202852c8df3076426585f90422099c37c46a988ae28f22efd00b0bbd12de2cf8003071212dc12d41ef8926250a0f0c6a903de077c30681e085831684310834d0b2e079c10c82c1035a408c1b98264927b1684310828b0cc91cc63988860925b11e410e444986e624347aa888d0892015a482c4ab093e24140f94387925a0e1a49dc027043124d658f801119d123ae31088ea8fd7124c3f544778a0e11da499c99b1ea9100e3118403080211e417d4931896602c4227439587260e54607492f80223372496c49f05dd221e16688868aeb15d4072477d8b5236fa25fc4bf01c90dee310845306f61f0a097c325025e1602169c2d30eaf0b3c1668e2685a73a541698dec8b1309b43ab8f3a873b109c2c4839c8daf196c36b86648acf02c4259810311e216342b3877d08a124ae25980b1004a046a156c10502020ab448f49299e9e1a3a23dc47b1e3114ce25e80ec8a1f1884299850f08a5249e059908f14c5206e2e781a7103617c2492c5cf1135248e1ae8361043223ee27283ac90370c1479f43cd91f6206a0c1c0b1095e00740c180ce8537011c28e8a63079a203414d491f81623c8a48ec04109ed24662be857f090523f623a884303e60f4447e800708a90e0e23a877f05021f3c1f9838291f711c41cf83589037246440d841911f52466484858b0b220d842388475122e07cc22a84190006015a489c91320a9046e08d80ec8f5b02cc48c8357073e1eb4227491b81620074067490f8492025a3b3c90f0ecd201600e8804923314fc2a2844e922f11c442149138b160afa488c0f11ede1aba487c3010d5d0bf680182fd041d243623c861d08990e7622a844f0c3a0e72485c59f0c42139c32d45878b0e240239ac1af204a1cd2484c4ab093e0fbc3bf83609037210c1e54379808203240068379111108f611e881a920f08ac44441ff808a210c0f983cd05ba3ebc05981fe86df02cc1b7429b88360a6a482c54b1ea9129e7ba81f28597174401080450d32106c16585630a42291425381fe88cf12dc23349039dde181477449018b360e842e147dd88521f2a1a1c3c91eaa0d0c7c041ff811a02b40ff83351ffd0fbe1f481f28657011c1f785cf008e0cac1e743ef8b9e0fbc3ee837686e3166c1d343658b9e067c1f5836507960dc407948fd8ac615a41e548fb9ef607ca30bd0550a7e1a62253c0250836185c253838484270e7c01281f305de12e40c1821301c9129e25381f291f321b44af8ff491ef2ec40088ab691eb0fd47bd48f38c4607cc12484af08a923c60c984b30b1a03fa477c41506d523b62d184510ef211521d1c59b07460e22475c5a101ea12c43bc845086df011c28e836e854b0d9415248e7802234a22e4c5c91881237e03b8b050022333a46dcbe1002a339246cc57f0ac60ebc1c148d780223512466c01717bd232e00b8bc69087143c42148c787de07ca2d5c5ab05a60b3c6f148c5801e2e92460cad5001e2e7a45cc07716bd22ce0088b82916333cc00c8dfe8e7721e4084873a91532b4c10a8b2c914f03fc25c81f287470e8c0f9446d800e077c2368198914b078c0f281de9103078c0f287e103311e7e02283eb0cae069c1b084cd0f3e120a157c0fb055e19bc1c4452b9fea14ac3f5479b823223741ae46db91021e6c6f484f90db5228e0d581fb06a91fbe2498738861f0c3c27281f28ef3009c3f746cf808e02cc16f40d9892a03622c9c5ef0ef114e600e809285630ac429c44c189be1302160c58b03d619ec2e285930b22407c15d82c110c11aee1a58a608c9b375c021803f17350ae6334864c8193000c00383ed1e320ae436780c920be106c20c87af03e50ae600182b90b160f1c35d4897800e3c644448891948a0c3c27284a1883a07ca239c47309421132263c0030dce001c1c384c7052a07cc26683cc911f0b4c3a6488d873e127c1c4468b85a61a2a445c01116451b9e1cf86e6910b0adc835488191023a2427f8e78910313ec27e8e8090cf344c00a8c0490b3092c133872383ae075410881d90e46)) (q (ReplayFast.packedGroup 6 0x14cc36581d9071a20744cf424983b615241d882590492264c25286e90d62005408b88f68d631d2426dc985176112962d185370bea20940ec838d131d09262a481db04921ac41fc84a50f16004426d478b95a21c0456744a5894a00443a4901916711ac631180b303fa147c238878a8493076c2a486230b46009c2998825111a14dc7ba81e303ca09243c5846d06621ac226dcc3d189e3c4c61d44a589b612922abc1171a0d12963928f0f19c109f67368de31c5a09f42ab4163894a058c470454983b60e0e3908901134e0e0c2a480270d961c9432a438381621cf41c1454987e61d2446f42e791ce2d7a0edc3b103b60e7448083b103b60e742cf86210982237c4c189a70a92195417387d304ea101401b83f28cab01dc58d801119c915262cf86210982237c05988eb0a27045c1f9c07703b90e7631084b10b3e1954224839d07e6000c33f86d6873b167c2588621098202cc34a80f508a2000428984710a91076e0ed83b1044624040ed83b104460e740ed49a380ee2656597800f17dd122e16681f883b7076c24586ab959a004461c448b9386076c35586e907f226543a48c9709162b4a374c6e9002a003c56546ab9386076c4e383f91eea26542ba86ab0b46009c29b85f5111a1b2c0ec838d03e612ac0968405133e268c4e4cad3002230fa4d1c7d31346331a355c9c3138e076c5688c89190e31ec008827905ce1aaa4e3c9c303b6271c4c889c9173a005461f49c98bea0e3429b81d90b4624ec412898e9323264457049c795a2003c5cd49c383b624024dccc8b00262b4a497c6ef1181219e58180111999076e809886703b6237c1fc89950aea26e44978b12937326dc29b85f503b20e348108ff51622004466d49b796020044665486783b61e263c48011002a2aca3c4cae5001e2eb2156cb01001e2f220edc78910ce26dc4dc83f9132a0ab45a78e8d03b63c9a4dcc789137226f24dfc077168126f673689bb80262d3a4dccd9f10cd26de3c489b589222ae400a8aea90cf1e2443389a707f226542ba8fc5135a26c429b85f5136707641c68ff5169a004468b49b1965a26be0088cf6935b2d3c0088d189357004468949a780ee2d040088d0a90cf01dc4d389a9127614dc2fa81d9071a219c4d585a3104a3fd45a6800f181126ae4c88b4e93532cb40078bec934f2d044d2c00f17f926664548ac9002a2bf2454c00f00222f123c4c74911521e244cc83f9132a26842d18537104a07644d18b970022357a4d1c9a300222e2c30b8b949347355430b8d5c93432cfc0088d08933326342d1893b0a6e17d441281d9071a263c4c88b96931b2cfc0078bfa8f1322a44c683f9132a266401385370bea1b2c0ec838d0f12267e4ce8011164a3cec591499d99de3cec67649999332266e59e80111a0d266613c82e70d56004458b86cb06e6216c59d46ab99c23dd41fc86cb06e61aaa4cac18d06e6161a4c6c98d0b4624ec29b85f5104a07641c6898f13272644563801515f5264600780111785263e4c78991002a2b0c7fa8ac493232bd47fa8af8931f003c0088bc10c2e2ef24c6c76913172cf40078bf893132c5c0078bdc930f23dc00a8985801e2ba2454c8a9130701dc4a348e596c2003c60e48b99c8e006468348a9915222e400880131a5122a613c82e711ca1c8403b8b2f11522c6a472c00f0022004c5da8cf919ca22a601386ca8c2f09e429545f798ae319463085f7159915d62a58f548917324c13e8f7c888306b447281ae873b0ec446784f1073a16340c9439d81620e72111c025016212cc111858d08aa110400d4223804a02c425981030446223482d856d0ae90df60d6848b035d0ab613e80c7036236641be8f7d1151088e08183fb004a02c4259888d044612fc15686170209161e2c380b88747160c2bf849f074526065c780111ab1251e5b080111a55135626a8c548c53115c31443f3928e0fca4bec2011865259627684be928b009c2d181d703a6099c0ec852a8883110423885670235249e821857f084d23f625980b120120e0a323c6470c55206e23888fc8e47009c39147298b3e1ca23c8c6190f211cee2cf8944827b04f439d476b87d6249233ec3eb1035131e2cf84c68a031404449429d853a23c2165c0270ed507ae0f5867c84b3200412c415b8596056a046c3ed011924462d18964920301dc2e4477f88e21dfa2a5c54b122104de272813689c315fc27044638ac6118a34ac6210d291ffe28e892686f30d241bc47a187d20d823bcc5a30ef11b9e1a687fe8cff167c373416f8a8a05ba158c59d0f4108e611c829a846f08dc158439b8b420e6a284c0b30a1102e62cd80b91202184c19f867e873b12cc1ce80fe92f734040088b368ff313fc3fc4979802235523e7cb590f5b004469145098f9e14243c54223804a12cc44687ad125615b411141eb8cfe3e440f585f88a9307cc0598509089e152409942239ef6088a062c497018a10ea4bbc6230326141c1e949758f4a22b24b9cd2f04be34824b8ce73016236224b7c015183d11de021847692db0d1c3d2447786923c02146c59b08ee0a341c348c7892612546d147cb96b6142c5af45818022343a1e9c47111e50e0e3118025032612cc2888451097e033c85083330b0109662cd862307420964238838286fb363c6cf8e8c8607187c2cf85328457188c28d85d1000e05cc1e9808d07d2) (ReplayFast.packedGroup 6 0x362c6ca87f91b2d064e012802110f5048e06180370b4600940108623024609642998825045a36546c78d911b26251439181bd0a6d058e12b88588247030c01b88de8187168c012802108360d4415f8591093e12ac0ff40378b46009401080370186209407a812310f626b2091cf830a6e17d40ec838d02463fd474787f91cf5048e74b87f91cf903d62d180250042223441281eb07420e1c47a85c2818700dc012802104b221ec26a4037818601dc01280210b4600da061cf83134d00de1168e6c804b030c07a8037096602c401281231ff61a540b181a3032631c463b8c7918d231ac3598277057231d42a984f1059e1f520c9c0c301ea00dc058816309663fec0c981da8347030c09184ff004a02c4259859b06220fec21c8843097e24c485183970359064e06180f5006e02c4012869502c612cc7fd821505a2093c133891f02c20454278819311e224c42c6905f034508566448f13198d058e061812309fe009405884b30b46088a01bc0f5006e09f40b18c6918d61d24629416382c6030c455803701ea20740edcc7b062632620b1c16301ea09f46358163006e03d413e8c690e3a1bd20b1c0f50186058c1e683ed0dd105a61368cc482c703d401b8163192e31ec7b586f482c703d401b816305a205a46328f0b18a905a61688f850e92321a0b1c0f5006e0e0c175403781ea030c21781db02c600dc0b48c6b18ee31e43b48c5282d3030c07a8163103a26e20b1c909052a0f3207ac16301ea030c28783cd12120a5427f823902d237c46e88d9f1ac505a60b180c301ea143c48483cd07da0a5427f82390e3a3c3c4c4416381ea030c48483cd07da0a540b18169062626a20b4c2d10e99058e06180f512120f341f683bd1331045e0078b0281ef03dc3b28ebb10223afa07bcebd10223b0207ac38301ea03dc08b859f0c42130414f411781ee045c07a83830186058c0918169202637420b4c0c3024605a422e87c71c5505a63e38de082c709f46b88d731ac616a46b041238a3a011c406829c81ef045c07a8383020e0b8c14d82dd0b3e188426080f71aea0c4c6cb40f78b3e188426081070962058c3208227086e0d8c1668303042a06ec4aa88e304ce09a400c801302d2198424e872f024603dc07c88128607223c6c242dd8706045c3928303042a1d64392838305ba0a6c01280c301621aec00b8c0c8607223c71d42dd8706045c07a82dd1aea365c10a875885bb0b3416e8ef51b050b7622e87c08537041c08b8383109216ac0fc411781ea0e0c06185a3004e0a6c14f84b30162045a14fc27d1ae61f1c6b14117877e040c1fd87ff022d0a6e07a829b0162237a14dc107004e168c07a80c30d76198c259822382060fec08bc219075e10644b240f5822e167c25886210186088c07a84510a0a242c14f88428447167c258862101860d24001882f00ae165c27383c70a8e11320b1cf67064a199201bc6210962009c10c8037024a20bc27083ae822f088c0b18117137600642ab41179c8e045c7364163818e088c13e838300ee058a13ec0c30a3a0a6c059804704fa1c1422a84190c3a04cc0a390251f5206ba13ec0c3008e02cc14d851d093e12ac19582dd026615341bb859108a622f41be41639092031c149822705c6058c2d58fe312b2253c32489548447031c0ed838300ee11220edc027018602cc023834082c7089c424864104fa058c22e8dd28187076c29781db0d62088c1818d8b06061ac411181db0efa36f42cf839d01862094669893507ca36ea3bec3030d62088c0ed87d90efa35ec2d1893b0a6e17d44128db703b20e347fa8dba8fb30c0c358822303b61f6422e8d7a8fb3076c18186b1044609646db86230692168c29b85f51eca07641c68f3b1b711f265bd80111a850c0e3588303073a076c2838d9f03b61ac43e48e310b4624ec29b85f5104a39ec0ec838d1fea39f23e4c3030f92076c13c824f059e15823e4c1db0d6215d441283f90b462fcc00a8cfc8607076c18185128f1700445a243038d621e2c3a481db060638c44888e7e8607076c31187c906920c0c7b285a31ca91f260ed87c91caa207406189348f9309640ed85370bea24440ec838d1dc23cec771478b9b3e1e2c0ed86b10c82096426a8e308f1709e438ac24b04a21d140d746b183b61a2e03b866f96aa004468f45f7802e30ba2b0cee510b6350a289c5811689144673180131689143e48483cd07d2242c26387d906ae143a283cb790022350227fc3cd121202c41df858d0326245c22843bf804a02c402b83fb077e3ec214ac125025a106414a43bd84563fea1b7c7c912890d061b7851d05360ef42c882f7083204cc2a6834103e6127c22743bd85361474476809d08a612ac1de85611fd1129633785c4889316ac3a6442f8ba2188c04e424989fe1a2a0edc2490962167c0ed8623076210bc4d382590e76112400188d8885f0ec40ed82490962188c25282590e76000c07a84510a22141c21744a583b609242cf89530762237c48085130962167c013893b124e00da124c249136a09240ed88fd094a219a2a4c011160512961d881db0a92096412484d507f212940088b4b16922cb438a8ad289ab168c29b85f5135a3f1441289b2894b30fc68c8d9f19ed09260ed88fd04921e240ed854911fa092425283b104b20fe426a90130bed12961d882590c46168c01385370bea))) (q (q (ReplayFast.packedGroup 6 0x48435d85d700f605d227ac26b035505ae2eb904b02d513b602084e689d72da40078c2489cf174428642fb8c3e15f428a82fa89c32c8c0078be48677185419d86ac89ab1c7c010867f03e5130647f8c8e897b2e9c0078adc896b06bc0d6837d047a04e2259c2cf202112c624987408957042c34144a5835a06ac12881fb0bbd1076011841c806f008401b449f8b461c8a24ec0250ea10c4e0c08312818b09e40624225912e0892195c04306550a7e023829e893311d43d0425f804a097a0cfc19f07d61dac7af861506761b921a1c129069a187423c83430b2e1e84421876709d63e02231c5cf07d6206c1b0445d95b6114e0088c468893173c04e4395872a305221cc941197510ce7748b8312823b7a217c495092636f21dcc4750a360bea050c40d0e7202841dc44239dee0284781440387263a9a172c40308660b9220fc58b0e9d1076035828b080d105e23c8f1887f725cc1398d1c829b09e40a643cd87da14743ff8f75120e06221e3c3490b9e0fac0cf86ff12490efe0118498877b0fac38b43a38a421c5c023888302710c3e0ec8890844b001c52283ed044a0f4217bc5a3000e174417b841909ea0c3c2c7439d995a09cc64d40f58ab603d21ccc0250fc90e260cb84a6870f2d2c0088d14814b029429a438580222d921c1cb71002234e21bdc40b0e8d0dde0b0842a86e300445b6436f9a6e00445b7436580222e121a8cdc112822c2a13bc34b04ed0be624a82f90ff90d0625285c6865f126c43b432b803e0e62189c28504420ca2113c0b1044d0c463c785d1112e08aa181c61106c10bce40582450c290bae38f82db04dd0a76145829c84df09bc425871f03e50b761b281a70ef2067a15cc3db1e990a7e059851d06f509661a680b104b10a762d080230fea03a4442833c853715fc2b4856d02350a561d285990cf2170a146c5830afe148a140c4fd05a21f5213ec59d074d09de2e7862684d30d2c12cc0451dfd08e62438f24844f12d43e14215882a086c41b41db83b60daa04dc01f0135076e0178072829f0fac2e786231036053a0dbc4650c5d064e3ed888882fb107428b4177882a16f20a5c415213d04de003879f09ed04a61f58f54823f11c41404107807e0fdc3cb40f58b3e1cfc17984bd0516178a072c42b0995021e232808681170d242cf8164810f095c4364037808600944028057011605f44564025806e02c425980250042021c20d82bf12260e142c6813708a1021e0db80f5126a00dc058802500420d2408380e501ea14440128021006e02c434a80f5010e085409483491dfa268c08f85f71d59047e13b81931e1503d626b80f481cb0394006803709660094041856708e2108a072c037016212cc012802106920394495891b029624c2081c00f090103d603b83b1042a0094010803701621a54259834901ea224c395800d0206076c40e8de119c217ac6ee4103806e12cc01280210b4604b44468083125503d61d88215004a008401b80b10d2a12cc0438e491c8e38b40948e4501ea39042cd83110206101408f87d31ba503d635982b904ce1f146e982d101e904a610a8037016212cc01280210c3a154c228846309a605dc0674087806e12cc0128021025a04a41888fbb010e24aa094c037016212cc01280210b4604b40929043083e160c82f84ed082e04a210ac025006e02c4259862308a225dc0108214844713ac11386d6806f009401080370b3e12c41c486210446196c48282278cf617043c34223804a008401b859f09620e24310873b208613ac4174217802234ea10ac3491dfa1c820ffc011167907a613c824b0cce28320c9c2d10ac1030e599801119f902e66818011167100de05c8193006e07a44de40b9832602e401b81e91b0e004c58140b98f0600dc012802101860e8440086b71e6a02e43bf850106b107ae16782cd1ae507a62cd88250173009401083a30b360e8435b877f06b202e41c341db9c72374471887f91c7500de0c980371362085c0ed8d8f12fe2c0a0edc037032626c43c189ac83270094010809b03263f843a487011ae1064e0128021013600dc0c9881d1ac1064e01b899b1f06058e4a58b168247135c6ba40c3818600dc7f940c3804a008404d80c3006e048c6b887011b05048e01b8fe10f81030e01b80250042026c06140f58d661a32061c0c311721c0445840c38f063e0c7ed4037824603d401b40b987ea02e201bc0c3004a008401b809b12b5030e06185a3024620940128021006e058c04d8d6b1ae235cc6b782cf06dd058e01280210136030c2d18123104a009401080370a6e07644ab85a312ce388430b8e28824706dc01b8654818700dc2d180250042188c09180c30326223429988250a1235bc6b18d6b1992058c6b64193818600dc0c981b78e5600920c9c6230b46009401083491aca3d946b681b71dfa232a061c0370246188c2d180250042030c44685330a12064c29b85f51bd637b40d1c1d91f45064e2d188250a6e17d40ec838d133a064c70f8f3b1c49064e13c819310b638720c9cf3b0c2e388a061c0370186064a091c025004207a41978371024600920c9c0250042026c31185a3004a00841a48de31eca37b40db8efd1199030e01b80c3004a008404d88b0818700940108f85057a030c32a412383ce1dbc32c828d03d5030e02180b30a3e1b2c4298138806f030c09180370326) (ReplayFast.packedGroup 6 0x9c2d18761084e15a42bf9042834f069c1a7417f82fe04d215ac53703c607942fa8151021a009c2d180eb056a1644494822907ea253421a4315800e14dc0f285f5073e009c2d1839706420ad449483f5114e0a6c0f941a7834e18943728025062a32642608c90862b0fe418a44bd918a2b6a18ac0270b46259c22641a78c4a17341a49053034e01dc2658211062a18940d782510bae18ac1fc84bd0cd22642265c6250b9a0d2482981a708b2099c26583f91df23d4c4dc44cb897a25144c842af8d4a2292103c4cb064608a41039004834f009c2d181e705623eec1578323034d12d66278019194d128e1c985b286370c6c1c88ad4861f17d418785368757003c5d34337866e0d3e1a78c9b07f20da65d0800f15ad0d3e1a78900866f0cdc03b8369193e32f41d581e70f6206b4648876b18bd0eae34f830d197619a41d58cb307d618a41b043ab92822b6a1b4c3690756329a222c00f17550eae1fc899086d3124c1b481e70b9208640d687b10002094427b83ab07ce3bdc62e43ab9dee323a1b4c49306d232844a18ad486d30da434f830c86d3124c354836102320fac1c683691df632d21b4c66906d220e42f985ae866f173482985a10f320cdc1a383ab084a111456a8c9d0722102c3b84445868e0eac212831b0ee2102c2224469874203cc2c343d19392023441883d0889b22a457143b987720c321e8cae3002231421e7c69517450ee61e680b307710f3626b8f99011a00941dc80070006086448084791eaa04641d685830a1a14242a5439187220e4c65043b987ae2402186cadf18990b860cf83eb079d069e114860d0b8905ce28e804701660f5c0d383cd0969047e0588623003611d408f408d811a00947ce412780222b5a046c08d0eb62402046c52f004a02342ad8fbe811b156c0938173055623040468767024e05cc1558ffb090e429400b8ba682e7156c058830c824f02340b9851b024e0b8400387b3080a1fc2170c55b055624ba0b9c55b0ba2188c2d086e7107e0ee2093c173080a049a0b9c55b194e146c3d980410ddd049e046855b194e1d9c4118cc0811b135c3118127000e30f4234851b02e61d543d982e1089a02341e8446989ae320461e83d109ae00943ad8c7e87a3006463e43b98c46009428d85bf1ff6157c3ee8468824f135c7eb84d7024e32140128c7f08f224cc2df8c80824f135c0128c7f0c46189425183d10ba2049c1dc44a389ae31f40128c7f0c46005c5cd82ab07a1111e0d681af0416229208fc0b111e6128c08f43cb856e041219dc3cb088e17f218bc3a506750ace07180ed062e0acc39f470580f61c822a7c6a504c9101e114840706660c9c2a74535804614d2220c4410e0a09940f89022856f0acc15b81ac8ef30aa4457476b84a20f9a3b3c59d0ea9156e276855a8ecb217444084f486b30fac23883588eb300545f8442b830210aa3a9c233050a0ad208fc623023e11423a8c85d056a06ac0d78263114917f624188dd099a0f2a29cc82b1f2606ba292cb37001e2fda280c50107f22adc00a8ae88a030fe426dc01109b513be0088d00894313b415643d1884632021e7c3d120960f3a194c59f0692189a149cbf5001e2cd20adc85102b506262778104830f00445b040799f6a07b402085fd07da3c6423d847d21420b6c250817d030e062429282e30a8601e4280853880f30a4c05a832900f21aea3a7c011168d018e02083ed0d92018a28bc04107da3c6444480c908fa3ec416d851705c91d26649826d192919de5a1800f17fd12ee00a8ac2895b0c8c32e4389871218ca04fc619035e027c2204389895a0e220f6cfb504d613d40d781ed0fc10a2614484ba813f19dc04f4747801e2bd23a0c00f177d1cfe15b81a88e772ae44a08c04857f009415f4295852a0e843cd472f9e3211c424c84a1122e0622391c34d0e451cae3828fb88e4702c438fc01d1df91c5e66980111611097e12f883c8e0b0cfc80184408e0306bc0d684410672400237fc6ad177d1bd627d81148ac307642c445058ac21412374c6e915d9132600884c88717428c08283ff06c105d6832838b023101ee090807b02ea014441e86c88dd32d745a990ab16bd1b961f58361112a1a3a36fc34b0b9e165a308caef0993003c5db430386060d721bcc10b09910afe0208f1906f2107c1f688890c220afc3d746d782f60222365cb630d6f0044696468d8d1a1ac655f801117711ab600a800f15ed1a5600a8c44847b06bc11e81ac86fb0df417f867a8d1b00540078af08d07246436f83608cf7409c81683608ccf0ad4347462f8c5e196600a86588c5f18bc5e0405380a62bda330c01500222af227fc4ff0abd19660078af88c930054317c011158917de4548ac88bc7004469e440388062d521cac3951575175e6508ca51fde329a2e3c077109e3472052c03d04d602940ef45c1998e21b466145a9984200546974599976e0064607458f92de34b22b3cc43203234ca2b1c2511e891586008800f1775156e11583d70773188c0a7822b077216fa25ac499008e147425a82fd02be1cd409c455788ea006a2a9c4f91e5d14d6057816c8a530e843fb45218ba6189a28ac3f508fa0d82288c3d71eaa08ac3a9450f97ce2f5c3d28ba88a1b15fc26f8529121914262e783eb04b91416560801515e5140619180e689ff15fc2b186d682d7115c830407b82d6)) (q (ReplayFast.packedGroup 6 0x179400f80ad02560aba02ac3f9068e015405b80a30f4a08ec11f8b83169e2e4c1c58b12847f21bc282423b96ee2d145b8838b161102de054829714ae2dc2054c29716f1015610c901f003e07ec61981e0809f0fe41a380cb077a02dc02a8219203e1ec4013801f047e2d9455e8b6d16c61314583842515ae3d6c24b8411009e1ee202ac0b7013a0fe41a380cb077a0e1c1c480af0f4a008c11d85e5001a079405488d1062a2af45b68b6316ce10942088669076a30cc02a87bc862b0bcc18a438987f20e241cc838b17062bcc1d2c27910b50e665a38b4f15d61194815438b93261bf424b882915e90e265838b0d061e2c4a1c3c0b7013a163430d83f9070e2daa05bc09d0b1a0fe405b8387804e17d429b839f03ca078c18b82af04620cc40e0867b02690dce6058ff518090d0e0078337985a30ac6178c0117a21bf461441c186620c9419e412b8086088436b40b787f2132204ec3470b9a02741a182d90256026419b80b70de6233a05bc3470256026429983470196173405b83430d3e04ac19988d1013a0fe41de8337084a30cc10d81fb035e06ac12881d9038a0dcc2da8601082a07043f68ede86e73b3476588f91d8d07062da8487034e10ba095c5cd06860b6434f833506660cc4299809d07f20ef413281af035a1a7405681fb038214640958421011e30cc19b43698afe0d3e1d6879a86871d4422390030d0240942f783030623151c1b04307802e33e2130c49b0861026e2ad818b103a1d6c49a90090136121c2da808c845741042e241f18c4602c42ab88f28317156c1cc875b0a2504f600f80251e9a0f544914129804a1d6c717405b9eaa0f54084813d090e016c23c8373004a135c1eb8119016202cc26f812901861e8c3898260827b016c3428479121a0d841a1889301663e0402d868508f20d84486853f0a1a0dcc01284d70252030c23c836107aa243427883b6812f36dc1c98b0880b70f5c04b847906e6009408c805b025308641d6405b88f20464059810900b6160c286410980b604a42ba409789ae268402dc4d7069e016c0468f5507aa025c0ec80a58e8a06aa04bc05b011a029434f847903fa0f2430e8373004a109409e81f1018624d410c83d70232144442e80b1060e1d9446883ad066a18fc2bf84df08d6062c04b81a50d2e08ac20a889911aa042449c422b9d8e3cec76441f180b63d6c046413d814a009409e80c31266205209ec373004a0d1c829821908e5029623c85bf082e08aa02dc69f08f207f41e4861d06e60094188851107ae04641c680a500b6086411083ad0afe10840498585039e076409e8fc51e760e1a09ec3110a220f5c3968f5507aa11e408c838d06e607c402d8219004a18740fe80a5066623441d684df012e13c41e482210afe10840498585039e076409e863f04a21a7c1b483e707123cec1db8db687131a7c4998db886d30da479d83b71dc50da61db8ee0827b00941db86ca80b711e408c8311004a030c02d83a5121e121c77d8814821f04f443c889d021e227a130cdd11ac21c746708877162d016e18884790a2204647aa80250c3a07f4052872d07920dcc02d40a5823207b405283ac83e311e408c8f550e5a0c440fe83c90c3a0dcc012835907120eb402d80a582161a8c31f82610149016e19a8333075a07c42bf81ab0842016a1acc1950ec90d3e1c68f8086870f041a1433b89ae38ba099c57d0a7a04ca0a7c5830afe148c0994131829e04c218bc4cd0fc50b8614b8f988537009406a90191f350a5680c8f98833734140088b3a8263173c1f58129004a04c402282e108c6000400386210cae0d8419d840508520a6c0078b31167a1fc4580404582521264022819b0cfa07cc18b8358826323dc397891c812b14a414a4009869a002c004834b012a148c0aa8130858b009c0cc821906660a1c1624277875e1272092cfcb1eba0492051c277014607841a740a381460ee213bc07701460c34012827705e60adc64f802504ee0bcc051830d0f020adc65483690a5a32721b4c07b06d10ade29b80270b461e0401283490bea0fe43a88515078e0e7c1cb833107e207cc33d82a502fe012400682b701690a96152844a86d3168c012827705e60a8c49742b7830a12e414280e684ef07840f380510a6e0da211dc0a3061a1e0419b41e186c6028c186885d056e168413b81e1066e08ec56d8cbb128232ca11dc2b701460c341c585a104ee0fe442e823b03c3079c0f0828710590e2e051830d056e168413b80771952252464e42b7856e0fe448042b7856e12f449783eb0586264a15bc3cf040f141443789928147081c04680a315c62b4c167824d04ae2b2a0d3c02301da03a40bc82b70716111a051c1a70146081c480808d0c4a0fe437283ab0726003c35a8ba28147081c046862503ce01440518439058206b40d5825103f61134260844506aa319a260c00f173911161f38444889b2b4c56683e715c110e60f38051125d028e0f3859d004624f40514207834e0d8c19b820707f210e410c87b1000213dc1e7844d193232444b48c56889b407c0fd8363066e11341aa8cbe889b1ec437888ff18cd10e631283f90dca08ee1e7823b08722b6a11dc8ff0899081e0d3892f00f6083480f807715aa32744a08ca08147299405187df0b2a08ec1a041a7834e081c03d892e840f18940d3834f084e079c10385f8884f) (q (ReplayFast.packedGroup 6 0x8442d0800b01961e6402280af126a258c49680110add045e4d38045015e207432a4115851613f43e88115090e05840c480e6808b237c0228117086e048c6c5869b0492062c6cb4123808a045c05984d700b6009421b881d126a358435c86910e963c2414b81eb027a023208bc4d7066e0114001811702461b6408b8337008a000c0958db9018636f410c8db70346369c2498943161104ae19b8231126e0d442b74021854a14dc2d1800306fa230c010813502560dd421a42318246045c00180d51b06000c10c8dcb034636c44a08b12824701140918399008a0c2c4188dbe822f011408b82311af635f447f8d84846308c41d585a1000601144b38dbe876709441d7c19503310eae118830b073320c46e4430b91fe0bc658a801119bd08c602281239b16363447f8d96822f0cdc0228003022e362c6c881230432363c0d18b031282362208bc9b7022e02d430f853703c607942fa82a7021a24fc0018219034e0cdc152804504620bc435384d485e311b41be86830dd50a9e29b81e3054e1a8c3e642a78b42187c33286a108cd06d642d82671052121c3944117866e168418581170006086430f82a7036a1d6c6d541b58b4224dc0da8daf0fae119412b882910b60bc431641b5866e000c4a0879d16222c3c49681b510b5045e19b8003043201146d38db91b6e025c6dd81171e7621d442d430b80060864022830b1b4e025c66988ef18ba00541ac8bd08617000c10c833720420c2c66c835180222c3a185d01907be0c2c4a08c5b06b22f3a185cacd06b22aca153c3510756370a096c56d0ad604b2152c5f5073e133415240378a6e07940128003016a00dc112c003043214dc17981e30416145426a82b68417000c10c82f30bea002c065810d04160fd4112420b8bea043400580cb06c21a3c44d820b0b2224fa112c4d508ce0ad4143865e806f168c0ce803702560fd43334117808a1bdc6874109833a016c05a40458212089446f8045022e0a9c1c4830b1b9a373c6e1839907160a045eb80150add0e6646f80c907310c2e1c482a7044a0c2c1d780030432237c6d580c9161a003c5ea43af91be068c6d9838b09662f3a1d5cda91b82068e2fa81a30a6d0ce619f8339041e4092185c8df07120d8c1c5811706162f6452b8bd28617012c3c442a7822e089446f80451b2e36446ca81230d66363400182191b1e295c6c485f50df23e8a112c2a711be001c02285d104ba0f54112838905ee0c2c6d68dab0d322f3a185c8df008a0a9c2e8822506160e665eb800f161d0c2e46f80070ba209741ea82250ab60c2c5e986991b810c2e46f80070ba209741ea8225022e0e641858dca873309b43ae820107262aca1c4c4d7136d0a9e46f84d700060864250411791be011408b810991be02cc084855b086e0a9c0f5881d0d223c2435c42a78a921b5208bc4d711be002c08b85d120a6128208bc4d711be045c2d0841f1aea36146c084b31791045e26b88df022e0a9c1d583af071235d41cc8bca875f135c46f8d8507322f6a1d5c4d711be36045eb839984460e2a1c4c4d711be0e24111838b17aa2acc3028bcf00060e4c2d988751f3d0e2e00183ed12450e2646f8bc91afe22241c68388854f135c46f8003100208646bc8d7d1aea36145e482cf1e320fb422b906110d218e42438f090c66066a08bc4d7022e0a9c6c284b31b010a9e1c581168447000c00385f5098e1dd4153841906c2097416d8591044620ba1c5c00312ce003c58a4045826e156c0038137008a13da1c4cf4510be3cea1c3cd8d004a36221b8ca571a0d0d0e7fa81ef071a17d46b3433787f21e22175c70f03ad09be1b88d3484bf0804267416f802a2f720a1c8b31a9504060fd870e80fb12543e8406189ae0fca018c18d09de0fe40c6860f0692123401f873d09e2009430280111a120354683867f096e1354080838d07ee055479d875d026a018401883b300fa2192027c0250692050c597818d11fe24dc59b8b3f162e013c59c80d5167a167c33f891507be40642788817156e19347cc82bd091a0bac1378ae9096e066c0b788bf105204d403084871191050e1a482730286123412f8b1700723e620a1cab707b60cdc2cd8b3707be2ce40a183b6866f0cdc59c8a81028713e427d8b3f02862c5a19bc87f0e210c5e4c989b507ce1e22183c73316050b9e20a8fce85730d8c16388ef191508fe6048e7d057239aa11dc4d7047e08ea164ce3304e638b213fcd9d1d6a3acc1308eb0847f08fc0ce872084fb078c802423f841a014477c90250d3e099419882ae847706741f94143833a050c00a83068287067402bc80317dd008601080250692050c4ba805683fb0b9c0fe81131a4d07f604386fd199d078600f81ad04520ccc13241a78c3e1684143900e833b04cc02781fd08e2147c311805b004a173413e869d0e6a17bc1d6835c809f013c099c4d70a0100de16b8036813b19843084055815e069a027c34701960fe404e861b0476013c10c901f03ce1ec43b78001041606b40ce805506c217b4164405586ae22f40998302809f0fe404e804f077a0d1c065861b00aa08fc0118343009e08ec14b81e0847f013c1a380cb07f20ef411d81e1013a186c2c680550bca07940f18231047e0f541fa82af0662070433d8135062e09fc1ff881f001e21ac19b423f809e0d8c491423b813a16341fc801f1066) (ReplayFast.packedGroup 6 0x324061893709ae017c02280af02c5021626b805f04e6011405882c9015e20746e94079810a135c139805f008a02bc0588007018203746e98ce1026e376c0728de101ce3c641f685eb1bba11f408782e503da0a2403c410f87da0972073c2cf00be011405784d720222f72072c05f008a02bc26b80dd04e6374c670800709ce05ba06ec81d0183135c02f8045015e02c41648dd1026e38dc0608e3b20c2115c78c825f17d9030626b805f008a02c41648cf7000e139c00a8bec810b017c26b80850186017c02280af09ae374405889370591021604284d700be030c02280af04e603043ad8dd28183135c139805f059a13ec49b8cf9018210f2042c4d701ba017c13980851c9624dc71e40dd80be021426b8cfb0eb209cc26b8e3d000e139c78c816b1ca5021602f8045015e135c6ea405f808a045c08a805f010a037405885a901ca01140588117026e0454042805f01ba07ac49b858e81cb011408b811500be021427580dd816202bc1fc838b1c123b4449b8ec8810b017c08b80450b4614dc0f2810f010a0f7406e88a4810b02c4001821905e614dc0f181d90bea0e3405780850256044409b82b701ce08a4157845904ce062406d80e50a562c9c49b8b76831302bc0078481049e04fe1b98c0881cf168c29b81e50bea0e5c1cf8003050a07040738487097207cc1fa88d2825714dc0f181e50bea0e5c1cf80030b46001c1854111815e04ac37f8011164a044444782f7172104ae639881d192904465ba82cb1649043e08780450162000c10c85a3022208b474141118222043c02280af010a02c40958ef11d0e0f943f3412b808a02c408881170a6e07642fa838d00be3fd47768d4907f21922088c0450162000c10c82f3022e017c08882b70bd1044629b81e50b4604aa087c0450162045c29b81d90bea0e5c1c680af010a017c00182190d7e386470a8ff50d720bcc1fc851504260ada02fc1170006086402f810f0222068c35f4111821e000c2d1822d022104ae1ee807f80fe2292088c117021e017c001821903461b82087c05f022a1d2c40e897081ff08d40f540e596f20b2c59440db85022c8a02fc5d5022a045c0228003043202bc003812b00be0df419c80db06620cd410781ab01fe03942d182a507e207040d18c71174e080408740ff844210aa06dc04500be04ac08a811700060864057800701fe036c07281891cea16dc6988c23059a04fc088837710ad062602280af022a04ac02f811701fe036c003827b17c637941ef84b3040224d40c4884c84f7017c11ac81d136903965d08c6f0ce2323206dc003043202bc003845904ce036c07281a318e23c4464940ff8baa017c19c8091043e077c06ec30106fd02461148235012101fe131837e80bf04ac08a8117008a000c10c82d104f61d940cc837901ba017c19b828b00fe12a432f407f81620d3a02fc1990006001c2d185f50a6e0e041cf88a505fe019402f83f700fe229a06ec04503321d9408b800700d60cdc2d1853708b222940d280dd05fe03fc03283f705ad0cde08a8117000608641c58337126e3b347638e711a5a021c7654337822a01140018219015e1f5c7038de506a6021c705427b8006001c199828507ba08840c085a3083e024c210855904f615fc08280e685a3000c10c80af05a203240d18c71059632d2168c0af071631bc49b8caa825704ac0348117008a000c00382d10b4617d429b839f03ca078c1cb830b88da0a140e080e7097207cc3dd884a85a304ac08a8117008a02bc1c582d116c624dc58e42d1a032045435b412b822a045c02282d103b204ac1c685f5099225f455e42d1815e06ac29b81fb09922c742b98b4282570454001821902563cec4b5412b808a000c10c80af1e7613842d181170006086409582f70502003c1658c2a85030b2c5b9412b80060864095800f111e1e12095c88f186d048e5a5800f180d045608a811706c604ac1c581ea822b01140588117025604dc1b1838b02460ce418582d10a0a0a0408a89928617045c1b1812b071626d212ec35d11f60d82124ce2704da3882091c11706c604ac1c581eb008a02c408b812b026e048c1b1838b11522d441668b9120222b22095c123008a02bc095895f106201140578123016204ac49a81170db6245434d412b8256011405882490e9e1b52124c12b022e092449b8b448493011405880af024604ac36d811700222454687412b808a045c0918831016204ac1b28d4c825724dc3e441238256045c0038045024602bc49a84e703d7011405781eb0f3a005455a41eb8022003c318412b903a04aa091c12b008a02c409180af03d62074590423180060fe406a8b7e83d7250402280b10006086481486d0824701140018219015e1b8c091888b0ab9048e09186e302560114057800312821e742858087164a1a7c593412382461b8c0228003043202bc4398941165104ae08b8045016202bc09581eb163224dc5a341eb82562d140958117008a02c40018219000e04dc2738b49169607ac1008ab883d7045c00381898ba209741ea826c8257048c09581890022045c52b8d188313045c02280b1000e1b5473c84e7002a19ca095c003043225044d54123808a02c400182190b421e6409581231d0639e44a08b468247048c09585a10f3206243718b44831316843cc812b0b0213ec48a811682572074091c04500d6))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc09b83f90076163c47f8018815f135c05780bf033504460d781ad03f61582057c019086e0114063803b09ae09cc71e80b500420b3c47f80c3026e394480887c717e202bc7cc40ff80423e1402240bf89ae00ec00c8021036e33ea059cec90716309203cc23b0169017e42783fa807701e402f80b3007501e60598019008a1254038827300f202fc0888eb90c16348a05fc01904e62d7421d846515d901e60108019008a1ff424a843f0aaa10ec298853b09a210b43128273022e03fc4a189c1138a2d7c237827900f202fc06b41178032011429d8117072603fa08bc019008a1ff424a843f0aaa10ec298853b09a210b431282731382271423780150b6a045655d835915a904460228019092a250a07fc019086e01c43d48071003209cc3d6407d803210dc2bc804480bf006413980b300be011424a8007087e01f43fe84f109f6392420287b30185017e00c805f01fe030c0228019092a01c40108273000e294452a8e4119f2413c3fe82f908b6117c20484130b9e1cdc2bd843f0a06390c3938f451f3e12cc1f1825504a609c41ad880681ff0114378801880e3000c038818d09ae03fc40a8019008a135c07f81110de2030a088c4d701fe261c03880190326011206cc8e9003101c607f84d7003209cc0ee403b8042011413a81bb037208440228019092a008413a82730006001c1b687fd01b2035c202816100e200ec0498ad4821f00648158044804300840878b4900220084689810f808a006407f8003134e0634399833a81ff000c10c40218042269a059c0450e660062010c01900be008204dc53703c6006421b8045018e039c105402189ae026c0108e2f018603244d440218136006421b8045018e000c05985a30a6e0a940f2810f016a04443c580c9044603fc1be8021026a04b40e081908223001c16e878a821f001c0d18d1505ba343a059c09b1ce20e2c33b409b813602cc5a1801101363434059c019008a031c47f89370166004468d81a31a2a022c0ce81091a320c3c6f740b396a22c640ce81a31695026e26b89b080bf1ccc022401989ae044440e811500be044405980190022026c2f58b26813702cc02d8654810b000c2d3401980be043c04281150166257405980110032026c58d4115822a017c059810f010a045c6798ae700060864361811102561fcc0078baf0f8e3d141d98c3a822f0214001805f021e086408a86c302220114059849b04c2429408b8854825702cc2d0875515ce250449a411780b6339208ac81d022102160888085103a1b12042c11100be004408a82cd00322cbc02d8084822b02cc58b411180be26d44d38f7500b60fe429c410f804a1f94087802501662074673410f903a02cc01280111639017e02f810f09ae1e4a087c05f09ae33fa03cc3e70089017e3848079000608640d8810f1d063b3c02f881d0d85043e08780791a5e01e41c2410f821e004428281110e1201e41c586b51a71043e38481b1021d044638481b10726043e5a3805f15e501e638480791f8d02c6233865a80f3000c05885370432039c0f18045018e01e41058d450346351a07fc53703c608f41af877281cf168c02280c70016189c05a80e7054e174c077c5a3044502c60a180b10e1103062d18003043215c414683bb0b9e0bcc2f840b1816201140638003016a039c2fa838d0a6e076410c80c10022351479d8d4681cf17d41cf82a50a2a1d440f983f906620fc433d817e8183011429b85a31f8e09e40f1800b04963e7c1288b85035e0bdc30d86a316e208c449040b18a6e07642fa838d000608640588e831d0e3fd474240b1816214dc0ec80c10006086446b40b18a6e076406080b1103a004442a40b18a6e07642fa838d1fea02c46a540c1800608640228b4716fa2e0c30b8b80816301144598011168e0e945c04079808a031c26b82250006086402f801116ca2df40d18b7e80bf002c00187930162030402f85a101de06bc073821103ae099c143824300f2111c29040ef8b42030400186fb03ae0844073c011132e2e1206ec1a503aa07240e9405f808a031c1b184c50f2602c406080dd035606b40fd847f00be0d54779405f80be011206ec045018e0d8c26287b701ce017e24d80dd008a126c07787b510e21acc02f40e78006086421940dd9dee2dc2060c045018e141407f80dd0f6e03042d088b7038a22cc24d883b01de043a060c50501821d941b18111050e039a088c0030182217428287650382002c30d859701fe011406380b505b222cc1258251035e1a4c09a814706ba01be1c6806e821f08c45b840dd8a0a03043b28003035a03740ea832303a5037612880450b42037207fc0450a0a03043b2826704f2000c10c836301fe168421940ff9166039e00181d70c360864072c4ad02160eb431b81188183141402280c7016a06740018219018203942d0861f034e06641bc80e710b6099c32e40e79dce3b744a08b8081cb000c10c804501ca0cc413281ad03b2039c13c849b10b621dc5c040e79dd22e0c48184a281cb01140cc825101bb00441258279170503060018045066607940cc825120d20aa42d081cf0422092c13c8eef125a3b7a058c79306c60e2c28240af9e3205f416d407990b601e2042cf09033501e65c0800f1861017e0018e5b04323baa022c4d7008a02c403c805f166a0044369407989ae01e4042805f01fe) (ReplayFast.packedGroup 6 0x2e00584d7000e266a01bc03b0006131c3ba84190f7d002e26b800700be008400c80450dfa066c13c849704e603fc32880bf049610ec30d825108ae06bc21f80f10d0e0d8472440078076168c0428003008a031c03c8037086a0cc4005807d000e0b740649001013606ba005c0790016141c02280c7003210dc03e803b0006168c03c8037086a0cc422c831d064a0a9405a81350cf6099c010810f08ae0d8402e87a68017011400c80210112031401d807d0bea0e7c0018045018e168c03c8037086a0cc422c831d064a0a9400c8437016a04d433d815503e6154404480af00be008437e83f904ce355c7a98003008a031c01d85a300f200dc21a8331003202140f28071024a002c0588457205502be02f80450032125c01d807d0bea0e3400180c70b4601e401b843506121164133808503b2008448a8a0d01fe092c2d984f30d7a19ac33682e90c12181c068871a811300ec2d18019086e000c03e8045018e01e401b84350662116418e8325054a02d409a867b07f2017c044801103463562044c03b00fa01e402f81a3171d01f6010807100f200ec057803708b2099c00585a3010a07940928003008a031c21a833104ee160c82f8325000e0224461807d1ea602c677c876d03661aba04dc45904ce026a057c03b006e116413380211ea600ec01b8045018e168c001807900e209dc2138583086a0cc403e85e70d5e3be4390407d80f2006402f802104e6011406381fc806f00dc01d8071003201f42d18707010a08440f2802104e6109c2ca82650bce07e41678946806f006421b803b00e201f402280c70b46000c03c82770ec2072c2c180b5006e1c1c06e841b07fa034c390409b84a2092c010407d8e0e0114128802107ce00ec02f81a3006e01e44c04037808a031c01d8071003210dc01b85a3000601e413b85830e0e02d411d8719003210dc02280c7016a00ec03880370b46000c03c82770ec20dd42c180850e0e08dc06e82630182229409a822102be0484213403780fa00ec2d18085008a031c1fc88c3006d01f62ca803b0e0e168c04281e500e20bcc15b826480f300ec03e807908b101f603e803b0b4602140f187cd04c602c203cc03b0b46021402f81bd093e02bc03e861900f200ec2d1801904e6002c69280cb0892026a058c1af0076168c04281e3060a1f32057c07d0076168c04281e300be02bc13187cd093e004403e861900f2006401d85a304e6002c5ad80cb08922d844138b54815f017c00c81af03f6091c03c82731866004456a811716b501f603c801904e601f4089803b015e22ac03c807d0032008412b82731e8a061a057c07900760064057861f00fa168c0428021000606d400c8273022502be03e8079003200ec2d18273015e02c406c8eaa81633cbc00c40af8042006413980af1d5617ac75740af803209cc27c81868137347c4138d2a80fb01f403c80190076168c02f802104e6003c5da88311a56022c30f8d25058a094442c407d80f200641398aec80f300ec02f809b015e01e40d18af680f300ec02f81a3003210dc01d80e700f2026c057807d0c3e168c0428021000606d45c640af803210dc01d85a3010a079403880e700f2026c03e81a70bea043430f80b103c624fc02280c7016a055c05780db00221d0203ec07d0166178c06dc03b0346017a059c03b00be068c00c88ff0022356a03ec0190076017c03e81a311fe2e4203ec03b00be068c5ba407981de00ea02fc071003209cc02f807d01662d645b98079171102ce03e805f007601c400c827301663aec77080c9001e30d2059c071003209cc3d6807d00e2085c03cc03b01de01e203ec3b100f200ec2d1808503ca017c038801904e610dc03e8b591712036c2fa88ff01ce2e2c08681a715ea187c45280b102ae12ec03c80af8076168c04281e5000e09ac1fb806480fb017c038807d0022354a03ec01900e209cc3d6803b003201e4007807d0b4602140f181e500e210dc00385f511fe039c08680111aaa187c0d380b1127e09ac1fb815900c901f6038884080f3135c038897a80bf135c038897b00be01c403c807d12f2017c03c807d00e2085c01d80450032125c038827305ee179c75c88291a4501f601d8071003209cc5ac8b8b05ee2dca03cc03b00be01c400c8003076201e45c580db0a1608ec5c3407980be00440228071003210dc06380031aaa142c03c8d4e80bf00843b48044807700ec02f80711f1d017e05780210032011403e86fd00be00ec21b80b302123b5c09b823b1d9624dc7054109816602bc022802100fa09e4320805f09ae00ec03880c70c360424728885d11a2043c22b8f530c7d02fe0228019092e008421d845703d102ce010804500fa09e402f824b04a2044203ec07d015f00ec057836e80fb017c01d80b3017e01f4095812d9a6600445b4412b89ae00ec00580cb0476375205fc03b003210dc76c813704763b3449b8e0c816700ec137802100be0444128824b04ce181430f80b309ae00ec40a40b38b4202143bd865c80bf00ec00c802104e610dc02f40af8076006413980af016602fc74f801904e600ec21b8021008a05347a287c71d4209441ce8117832a111a05fc03b003209cc0598437015e0084022814d1d423d143e384b304a20e741d78c0e816702bc05f80b30042158c08840b3803200ec47f80b30076003c5b440bf8032)) (q (ReplayFast.packedGroup 6 0x1d4c03381cf01020212037c34d000600a40f281e300de0b8c03d805b003618542c8831301d501ee23a8471030607ca037c1e303ca007431183a7003642840e2868103020212029c02909ae0d34095805310621e940ce88f706f6072a029c02d00a600942d284d7074e015e41889a080a7135c014893d044e13c412c8f03018500b60148053032e07c401684d71342015c3e38f9880db105410d81da80af00b426b89a100520d3412c87a50186015c0368b1680af135c014834d0256136a029c061005b1ec4014c02900a600bc01681e7203e0864811820504861d8c41681e0805b00a40178053005a015c02d803280af01dc3e7402d805a00a41a6812d00a6038c037805b00ee015a037c02d005e0d34014812d00a6038c03b803300af240401ac4151f9e16f45ad40338c421684092801b08e2129a016c0ab00520d34096805301c6028c1fc802f0b4218847b28077006600b403d80351d5e103410d8072806b014c2b18ef880671f1c5b0402f80ee04b4029804b015600bc24d827903920db406b8033054202f426c86c10dba03f2017c02900ee0d34096805301c600bc5af8ae1026202a2017c029069a04b402980e30022015c1c68393006600bc01a8d5303ce029c43080f90eed015e0148077069a04b402980e31a5204c46a08f63189d014e096806f00a605ac05589930c5e09e4130805710b62ef208ec84500af00543a34053823a00a4096872100b6015c310801b00de1684092847100a61a3406c83ef06ba0e340ab8015001e1ab42598afc82af055c4778aae82af004445487c71731014e02988310bed014e00a800f00a50476390855b0d1a1d6c096406f80ae00a40ee872080af00a41a6806f0b42059402b82c10372191202bc029025a01bc1a685a10c42055c0b2805703d2005408e8af083d320c4564415782d6003c0088bc1025a00a403780570b42003c0088bbd069a05943108625024a00941a68943090e022405784d30006028c050815680df00a4055806f132603ce0f3876b035901be096899303d201bc39080f306ba0f547a686b080df02ac037812c83d307a40078017015604b45ac826102d62d720f4c00f002a02ac096805b0cb2098457a41c987ce02aa096c025013a04b4014834d01c6074c098c04102e60fb424c82e4825b04c4014834d01c60f440e481d307f204b204dc4df0135077e012901910623b6a0eec05b058204f2096c025203204b20e9c0250b8d072601286ca8383087c11081de827b053c80f4131804a027202bc6210b421b7a014c4d7005202ac09e80570b9e07040988017132907061d881c1033a26847cc86cf039107061678f8517f20a7c0e94057805204f40e0805702e6072c25981d3903a2f720e5c81d1bb5015e0e082cf00ae005c8088e4283830ec40ce89a11f32156c36781c1002e07263928bdc83831c946e94029827a009401880290e5e0fca09ec13d037700940d9c4d7102904f626b80c3027a02ac08e8e4d0c422cf209ec00b0eb6004400984d719f102ae055813d0e2d03d60088cd2815701dc05581bb004a00a40188788815702ac07a855b05e103d66d280f50cc502ae46f82cf036606ec0b9885703c61e2402083ed0b7202ac2a141bb81b206ec26b8b011aee003c3978bc88377135c80341b38712009409e8da703662f3c07a80d91b661f1c62d41b3804a003c583419d818603fc4d040e3803e038a09ec077036604f426b8b011aee20c440e89a11ac200440ce413d827a237a0dcc1e7114504f60d9813d036b0a5c1e841b3804a3f4a0d3c161019d067636780c305c225b46654193804a0cea0c8c5db1cd106260128c8c830f1ba45ab417f84a209344da417d86be0a620b7c207013905b662d8c5f14ae31920b5c05b0e4105a6186816302d232f46238c91197632fc334825710b6191c325416982d211942a985c104ae32620b4cc51189623fc4a4852d0c060f6464d4163996e32d46478c45010e32ca0afc347001905766c58b451cf639fc3da8e7082b32dcc24f8b7482af003c60f8ba305ce30aa0a7c05d03ce16747f2834080bb3f9402e4099892a1ce2001c00301310536001814e8287000c3bc413b8006123209cc003056504de00184068257000c38f4125800613fa090c0030745047600184228143000c050411b8006107208bc00304d1044e001829c8223000c407410f800612fa086c0030235042600187f481ff000c3c740f580060aaa078c003064103be0018576819f000c06740ed8006057200dc003003503a600188b481cf000c0b640e380063bf206ec0031079036e001848e81b3000c10140d180060b7a064c00306cd03060018ffa817f000c41040b580060472059c00301d102be00184508137000c227408980061152042c00301c501f600180ec801b000c0064079800604ea038c0030271017e359868880bb07942ce822a809f05a4660404597e20f84728403b801e2cda01bc98909f60a4a018c0030d75008619981a68033009c07a400b89ae030a003c4770007001c26b83f3003210dc02280c7016a135c003800b0186008447f803b0006013c02e805f006e340c80c83df122a205c7cc8bb1057a00c201bc03b0032135c00380210006002c0618011009d002e02e803b0016001c03880c9067200dc220405d89ae001c00c8437026e030c1fc803b0016167c17688ff1319) (ReplayFast.packedGroup 6 0x26e1a385cf0c4e1b9204ac5370bea0e5c0f285a301e201fa049c53703ca078c01385a307e205f43ca83448123068400b80950b0d023e5e485b91ea23c62009c013013902260288ef903ca218a009c5c700261b2c0d9811107f2159c0088b6920322b5a009c0891686004400940898026135c3f480d90026049c2e380130022027427687c716dd004e68684d715de004c06c8cfa8027003c5db8c430026347427687c71a6d00be071802e8087135c5968b4301122d14046808f003e2d3c2588b190086057c2ec8b40811f135c596801f04322d22046c017168d022626b80d9165901ee30f8347019601ec072802080f71654452822901220cfc27a4075999e0064694405f869621f200ec017007e01c40aa81530606051c00e81ae80b70ca41d0867506ba08bc2f085c280ab079c1cd882d05060a1c45082630482407a029c2bd005b08ec0904029800e3e62012c13b0e41007681282648037007c3ef40178036135c00b8029005a007459681dd137d006e00984d70036005c014802d004a38b43ef901f003e01160fd8c331915009600b801d03ba0092019c4d7130d006e26b801b002e00a40168b2d004b00a400b802d09ae26ba00dc017003a0094019801b0c420b0402988610e62011427280ae80a7188407d8679019101161d488608067005c014802d00b6269a014c0330376005c3ef901f003e008c0fd802918660622019c01703760094022893d00520b0401940458376005c00e801b00b6074a00dc1e70b3a053c13e81a90552006a01ec08f012600f4461401b8c260d0200bc01d004a006c022801709ae394200bc01d003600940228e77002e00a41a6881d1c1205cc0018ec91962047c0ef4045804a006c00b834d008a064c01484d7103a37540b987a5052a030a022c0250036005c80d8e75005224f4769805f023e3b5200bc01b004a005c019ce61004a0b5200bc01b003a0094022834d0066038c00b80551d3d005e00d8045069a00cc0718053004a3a7400b8c2280a700941a680e30b321814012820107be12cc2ee83e11d4603fc74c4045806600a400d801d004a135c7278e511c7a18143918bf1008a08042ee4033803600cc04684d700520074012821b0916014c7288dd520321b3c0614053811a0074012834d0046014c74f8e090276015600b8c2480a7086c012834d2032059c0298c1f027624d2029c0250d9e172c0684033803600cc01287c71f7d00ce012878d1d45006e00e807700aa006c3108623017a014c02a801b0b1a188c03d80290046057c2f281e512ce01d408c836100660e341ea836b1e9a105465c40758052188c30e8443214201d43a1830d18a2099c42d407b80aa006c3118621036a01ec4da4033804a04641b083c301360eb200dc01b0176015400d808d082a01dc05085b5090e0dac06084028037014c02a8077003624f4014808900b600cc4da4089927a00a400e8c8b1cd205dc733401b80a6015403b801d069a006c02d80a719160f346518ca9005212cc011813b173d006e02a8077019e006c2058f031e9a13c41ea808904720d72067c01d017b029c64584b500be32a2053c21b082a03da00dc05300aa007400d847100f60ce44da810513260474014802302be01d4053830d090e19a44a1864b15c501ee0298055069a01ec01183bf006224d440e8c8f111e3a0203dc13100f5029e0678089025e1d0a03ac21b082a16d403a8487034d015602980a702220d3405e80d90006035c02a80291369015602980a7035e09440d581d900b60d3405e8003018e24f402a881d1e8a38a471588f91c41015602980a7035e09440d581d90222016c1a680bd003a036400181b101d203ac1008e8b00aa23e474840eb8e763002074c01d01d1035e02d801d03f60bf40d681d901ae03a60fb82d3090216241bd8e7a81af00740fb82cd059e1d5c2c48e20817b029c05dc623003611d40c583d3005102ae80886528153194c60b40a780a60d34071872080cf003c60b405389ae0fcc00e806700a6135c05386251c6e04a4061872f094a1cac380406780a6135c03b8f99082a086c00e85ff06d630cc1c68e37071e080430280c31c8222245fb405389ae01dc00e8029018e014c7cc85b50e9a086c20a87c7090e0b3403a8601134240240b88dd31bb6019c6ec40a789ae066c02d83f280cf105447785b50c0a17ec1c6864306ba16c41ea81d90ebe09b202fc2cf00bd015e40e893480ab00747498e37127a3642017c0d913450076017805500ae01dc014801d069a1c8477c83bf04a216ac126405780aa135c00e805680ab269c017c02f07f226d2017c01d00b604cc1fc802900461ec40af86e500ce01240178055010a03a40bc8447200608a40e781e50d01021627183ca805f099c1428f53088d007600e8133003a0d340658085005e062a042c11f003901ee012802f02b9007603b869f0b9a188c030864f069a032c012801d005e361c7368e611cce1ed45a0406f9bfe39b476183e51a51007603080230b9a188c327834d019608ec012800d00de03fc01e801d03b201ec0428dff103a39b2042c025010a08fc73382c71fe9021640e88da80df01bc1068ef9204a153a03dcdf5103a3982037c025069a0184011800d0476012406080bb095e10a200ec01d0356408c0d68753039e0704040814280cf00a400e805b02be01bc0d581ad2046))) (q (q (ReplayFast.packedGroup 6 0xd1c028813b004a20740088ace80a300b402885a3004e14dc0de803903ca078c1338061050e0026004837e80c3028c02ec4350662014e10787a680a300b40138219014600e429b81d90bea0e34133830d10b601446248f3b0dfd014601383470276009201cc9c900a600b401a80390a6e07642fa838d004e086402e800f00a2301a02ec053005a027401a8039009214dc2fa815103b20e34013821904760c5415b82b5050e003c09f4053805a027401a8039009214dc2fa815103b20e340138219157225f45a5823b062a0adc15a828700a500e600b8027068e04ec02c8b45168e00e458c40598b02005c20880111a222024671405396922d347fa8b4e806b14dc0ec85f5071a009c10c809d0b4601040a882a3006a30cc091820100a33cec60240358b4614dc2fa81510546009c10c8c950346324a018c01719221ccc62b402f802e39f473d8e790fd639fa016c017005a004c0178023051626d44e48031016e0a5c2c0402f805a004c00b802f002234443998ccc805f0c1c046402d802600b40178035052e005c3b2828700a200440298219006234ec6a081ef1a71014e13381c31fb901463b2828504ce0a5c7ee8017038600c45b880458e662c2201ac02d005e1d94142828704ce005c009816d0e6632f456d832f188d00be1338fdd005e004c00b835d071a1414161853b13260a2c3c4402f8df6164c0d7402d84ce3d4c13381ad035e0a640f381c302be093c16682cf1246051c02c802f02320e5c1d685830afe137c016402f802e070c0af8059028e079448c88dd0a8a428426e802d805a1d4c0878047080100b60e1815f00b20f540fd81e703ca078c1a38847005a083c200833101ce0f141489053049100b600b83eb009208ec0774025804e168c61f822d1875006619880f1010a044a002c077005e0184002802d0032349401a8ccf004a1bc400940258692009c165802519c900d600b80c7004600d400980750a5a03546954035802e008c01a8d2901aa13a4695403580d60844496401980c2001401a8011004600b402880130a5a00640224051805a01440358211125a2d6a028c023005a1f2c5af84e916c100d60088061000a00b401a8027003e004c582809915a900d60308005006a01440168b5b00a62d644148b5d20320f7c08a405380aa20a45ae4051805a2c1424a801306920b2c58d813b002a2aea01ac061000a00b401a88c7002614b4022c7cb16c100d60308005005a1f2c01a8e6f1d8a03146d2403580c20014386802c805f005c384402d80a200bc022866f00ba00b402980171d620d2c01880e3004e008c0388ca0805b005c02e834b005a00c407180270046004c01a831b193e14ec62c402d805a019c167806f0026168c032406f802e0d8c055806e805b179c00b8013005a01be6098c1b072a3ef2016c00f16b608048088573057a00b458d4067983a3b041008c3301b232a202ec5a10f320174013803111ca0196013896680bb004c2d08799069601740298ebd01c61f1c650405d806a01745ad8ca301c6019a02ec5a10c32181402e89430726121c376405d95aa2d8407184b3157501460228e671cc62d04028801301b20ae2028c02700622692017c02f008a398c7348e6b00a2361c733805d004e00c43028bfd0402064202ec0171cca004c230904e80a3005c7338e65004600c45fe8167042201ac73689450026124c4a18b40805f0114017805d004600c40548017004600c429a806502ce19c41088df700d60142032cc1917c20f945da40539d6e3054259867120223af40298df880bb00bc01180451d4e3aac754860500ba168c00c822d1d5a24d44a2873d0422059c608405d802e3a9c752801316aa100c2518fbd03b20e6c756402f802e0114017805d1d4a3a9c7568eab0dfa366a02ec045005e01740378721002e0d2c0718041013a004c0c3827f1f7a01c41c8405d802e0d2c023872101c60274009818704fe231c038839106d900be043805d0b42011426b808906960194023802f013a004c40b82cf1d7a00d46544065808a2074032408780ba168402280890ba2021c00b85a1008a01941168001004e004c17c87088113005c7528ea71a3e3aac754846504ae413c42c8012810f0bec06c80e70b76009c21440659bf224d46fd860501b231b410d814b02ce004c5f08027006101766d0801700ca3672022c01703ce011402e813d073636746c38da100cb06dc667405d80ca0174381868a80cb01143d88d8680bb06e44c1404580ba398c80f80d900890176079859d00ba06e45aa8b5f0f322d8202ec06503ce06b481180110372017419982651a3e1c0c695405da03e079c811805d01bd01960f381ad04a2408c80f814902821d8a002c00500c901c600988c70b690196382868a800b01840328017000a37dc40e8e6480cb0184032831f203d0196030800500ca0b2c32a406580ca00144d38013103a37e46ff849312862c6a032c005134e0194009865509f60b3421f86c70dea121c46f816102110196002808b0a5a0b2c700405199ca37e46ff80871bf900160028720801321743f0400584760ec4032876500a2028c001817b0656001405a85650011014601f809d00a20834034808907aa01c204ec349004e0032044c86b002501c636480d280cb005c1069025007e3be411d808904ca000c17a82ff00e201943d5828d0659) (ReplayFast.packedGroup 6 0xcf422c81c10c7a003400f901f05e60adc1b0840102760e3410881ab03b200540fc82cd0022267200fc0190012000404e81af04c6217422c81c10422168c02f8047006a07e40108886802b006400081af04c621740048459038201644e4400f80320024000901f035e098c42e845903820bcc15b83b502b100361b084cd10960fa42a681350091000600080130012040422c40018e8a0004007800d0b4207ec00f80151595007e00b8363068e000c021801f0ae62c8200fc36300860d1c00180d900ae005c1a38003003e006447f893716562ca406a869f1649000600b800f00020d1c3a28ac1155e03640018051157d003e00b800d0b420004282800f0022264c3fd886f173203645dc400d8012000400681fb05d6008c3c4400d8e66005c282800183f60064004834702220fe40068251034a14dc000838d06ba046444480ed0c762184012870f03a1009600b8019004621741c6811921420d741ea80130012168445b81cd004a025c6198c5f006321bc6324025884a004c012821b082a254440c80cd12c100963a483e7009d00060fd8c330062009400681a50a6e044400c885d002609ac0fd8009007e07540e8800104220a3c193853b002e044400c801307f200246318c570ae624b46298c5d00f20fb478c847b214e0b0c31a866518c900fe2d08fbd0a763192018c00d034a08140888009068e008c1df8137039d009600681a504a204440fd8c33002e006429b80091922317c1f38cbd0b4201540e8807b1e8a32fa006c017022207ec0128031186611741ae838d068e0034011809d002630cc088853b0d5500c60fd803f006101160088c4b19de1c9468a403f80121c3c22c4031803200fc020802506ba0e3442e81ad005e04440fd80131866006c018853b1f7a004461c811b189d00c600b8452804b00941a383d506ae0fb407685f50046004c01881111e9a14ba018c013114200c4435804500a60e4c10b40538a7603d2018c01310d600b600b8382804b006445081ad04120d1c1b08119109603b401381c7075a042c0584021859e0b340088cf48037005c56d8ad9126e2b3a00cc017004a02740098347001a008c00c801b0222218c0d681af0332079c0fd802d09da00840fa821b061a05b40b18e4d0de232f2016c01700320444012809d0036218c0d681e7005a06bc0fd8347001a008c02e8031020e0c0c1f68147029a07ca018c0170026149c2dc805303ee0a5c018405d802e006400d8347004a00342558009013a008c016825b0cbd009601280190222002400081d7003608440fa81fb035e16541324031863200c2029c05702b900be1cb90a10231009600b801900120d1c2d1859d0b4200b40ba802f035a06bc0e380ed02760d741cb80b3004900be00c801b0222218c00c801b0e16005c00c803f000216842d181110b3a00b40ba8009031e01f4012402d802e0da2012c0170b42168c0098019083e009403680b6804b005c2d085a30026006420f859d07f20444018816902da207439986cc8037005c1fc811100120ccc0f29025033207ec00d876303a20aec2c5858d083e07d40fb82bd0a82086c0b4401b8202409200cc009068e006400f80d90006006c012802d002617e422c8221005e0abc240817f088d00be00b85f5071a00242fc81d90b4600bc00881591582014649b8ab4805f014c5d94025804a00b4009402580320d1c001801f0b46003c00a84848033005c0048019005a004c22c82110562168c01285050c5e26d408e86fd00a2264c00a81f9059e00bc56440518562116401385a312ce2bec0178afc804b003c00b802d0026004400482b108b2009c2d18bbb17662ef45e08967004a22a44c9802f8042103a016c0170072006600b80090f12141401187b102be04743178025132616841cd806b0032084445281f503f604e40408594804b295c187801280130d1c01280e3005a168401780090006007c1338051002220740078bae80a708b44ce4051903a121442d8b26807b005c01c8788805f0d1c01280e313690026012802d032a22ec1198008805b0d1c01280e3005e00b404a803d04ce3f74017802d050a08cc03f402d804a0d1c071802f000608cc133829106620cd4016803d00ba014434f805280bb005c7888aff15ce2c840628b2880a3040c127403d8922010a016c347004a038c4da85f5005e009400f8537068e038c1198291064a320c01e839f05de1454133802c805f005c012801f04320d1c00180d900a200bc00985a30a6e076402e8061103a2bfc6b78d691ae20d0c6b540618026362c6b18835070d01762fa8025003e08642d18537037a20cc1a380e3015a03842d6815f01060e7c086402f804a007c10c834700060364071826706c60174021802f001e005c71a405d84ce093c1a380250006007c10c805101c603640348267059a24d40a08251035e01743a98061001e005c5938b2116521fac5914061802e120428780d517d1017657f800f178d01460288347004a038c063801f098606b40d785931245014602880250466031c14883251906007c2fa8537073e00f417783f5062101461a3802501c608cc0638291066a0cc410784c3035d00e63998504805b009c29b81e30b460172012c039004a099c38a4025807200b429b81d90bea0e34013821904ce009404a828b061a216c6248ff5189d009601c802d004e)) (q (ReplayFast.packedGroup 5 0x263c8809e800f005c0098007001e0014444838d09ae000429d87930011003e00b800509ae00040258117011e35f2003c0050002045c26b82ad002e00e400240038006004c002800109ae001c06d800f033611a400a815b0a4a135c0008f99186607ec0d781ab04a2076447c898a802b000423484d70336036c0cf84d700023e6461981fb035e06ac031825103b2004472e88f91cbd004626b80010402403479b8bf6801f135c009800101b6003628b8986800f001400180010016001c009800d0002135c49b88ff13421a7c00a80190022003a00cc4d7000223fc4d0829b03fd0056683829b1a05003e58b823b1671003600b800109ae3fe2003c017000a000400580030026135c0cd800d06ba0d847af838d073e115c00c800f002a24dc6ec803b000e23dc0838482802b135c000819b1ebe0d741c6836108ae00640058015003606ac0fd8937186600a46ef401b89ae00040cd835d071a0d8422b80151ebe00640ec801b034a3ee412289291e76397a00dc4d7000238e449b8817087a377c15e84f1047600743804019802e135c0008e591cae0056436885f1fe9003e00084d713420d8422b902f00150036002800300260f5400b84d70002002c1db800d1f32001c06e8036801b00047ad800a8013005c26b800119fd000e00b80050002135c7fc84d70002000c52b8b3c8007135c000801106e1000600780090002000c06c81ab00c606bc128831680070034001800f07f20082006c00307f21a32004c001035600640d78263114a217401780f10b42006a001c017001a00040d58347001e006c00a8003084a008c0df801f0012117400682970025002600b800d003600042628019002606ac0d78263114a0c2442e802f001206c4012840d0fde086c4b08951103201cc24a848900560132012c00d0036004c3788030803f005c00081ab004606fc0068347001e006c00a8003084a1314009802d0a5e10bc00f821b12c1008e007801b002a02fc3468021802e00340b7401b802e003400081ab003206bc13188a510ba00bc0048023027202cc0c28174802b00340098347002a038c01e4015801a004c00a801b052e24d410a8b08802b003400980010356076480f801500420dac1c6839306ba0f540128f4d1969009610d81f9059a24d41c78e1a80430034009801f882a102c297401580263f141c98f3b0089003e00c85a10c32003400081af0012407c32e810b028a0872006c027068e024c04e801910ba002400081af04c6168c19e8459038218f4006801f203e0bcc15b8361080204ec1ea801502b2006c208800e802b009c1a385f50126027400c885d001200040d782630b46) (q (ReplayFast.packedGroup 2 0x167c002818d00b60242006c0050002135c00380db001a003c00282bf000d003e0028001000e000c455859f01361c0412884d7000a00040cd80090022177a004c4d7000a000405c4007800e135c0028001130d001e00b84d7000a00040038f9900060fe402084ed07da3c643dd83030012029400281a500c5) (ReplayFast.packedGroup 1 0x2800709ae0014000800d002603747cc83f90006002c80c8008801b001400080030eb6002a003c0010065000e00680070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32144 : (runProg 6 (evenMask 217) (s32144,get4 s32144 0) p32144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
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
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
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
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h82 h85 h89 h104 h114 h119 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s32144 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4947,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1105 21),Z6158,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1974 u104 104),(R Z6984 u89 89),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z7452,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z340,Z5062,Z340,Z340⟩,⟨Z1394,Z6543,Z1394,Z1394⟩,⟨(R Z2184 u74 74),Z7099,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3103 u128 128),(R Z7711 u89 89),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5253,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u126 (R u96 Z1558 96) 126),(R Z6766 u68 68),(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,⟨Z2318,(R Z7221 u74 74),Z2318,Z2318⟩,Z3528⟩,⟨⟨Z767,(R Z5701 u127 127),Z767,Z767⟩,⟨Z1810,(R Z6866 u68 68),Z1810,Z1810⟩,⟨(R u112 Z2476 112),Z7327,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4975,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1191,Z6234,Z1191,Z1191⟩,⟨(R (R Z2024 u104 104) u119 119),Z7002,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u113 Z2933 113),Z7478,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z378,Z5104,Z378,Z378⟩,⟨(R u32 Z1425 32),Z6622,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,Z7131,Z2218,Z2218⟩,⟨(R u126 Z3190 126),Z7739,(R u126 Z3190 126),(R u126 Z3190 126)⟩⟩,⟨⟨Z651,Z5287,Z651,Z651⟩,⟨(R u96 Z1601 96),(R Z6786 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2341,(R Z7250 u74 74),Z2341,Z2341⟩,Z3656⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5785 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1847,Z6892,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z7359,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4816⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5001 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1242 96),Z6318,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2110,(R Z7043 u74 74),Z2110,Z2110⟩,⟨Z2999,Z7591,Z2999,Z2999⟩⟩,⟨⟨(R u2 Z477 2),Z5149,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u21 Z1474 21),(R Z6724 u68 68),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2237,Z7161,Z2237,Z2237⟩,⟨Z3330,Z7762,Z3330,Z3330⟩⟩,⟨⟨Z677,Z5375,Z677,Z677⟩,⟨(R u96 Z1653 96),(R (R Z6829 u68 68) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7270 u74 74),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3763⟩,⟨⟨Z969,(R Z5989 u68 68),Z969,Z969⟩,⟨Z1905,(R Z6914 u74 74),Z1905,Z1905⟩,⟨Z2674,Z7377,Z2674,Z2674⟩,Z4904⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5030,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u82 Z1348 82),(R Z6493 u89 89),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2144,Z7062,Z2144,Z2144⟩,⟨Z3049,(R Z7688 u89 89),Z3049,Z3049⟩⟩,⟨⟨Z557,Z5223,Z557,Z557⟩,⟨(R Z1516 u85 85),(R Z6746 u68 68),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2274 112),(R Z7189 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3436,Z7806,Z3436,Z3436⟩⟩,⟨⟨Z724,Z5560,Z724,Z724⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6847 u68 68),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2411 48),Z7294,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4060⟩,⟨⟨(R Z1015 u18 18),(R Z6058 u89 89),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1943,Z6936,Z1943,Z1943⟩,⟨Z2763,Z7422,Z2763,Z2763⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4952,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1138 82),(R Z6175 u74 74),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u55 Z1983 55),(R Z6989 u89 89),(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨Z2853,Z7456,Z2853,Z2853⟩⟩,⟨⟨Z347,Z5066,Z347,Z347⟩,⟨Z1405,Z6562,Z1405,Z1405⟩,⟨Z2191,Z7106,Z2191,Z2191⟩,⟨(R (R (R (R Z3127 u53 53) u57 57) u62 62) u189 189),(R Z7717 u89 89),(R (R (R (R Z3127 u53 53) u57 57) u62 62) u189 189),(R (R (R (R Z3127 u53 53) u57 57) u62 62) u189 189)⟩⟩,⟨⟨Z621,Z5261,Z621,Z621⟩,⟨Z1572,(R Z6771 u68 68),Z1572,Z1572⟩,⟨Z2328,(R Z7226 u74 74),Z2328,Z2328⟩,Z3572⟩,⟨⟨Z771,Z5714,Z771,Z771⟩,⟨Z1815,(R Z6872 u68 68),Z1815,Z1815⟩,⟨(R (R u112 (R Z2487 u104 104) 112) u128 128),(R Z7344 u89 89),(R (R u112 (R Z2487 u104 104) 112) u128 128),(R (R u112 (R Z2487 u104 104) 112) u128 128)⟩,Z4760⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4981,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1198 u85 85) u119 119),Z6258,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2028 u104 104) u119 119),Z7009,(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨(R (R (R (R Z2967 u50 50) u57 57) u62 62) u186 186),Z7487,(R (R (R (R Z2967 u50 50) u57 57) u62 62) u186 186),(R (R (R (R Z2967 u50 50) u57 57) u62 62) u186 186)⟩⟩,⟨⟨(R Z403 u104 104),Z5122,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u96 Z1440 96),Z6666,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2225,Z7136,Z2225,Z2225⟩,⟨(R u126 Z3202 126),Z7743,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z656,Z5303,Z656,Z656⟩,⟨(R Z1624 u127 127),(R Z6791 u68 68),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2345,(R Z7255 u74 74),Z2345,Z2345⟩,Z3708⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R Z5887 u74 74),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6896,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2645,Z7363,Z2645,Z2645⟩,Z4841⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5005,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z6330,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2121,(R Z7047 u74 74),Z2121,Z2121⟩,⟨Z3018,Z7596,Z3018,Z3018⟩⟩,⟨⟨Z518,Z5184,Z518,Z518⟩,⟨(R u21 Z1480 21),(R Z6730 u68 68),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2241,(R Z7173 u74 74),Z2241,Z2241⟩,⟨Z3335,Z7771,Z3335,Z3335⟩⟩,⟨⟨Z692,Z5459,Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6833 u68 68) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2387 112),(R Z7275 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3831⟩,⟨⟨Z979,(R Z5998 u68 68),Z979,Z979⟩,⟨Z1912,Z6919,Z1912,Z1912⟩,⟨(R Z2678 u114 114),Z7382,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z4911⟩⟩,⟨⟨⟨Z300,(R Z5035 u127 127),Z300,Z300⟩,⟨Z1362,(R Z6502 u89 89),Z1362,Z1362⟩,⟨Z2158,Z7069,Z2158,Z2158⟩,⟨Z3054,(R Z7692 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z562,Z5230,Z562,Z562⟩,⟨(R u32 Z1520 32),(R (R Z6751 u68 68) u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),(R Z7194 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3452,Z7821,Z3452,Z3452⟩⟩,⟨⟨Z739,(R Z5580 u127 127),Z739,Z739⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6851 u68 68),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2432 112),Z7300,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4100⟩,⟨⟨Z1022,Z6098,Z1022,Z1022⟩,⟨Z1955,Z6944,Z1955,Z1955⟩,⟨(R u126 Z2774 126),(R Z7437 u89 89),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4967,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1148,(R Z6198 u74 74),Z1148,Z1148⟩,⟨(R u55 Z1993 55),Z6993,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R (R Z2888 u119 119) u128 128),Z7461,(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩⟩,⟨⟨Z351,Z5070,Z351,Z351⟩,⟨(R Z1409 u89 89),Z6582,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2202,(R Z7121 u89 89),Z2202,Z2202⟩,⟨(R u126 Z3138 126),(R Z7724 u89 89),(R u126 Z3138 126),(R u126 Z3138 126)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5265,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1576 32),(R Z6776 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2333,(R (R Z7241 u74 74) u89 89),Z2333,Z2333⟩,Z3614⟩,⟨⟨Z775,Z5743,Z775,Z775⟩,⟨Z1822,(R Z6877 u68 68),Z1822,Z1822⟩,⟨(R u113 Z2515 113),(R Z7348 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4779⟩⟩,⟨⟨⟨(R u2 Z155 2),Z4991,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R u32 Z1218 32),Z6286,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z7019,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2976,(R Z7580 u89 89),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),Z5138,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1450 96),(R (R Z6714 u68 68) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z7140,Z2229,Z2229⟩,⟨(R (R u126 Z3210 126) u128 128),Z7748,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z665,Z5330,Z665,Z665⟩,⟨(R u96 Z1643 96),(R Z6809 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),(R Z7259 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3733⟩,⟨⟨Z936,(R Z5954 u68 68),Z936,Z936⟩,⟨Z1871,(R Z6904 u74 74),Z1871,Z1871⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7368,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4852⟩⟩,⟨⟨⟨Z261,Z5013,Z261,Z261⟩,⟨Z1307,Z6409,Z1307,Z1307⟩,⟨Z2133,(R Z7052 u74 74),Z2133,Z2133⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7600,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5197,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1485,(R Z6735 u68 68),Z1485,Z1485⟩,⟨(R u48 Z2253 48),(R Z7179 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3392,Z7777,Z3392,Z3392⟩⟩,⟨⟨Z697,Z5524,Z697,Z697⟩,⟨(R u2 Z1727 2),(R (R Z6838 u68 68) u89 89),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨Z2401,(R Z7280 u74 74),Z2401,Z2401⟩,Z3861⟩,⟨⟨(R Z984 u81 81),(R Z6018 u68 68),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1922,Z6924,Z1922,Z1922⟩,⟨(R u113 Z2724 113),(R Z7412 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4921⟩⟩,⟨⟨⟨Z320,(R Z5046 u127 127),Z320,Z320⟩,⟨Z1372,(R Z6522 u89 89),Z1372,Z1372⟩,⟨Z2164,Z7076,Z2164,Z2164⟩,⟨Z3077,(R Z7697 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z568,Z5236,Z568,Z568⟩,⟨(R u32 Z1531 32),(R (R Z6756 u68 68) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R Z7199 u74 74),Z2295,Z2295⟩,⟨Z3458,Z7830,Z3458,Z3458⟩⟩,⟨⟨Z747,Z5603,Z747,Z747⟩,⟨Z1796,(R Z6856 u68 68),Z1796,Z1796⟩,⟨(R u48 Z2457 48),Z7305,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4560⟩,⟨⟨(R Z1040 u68 68),Z6118,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1959,Z6962,Z1959,Z1959⟩,⟨(R Z2783 u114 114),(R Z7442 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4971,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u55 (R u21 Z1163 21) 55),(R Z6214 u74 74),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z2014,Z6998,Z2014,Z2014⟩,⟨(R u113 Z2921 113),Z7472,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z359,Z5080,Z359,Z359⟩,⟨Z1413,Z6602,Z1413,Z1413⟩,⟨Z2208,(R Z7127 u89 89),Z2208,Z2208⟩,⟨Z3150,Z7733,Z3150,Z3150⟩⟩,⟨⟨Z646,Z5272,Z646,Z646⟩,⟨(R u32 Z1581 32),(R (R Z6782 u68 68) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2337,(R (R Z7246 u74 74) u89 89),Z2337,Z2337⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5764,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1840,(R Z6884 u74 74),Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z7353,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4802⟩⟩,⟨⟨⟨Z159,Z4995,Z159,Z159⟩,⟨(R u96 Z1235 96),Z6310,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,(R Z7037 u74 74),Z2084,Z2084⟩,⟨(R u126 Z2985 126),(R Z7586 u89 89),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z471,Z5143,Z471,Z471⟩,⟨(R u96 Z1457 96),(R (R Z6720 u68 68) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2233,Z7151,Z2233,Z2233⟩,⟨Z3234,Z7756,Z3234,Z3234⟩⟩,⟨⟨Z669,Z5365,Z669,Z669⟩,⟨(R u96 Z1648 96),(R Z6813 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),(R Z7265 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3759⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z5970 u68 68),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6909 u74 74),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2664,Z7372,Z2664,Z2664⟩,Z4877⟩⟩,⟨⟨⟨Z283,Z5018,Z283,Z283⟩,⟨(R Z1328 u18 18),Z6418,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2138,Z7058,Z2138,Z2138⟩,⟨Z3045,Z7616,Z3045,Z3045⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5211,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1508,(R Z6740 u68 68),Z1508,Z1508⟩,⟨(R u48 Z2260 48),(R Z7183 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3399,Z7789,Z3399,Z3399⟩⟩,⟨⟨Z717,(R Z5541 u127 127),Z717,Z717⟩,⟨(R Z1759 u114 114),(R Z6842 u68 68),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2405 48),(R Z7285 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3880⟩,⟨⟨Z989,(R Z6034 u74 74),Z989,Z989⟩,⟨Z1930,Z6930,Z1930,Z1930⟩,⟨(R (R (R (R Z2755 u50 50) u53 53) u62 62) u182 182),Z7417,(R (R (R (R Z2755 u50 50) u53 53) u62 62) u182 182),(R (R (R (R Z2755 u50 50) u53 53) u62 62) u182 182)⟩,Z4925⟩⟩,⟨⟨⟨Z332,Z5058,Z332,Z332⟩,⟨Z1376,Z6535,Z1376,Z1376⟩,⟨Z2170,Z7081,Z2170,Z2170⟩,⟨Z3086,(R Z7705 u89 89),Z3086,Z3086⟩⟩,⟨⟨Z588,Z5247,Z588,Z588⟩,⟨(R u96 Z1548 96),(R (R Z6761 u68 68) u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,(R Z7217 u74 74),Z2312,Z2312⟩,Z3467⟩,⟨⟨Z762,Z5666,Z762,Z762⟩,⟨Z1800,(R Z6861 u68 68),Z1800,Z1800⟩,⟨(R u48 Z2466 48),Z7323,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4736⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z6138,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1969,Z6969,Z1969,Z1969⟩,⟨(R u55 Z2807 55),Z7447,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z4943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4948,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1121 u18 18),Z6162,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R Z1976 u104 104),(R Z6985 u89 89),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2840,Z7453,Z2840,Z2840⟩⟩,⟨⟨Z341,Z5063,Z341,Z341⟩,⟨Z1395,Z6546,Z1395,Z1395⟩,⟨(R Z2185 u74 74),Z7100,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3104 u128 128),(R Z7712 u89 89),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z616 u68 68),Z5258,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1559 96),(R (R Z6768 u68 68) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2319,(R Z7222 u74 74),Z2319,Z2319⟩,Z3563⟩,⟨⟨Z768,Z5709,Z768,Z768⟩,⟨Z1812,(R Z6867 u68 68),Z1812,Z1812⟩,⟨(R u112 Z2477 112),Z7330,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4751⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4976,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1195 u85 85),Z6242,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2025 u104 104),Z7003,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2936 113),Z7480,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z379,Z5110,Z379,Z379⟩,⟨(R u32 Z1426 32),Z6630,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,Z7132,Z2219,Z2219⟩,⟨(R u126 Z3191 126),Z7740,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z652,Z5288,Z652,Z652⟩,⟨(R u96 Z1603 96),(R Z6787 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2342,(R Z7251 u74 74),Z2342,Z2342⟩,Z3658⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5865 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1852,Z6893,Z1852,Z1852⟩,⟨(R u113 Z2617 113),Z7360,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4818⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5002,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1244 96),Z6322,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2112,(R Z7044 u74 74),Z2112,Z2112⟩,⟨Z3005,Z7592,Z3005,Z3005⟩⟩,⟨⟨Z478,Z5160,Z478,Z478⟩,⟨(R u21 Z1475 21),(R Z6725 u68 68),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2238,Z7162,Z2238,Z2238⟩,⟨Z3331,Z7766,Z3331,Z3331⟩⟩,⟨⟨Z678,Z5376,Z678,Z678⟩,⟨(R u96 Z1655 96),(R (R Z6830 u68 68) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2378 112),(R Z7271 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3764⟩,⟨⟨Z970,(R Z5990 u68 68),Z970,Z970⟩,⟨Z1906,(R Z6915 u74 74),Z1906,Z1906⟩,⟨(R Z2675 u114 114),Z7378,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z4905⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5031,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z1351 82),(R Z6494 u89 89),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2145,Z7063,Z2145,Z2145⟩,⟨(R Z3050 u127 127),(R Z7689 u89 89),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z559,Z5224,Z559,Z559⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6747 u68 68),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z7191 u74 74) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3437,Z7810,Z3437,Z3437⟩⟩,⟨⟨Z735,Z5561,Z735,Z735⟩,⟨Z1765,(R Z6848 u68 68),Z1765,Z1765⟩,⟨(R u112 Z2428 112),(R Z7296 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4068⟩,⟨⟨(R u82 Z1016 82),Z6066,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1946,Z6937,Z1946,Z1946⟩,⟨Z2764,(R Z7434 u89 89),Z2764,Z2764⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4956,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1139 82),(R (R Z6190 u74 74) u89 89),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u55 Z1989 55),(R Z6990 u89 89),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2866,Z7458,Z2866,Z2866⟩⟩,⟨⟨Z348,Z5067,Z348,Z348⟩,⟨Z1406,Z6570,Z1406,Z1406⟩,⟨Z2192,(R Z7118 u89 89),Z2192,Z2192⟩,⟨(R (R (R (R Z3130 u53 53) u57 57) u62 62) u189 189),(R Z7718 u89 89),(R (R (R (R Z3130 u53 53) u57 57) u62 62) u189 189),(R (R (R (R Z3130 u53 53) u57 57) u62 62) u189 189)⟩⟩,⟨⟨Z622,Z5262,Z622,Z622⟩,⟨(R u32 Z1573 32),(R Z6772 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2329,(R (R Z7238 u74 74) u89 89),Z2329,Z2329⟩,Z3589⟩,⟨⟨Z772,Z5720,Z772,Z772⟩,⟨Z1817,(R Z6873 u68 68),Z1817,Z1817⟩,⟨(R u113 Z2511 113),(R Z7345 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4763⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4983,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R Z1199 u119 119),Z6262,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2032 48),Z7010,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R (R Z2968 u50 50) u57 57) u62 62) u186 186),Z7488,(R (R (R (R Z2968 u50 50) u57 57) u62 62) u186 186),(R (R (R (R Z2968 u50 50) u57 57) u62 62) u186 186)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z5127,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨(R u96 Z1444 96),Z6678,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z7137,Z2226,Z2226⟩,⟨(R (R u126 Z3205 126) u128 128),Z7745,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z657,Z5304,Z657,Z657⟩,⟨(R u32 Z1632 32),(R Z6792 u68 68),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2346,(R Z7256 u74 74),Z2346,Z2346⟩,Z3710⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5895,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6899,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2646,Z7364,Z2646,Z2646⟩,Z4843⟩⟩,⟨⟨⟨Z247,Z5006,Z247,Z247⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6338,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2128,(R Z7048 u74 74),Z2128,Z2128⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7597,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z519,(R Z5186 u127 127),Z519,Z519⟩,⟨(R u21 Z1481 21),(R (R Z6731 u68 68) u74 74),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2242,(R Z7175 u74 74),Z2242,Z2242⟩,⟨Z3337,Z7773,Z3337,Z3337⟩⟩,⟨⟨Z693,(R Z5463 u127 127),Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6834 u68 68) u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7276 u74 74),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3832⟩,⟨⟨Z980,(R Z6002 u68 68),Z980,Z980⟩,⟨Z1918,(R Z6921 u89 89),Z1918,Z1918⟩,⟨(R Z2680 u114 114),Z7386,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4913⟩⟩,⟨⟨⟨Z308,Z5036,Z308,Z308⟩,⟨Z1363,(R Z6506 u89 89),Z1363,Z1363⟩,⟨Z2159,(R Z7071 u89 89),Z2159,Z2159⟩,⟨Z3060,(R Z7694 u89 89),Z3060,Z3060⟩⟩,⟨⟨Z563,Z5231,Z563,Z563⟩,⟨(R u32 Z1521 32),(R (R (R Z6753 u68 68) u74 74) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),(R Z7195 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3454,Z7822,Z3454,Z3454⟩⟩,⟨⟨Z740,Z5592,Z740,Z740⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6853 u68 68),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2434 112),Z7301,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4212⟩,⟨⟨Z1024,(R Z6102 u74 74),Z1024,Z1024⟩,⟨Z1956,Z6945,Z1956,Z1956⟩,⟨(R u126 Z2775 126),(R Z7438 u89 89),(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4968,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R Z6202 u74 74),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u55 Z1994 55),Z6994,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),Z7468,(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z352,(R Z5072 u127 127),Z352,Z352⟩,⟨(R Z1410 u89 89),Z6590,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2203,(R Z7122 u89 89),Z2203,Z2203⟩,⟨(R u126 Z3139 126),(R Z7725 u89 89),(R u126 Z3139 126),(R u126 Z3139 126)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z5267 u127 127),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1577 32),(R Z6777 u68 68),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2334,(R (R Z7242 u74 74) u89 89),Z2334,Z2334⟩,Z3615⟩,⟨⟨Z777,Z5744,Z777,Z777⟩,⟨Z1828,(R Z6881 u68 68),Z1828,Z1828⟩,⟨(R u113 Z2516 113),(R Z7350 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u2 Z156 2),Z4992,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u32 Z1221 32),Z6298,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z7020,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u126 Z2978 126),(R Z7581 u89 89),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u65 Z450 65),Z5139,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1451 96),(R Z6715 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2230,Z7145,Z2230,Z2230⟩,⟨(R u55 Z3222 55),Z7751,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z666,Z5332,Z666,Z666⟩,⟨(R u96 Z1644 96),(R Z6810 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),(R Z7260 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3735⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R Z5958 u68 68),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1873,(R (R Z6906 u74 74) u89 89),Z1873,Z1873⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7369,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4854⟩⟩,⟨⟨⟨Z262,Z5014,Z262,Z262⟩,⟨Z1310,Z6410,Z1310,Z1310⟩,⟨Z2134,Z7053,Z2134,Z2134⟩,⟨Z3029,Z7604,Z3029,Z3029⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5198,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u21 Z1486 21),(R (R Z6737 u68 68) u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2254 48),(R Z7180 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3394,Z7785,Z3394,Z3394⟩⟩,⟨⟨Z705,(R Z5531 u127 127),Z705,Z705⟩,⟨(R u2 Z1730 2),(R Z6839 u68 68),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2402 48),(R Z7281 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3863⟩,⟨⟨(R Z985 u81 81),(R Z6022 u68 68),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1923,Z6925,Z1923,Z1923⟩,⟨(R (R Z2731 u85 85) u119 119),Z7413,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z4922⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z5050 u127 127),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1373,(R Z6526 u89 89),Z1373,Z1373⟩,⟨Z2165,Z7077,Z2165,Z2165⟩,⟨Z3078,(R Z7698 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z569,Z5240,Z569,Z569⟩,⟨(R u32 Z1533 32),(R (R Z6757 u68 68) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2300,(R Z7200 u74 74),Z2300,Z2300⟩,⟨Z3460,Z7832,Z3460,Z3460⟩⟩,⟨⟨Z748,Z5634,Z748,Z748⟩,⟨Z1797,(R Z6857 u68 68),Z1797,Z1797⟩,⟨(R u48 Z2461 48),Z7306,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4576⟩,⟨⟨(R u21 Z1044 21),(R Z6126 u89 89),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1960,Z6963,Z1960,Z1960⟩,⟨(R u55 Z2795 55),(R Z7443 u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z4940⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),Z4972,(R (R u2 Z61 2) u18 18),(R (R u2 Z61 2) u18 18)⟩,⟨(R u55 (R u21 Z1164 21) 55),(R Z6222 u74 74),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2016,Z6999,Z2016,Z2016⟩,⟨(R u113 Z2924 113),Z7474,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z360,Z5083,Z360,Z360⟩,⟨(R u32 Z1414 32),Z6606,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2209,Z7128,Z2209,Z2209⟩,⟨Z3151,Z7734,Z3151,Z3151⟩⟩,⟨⟨Z647,Z5280,Z647,Z647⟩,⟨(R u32 Z1582 32),(R Z6783 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,(R (R Z7247 u74 74) u89 89),Z2338,Z2338⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5767 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1843,Z6888,Z1843,Z1843⟩,⟨(R u113 Z2604 113),Z7354,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4804⟩⟩,⟨⟨⟨Z161,Z4996,Z161,Z161⟩,⟨(R u96 Z1236 96),Z6311,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7038 u74 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2988,(R Z7587 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z472,Z5144,Z472,Z472⟩,⟨(R u96 Z1458 96),(R Z6721 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2234,Z7152,Z2234,Z2234⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7757,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z670,Z5368,Z670,Z670⟩,⟨(R u96 Z1649 96),(R Z6815 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),(R Z7266 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3760⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z5977 u68 68),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1899,(R Z6910 u74 74),Z1899,Z1899⟩,⟨Z2671,Z7374,Z2671,Z2671⟩,Z4878⟩⟩,⟨⟨⟨Z289,(R Z5020 u127 127),Z289,Z289⟩,⟨Z1330,Z6422,Z1330,Z1330⟩,⟨Z2140,Z7059,Z2140,Z2140⟩,⟨(R Z3046 u127 127),Z7617,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z550,Z5217,Z550,Z550⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6741 u68 68),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R Z7185 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3432,Z7790,Z3432,Z3432⟩⟩,⟨⟨(R Z720 u74 74),Z5543,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1760 u66 66),(R Z6843 u68 68),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2407 48),(R Z7286 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3881⟩,⟨⟨Z999,(R Z6035 u74 74),Z999,Z999⟩,⟨Z1931,Z6931,Z1931,Z1931⟩,⟨(R (R (R (R Z2756 u50 50) u53 53) u62 62) u182 182),Z7418,(R (R (R (R Z2756 u50 50) u53 53) u62 62) u182 182),(R (R (R (R Z2756 u50 50) u53 53) u62 62) u182 182)⟩,Z4926⟩⟩,⟨⟨⟨Z333,Z5059,Z333,Z333⟩,⟨Z1379,Z6538,Z1379,Z1379⟩,⟨Z2176,(R Z7096 u89 89),Z2176,Z2176⟩,⟨Z3087,(R Z7706 u89 89),Z3087,Z3087⟩⟩,⟨⟨Z590,Z5248,Z590,Z590⟩,⟨(R u126 (R u96 Z1549 96) 126),(R (R Z6762 u68 68) u74 74),(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨Z2313,(R Z7218 u74 74),Z2313,Z2313⟩,Z3510⟩,⟨⟨Z764,Z5674,Z764,Z764⟩,⟨Z1801,(R Z6862 u68 68),Z1801,Z1801⟩,⟨(R u48 Z2471 48),Z7324,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4740⟩,⟨⟨Z1095,Z6142,Z1095,Z1095⟩,⟨Z1970,Z6970,Z1970,Z1970⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z7448,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4949,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1133 82),(R Z6170 u74 74),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1977,(R Z6986 u89 89),Z1977,Z1977⟩,⟨(R u55 Z2841 55),Z7454,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z342,Z5064,Z342,Z342⟩,⟨Z1403,Z6550,Z1403,Z1403⟩,⟨(R Z2188 u74 74),Z7104,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3105,(R Z7715 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5259,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u126 (R u96 Z1560 96) 126),(R Z6769 u68 68),(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨Z2326,(R Z7224 u74 74),Z2326,Z2326⟩,Z3564⟩,⟨⟨Z769,Z5710,Z769,Z769⟩,⟨Z1813,(R Z6868 u68 68),Z1813,Z1813⟩,⟨(R u112 Z2480 112),Z7331,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4753⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4978 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z6250 u89 89),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2026 u104 104) u119 119),Z7004,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨Z2946,Z7481,Z2946,Z2946⟩⟩,⟨⟨Z382,Z5116,Z382,Z382⟩,⟨(R u32 Z1430 32),Z6650,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,Z7134,Z2223,Z2223⟩,⟨(R u126 Z3193 126),Z7741,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z653,Z5293,Z653,Z653⟩,⟨(R u96 Z1604 96),(R Z6788 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2343,(R Z7252 u74 74),Z2343,Z2343⟩,Z3672⟩,⟨⟨(R u82 Z920 82),(R Z5875 u68 68),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1858,Z6894,Z1858,Z1858⟩,⟨(R Z2626 u119 119),Z7361,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z4822⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5003,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1245 96),Z6325,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2113,(R Z7045 u74 74),Z2113,Z2113⟩,⟨Z3006,Z7594,Z3006,Z3006⟩⟩,⟨⟨(R u2 Z479 2),Z5173,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1476,(R Z6728 u68 68),Z1476,Z1476⟩,⟨Z2239,Z7165,Z2239,Z2239⟩,⟨Z3333,Z7768,Z3333,Z3333⟩⟩,⟨⟨Z679,Z5378,Z679,Z679⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6831 u68 68) u89 89),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2385 112),(R Z7272 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3829⟩,⟨⟨Z971,(R Z5991 u68 68),Z971,Z971⟩,⟨Z1907,(R Z6916 u74 74),Z1907,Z1907⟩,⟨(R Z2676 u114 114),Z7380,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z4907⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5032,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6495 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2146,Z7066,Z2146,Z2146⟩,⟨(R Z3051 u127 127),(R Z7690 u89 89),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z560,Z5225,Z560,Z560⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z6748 u68 68) u74 74),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R Z7192 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3439,Z7816,Z3439,Z3439⟩⟩,⟨⟨Z736,Z5562,Z736,Z736⟩,⟨Z1770,(R Z6849 u68 68),Z1770,Z1770⟩,⟨(R u112 Z2429 112),Z7297,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4076⟩,⟨⟨(R u82 Z1017 82),Z6090,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1948,Z6940,Z1948,Z1948⟩,⟨(R u126 Z2769 126),(R Z7435 u89 89),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4958,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u82 Z1140 82),(R (R Z6191 u74 74) u89 89),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1990,(R Z6991 u89 89),Z1990,Z1990⟩,⟨Z2879,Z7459,Z2879,Z2879⟩⟩,⟨⟨Z349,Z5068,Z349,Z349⟩,⟨(R Z1407 u89 89),Z6574,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2193,(R Z7119 u89 89),Z2193,Z2193⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7721 u89 89),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z628,Z5263,Z628,Z628⟩,⟨(R u32 Z1574 32),(R Z6773 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2330,(R (R Z7239 u74 74) u89 89),Z2330,Z2330⟩,Z3591⟩,⟨⟨Z773,Z5727,Z773,Z773⟩,⟨Z1818,(R Z6875 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2512 113),(R Z7346 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4773⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4984,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R (R Z1200 u85 85) u119 119),Z6270,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2035 48),Z7013,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7578 u89 89),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z5132,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R u96 Z1445 96),Z6702,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,Z7138,Z2227,Z2227⟩,⟨(R (R u126 Z3207 126) u128 128),Z7746,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨Z658,(R Z5306 u127 127),Z658,Z658⟩,⟨(R u32 Z1633 32),(R (R Z6807 u68 68) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2347,(R Z7257 u74 74),Z2347,Z2347⟩,Z3715⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5943,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z6901 u74 74),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2647,Z7365,Z2647,Z2647⟩,Z4849⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5007,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6342,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2130,(R Z7050 u74 74),Z2130,Z2130⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7598,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z522,Z5195,Z522,Z522⟩,⟨(R u21 Z1483 21),(R Z6732 u68 68),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2243 48),(R (R Z7177 u74 74) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3339,Z7774,Z3339,Z3339⟩⟩,⟨⟨Z694,Z5468,Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6836 u68 68) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2389 112),(R Z7277 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3859⟩,⟨⟨Z981,(R Z6006 u68 68),Z981,Z981⟩,⟨Z1919,Z6922,Z1919,Z1919⟩,⟨(R u113 Z2712 113),Z7390,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4914⟩⟩,⟨⟨⟨Z309,Z5042,Z309,Z309⟩,⟨Z1364,(R Z6509 u89 89),Z1364,Z1364⟩,⟨Z2161,Z7072,Z2161,Z2161⟩,⟨Z3061,(R Z7695 u89 89),Z3061,Z3061⟩⟩,⟨⟨Z564,(R Z5234 u127 127),Z564,Z564⟩,⟨(R u32 Z1522 32),(R (R Z6754 u68 68) u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),(R Z7196 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3455,Z7824,Z3455,Z3455⟩⟩,⟨⟨Z741,Z5598,Z741,Z741⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6854 u68 68),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),Z7302,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4384⟩,⟨⟨(R u82 Z1028 82),Z6106,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1957,(R Z6960 u89 89),Z1957,Z1957⟩,⟨Z2776,(R Z7439 u89 89),Z2776,Z2776⟩,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4969,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u21 Z1160 21),(R Z6206 u74 74),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u55 Z1996 55),Z6995,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R (R Z2891 u104 104) u119 119) u128 128),Z7469,(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R (R Z2891 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z353,Z5077,Z353,Z353⟩,⟨Z1411,Z6594,Z1411,Z1411⟩,⟨Z2204,(R Z7123 u89 89),Z2204,Z2204⟩,⟨(R u126 Z3140 126),(R Z7726 u89 89),(R u126 Z3140 126),(R u126 Z3140 126)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5269,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1579 32),(R Z6778 u68 68),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2335,(R (R Z7243 u74 74) u89 89),Z2335,Z2335⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5746 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1834,(R Z6882 u68 68),Z1834,Z1834⟩,⟨(R u113 Z2518 113),(R Z7351 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4785⟩⟩,⟨⟨⟨(R u2 Z157 2),Z4993,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u96 Z1229 96),(R Z6306 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z7025,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2982,(R Z7582 u89 89),Z2982,Z2982⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5140,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1452 96),(R Z6716 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,Z7146,Z2231,Z2231⟩,⟨(R u55 Z3228 55),Z7752,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z667,Z5342,Z667,Z667⟩,⟨(R u96 Z1645 96),(R Z6811 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),(R Z7263 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3741⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R (R Z5962 u68 68) u74 74),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6907 u74 74),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7370,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4859⟩⟩,⟨⟨⟨Z263,Z5015,Z263,Z263⟩,⟨Z1313,Z6411,Z1313,Z1313⟩,⟨Z2135,Z7055,Z2135,Z2135⟩,⟨Z3034,Z7610,Z3034,Z3034⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z5200,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨Z1489,(R Z6738 u68 68),Z1489,Z1489⟩,⟨(R u48 Z2255 48),(R Z7181 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3395,Z7786,Z3395,Z3395⟩⟩,⟨⟨Z706,Z5536,Z706,Z706⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6840 u68 68),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2403 48),(R Z7282 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3864⟩,⟨⟨(R Z986 u81 81),(R Z6026 u68 68),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1924,Z6926,Z1924,Z1924⟩,⟨Z2734,Z7414,Z2734,Z2734⟩,Z4923⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z5055 u127 127),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1374,Z6533,Z1374,Z1374⟩,⟨Z2167,Z7079,Z2167,Z2167⟩,⟨Z3080,(R Z7699 u89 89),Z3080,Z3080⟩⟩,⟨⟨Z574,Z5241,Z574,Z574⟩,⟨(R u96 Z1546 96),(R (R Z6758 u68 68) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,(R Z7201 u74 74),Z2305,Z2305⟩,Z3464⟩,⟨⟨Z749,Z5635,Z749,Z749⟩,⟨Z1798,(R Z6858 u68 68),Z1798,Z1798⟩,⟨(R u48 Z2462 48),(R Z7321 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z4733⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z6130,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1967,Z6964,Z1967,Z1967⟩,⟨(R u55 Z2796 55),Z7444,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4973,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u55 Z1167 55),(R Z6226 u74 74),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2018,Z7000,Z2018,Z2018⟩,⟨(R u113 Z2927 113),Z7476,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z366,Z5091,Z366,Z366⟩,⟨(R u32 Z1419 32),Z6610,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2215,Z7129,Z2215,Z2215⟩,⟨(R Z3157 u127 127),Z7735,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z648,Z5281,Z648,Z648⟩,⟨(R u96 Z1599 96),(R Z6784 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,(R Z7248 u74 74),Z2339,Z2339⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5775,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1844,(R Z6890 u89 89),Z1844,Z1844⟩,⟨(R u113 Z2605 113),Z7355,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4806⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4997,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),Z6313,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7040 u74 74),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u126 Z2991 126),Z7588,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u2 Z473 2),Z5145,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1466,(R Z6722 u68 68),Z1466,Z1466⟩,⟨Z2235,Z7156,Z2235,Z2235⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7758,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z671,Z5373,Z671,Z671⟩,⟨(R u96 Z1650 96),(R Z6816 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),(R Z7267 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3761⟩,⟨⟨Z967,(R Z5978 u68 68),Z967,Z967⟩,⟨Z1900,(R Z6911 u74 74),Z1900,Z1900⟩,⟨Z2672,Z7375,Z2672,Z2672⟩,Z4880⟩⟩,⟨⟨⟨Z293,Z5024,Z293,Z293⟩,⟨(R Z1332 u18 18),Z6426,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨Z2141,Z7060,Z2141,Z2141⟩,⟨(R Z3047 u127 127),Z7618,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z554,Z5218,Z554,Z554⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6742 u68 68),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),(R Z7186 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3433,Z7800,Z3433,Z3433⟩⟩,⟨⟨Z721,Z5547,Z721,Z721⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6845 u68 68),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2409 48),(R Z7291 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3886⟩,⟨⟨Z1009,Z6038,Z1009,Z1009⟩,⟨Z1932,Z6933,Z1932,Z1932⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7420,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4927⟩⟩,⟨⟨⟨Z335,Z5060,Z335,Z335⟩,⟨Z1380,Z6541,Z1380,Z1380⟩,⟨Z2179,Z7097,Z2179,Z2179⟩,⟨(R Z3099 u128 128),(R Z7709 u89 89),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z591,Z5250,Z591,Z591⟩,⟨(R u96 Z1556 96),(R (R Z6763 u68 68) u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,(R Z7219 u74 74),Z2314,Z2314⟩,Z3514⟩,⟨⟨Z765,Z5681,Z765,Z765⟩,⟨Z1808,(R Z6863 u68 68),Z1808,Z1808⟩,⟨(R u112 Z2472 112),Z7325,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4743⟩,⟨⟨(R u21 Z1099 21),Z6146,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1971 u104 104),(R Z6982 u89 89),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z7450,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z4951 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1134 82),(R Z6174 u74 74),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u55 Z1980 55),(R Z6987 u89 89),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2852,Z7455,Z2852,Z2852⟩⟩,⟨⟨Z346,Z5065,Z346,Z346⟩,⟨Z1404,Z6558,Z1404,Z1404⟩,⟨Z2189,Z7105,Z2189,Z2189⟩,⟨Z3121,(R Z7716 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z618,Z5260,Z618,Z618⟩,⟨(R u126 (R u96 Z1561 96) 126),(R Z6770 u68 68),(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,⟨Z2327,(R Z7225 u74 74),Z2327,Z2327⟩,Z3566⟩,⟨⟨Z770,Z5712,Z770,Z770⟩,⟨Z1814,(R Z6869 u68 68),Z1814,Z1814⟩,⟨(R u112 Z2483 112),(R Z7343 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4757⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4979,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z6254,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z2027 u104 104) u119 119),Z7007,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨Z2962,Z7482,Z2962,Z2962⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z5120,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u32 Z1432 32),Z6662,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2224,Z7135,Z2224,Z2224⟩,⟨(R u126 Z3194 126),Z7742,(R u126 Z3194 126),(R u126 Z3194 126)⟩⟩,⟨⟨Z654,Z5298,Z654,Z654⟩,⟨(R u96 Z1606 96),(R Z6790 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2344,(R Z7254 u74 74),Z2344,Z2344⟩,Z3675⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5879,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R Z1865 u104 104),Z6895,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2628,Z7362,Z2628,Z2628⟩,Z4827⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5004,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1255,Z6326,Z1255,Z1255⟩,⟨Z2115,(R Z7046 u74 74),Z2115,Z2115⟩,⟨Z3009,Z7595,Z3009,Z3009⟩⟩,⟨⟨Z512,Z5183,Z512,Z512⟩,⟨(R u21 Z1477 21),(R Z6729 u68 68),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2240,Z7172,Z2240,Z2240⟩,⟨Z3334,Z7770,Z3334,Z3334⟩⟩,⟨⟨Z680,Z5379,Z680,Z680⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6832 u68 68) u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7273 u74 74),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3830⟩,⟨⟨Z972,(R Z5994 u68 68),Z972,Z972⟩,⟨Z1911,Z6917,Z1911,Z1911⟩,⟨(R Z2677 u114 114),Z7381,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z4910⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5033,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1360,(R Z6498 u89 89),Z1360,Z1360⟩,⟨Z2156,Z7067,Z2156,Z2156⟩,⟨Z3052,(R Z7691 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z561,Z5227,Z561,Z561⟩,⟨Z1519,(R (R Z6749 u68 68) u74 74),Z1519,Z1519⟩,⟨(R u112 Z2280 112),(R Z7193 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3451,Z7820,Z3451,Z3451⟩⟩,⟨⟨Z737,Z5577,Z737,Z737⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6850 u68 68),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2431 112),Z7298,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4084⟩,⟨⟨(R u82 Z1019 82),Z6094,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1950,Z6941,Z1950,Z1950⟩,⟨Z2770,(R Z7436 u89 89),Z2770,Z2770⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4966,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1145 u85 85),(R Z6194 u74 74),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u55 Z1991 55),Z6992,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R (R (R Z2887 u104 104) u119 119) u128 128),Z7460,(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R (R Z2887 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z350,Z5069,Z350,Z350⟩,⟨(R Z1408 u89 89),Z6578,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2201,(R Z7120 u89 89),Z2201,Z2201⟩,⟨(R u126 Z3137 126),(R Z7722 u89 89),(R u126 Z3137 126),(R u126 Z3137 126)⟩⟩,⟨⟨Z634,Z5264,Z634,Z634⟩,⟨(R u32 Z1575 32),(R Z6774 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2332,(R (R Z7240 u74 74) u89 89),Z2332,Z2332⟩,Z3595⟩,⟨⟨Z774,Z5733,Z774,Z774⟩,⟨Z1821,(R Z6876 u68 68),Z1821,Z1821⟩,⟨(R u113 Z2513 113),(R Z7347 u89 89),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4774⟩⟩,⟨⟨⟨(R u2 Z154 2),Z4985,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u32 Z1215 32),Z6274,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z7014,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R (R Z2971 u50 50) u57 57) u62 62) u186 186),(R Z7579 u89 89),(R (R (R (R Z2971 u50 50) u57 57) u62 62) u186 186),(R (R (R (R Z2971 u50 50) u57 57) u62 62) u186 186)⟩⟩,⟨⟨(R u65 Z443 65),Z5133,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1446 96),(R Z6713 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2228,Z7139,Z2228,Z2228⟩,⟨(R (R u126 Z3208 126) u128 128),Z7747,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨Z659,(R Z5309 u127 127),Z659,Z659⟩,⟨(R u32 Z1642 32),(R Z6808 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2348,(R Z7258 u74 74),Z2348,Z2348⟩,Z3724⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5951,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6902 u74 74),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7367,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4851⟩⟩,⟨⟨⟨(R u2 Z260 2),Z5012,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6346,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2131,(R Z7051 u74 74),Z2131,Z2131⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7599,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z531,Z5196,Z531,Z531⟩,⟨(R u21 Z1484 21),(R Z6733 u68 68),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2248 48),(R Z7178 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3341,Z7776,Z3341,Z3341⟩⟩,⟨⟨Z695,Z5521,Z695,Z695⟩,⟨Z1712,(R (R Z6837 u68 68) u89 89),Z1712,Z1712⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7278 u74 74),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3860⟩,⟨⟨(R Z983 u81 81),(R Z6010 u68 68),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1920,Z6923,Z1920,Z1920⟩,⟨(R u113 Z2713 113),Z7391,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4916⟩⟩,⟨⟨⟨Z310,Z5044,Z310,Z310⟩,⟨Z1370,(R Z6510 u89 89),Z1370,Z1370⟩,⟨Z2162,Z7073,Z2162,Z2162⟩,⟨Z3075,(R Z7696 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z567,Z5235,Z567,Z567⟩,⟨(R u32 Z1530 32),(R (R Z6755 u68 68) u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),(R Z7197 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3456,Z7825,Z3456,Z3456⟩⟩,⟨⟨Z742,Z5601,Z742,Z742⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6855 u68 68),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2456 48),Z7304,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z4536⟩,⟨⟨(R u82 Z1030 82),Z6110,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1958,Z6961,Z1958,Z1958⟩,⟨(R u126 Z2780 126),(R Z7441 u89 89),(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4970,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u55 (R u21 Z1161 21) 55),(R Z6210 u74 74),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u55 Z1997 55),Z6996,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R (R Z2892 u104 104) u128 128),Z7471,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z354,Z5078,Z354,Z354⟩,⟨(R Z1412 u89 89),Z6598,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2205,(R Z7126 u89 89),Z2205,Z2205⟩,⟨(R u126 Z3141 126),(R Z7731 u89 89),(R u126 Z3141 126),(R u126 Z3141 126)⟩⟩,⟨⟨Z645,Z5271,Z645,Z645⟩,⟨(R u32 Z1580 32),(R Z6780 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2336,(R (R Z7245 u74 74) u89 89),Z2336,Z2336⟩,Z3617⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5749 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1838,(R Z6883 u68 68),Z1838,Z1838⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z7352 u89 89),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z4800⟩⟩,⟨⟨⟨Z158,Z4994,Z158,Z158⟩,⟨(R u96 Z1232 96),Z6309,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,Z7026,Z2083,Z2083⟩,⟨(R u126 Z2984 126),(R Z7583 u89 89),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u2 Z470 2),Z5141,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1456 96),(R Z6718 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,Z7150,Z2232,Z2232⟩,⟨(R u55 Z3229 55),Z7754,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z668,Z5353,Z668,Z668⟩,⟨(R u96 Z1646 96),(R Z6812 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),(R Z7264 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3758⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z5966 u68 68),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6908 u74 74),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2660,Z7371,Z2660,Z2660⟩,Z4860⟩⟩,⟨⟨⟨Z282,Z5016,Z282,Z282⟩,⟨Z1317,Z6415,Z1317,Z1317⟩,⟨Z2136,(R Z7057 u89 89),Z2136,Z2136⟩,⟨Z3035,Z7612,Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5203,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1502,(R Z6739 u68 68),Z1502,Z1502⟩,⟨(R u48 Z2259 48),(R Z7182 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3397,Z7788,Z3397,Z3397⟩⟩,⟨⟨Z707,Z5537,Z707,Z707⟩,⟨Z1749,(R Z6841 u68 68),Z1749,Z1749⟩,⟨(R u48 Z2404 48),(R Z7284 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3875⟩,⟨⟨(R Z988 u81 81),Z6030,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1927,Z6927,Z1927,Z1927⟩,⟨Z2750,Z7416,Z2750,Z2750⟩,Z4924⟩⟩,⟨⟨⟨Z331,Z5057,Z331,Z331⟩,⟨Z1375,Z6534,Z1375,Z1375⟩,⟨Z2168,Z7080,Z2168,Z2168⟩,⟨Z3082,(R Z7700 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z586,Z5242,Z586,Z586⟩,⟨(R u96 Z1547 96),(R (R Z6759 u68 68) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2306,(R (R Z7216 u74 74) u89 89),Z2306,Z2306⟩,Z3465⟩,⟨⟨Z761,Z5658,Z761,Z761⟩,⟨Z1799,(R Z6860 u68 68),Z1799,Z1799⟩,⟨(R u48 Z2463 48),Z7322,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z4735⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z6134,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1968,Z6965,Z1968,Z1968⟩,⟨(R u55 Z2797 55),Z7446,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4974,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,(R Z6230 u74 74),Z1180,Z1180⟩,⟨Z2021,Z7001,Z2021,Z2021⟩,⟨(R u113 Z2930 113),Z7477,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z377,Z5097,Z377,Z377⟩,⟨(R u32 Z1420 32),Z6618,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,Z7130,Z2217,Z2217⟩,⟨(R u126 Z3189 126),Z7736,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z650,Z5286,Z650,Z650⟩,⟨(R u96 Z1600 96),(R Z6785 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2340,(R Z7249 u74 74),Z2340,Z2340⟩,Z3654⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5778 u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1846,Z6891,Z1846,Z1846⟩,⟨(R u113 Z2615 113),Z7356,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4808⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4999,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1241 96),Z6314,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7042 u74 74) u89 89),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2996 u114 114),Z7590,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z475,(R Z5147 u127 127),Z475,Z475⟩,⟨(R u21 Z1471 21),(R Z6723 u68 68),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2236,Z7157,Z2236,Z2236⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7761,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z676,Z5374,Z676,Z676⟩,⟨(R u96 Z1652 96),(R Z6817 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),(R Z7269 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3762⟩,⟨⟨Z968,(R (R Z5986 u68 68) u89 89),Z968,Z968⟩,⟨Z1901,(R Z6912 u74 74),Z1901,Z1901⟩,⟨Z2673,Z7376,Z2673,Z2673⟩,Z4886⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5029,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1333 u18 18),Z6438,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2143,Z7061,Z2143,Z2143⟩,⟨(R Z3048 u127 127),Z7625,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z556,(R Z5221 u127 127),Z556,Z556⟩,⟨(R Z1515 u89 89),(R Z6745 u68 68),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2273 112),(R Z7187 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3434,Z7801,Z3434,Z3434⟩⟩,⟨⟨(R Z723 u74 74),Z5548,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6846 u68 68),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2410 48),(R Z7292 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z4056⟩,⟨⟨Z1014,Z6042,Z1014,Z1014⟩,⟨Z1934,(R Z6935 u89 89),Z1934,Z1934⟩,⟨(R (R (R (R Z2759 u50 50) u53 53) u62 62) u182 182),Z7421,(R (R (R (R Z2759 u50 50) u53 53) u62 62) u182 182),(R (R (R (R Z2759 u50 50) u53 53) u62 62) u182 182)⟩,Z4928⟩⟩,⟨⟨⟨Z336,Z5061,Z336,Z336⟩,⟨Z1385,Z6542,Z1385,Z1385⟩,⟨Z2183,Z7098,Z2183,Z2183⟩,⟨(R Z3101 u128 128),(R Z7710 u89 89),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5252,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1557 96),(R Z6764 u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,(R Z7220 u74 74),Z2315,Z2315⟩,Z3515⟩,⟨⟨Z766,Z5684,Z766,Z766⟩,⟨Z1809,(R Z6864 u68 68),Z1809,Z1809⟩,⟨(R u112 Z2473 112),Z7326,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4745⟩,⟨⟨(R u21 Z1104 21),Z6150,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1972 u104 104),(R Z6983 u89 89),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z7451,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,Z4946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32144 ok32144)
