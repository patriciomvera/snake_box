import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s15153 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 111061479882826) (lf 2113542) (lf 2113542)) (lf 8389107741) (lf 1810641) (lf 109961363914776)) (node (node (lf 1237015) (lf 3355738132) (lf 1237015) (lf 1237015)) (lf 12101460473106039095304) (lf 8523800631) (lf 119858310889516)) (node (node (lf 270353) (lf 1062960569982205990) (lf 270353) (lf 270353)) (lf 7583965201) (lf 3457297) (lf 119861129461846)) (node (lf 32439284441139) (lf 14832853195) (lf 3375457) (lf 9371927876426256826426))) (node (node (node (lf 110512261243017) (lf 675614713446580232) (lf 110512261243017) (lf 110512261243017)) (lf 4228309039) (lf 16644636840) (lf 109961632350236)) (node (node (lf 119307280507017) (lf 1062957271447273492) (lf 119307280507017) (lf 119307280507017)) (lf 120410416455883) (lf 1153058410315055288) (lf 109963242962996)) (node (lf 22542605918217) (lf 1786070) (lf 3359007) (lf 6346391609265000529936)) (node (lf 31339772698647) (lf 6241820749) (lf 3539313) (lf 882794047046451212))) (node (node (node (lf 112161729937549) (lf 76969169551372) (lf 112161729937549) (lf 112161729937549)) (lf 401441) (lf 138554371571884) (lf 109961766567966)) (node (node (lf 102265185861787) (lf 909809593067388950) (lf 102265185861787) (lf 102265185861787)) (lf 130306155323589) (lf 16980484285) (lf 119858981978166)) (node (lf 90673421238059478307602444) (lf 16577667287) (lf 3457325) (lf 7527046286976412385308)) (node (lf 3825639465) (lf 1826911) (lf 3359103) (lf 1107967979624341526))) (node (node (node (lf 82209907429036952849072140) (lf 1062926485658894348) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 9445588753034933305504) (lf 16175177937) (lf 112161460944936)) (node (node (lf 86441664369572614550798350) (lf 111055640772644) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 13893198023) (lf 2105593) (lf 138551887888456)) (node (lf 3288703017) (lf 8120901705) (lf 3424585) (lf 8043555122140730982430)) (node (lf 1531963) (lf 14967038111) (lf 112159850332176) (lf 108862456250406)))) (node (node (node (node (lf 1543626759) (lf 630578717172793352) (lf 1543626759) (lf 1543626759)) (lf 16980091067) (lf 1712289) (lf 117657945423896)) (node (node (lf 47832447000599) (lf 7784923156) (lf 47832447000599) (lf 47832447000599)) (lf 14564270279) (lf 140204444672183) (lf 139649520484396)) (node (node (lf 1319057) (lf 909834881834975282) (lf 1319057) (lf 1319057)) (lf 14027448465) (lf 3375385) (lf 139652339056726)) (node (lf 33538661834789) (lf 121510733373595) (lf 3490145) (lf 630578723279699976))) (node (node (node (lf 900812294652559497) (lf 74769341120520) (lf 900812294652559497) (lf 900812294652559497)) (lf 12819325111) (lf 62129722466349) (lf 117658213859356)) (node (node (lf 972878685320454280) (lf 693636808537489430) (lf 972878685320454280) (lf 972878685320454280)) (lf 1679437) (lf 17114554555) (lf 117659824472116)) (node (lf 101166882300040) (lf 14564368581) (lf 3522847) (lf 7526974227183351070744)) (node (lf 65424633258007) (lf 6241755165) (lf 3424633) (lf 88520215789582))) (node (node (node (lf 25840603766799) (lf 76973598736396) (lf 25840603766799) (lf 25840603766799)) (lf 1564849) (lf 17114456239) (lf 117658348077086)) (node (node (lf 119859250970779) (lf 909809595886157846) (lf 119859250970779) (lf 119859250970779)) (lf 130306960629901) (lf 1720445434923302974) (lf 139650191573046)) (node (lf 129754989961356) (lf 14967038151) (lf 3350935) (lf 9371783744745506291740)) (node (lf 8120639513) (lf 6376054863) (lf 3506559) (lf 88521021751322))) (node (node (node (lf 114908697059469) (lf 675618012786769934) (lf 114908697059469) (lf 114908697059469)) (lf 178126521434181) (lf 16175177937) (lf 131952670539816)) (node (node (lf 122606218076311) (lf 135247849472036) (lf 122606218076311) (lf 122606218076311)) (lf 13893165199) (lf 3260675) (lf 131955086458956)) (node (lf 7583703081) (lf 14564384969) (lf 3293515) (lf 8043681222930297585694)) (node (lf 11584834534455804051482) (lf 778333) (lf 131951059927056) (lf 141300800765990)))) (node (node (node (node (lf 1122313) (lf 639585917232857096) (lf 1122313) (lf 1122313)) (lf 12684992669) (lf 581671) (lf 138548666662936)) (node (node (lf 100066162573463) (lf 7784939540) (lf 100066162573463) (lf 100066162573463)) (lf 13490495625) (lf 136356019486902) (lf 113261375242286)) (node (node (lf 160532187643941) (lf 1062960569982206002) (lf 160532187643941) (lf 160532187643941)) (lf 16174948553) (lf 3162395) (lf 136355548954736)) (node (lf 64324987297813) (lf 14698504347) (lf 3244397) (lf 891801246032773128))) (node (node (node (lf 42334217707533) (lf 74770146443272) (lf 42334217707533) (lf 42334217707533)) (lf 12819292335) (lf 1639378441399271468) (lf 138548935098396)) (node (node (lf 50031738724379) (lf 891795194289356822) (lf 50031738724379) (lf 50031738724379)) (lf 59928551710733) (lf 16913219770) (lf 138550545711156)) (node (lf 19998916654) (lf 48934106488855) (lf 3309861) (lf 6641602569237720039448)) (node (lf 135252279746710) (lf 16980353243) (lf 3187075) (lf 10804838420))) (node (node (node (lf 96217938927759) (lf 909804095509151756) (lf 96217938927759) (lf 96217938927759)) (lf 1548465) (lf 17047339182) (lf 138549069316126)) (node (node (lf 85837127663781805736280076) (lf 84670180278298) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8707854109071898083468) (lf 2089183) (lf 117660227125306)) (node (lf 4228243495) (lf 16577650839) (lf 3473729) (lf 9298113862040845713436)) (node (lf 16711622839) (lf 6375989279) (lf 86871082516496) (lf 107762944606244))) (node (node (node (lf 7674638256168252850316) (lf 891790796242960398) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 14228750533) (lf 68727329169461) (lf 95669054717996)) (node (node (lf 8191075032088930599054) (lf 107756703334438) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5436465229) (lf 3350935) (lf 116562057658446)) (node (lf 11879702673) (lf 16711885013) (lf 3408207) (lf 9150566932148176764958)) (node (lf 1548349) (lf 663585) (lf 85772107743256) (lf 891820489163980868)))) (node (node (node (node (lf 40134926082057) (lf 74770146295816) (lf 40134926082057) (lf 40134926082057)) (lf 4228341815) (lf 16711753897) (lf 94568469331996)) (node (node (lf 84626873552489231146975240) (lf 129749620244500) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 50033081294923) (lf 13872528070710125068344) (lf 136351119769646)) (node (node (lf 3691307015) (lf 1108015258624950322) (lf 3691307015) (lf 3691307015)) (lf 14698602709) (lf 3391773) (lf 139654620758136)) (node (lf 1507509) (lf 6241869909) (lf 3441009) (lf 725162012774154252))) (node (node (node (lf 112710479126669) (lf 74774575726600) (lf 112710479126669) (lf 112710479126669)) (lf 17114325167) (lf 139104127393965) (lf 95668115193886)) (node (node (lf 102815008792731) (lf 882787994900414486) (lf 102815008792731) (lf 102815008792731)) (lf 114912724082829) (lf 14020102025498824769596) (lf 112162400469046)) (node (lf 3020201997) (lf 12617996333166656798742) (lf 3244331) (lf 6715326497336932417564)) (node (lf 3825655861) (lf 14832803997) (lf 3441021) (lf 135250735710228))) (node (node (node (lf 113260302041231) (lf 1062926485121548300) (lf 113260302041231) (lf 113260302041231)) (lf 1515681) (lf 13577380161132188794928) (lf 98967321215016)) (node (node (lf 8117414157133615939724) (lf 1107970178647736346) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 14027448523) (lf 1056889) (lf 113263120072776)) (node (lf 1450033) (lf 8120901719) (lf 3178821) (lf 9371927859933582409756)) (node (lf 12416524441) (lf 17114587355) (lf 98965710602256) (lf 135250735710244))) (node (node (node (lf 46731190542357) (lf 1107967979624251412) (lf 46731190542357) (lf 46731190542357)) (lf 14362935495) (lf 69827109511255) (lf 112161729380396)) (node (node (lf 1318945) (lf 7785037862) (lf 1318945) (lf 1318945)) (lf 7583965261) (lf 3547567) (lf 138552290541646)) (node (lf 16174686381) (lf 16711884953) (lf 3424599) (lf 7527109346167288709164)) (node (lf 4094074909) (lf 1827025) (lf 95667712540696) (lf 909835987185123398))))) (node (node (node (node (node (lf 1006706695) (lf 135250735710324) (lf 1006706695) (lf 1006706695)) (lf 12685107381) (lf 1810593) (lf 112160387203096)) (node (node (lf 17044108140551) (lf 107756703219732) (lf 17044108140551) (lf 17044108140551)) (lf 12101460473106039078920) (lf 69826975031351) (lf 131952938975276)) (node (node (lf 1319071) (lf 111058459639846) (lf 1319071) (lf 1319071)) (lf 14027448525) (lf 3490065) (lf 131955757547606)) (node (lf 168228903354419) (lf 1810651) (lf 3408225) (lf 9298113888429124780108))) (node (node (node (lf 92369178460297) (lf 675614714251886600) (lf 92369178460297) (lf 92369178460297)) (lf 4228309023) (lf 1941613) (lf 112160655638556)) (node (node (lf 119309428007063) (lf 107759924707348) (lf 119309428007063) (lf 119309428007063)) (lf 13826097355) (lf 17114833115) (lf 112162266251316)) (node (lf 10920724719606218145828) (lf 1744981) (lf 3440927) (lf 7526983229984559317008)) (node (lf 34638307680295) (lf 8389369941) (lf 3178869) (lf 891801246301208588))) (node (node (node (lf 112161730035853) (lf 882782497342128140) (lf 112161730035853) (lf 112161730035853)) (lf 96718788214909369626001440) (lf 17114734799) (lf 112160789856286)) (node (node (lf 119857371906203) (lf 82471157121046) (lf 119857371906203) (lf 119857371906203)) (lf 130306155323533) (lf 1153060608667254972) (lf 131953610063926)) (node (lf 103365905588364) (lf 14564384919) (lf 3162419) (lf 7822194192156302082076)) (node (lf 3825639449) (lf 6376087639) (lf 3383707) (lf 88521021112346))) (node (node (node (lf 82209907429036952849072136) (lf 78067875872782) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1613893) (lf 16175177905) (lf 113260972589096)) (node (node (lf 86441664369572614550765582) (lf 135247849373732) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 113813078204559) (lf 2105585) (lf 139651399532616)) (node (lf 3288702993) (lf 5973286937) (lf 3457353) (lf 8043564129339985739806)) (node (lf 4228341811) (lf 17114587343) (lf 113259361976336) (lf 108860308766758)))) (node (node (node (node (lf 2617368583) (lf 630578717978099720) (lf 2617368583) (lf 2617368583)) (lf 12685058221) (lf 9445732885817342951584) (lf 119856968712216)) (node (node (lf 47832447049751) (lf 3355754516) (lf 47832447049751) (lf 47832447049751)) (lf 13490512009) (lf 136905775308983) (lf 98967723868206)) (node (node (lf 29140078370853) (lf 107759924707378) (lf 29140078370853) (lf 29140078370853)) (lf 14027432137) (lf 3408153) (lf 131956025983066)) (node (lf 29140480991253) (lf 14832853147) (lf 3514795) (lf 725157614459142152))) (node (node (node (lf 1155085) (lf 74770146426888) (lf 1155085) (lf 1155085)) (lf 12819325103) (lf 68726792233005) (lf 119857237147676)) (node (node (lf 1269787) (lf 693636809342795798) (lf 1269787) (lf 1269787)) (lf 59928551710789) (lf 17047716058) (lf 119858847760436)) (node (lf 3959808045) (lf 14832804037) (lf 3178789) (lf 8043483061248158040088)) (node (lf 65424633159703) (lf 8389369885) (lf 3449251) (lf 882794047180668942))) (node (node (node (lf 43432789811215) (lf 76969169682444) (lf 43432789811215) (lf 43432789811215)) (lf 1564833) (lf 17047617742) (lf 119857371365406)) (node (node (lf 15944730714125) (lf 1107967979625021462) (lf 15944730714125) (lf 15944730714125)) (lf 8707854109071898132676) (lf 14093889002893308837950) (lf 109963645616186)) (node (lf 1433647) (lf 14967038103) (lf 3375425) (lf 7822338307344378200092)) (node (lf 12416639157) (lf 8523604055) (lf 3539327) (lf 1107974029354909722))) (node (node (node (lf 114910844559503) (lf 78067876003854) (lf 114910844559503) (lf 114910844559503)) (lf 178126521466949) (lf 68727597867093) (lf 136350717116456)) (node (node (lf 122606218076303) (lf 909835981346619428) (lf 122606218076303) (lf 122606218076303)) (lf 14966972559) (lf 3293443) (lf 136353133035596)) (node (lf 7583703057) (lf 16711885015) (lf 3342667) (lf 8043699237328807100446)) (node (lf 12685107355) (lf 778329) (lf 136349106503696) (lf 141303082745894)))) (node (node (node (node (lf 22541666230281) (lf 639585921662042120) (lf 22541666230281) (lf 22541666230281)) (lf 16980091053) (lf 16712081609) (lf 139648178307096)) (node (node (lf 117658348617879) (lf 135247849373716) (lf 117658348617879) (lf 117658348617879)) (lf 14027399305) (lf 139654554370230) (lf 116559910174766)) (node (node (lf 160532187676709) (lf 111058459639858) (lf 160532187676709) (lf 160532187676709)) (lf 14027399313) (lf 3277083) (lf 138554572243056)) (node (lf 12617973941) (lf 1794203) (lf 3285391) (lf 909815644542287880))) (node (node (node (lf 42334217805837) (lf 882780298319020040) (lf 42334217805837) (lf 42334217805837)) (lf 12819292319) (lf 139104396091597) (lf 139648446742556)) (node (node (lf 50031738740763) (lf 909809593067274262) (lf 50031738740763) (lf 50031738740763)) (lf 59928551661581) (lf 17047437498) (lf 139650057355316)) (node (lf 1417261) (lf 65426915254295) (lf 3424553) (lf 7527046284777389129752)) (node (lf 1107989974287310998) (lf 14832853149) (lf 3375485) (lf 107762944606228))) (node (node (node (lf 113810124972175) (lf 1062926485121449996) (lf 113810124972175) (lf 113810124972175)) (lf 1548449) (lf 1974385) (lf 139648580960286)) (node (node (lf 85837127663781805736230924) (lf 1107970178647638042) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1695823) (lf 2089151) (lf 119859250413626)) (node (lf 3154436111) (lf 9076798002144061472918) (lf 3506497) (lf 8855419025868775440412)) (node (lf 12416622761) (lf 8523603999) (lf 92368640737296) (lf 108862456250404))) (node (node (node (lf 7674638256168252850312) (lf 9076689875064563744782) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 47834058006599) (lf 1675407239156768820) (lf 98967589650476)) (node (node (lf 8191210140627843104918) (lf 108856349179942) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436465225) (lf 3449251) (lf 117661569302606)) (node (lf 16174686383) (lf 14564368537) (lf 3457359) (lf 9298140884738121613342)) (node (lf 4094124085) (lf 106390194915959185433296928) (lf 86871619387416) (lf 1157533969039278148)))) (node (node (node (node (lf 92919001391241) (lf 74774575480840) (lf 92919001391241) (lf 92919001391241)) (lf 4228341807) (lf 16644964552) (lf 98966515908636)) (node (node (lf 84628054252200188107210772) (lf 7785037844) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 181424653697099) (lf 16712130777) (lf 139649654702126)) (node (node (lf 1384489) (lf 135247850012722) (lf 1384489) (lf 1384489)) (lf 14631485652) (lf 3440925) (lf 7526956208386795044880)) (node (lf 1540277) (lf 6241869901) (lf 3457393) (lf 725164211797442572))) (node (node (node (lf 112711552868493) (lf 1107960283043086344) (lf 112711552868493) (lf 112711552868493)) (lf 17114325151) (lf 138554573168844) (lf 98966650126366)) (node (node (lf 120407194837147) (lf 891795194289373206) (lf 120407194837147) (lf 120407194837147)) (lf 112713566560397) (lf 14020102025498287898684) (lf 113261912113206)) (node (lf 7315234853) (lf 12618104422856315822102) (lf 3260715) (lf 7526983236581629083676)) (node (lf 3825655849) (lf 16980353229) (lf 3473789) (lf 725164212468531222))) (node (node (node (lf 113261375783055) (lf 76973598982156) (lf 113261375783055) (lf 113261375783055)) (lf 2105529) (lf 1657395039200477232) (lf 100066832859176)) (node (node (lf 1302559) (lf 7453376403172240179226) (lf 1302559) (lf 1302559)) (lf 14027448519) (lf 1056881) (lf 116561655005256)) (node (lf 3288719405) (lf 5973401625) (lf 3227973) (lf 8043537107742221467678)) (node (lf 16711622825) (lf 14967070879) (lf 100065222246416) (lf 107762944606246))) (node (node (node (lf 46732801155093) (lf 84664945688596) (lf 46732801155093) (lf 46732801155093)) (lf 14362984647) (lf 69827109511223) (lf 113261241024556)) (node (node (lf 270367) (lf 135247849472038) (lf 270367) (lf 270367)) (lf 5436448785) (lf 3293453) (lf 139651802185806)) (node (lf 11879653521) (lf 1794139) (lf 3359067) (lf 8043699252721969889338)) (node (lf 8389107765) (lf 2105567) (lf 98966247473176) (lf 1157536168196784198))))) (node (node (node (node (node (lf 1543577607) (lf 630578715964833800) (lf 1543577607) (lf 1543577607)) (lf 12685107373) (lf 1777873) (lf 113259898847256)) (node (node (lf 30238650343447) (lf 111055640756244) (lf 30238650343447) (lf 30238650343447)) (lf 13490512069) (lf 7986667575) (lf 136350985551916)) (node (node (lf 1319069) (lf 129750157590566) (lf 1319069) (lf 1319069)) (lf 14027448521) (lf 3178773) (lf 136353804124246)) (node (lf 168229171789875) (lf 14832853147) (lf 3440993) (lf 88520082333708))) (node (node (node (lf 109961364504713) (lf 675614718681071624) (lf 109961364504713) (lf 109961364504713)) (lf 8523341879) (lf 68727060930637) (lf 113260167282716)) (node (node (lf 972878685320454294) (lf 111058459639828) (lf 972878685320454294) (lf 972878685320454294)) (lf 14631403723) (lf 17114833083) (lf 113261777895476)) (node (lf 10920724719606218145800) (lf 64327135043605) (lf 3473695) (lf 8043492064049366286352)) (node (lf 30239992635415) (lf 6241820701) (lf 3277173) (lf 909815644810723340))) (node (node (node (lf 918828892453732493) (lf 909804095509004300) (lf 918828892453732493) (lf 918828892453732493)) (lf 1564861) (lf 17114734767) (lf 113260301500446)) (node (node (lf 981886983952629915) (lf 1107967979624480790) (lf 981886983952629915) (lf 981886983952629915)) (lf 121509793800333) (lf 2089087) (lf 136351656640566)) (node (lf 129754989985965) (lf 119311441649815) (lf 3277107) (lf 7895981168451274506268)) (node (lf 8120639541) (lf 6376087631) (lf 3441023) (lf 891801247240732698))) (node (node (node (lf 82209907429036952849055752) (lf 1107963581577723918) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 46734412161093) (lf 1974481) (lf 117659019165736)) (node (node (lf 87421577519247) (lf 111055640870948) (lf 87421577519247) (lf 87421577519247)) (lf 13893197967) (lf 3162371) (lf 116561923440716)) (node (lf 7583703085) (lf 8120901657) (lf 3162443) (lf 8043600158137004769310)) (node (lf 4228341787) (lf 14966972575) (lf 117657408552976) (lf 141300532297766)))) (node (node (node (node (lf 2617434119) (lf 639585916293333000) (lf 2617434119) (lf 2617434119)) (lf 12685058205) (lf 974919) (lf 131951596797976)) (node (node (lf 118208171548823) (lf 108856349081620) (lf 118208171548823) (lf 118208171548823)) (lf 14027399365) (lf 139654621749462) (lf 100067235512366)) (node (node (lf 1315079681447624741) (lf 909835981346619442) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 16174948557) (lf 3424537) (lf 138553095848026)) (node (lf 64324987412517) (lf 1827035) (lf 3539297) (lf 74775447896072))) (node (node (node (lf 24740957921293) (lf 74774575611912) (lf 24740957921293) (lf 24740957921293)) (lf 12819325087) (lf 1639378441600868396) (lf 131951865233436)) (node (node (lf 32437673631771) (lf 9076491721079005593622) (lf 32437673631771) (lf 32437673631771)) (lf 42336231399437) (lf 17047716026) (lf 131953475846196)) (node (lf 19998818348) (lf 120960776315076) (lf 3227941) (lf 6641539518842936737816)) (node (lf 104465954168982) (lf 14832853205) (lf 3473785) (lf 88520752545812))) (node (node (node (lf 43433863553039) (lf 1062926485121433612) (lf 43433863553039) (lf 43433863553039)) (lf 2105535) (lf 17047617710) (lf 131951999451166)) (node (node (lf 85835946946058649289785356) (lf 84665751093274) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 8117504253868195217548) (lf 2089207) (lf 113262180548666)) (node (lf 3288719399) (lf 16577650887) (lf 3408193) (lf 8043699236229295472668)) (node (lf 12416639145) (lf 6376054815) (lf 83572547584016) (lf 10804838436))) (node (node (node (lf 114908697043081) (lf 882783596853903374) (lf 114908697043081) (lf 114908697043081)) (lf 13691846853) (lf 68727597867061) (lf 138549740404776)) (node (node (lf 122606218043535) (lf 111058459639844) (lf 122606218043535) (lf 122606218043535)) (lf 8191291231262545068174) (lf 3318163) (lf 138552156323916)) (node (lf 11879702701) (lf 14564384921) (lf 3457357) (lf 8043744273325080887326)) (node (lf 12819325083) (lf 778321) (lf 138548129792016) (lf 107762944606258)))) (node (node (node (node (lf 40133852274697) (lf 74769206771720) (lf 40133852274697) (lf 40133852274697)) (lf 16980091037) (lf 16712081577) (lf 86871887822876)) (node (node (lf 117659959230615) (lf 107756703334420) (lf 117659959230615) (lf 117659959230615)) (lf 7969930299079227113608) (lf 2039929) (lf 117659421818926)) (node (node (lf 30239724216359) (lf 1107996566926999602) (lf 30239724216359) (lf 30239724216359)) (lf 16174948497) (lf 3326235) (lf 139654083887216)) (node (lf 12617973941) (lf 14698504347) (lf 3375473) (lf 725157614727577612))) (node (node (node (lf 1207006484530167821) (lf 1107960283042988040) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 17114325175) (lf 139104396091565) (lf 92369580261406)) (node (node (lf 1270064576834273307) (lf 1107967979624366102) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 100344827939109294114947084) (lf 2072701) (lf 102266795671606)) (node (lf 3288703013) (lf 65427317907479) (lf 3522857) (lf 6862999526919656341528)) (node (lf 135252682399894) (lf 14832804045) (lf 3391869) (lf 108862456250388))) (node (node (node (lf 113811198713999) (lf 76973598883852) (lf 113811198713999) (lf 113811198713999)) (lf 2105533) (lf 1657395039200706640) (lf 94569274638376)) (node (node (lf 990879889489084556) (lf 891797393312727066) (lf 990879889489084556) (lf 990879889489084556)) (lf 12322848423588720623630) (lf 1056895) (lf 136351925076026)) (node (lf 11879702671) (lf 1777753) (lf 3522881) (lf 9150566931048665137180)) (node (lf 12416622745) (lf 14967070935) (lf 94567664025616) (lf 141300532297764))) (node (node (node (lf 7674638256168252833928) (lf 82465922400276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 118211393167559) (lf 1675407238955171892) (lf 100067101294636)) (node (node (lf 8191210140627843104910) (lf 111055640870950) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 7583965263) (lf 3482023) (lf 131955220676686)) (node (lf 11879686313) (lf 16711885001) (lf 3539279) (lf 9371927861033094037534)) (node (lf 4094124061) (lf 1827037) (lf 92369177608216) (lf 909834887673495620)))) (node (node (node (node (lf 110511187435657) (lf 1107960283042840584) (lf 110511187435657) (lf 110511187435657)) (lf 4228341791) (lf 16644964520) (lf 100066027552796)) (node (node (lf 84628054252200188107210760) (lf 135247849472020) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 181425459003467) (lf 16712130745) (lf 100067638165556)) (node (node (lf 26940786663461) (lf 909835984165224518) (lf 26940786663461) (lf 26940786663461)) (lf 1753300) (lf 3473693) (lf 5829873768000938803216)) (node (lf 12617973941) (lf 8389369947) (lf 3482023) (lf 88520081588236))) (node (node (node (lf 94568470151309) (lf 76968230027276) (lf 94568470151309) (lf 94568470151309)) (lf 516129) (lf 138554573168812) (lf 100066161770526)) (node (node (lf 120409073885339) (lf 1107967979624382486) (lf 120409073885339) (lf 120409073885339)) (lf 121509793849485) (lf 114852675792886373586534460) (lf 116560447045686)) (node (lf 7315234829) (lf 103367511432038939215052822) (lf 3309867) (lf 9371657643955939688476)) (node (lf 3825655833) (lf 16980353181) (lf 3506557) (lf 88520752775190))) (node (node (node (lf 927837191354318991) (lf 8707745985290935238668) (lf 927837191354318991) (lf 927837191354318991)) (lf 1450145) (lf 13577380161132188794928) (lf 102265856147496)) (node (node (lf 17044242358287) (lf 107756703236132) (lf 17044242358287) (lf 17044242358287)) (lf 114912858267791) (lf 2105599) (lf 117661166649416)) (node (lf 3288719401) (lf 5973385289) (lf 3293509) (lf 6862963501421172195358)) (node (lf 16711622809) (lf 14967038159) (lf 102264245534736) (lf 141300398063654))) (node (node (node (lf 46732801187861) (lf 84670180179988) (lf 46732801187861) (lf 46732801187861)) (lf 1646665) (lf 66528440148023) (lf 116559775957036)) (node (node (lf 270365) (lf 891820483057057830) (lf 270365) (lf 270365)) (lf 7583965257) (lf 3408145) (lf 117661971955796)) (node (lf 16174686377) (lf 51133398212635) (lf 3391835) (lf 9150566947541339553850)) (node (lf 4094009373) (lf 1826977) (lf 100065759117336) (lf 1157554859894734918))))) (node (node (node (node (node (lf 2617319431) (lf 630578717038575624) (lf 2617319431) (lf 2617319431)) (lf 12685107357) (lf 1777825) (lf 116558433779736)) (node (node (lf 47830836387863) (lf 129749620129812) (lf 47830836387863) (lf 47830836387863)) (lf 14027399367) (lf 140204444672215) (lf 138550008840236)) (node (node (lf 1319065) (lf 135247850012710) (lf 1319065) (lf 1319065)) (lf 16174948559) (lf 3277077) (lf 138552827412566)) (node (lf 168229171806259) (lf 14832853195) (lf 3473761) (lf 17247289377))) (node (node (node (lf 109962438312073) (lf 9076473698983914684424) (lf 109962438312073) (lf 109962438312073)) (lf 8523341855) (lf 68727060930605) (lf 116558702215196)) (node (node (lf 7969822190145161576584) (lf 129750157590548) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 14631420107) (lf 16980336827) (lf 116560312827956)) (node (lf 12416524425) (lf 102762974726248130400518164) (lf 3490079) (lf 6715317487938654404632)) (node (lf 65424633258023) (lf 8389369933) (lf 3252619) (lf 1107974028415385612))) (node (node (node (lf 1171471) (lf 1062926485121302540) (lf 1171471) (lf 1171471)) (lf 1564857) (lf 16174932143) (lf 116558836432926)) (node (node (lf 119859250954395) (lf 9076689879462610255894) (lf 119859250954395) (lf 119859250954395)) (lf 130305886822541) (lf 1720445434923499582) (lf 138550679928886)) (node (lf 129754184654988) (lf 135804250415255) (lf 3391803) (lf 6862999529118679597084)) (node (lf 3825541145) (lf 8523604059) (lf 3473791) (lf 909815645750247450))) (node (node (node (lf 79724190736521) (lf 5682272792713718054926) (lf 79724190736521) (lf 79724190736521)) (lf 178125984563269) (lf 1974449) (lf 119858042454056)) (node (node (lf 105014032031895) (lf 129749620244516) (lf 105014032031895) (lf 105014032031895)) (lf 14966972615) (lf 3252619) (lf 119860458373196)) (node (lf 3288670225) (lf 14564384981) (lf 3244363) (lf 9371783745845017919518)) (node (lf 3959840795) (lf 17114587295) (lf 119856431841296) (lf 111061479538726)))) (node (node (node (node (lf 4764917767) (lf 639585916427550728) (lf 4764917767) (lf 4764917767)) (lf 16980091061) (lf 974887) (lf 136349643374616)) (node (node (lf 118209782210711) (lf 129749620146196) (lf 118209782210711) (lf 118209782210711)) (lf 114912455598217) (lf 139654621749430) (lf 102266258800686)) (node (node (lf 160531650773029) (lf 1107994367903711282) (lf 160531650773029) (lf 160531650773029)) (lf 14027432081) (lf 3490073) (lf 139652607492186)) (node (lf 64324987412501) (lf 1794251) (lf 3178861) (lf 882794046778015752))) (node (node (node (lf 42333143965709) (lf 1107960283042971656) (lf 42333143965709) (lf 42333143965709)) (lf 17114325179) (lf 1639371844329504812) (lf 136349911810076)) (node (node (lf 50029859676187) (lf 82465922514966) (lf 50029859676187) (lf 50029859676187)) (lf 51132458688525) (lf 139654889947322) (lf 136351522422836)) (node (lf 19998916652) (lf 1761367) (lf 3260709) (lf 8043492068447412797464)) (node (lf 135252682408119) (lf 14832853197) (lf 3506553) (lf 88521021014036))) (node (node (node (lf 43433863667727) (lf 76973598867468) (lf 43433863667727) (lf 43433863667727)) (lf 1548473) (lf 16107815086) (lf 136350046027806)) (node (node (lf 85837127663781805736280084) (lf 882790193923670042) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8707854109071898132620) (lf 17114783967) (lf 116560715481146)) (node (lf 3288719375) (lf 14430036119) (lf 3440961) (lf 9298077833243826683932)) (node (lf 12416639129) (lf 8523604047) (lf 85771570872336) (lf 17247289380))) (node (node (node (lf 7674566190327676371080) (lf 882783596854001678) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 14228717765) (lf 66528305913909) (lf 139649252048936)) (node (node (lf 122608365592727) (lf 129750157590564) (lf 122608365592727) (lf 122608365592727)) (lf 1712209) (lf 3326211) (lf 139651667968076)) (node (lf 11879702697) (lf 14564368585) (lf 3359055) (lf 8855419026968287068190)) (node (lf 104466222637210) (lf 778273) (lf 139647641436176) (lf 135247849472033)))) (node (node (node (node (lf 40134926016521) (lf 74769340989448) (lf 40134926016521) (lf 40134926016521)) (lf 1564735) (lf 16174882985) (lf 92369446043676)) (node (node (lf 117659959279767) (lf 111055640870932) (lf 117659959279767) (lf 117659959279767)) (lf 1663051) (lf 13872528070710259286072) (lf 131953073193006)) (node (node (lf 3691323431) (lf 129750157590578) (lf 3691323431) (lf 3691323431)) (lf 8855378520966094717072) (lf 3375389) (lf 138555109113976)) (node (lf 12617973941) (lf 1810525) (lf 3408241) (lf 76974471151628))) (node (node (node (lf 95118293082253) (lf 891787497708077064) (lf 95118293082253) (lf 95118293082253)) (lf 12819226783) (lf 132507057627309) (lf 94568603549726)) (node (node (lf 1270064576834289691) (lf 82466727837718) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 100344827939109294114897932) (lf 14020102025498824900668) (lf 109963377180726)) (node (lf 4094009381) (lf 65426780905495) (lf 3162411) (lf 6346391615862070296604)) (node (lf 1515577) (lf 16980353237) (lf 3416479) (lf 111061479538708))) (node (node (node (lf 95668115996815) (lf 1107962482066243596) (lf 95668115996815) (lf 95668115996815)) (lf 1515697) (lf 1657395039200706608) (lf 95668786282536)) (node (node (lf 990895282853224602) (lf 84670180376602) (lf 990895282853224602) (lf 990895282853224602)) (lf 12322848423588720590862) (lf 1056893) (lf 139650460008506)) (node (lf 104465417232526) (lf 5973401673) (lf 3547567) (lf 9298140883638609985564)) (node (lf 16711622837) (lf 14967070927) (lf 95667175669776) (lf 111061479538724))) (node (node (node (lf 29139004497941) (lf 82471156891668) (lf 29139004497941) (lf 29139004497941)) (lf 13826064583) (lf 2023543) (lf 109962706092076)) (node (node (lf 8191210140627843072142) (lf 129749620244518) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 5436448841) (lf 3514795) (lf 136353267253326)) (node (lf 11879686289) (lf 14564270233) (lf 3391829) (lf 7822230229749414133804)) (node (lf 4094074925) (lf 1827033) (lf 94568200896536) (lf 107762944999492)))) (node (node (node (node (lf 110512261177481) (lf 675614713312362504) (lf 110512261177481) (lf 110512261177481)) (lf 8523341883) (lf 16107765928) (lf 102265050841116)) (node (node (lf 84628054252200188107194376) (lf 909834881834975252) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 181425459019851) (lf 16711884985) (lf 102266661453876)) (node (lf 31338833174565) (lf 1786068) (lf 3490077) (lf 7822122127965194256400)) (node (lf 1499191) (lf 6241869853) (lf 3506545) (lf 88520081686540))) (node (node (node (lf 112160656195725) (lf 76968364245004) (lf 112160656195725) (lf 112160656195725)) (lf 1056831) (lf 131957301805228) (lf 102265185058846)) (node (node (lf 120409073901723) (lf 891795194289471510) (lf 120409073901723) (lf 120409073901723)) (lf 130305886871693) (lf 16980484317) (lf 117659958689846)) (node (lf 59926403915789) (lf 14564384967) (lf 3326251) (lf 6641602571436743295004)) (node (lf 8120639543) (lf 9298154428528259072156) (lf 3539325) (lf 88520753315862))) (node (node (node (lf 113261375897743) (lf 882782500563746828) (lf 113261375897743) (lf 113261375897743)) (lf 2105521) (lf 1974509) (lf 109962437656616)) (node (node (lf 86441664369572614550798358) (lf 108856349081636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14027448463) (lf 2105597) (lf 136352864600136)) (node (lf 3288719377) (lf 5973385241) (lf 3342661) (lf 7527046288075924013086)) (node (lf 9150418326558640242840) (lf 17114587351) (lf 109960827043856) (lf 108856349081633))) (node (node (node (lf 1243039680132513813) (lf 2550431764) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 44535120437257) (lf 8523800663) (lf 117659287601196)) (node (node (lf 270361) (lf 909834881834975270) (lf 270361) (lf 270361)) (lf 5436416017) (lf 3440913) (lf 138552693194836)) (node (lf 16174686353) (lf 12765570287955624935450) (lf 3318163) (lf 9298140900131284402234)) (node (lf 8389107757) (lf 1810649) (lf 102264782405656) (lf 1107994370789785670))))))
set_option maxRecDepth 524288 in
private def p15153 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14f429b85690a220a6c14e842f05e60f141cc8591123d086e1ae81c1055604ec097812d03e6086c17e815d0aca153c14d829d04fe0f141cc855488630aac2c2813b025a04bc155894504fa09dc13c82d305b60cfc14d85650a220bf421880f90f0e16922c2c53d0aba15a413385a3053509d60d38822800704ec00187750a6214b42b489210b0a04bc206840f03c223f43f287e10b1a0aa4138826d06520a3413a4775881e1dd2419c41f0836076c25042758b4a09d23bac0030276103444645a587060e34205427589660c841ef840b06560c7a001c003069e09d429e8569081e1dd445c85a504ee0ba4436800909d5169614585a510651dd6142827705a624c413642758276108c097840f03c20d3c1a4833f04ea09dc16d82e90eea1f6c3ee840b070612cc25884d3077a03dc0628933119d1dd61a4833f0eea09bc18c832b0962130c129840a84eb0d2419f8275050e0a144a487db08160c6e1c184b1076e0c7a001c13b04f609e4182896905120a2c174831b0a7a103c436800310650c6e09781e105ce103c3ed87dd08160e0c18d83b7096125ce3a4826692e3063445142fd843614ac2ac85110226043c133842f03e607040ae82fd0acd13c6278812c92df0484087458d827616324b6c4f30b8925ae2b983f292d30a1413c48df881a237a446c8f30226062c446496786d612822d3c27d0b4d2516155826709ce156a3a4c55900011cf60e780928b87054c0964431825e10c40f089688007000c27545b78b36116a0f6c1eb03da09822d8c4d10895160e2c185428b570b1413845a78556099a2d2c00509d5139e49084e70b0a1636096829b085e052c2c645a384fa0b4c13b459d83ce14ea2c9c569053d16462cd83f2819b03f4066458b85fe259a285c0fd0e910d7e1af850a8b0303f439e44f789b213da2bfc4d71289152626c85808933136424c449789b2125a068c0fd01a1033e07e80ce81a703f406944c989aa1322263c4d5098d12de26b84b680cb040403240618202018222bc4db08ad115626d8454813f03fc04f409b81fe026a04cc0ff0131027607f809c8973135c25c44bd89ae12f225dc4d70975116626d84588a4f162c29344ef8a9213ba28ac5490a2913ee2bf84fa8ae716742b9456d8b3a15b22a0c59d0a8115e62d585788ac316ac2b0457d8b6e15f22a3c5b70a8d15ee2e1857a8b0f164c2d245138b26144a283c5930a0d16162d385908b0716c42d143f38b0e0fca2a9c58507e515462c183f28487154c12144e58aa2090a000c4e5000113be277800081bf03ec06f40e181f60382031c10100c5038e07d80e288bb0bf422e494f87c2253a3acc1010eb1254626d895080eb042403a406f821201ba039c10900e501c6084807081ab041406a40d9820a036207bc10301ed03ce08180f2923f136c48f40a9820e02a2052c1070149130e26f84c28943138425040f1820603c207ac10301e9259608489648a9f0494121854f0a6716ac299453b830e14ec0974969896a12c22c6c45305a6113a2aac24307e616342aa454b8a96090a2abc2430aae15522a2c187026214ee29d854489d313a4000410d831a04324b3c01502c600b427f445d89b605a422e4965862a05fc039496386160ebc205445b89b6116a4a7c107011a03da4a2c20109751e061b483dd060a102a280c3f30a02038a2a6c1fb09ae056c21589450a9a1e02494c0fd03fa00b4069478189ae0e8c23884bc8eeb138c270892885770aec01f450b80f20e9428547678b3e140e2c585028eb305ac18080608e930eac4a785af097913de07f81c906ca13dc04d473d8756080425e80cf0b5f16f428fc58b0a3d15362da854c8a5314a43ac874901661cf2294c5af0ece02bc3c044f989f214a22d7c0b1015a1dd2287c28504dd13de28784f70b5e1262285c0ff0a152586121809d0a9e14362d5850c92bf153c121495d89ba138c4adc2e9089515de271857689ff03fc04f80650a1a16ac27f49598b5e255e2c5850e929f0804069458188da253a280c5210b0113d627a850092ab1654290c5c30a41142e04f850b01a52536148826c8b5b2534088451984ce2534087450b8a3216dc285459b89ea166a2b1c5ad0b3a158a29ac4f90a69254e27184e1083525460b5830108b9253e0fd84bc8b6b16dc2da494d8a6215762bf855c9297138c26f843a9293138c26e844a928f0d3c13d43e389ba0f8c2054945844206e4121457789ba113206bc10501ad0c9e1f98577064d250e1f9858f0b8216024a0c257048e055a1fdc3fb07fa098249fc3ad075e09c249ec54d048524ee173840a8b530694449458d89f21632279c4f30b5124d61f985190b6e160a066c935019915de2c185b70aed162627b858907e524e61fb82ec926f090c2c7854b0b83170c2e049358a3e090c27b85529267079c478453b8b2614ea498c2a9053524be14d8923924604ba053c107014d24b626684929257133422544cb89aa0f3c265458f89aa132a2b7c5b70a31159e26d845b0a7f090c2cd859d0aa114e62e1856e8a2316c42c744ed89da04c2278c4f10a7d13b629e84eb800213b427544e78b4e159a05ac539021e139c296407f819602d403f85110a0b16c42824929850a106a493c0cb00fd14ae2d8852a830b06340c249258b261512491c53d0ad315fc2b445598b621562490c5a70a71247e17e816908b5) (ReplayFast.packedGroup 6 0x1dfc39f82a68a8314ac2a181848a7f161c2974507857a0982233c46702ad0b86170850681f303fc07c4529820214fa0e3c101038d142e1b985a48a0b03ec39c414984320522272c1f30ecd12be1b1858a87d70804285430183fe1d7217dc4d70b0103161b280c484d30eac13442b7875615fa148c23b10d9090e1b5877880eb0c5403a421b83ba1d020f2c3770a9d057e0b68156829307cc0dc84e48283095c1288192818b072424b409f82060414062809f028202cc05886148283027c0628141015e041430f4141820618fa07cc3650392258204fc1050c56031436980f90282079404f41418212040c06286d3015a1c943b8810509b6135c3a98773086610d43b58045005e1e1207cc1090206031436980ad0e4a057c0b587630ea611140848103018a1b4c056872502d61d4c3b8810502c60a4421a84ae813f040c06286d3015a07d439580f9020a027c1f5835b06ca0d8c3b685ad0ed2252c3ad85290aae254a04fc103018a1b4c056872b013e06f40e487650b5a086c259409f8212040c06286d3015a1c940fa872b0ee2108c07c810509ca155c49e82430a8215b42cd85bf0ade027c17d89490282155439783a90b1a10cc29f87528283031436981f50ee2108c1f484590ea6050425d85048283042408180c50da602b439281f50e561dc42118105086a10cc148876b005a05044948149056d0bee0848103018a1b4c056872503ea1dc4211810505f60c042c6875308661d842824753820604143a980ad0edd16b606287550ef914160628103020a16b2000c9270a0a00023aac103020a1d52062c95b0206041406287c30f95257622f841a92b71334259453f82d60c0429f816b08b1251e2d780d08b8f171c096425584aa0192492c2e51249071e0e3894692af070c1af47718ee212c213fc15304fd1f0e20787c28b8f052c02b419d84b2094c0ce45b7899216dc2e3472787a61c9a04fc9570a060d8c04f475b8206071c20c875a92a7101c12c85cb0b1e11dc250494b880e096424384a09293071c0b380130486251c28189488437101c244821a813f005417f809f1293032c03249478026059c46e809e8ee3100c12984c2867715e419d47558eaa02b43b8472f815a0eac3b9472b82060414083872f015a1caa4a2c4f509c9250e1d980d6821f04e4087493b81760ecc06c493384f20c1413d4931842605b40a14787828e19e239fc30309c60c843c3831e8a0f0d3413d41138272249c08985070a5d1cc608281070e6201e439f49258212040c02c42e38212040c1718058924709f401249218242146248fc4110f8523f63e2840d0f95237e08d842091bb14344af44b987a6089c0704269840212e20a4c07900ee09a20a3c14704a2052245cc02700460da41898260911b05ac180845a90db0f9c07b486b84760f9c07a47fd88da230a3f4c3d50fd1156e1f0855a8a2b14542b547fb876a09823f9c01b01511fae1c783208fd30da426e47e5840e02f406b47e387c203da3efc3e507ce11423eec175040a066a3d8c7c301961ec2014c27d00511f56084810300ad1f3e1f080f08f0f0d9c1ee82608f031334246477f871e0a923bdc44b00aa11323bcc48b04351d36213874c8eeb0d4418e4767843206e449e4761875616d425d475d875600cc215875781a216bc25d474d82ca11623a4c37903ba02a203ac17f00e91d061bc80a48b4b0294054894d065a0d441d683208b0b117c2c282390895161622f844e89c70ebc1da831e849b09342d241ed849a07b226ec24d12c5102e126878084c30934205419b849a09820ccc19b049e0662126c24d09c613742c2844c8b5b1d243b942698b5a09a239cc3d3044e250a393c2270991168e39c80870e4d16363a6876b015a1dea2bbc393018513863bc8741015a1d7a148c7370ec202c43ae425f895602fc256425b80ce009212ac4f50a3909362c6824c80c7116c3b38062849b15dc12684e309ba2524226814b05a6095427184e104be096c20e841b082204a43fe87d5052204ec3f982ab04fd15de2bb824c8b23052c13f457784aa1fac27184e1083609f420e811b04be096c3e7812902760a442d187dc849b09344ae8590849b097c12681570aed1d263bf80ad0ead168e1558518830724940c144df92460a7212ac25504fa254a12ac4e309be097c12a85a3087a10ec16381428b4f064408845a389c6138426f841d023616344a5843d055204cc2d185190f9e10443ea45a38fe610443ee45938ab214da2c8c7fb08221fa213fc27f053516362bb84e309ba097c126895b02ad161627184dd04be09340ab82e5089502d605a812e8aa316d42a8456992a21d9c3ac455f8b2614f22adc23701e9153e01081d9015114b61c9831e89e309f420f44e78462073c0d744318b6a24f2217c22d03dd0e661c98320869f0e4c259432b89a606ba194c37301490bf6279849885d3001c277427f89e215aa135c2ab04d5061e0c3892509d1086e0e884a0836b0b6c1438276836306d412381b08007103c10d800311bd086e2078003043609fc46e42858e9209aa13fc2ab04fe0a6c1698277128e0a2c2d388af1052157c00284ee84ff15942b585590b4e09dc13c82e9069e21ac457800909dd086e3e687cf050a09bc13b832b06520b6c49d40038276000c155840d081e10c43f187df09ce2514296855b0226043c135835d0436)) (q (ReplayFast.packedGroup 6 0xd4c18e400584a6092c3b6800512d20c642874009800a0d4412c8109020a092c0d68009057600a401a82e10edd00d6125892506a209640d6802904a607bc04f837b000a041408482bb032e10443d84029800e040c08281070c3a17c40428614801b176c08a85d680130014006827105520024129824b03de027c1bd839109de15ac0148411053a1f9a014c29d0ff10036129824b03de027c1a88259035a0c644964009800a0d344b4400580ba030c002802900ba0024129824b03de09dc150809e800b0174004802905c60034154827d051600144b940298012003413f8409080600a42c682d08053020c03f87d3001a017400482bf05520424083803502360e443f08973024200a43c840358f460024154810f027214c427d85c70069020e0418009000e003c00682a90212041c13340838812101c14a825904ba04a4289407f923e1f12002c005000d0176204840300120b34131800d801a1e84022c5190b1900362018409001200ac1c782cc8013146400484f10f4200343fb80090fda101c201819d0f660cb40c784e8801b002409c87d080131dfc08481050012003402285910f35011620384030089003600484070806003415687c7008b0cb4296400d8012001c28c805d008a003404182850ab21f22006c00d09d501160828107008a1ca202ec103020a15dc3d740458212041c399802d0e3500360848103020a003439d802d0e4500360848103020a00cc018871c801314640068009008a101c201832d021204143db88010abe032c192807f0e3d0116277856b0156094c12585650ec100360048109020a003428c80450f4a042408280450156094c12580dd0f2a159402e40dd8156001c129824b0aca0372006c109020a079c28c80450f3d002608481050a32011414d8009001a079c3cf400d83c2040c08282ad09c204e4003800d0f990a6e003800d0fcd002608481050a320114003800d0f3a0ab414d81390f99001600280090f150176084810309de13b42b5814b053e0b4c02e44eb8212040c082875f0e6e00bc390429b800e040c083812f0e661d7c14d853c8723001c006800f0fc10a6e04184ea832f0d4414d8794800f0d443df8253000e09640cb407f80621d0a003c3510212041403f8799007e001c2c6407f86a21cb419187ad0ee216dc04f837b0e6a1eec3bc807e81870e4406147358726027a396c77706a21eb40818105020e1ef40c785b70e8e01e439687730e691d1e08287470ef30d443de855903ce1eea2dbc253049616da3bbc7710d4d1dce05680c10f751dc61a887ad031e1ef2297c18d0a5d030e081810501851dbe3e285c78f6a032c3d14263821204142c68263007d0e3e129824b071e027c2dbc55903dd0d46081810706a20964081824b020e06bc04845918a320112088c18b02210d461a880928acb0dec3b6455f90021edc14287f485d30ba42b54559820604142bb4519800e0974129814309e30424082803e825b157c09642c78252107a003c27f04ba094c0a28143058e001c3c787db0212041c012828b08221fc2003c27f04ba094c0a18145058e04cc08481030fb6001c00584eb0f5614f42e3429b8f3e1e643cd81e701b90a5e06181ee84ff098c12e82530285099e491897284c7098c154825304ba051415f84370b6d098e201840904c60a5c165843702660aa4125859102be113c16982670f9a09fc3d4426784b2097428c8129053615942ac84f104cd1646084810300b20aa409982d30b221f5228cc1330a3116de09987d70a3216da3b6c1ef013d146608481070a3116de3c987d704b2097409487e709e224822bec36d06e60c7204cc0fb010a06f446e809887e30d9c1db826087df0f3c26a816b126d0dfe04a80f285af15f41bf424184e60b5a11ec3f1048208f41f785b68ed717fc2fb812b0bf11da618782cc8b73081c0f742fd85fa16e2106c20d03251d9e43584508ecb240447f82b310a1170e02b85c300b507060f981c10a951cfe1188173033509be39f826e8ec70c3420d4761855a0a723aec0a101461d6e2108755883605f40944753846606ba3a0c3df09651cfe13887e9063d14fe137826d06ce1fea239c53f08e514a626d85288a0b135428243eb89ae0faa398c3dd092516b62da84bc8b3b03b402c456388be10ea29dc40f1115144e22f841e89d31cc43bb42c9839a06ba0c3c00d030d060e0d482c88223060c088435f8276167208cc13b06be079c29e81190a75037600480dd0a2613a228ac0e309f313e42e542c9915a0694469400b801616b208cc11909d5061e0d281868503125c2b1828085870b0c16440b7853a145405b473984920512397c5af056d16b627585ac8a27144c05b472b82ae113a392c23102ad1b4e11680f28c3f03144ac809c8b870f9407945b38322245a000c191000115ee2bd84ba8b43062c4244535824a14d42d0457b8b6615ec1bf4111831604422d6c53d0b850d7e09d81e7025d07d60fa835e868f0d1c3c04519804a008c13e811b0a310a16192828485930b2413045a582f205fc020458d820a042401e458b86ce0cb2283c20303290ae615c85068b0f081c06b4401880210141964583874e16222c0c86903ce219a2b7c31d0ade0c822bfc17100e515be1d6832c8a5f04440c1c1830a5d11d62c184748aab1334247454f875a0ed415242d985b20ae41514543871e) (q (ReplayFast.packedGroup 6 0xacc44f400b803e108c065800b04d60eec1d883b7077a047c1528147112e04ec137400b8196007c211819900160ed4353813b0ce6051c15e82c51212225c19289128017007c2118199001602a608f8147027619ca005c1990d46032c00f84230d62109421586ad0ce605e40a38145049e0844102861b007e12c41d6893f0d4e002c06188968017007c21181990ce6051c1ff80790bf602a4033801d0d420994478800b10dd032e065801f0846066409d867303220aa41d783bb09620784102892f028a0b4c0b68179089d0646211814703321a8c08f86b1084a1ab40bc8145040a099a065c01f09c6032c09f885b0322210209fc423027e0ac43c340cb89c6007c211811f01960a2e1d683b9008604be01f8177052a051208fc3bd008600fc109811e8197138c138801f025e064448582ab0dca01f4065862284df19f403e861884d7138c097826b0322030c489426b825e064400f84231226216c09d854f0f0e09c4159890a825f04bc00f8423113604ec13784710cfa051c2d588950186225c13582ab075e1b92061c3ff07ea030c1c382a484df108c34381470b562254271831f0dda0e04155889684d7225409d826e825f0eb41da854f0646007c09d888b112e12c40f0812f0a7a14dc2ae852b12de066c135894d112909be25881e1025e164c13541e5807e047e0bb8144803f007c1dc80cb87660c7a058c87d0316235a00fc1990162047c0a880cb03ca09bc353828b02ea051c0a285ab049e081409484b1075e1a8c01f82b9003e17ec350807904ca2282145c199019609bc35381e50ce604e42718271008621744308325108d09be0f2811f02a2066406586b1040202c408d8397076a0eb425881e103d619cc021813904de218439780d30a82169a0f2c0cb023e05440f283b5075a110414581eb840a12ac11781ea8517054414581e5823e054406580b103ca0aec14e8563075e12c215dc1990d4e1ac41ff83f50056040c21d82b9082a0aea0f2c19901961a9c08f81510d6202c421e867303ca105409c82bb8bf61abc03c846b07d50a760ba829a83cb066406580b103ca1a841ff81d90152006c2ec82ff00221a9c08f81510d6208041cb843d0ce6105409c81350d5e019423585ad09f90a6e102814281970544058829b053a032a15cc1d9008600fc0ba801b02510a761ff83f505390ab621b81468537117c065411f816206641cb861b0536047c3188415082e18bc3108361038a152423682fc853702c41ff83f5023e0a6c14ec43b087a0ebc0818175052a050a14dc1990196186a08fc199023d02c60a880b0823f047c30d4285842610d4131c179028905461db83b1063d047e25f80cb8196062c2d940cb9132063445340b1833202c408983ad01961ac430d8659040203f408e811f03321ac426b8397095612ec2dd85bf0b36155c0a8868b088a115c35641eb83de02ac0f540cb84ce044c1d683b50a9e02c41cb80cb023a047c085826308821a1c30c86790d0203f425581fb09ae0e5c1428683088a110c338867b02a605441e282f10532155c2ba82d4850b07ec17c84570ace165c0a885b50ce212f4224818d0cf60a644884263840a092c01f81770ac60512065c66d0c2e07ec065826304de081425584bb045e16f40f7851f01560342137c44100862162131c02b0272098c32a42678516044a065c18b031a032a130c2f105320b52089c383063d032e336861704c20fac05581e7005604e432e8655040a07bc12481428163066413380cb03221ac430d829b06460eb414286ab0156044c058826f0d3d0a6e0cc83ff0d4e11ac03c86af0bf6086c0ee877509410a160cc83b5075a0a1425883b50332186c102824b005607ac137428580861104339813910a507ae0cc86a30d6208041cb81eb06020adc33985bd0496147c01580d08197099c0658285076a0eb414d818b11f10a6e0cc83970d62186c10084bd0b7a147c068802b027219cc1258295840a12c2142c8d109c609fe1c283be8197099c0cc83ff07ea02ac47c818b03ce186c34f80cb04de241442a810307060efa137c3b5075a12ac11781ef040a010c220885284cf09bc448888f09c61104445819903ce0634133869f0056098a137c89104de09fc271824b040a0a14145c3ad09610a161df838510f509fe0cc883f027219cc343818d08e223dc33e83b5088109be015888b04cf06641cb818d0d62186c100872f01a5098e102824a84c319b417d861684bb16bc13442598c4e099431142538556210a126c02d005e19e2125c147087605e40a141ed90ee22440d2889a836709ec49983d7001d0016049809706e600120cec3bd042a035a0cdc19b105620b40c788148337066c41c81911031066e0c6818b10350006000831c832f0c14188892a821f0b641c3800e800300041374109800214fa083c00107e10416000873e8207000416140dd8002150a061c0010571027e00088b8810700043ee407f8002093202ec00103d9011600084dc806b0004205402980020f8a007c00104c10026000819a800f1354112895e800b073c05440018ab20114002800911fa001c01a800f001200a4191840d0f4e200c3dc80010fb100d612c800906a200140038103020a092c08387ff0f461dbc28c803503661f840d585a2806b0014004840706a20ff41a981050e8a04e43e940298012101c1a883fd000a) (ReplayFast.packedGroup 6 0x11c03141b580460c4c013411784d6076c0e881dd049e091c16182bd12820b6c13e831306160c4402c844b093a06d41468117056a060447d840d11e50ad615182e300260ad42ee85e1057207bc05f88f50532179a171c2a30c0a17fc30181ef017e129405c82e30c150ae626282a3056a17742f082b903de129405c82e3853210ec01f876485b7076c162c465083d0b0e2fe826f00260c4c2ed42bd88ca113a158c2b110610abe232844a84d7076c0eb81d103ba196424e82c505860abc0ed82c30cc6127416282bd03ba17d407f81d70cb2074432d800b036e003c1e082e3082619a426d82f505f20254332826b06b60afc04e84830a12143433785210aa60f641f382a70cce18d416d837d0446037a17cc3df08950b8e013819a85870b140eb81db0cb207440ee82e105850b1615e81d703b619640e881dd06d60dd401382c485c30c14183841e85b72324459818d11810b5618a844a858b17d404a826b103e208c0c68824857b12740ed81dd0bea0b1415e849f03ae19640e882af855e0fe42fa80ff0cb6093c12381b508ca113c1a986691066250404884db062603942e981ef02d6223432e859b02910abe33182ef0bea03fc33283c906b6119422786691066250426d83130616011c2e9866102d622342ca859f0a72140c2c482d5055e0182162c49f03ae076c32c81dd0bea074432d800b001e127416280950cca09ac15f84830cde0b661ec8320858b127c0ed81dd03a2075c32c82c30016003c1e085f50cb60f841ef86350cde021411182c50cbe104c22542c58c6a004413e8015083e174c4b2804701c6149c2e487268587002c00780290e6217d432d800b001e00a41f283dd0cde0244043866509060afe46288b5031a232a15ec309060a174c00a865e857706a40d288348573176c2f785e7030212a42ee42b58db20c4c2f142b3802e1802152c2b1034e0a9441742b19052062c40b42a58316069c40e429d802600642ef429587be12aa0fac6590d42186c353801903e90a2e4a0844e850702b4455427f834a069c43c426f8cb6006435b426b8cb602243324087810e1afc0428648810f021c044863c84d301ec03b8626845f17d408a85f883eb17ec0fa869e83c7078c1e9822e84cf0734195425380160db4232800e845f079c102c0df09f2163a098c3cd07a61c2208cc41102620f5c1fc800b07ee00a41f283dd040a08bc04b811904f2231a117c1b10126073c0d782290965081609883f900160fdc01483d7040a1044129822f05ce243a129c15305ce21ca102c2eb026304c4102824b87b60c82102c13104f6029402f812f023e04c4052805f025e06c40a58205008e0f040d2863d0a8a08740f380e10a4e17242c784d10d910816098827b01dd04c605283d507c20f7c02f814b040a08bc47484b303c204c42558537089612d4288845308be246409d842c845f06942a281e1096508161a5811904ee047e08f88c681df104448740a5814a0f541ef80ef089605cc0ab822b096503be05283df08a1029605284d108a10296208827b10e6054c48783f7128203bc0d888c7034a1afc10283db0c7a021c05285fc840b243c2a281e109a212ca077c20507ce03bc233844a840b024c097809708a207ae0e7832a83cb0d9c1a1852d01e506460b7815682a3128c21d413f86de0da418e4045871a01fc02284610876128c225413d801609e413b83dd05b6003a097c09309ce025a08cc8bd02321044463411f882222f208cc1190016047c143800e823f0d2413d83d70641046645e84110512231a089c01500261a8420c865880fb01f403d85f081971c5c37f846f0d61030e1858762816305d409440758dee09cc36f400b8186044c1db83b50636032c2208075001602c447388ef031e221a058c31b0196044c2a783b500ea002c09e8679056202c2061c113076a0ee418d80cb0086002c06140cb82260ee41db83b5075a01d41cb801f040a108c21d824b095600ac11781ef0156032c22181190c4a18c43118299078a07ec2bd41198196044c1db83b500ea0e5c0fc80d10a3a147c2b685bd056e1bb437c829905e20ad2065c11307720edc1d68075072e1c3431581fb0ead030e4278075001620f40c7884a81632394476818f110901d60a8838300ea0c7a054c887027a20f203ac3ad096206641dc861b076a0eb43588075084607ac220407583320ee430d83b50d46002c00f8673008610ac019884c803f051c10281e48017066400f842300ea02a409d8673028e002c1d683b5077204ba005c0750332002c27186a28017007c2118075033202a409d8673028e16ac353802b0d62002c1cb82a9084a1ab40bc814503e20844102861b0d3e079c068851b0a3e15842de826908d61abc20a84130cb21a84132835d05ee0a0c090827f119d02a603a801f084606641dd80a880eb138c00f813b0016062c0c680c300ea09c445182ab063e0dec26f81e7071602c203ac01f084601d408f828a8187007c005818b031a229444882a5071204640584075803e04ec005818b031a108c0a3878701961a1c2128683027e01d413888490566228a03ac423028e0ee430c854f0f0e211412685d500ea2534061413f803e108c0a3813b0f0e002c0c580cb0d0e06240c68397027e0aac0c883b90c320974069419184e2217a065c01f07620edc1528271018604fc12940c3908a)))) (q (q (ReplayFast.packedGroup 6 0x24cc08c800e82d71924329801d047a06c431e82250246172c241821f0c8e1354256863f04fa021c2f983010c7607cc0dc81810fde23ec474855702b204d408e86370c6a0a14135801b0c9a05ac2e841b3801606ca13ec63f036218f44628181033218ea11ec01d025e025c0498639039e075c256863f025618dc118c285089905a639e81d6803b007424680070926002c0b48231035a024c1bc832105620c7404980070a15087e191831c82d30074246834d000e124c0058169048a094410481ad0966024c1eb83790692003a0b4c34d001609d4082c45f09850076246834d000e124c00e84b304121144082892a803b124c00e823108a10586345865704fa05a40b08697050a19c200ec34d094e1234003849308ee06b4040801d043e04c415c823c84fb1a3c0e08656847b1b5c319821512560a14082868902561a6a10fc48d069a0654003849308ee18fc32486530c2a18ec10f83cb042a163c00485c1047a18d413e892a847b056426a821f0382040411e85d102fe193200ec493091a001c0d6809301020d34253847705ee1d2400e834a85ef0bdc38486530dae1bec37183cd043a02b4139835701be0cf42bc852285ef0d441ba82f70d960dbc32043758c921b441b7c0ad04090bde1ab836f0c7e191410f827305ee163a1b7c357040a097405685c50d9a15e4139833c817b02f42dc435187d20fb41e583cf06a21b7215cc22704ba172429380e3008e0ae2102c131044e08121aec42908561c4a1a8c6f30c8a1bec1ab8504869b123400384ad0956124c11481ad01260de41c9807f03de09441a4c46506910d2e02c82b88693002c13a892b02ae0f5c197c2df001d0cae1d383a90c610c9e26d84d90e210c9611c822b09590c6e25883d90959075e11481ae81b7036c1978087011617f2062c3d30a2a131a04dc0c506ca256404d418583ce063423a8184831f075c0c7818d10790c060ea832885fb019c2e142fb846e1f8a17bc5c50af20cf217ac273009621ca171c2e305ea0e8c1d2874e85eb0b8c3a583ab0f050b8e1d083a707521d4216dc0510ab5083e1dd82da832b083c0ca42db88660b2a0fdc0fb03f50b6603b80790d4d07ee17b83a103f5075e42785a110b506560eb819484bb089c2c740d184ba0342161c36906d6257212ac16304a90aee182831300b101561848054857324ac22881730e490ad6202893883d307cc0c084e50a8e07a2044c1bd0112026a159c22b01050ac61eb8303001d0a761ba84a0851b0f74084428b848a09440ab405580aa15fa0e5c1cb035e09140ca402984f624cc01441b5847606d2091c3cb024509fe29080de84fb05f40e6800884ab24a4016825484eb1334226411785e6045a076c46f01d909be0298290802f117400b853484d70764094424b878e089423d858f12da125a068c3ab04020342006c27f001a21d2120c43b126210fa117c2ff06c600540e1807709fd03f607e83ab0aa20ada0fdc35d04ca0c9a0eec49b001d076e2e484c883a3087407041c587a2140207bc22d01ed06d61f380f2824b0de40ee84a08247120c2c741178792090208ac0ff06ca1622089c48712cd03b60e28498809b117c2254007800e01341eb83dd0641018e1ba8305001d0136003800b03b6127c170800e80470a7415985cc801b06a42d44007800e018c00581db03ae07440ee849f093a003c076800d009a104c013802303361a72026c063093e044a011c04d04ea209a006c00704d6076c0eb81d103ba06dc006869d0d760ac401384130d8605a417a81250a66166422d400d801a018c005849f001e127400381db03a2077412b8023004e104c089c00b0b62003a076c09107c20252011c07310620aec41080ed01210036031800b093e003c24e800704d6076c0eb81d103ba008c006883105621a7413e82bb12821674410400d80c6002c24f800f049e091c006812300b1013615d81ab1075003613581d1128200340e8826b1282044c0ee81db0046001c0eb81150d3a1a340268813101a06344084115833609f2089c6bb022a1a42009c22f0bf9001e031826b0016077424f800f000e004c2e680170c02104c145805907ce112a009c0630016127c0078007022609ac0e881dd053a127420982f90026176c04a85e501120afc24182d90bdd001e08b800682470f9c125411788a616c2085c5c90a4e12e2003c3c104ae018c0088073008e044c135800b03a207740db824f048e045c2fe86050c1a06d430984d5044a092c2f980fb08be130c0a286110bee07ec0858161000e152c29985c10a42048c26581ab01c5092e07583db03de12ca08bc49d04ae018c0088073022609ac0ed81d103ba03fc00c8117082609bc1258089010a1b741f08640849706d4371822509aa0f04146805f07c2092a146c047001606dc127825700a2117c32084c3028a038c37086770a4207ec0b0854a836b0f9c222805e822f1b0c17c80950e06022415f848305b21c52089c01100c609ac00581d703a2077412b85fb022600642ec86a100e60dd4007811708261ab208bc3c10d4a17ec34e845302d20bd417c86a90112113c02380510c76116c111895501c5018e13581d703ba018c08b85fb022600642ec83130d41018e0ed82c503ba075c0ed81b50336074434e82ef04d60c4c18885d90d5a059c031827d8bb21a94345805b022a013440740639282) (ReplayFast.packedGroup 6 0xe8c1d386e48007001423b8003012e07ac049400388ee00a449982ef003a00140d883990fd60c8418e84a3095201240438337066a0ccc03a800301de235431e86b5015a1872001c1a90c7a1b1c35a84d70c3a02b407e800311b501d64a1824f0651012623b84850091012e1818307087501260d8863d0d6a012c35d844906121a342ed805700921602025c63d043a01d42c0804f009501d631e83cd008e0aec07186b70a460d5c13985790671012e025868d0bb608e4031c17102ad00a6014857d01660012014c0050016018c13c82890051018e0028063013a00740438097016e030405b80a100fe106c0028063013a007404380970192031403a88ba8193028403f841b000a018c00e8087012e01d445f40c5834e231c03ac44300e9030623e811e816f018c2fe80a10d8a007403f86b70842106c08d8005010e025c05b84430d7502de13988bf116214bc08884f68167002c05940a1800a002c05080b389a2003a050c3710639027600584cf03ba124203fc321027e01fa043c0db010e17ca031c005013a073c0498062813b001411a800b035a06bc04984cf0912003c1bb875c803b001400e8089812e08d404981cf099a06ba040c4210622107200ec005099a028400e86d103621afc0448705010202dc04487050102231420788b6810306c4040408983621afc050801d0da2192400280c5013a128c38080c9011202cc0c1409d83621afc368870701821aa40c0846d01390306383864903621afc04286090da20c0410686fd018218a423580ad0306235a062c0a1003a1b443248005018a128c06f8121041a0304141862882431c1c3fe86a881bf06c435f86d1016f19240c086a9041a030431480ad016d03160d886bf0da2192438080c9011202cc05bc8a9034e22b2050c0c5000a018c0508609000e1c1400e86d1000a1afc04384910302022425187fd0e0d02860038705003a1b4400281cf03aa1afc24886a903020224251870708da230c04ec8f90356246a044c6d10c921c0406480b311b222ac0d588cc8103021c10d8608803b00740024063899a06c200ec4a90641001600e809d000a018c38481b109021afa031c089000a1c2411380630262007404080970126073c0eb80a10da10016031809d003a001405b847f0362047408c80070d92069c0d480df0a0e1aca06fc26b115d02de04e801d000a06c408e811900c612b40ca80b70d921b5c0c086b2816f11fc04e40a183ce037c29381da800b007404b8093039e06bc124821703ae04bc0408063013a022409880fb024a072c05b80050252048426a84790daa1a6433581e70141048607d86d70d361c6433781e709b202860ae827f0381001600e8093012e073c0d782450016075c25684c30966024c050800500fd02de35984790d5d0016049857d063a15bc002828f015f0b041364063813a1034031809d0112007405781b1016e09e408e8119000e0a7208ec47908fa1b2208cc71909061b1205bc1b1117e03bc06d86c908f2086c36240af80c6027400e812f012e024c0e781d709660dec05b80af0d3611e40928698815f23cc005815310e2114417582df05a60b94007890d01420a7c174883680c7027400e80af00c604bc04b80930d2a073c0eb84ad0da204ac118867e80c71c2400581b10d7e11ec077870504f209ec173806281df22fc0d588f2815f103404ec0890262007404e88fb023a025c4628087015e022c0d086090e1209742e284f302420464077412186aa0de424b8704815f027400e80af07322362057c01d0112027408e8097118a048436486bf01b602ac091861d015e1b0425380b70d8e243c1d583310a0a0bbc2be807e8247002c2c34121895a1ad41cc88d9015a067430e411d803a02740d88093039e075c2598093016e243c20888fa818b0664354409d813a0c7205bc27906ee06ca04ec0890262027405b84ad018a025c36486bf04ba17242e585c10a4e1ad40f180db06021a740f9822709aa03ec0f384b9008e0ca40db81d91282155c0a78160818b02dc2568323011200740d88081025e024c0e78373035e128410b811d0242079c36b868f02a60312090c4b511c60614483411d8262081406f87090e32148c1ac833a816f007405b8169012d02de0f0809d0112007405b809d003a06c404486bf01b60c0434e818711c6062c44940b7826206c4364825d0b92149c11388bd040a038c055804702a602dc346409d811200740cf8097023a1c240458121024602ac15f809d0d65048e1cc88ac82431b5c0c081990d6504761918121116a081408e84ad096a06144654121810a022c0d2860911c60c0413586a8823b04c412e85c90a4e088c45e88b5040a038c055804702a6027405b826b0d1502de115828b03dd027610181ef048e064a044c01d0c92194c10f8647047a06c431e82250906048c2e2850d02d602dc08e85f3010e0d6c0de8089013a22f445a8121031618d431d813583a6141a08ec01d0ca6087c323823d02d602dc32481b10c7a089409185cb09061354180863b04fa06c431e81b90f8222f445a81890aae053409a811d0c7218dc31a81d9056509f632481b10c7a120c0d288e304d7062c00640b783c219240d8863d044a048c2e4848309aa0f2c3f788c5010e17cc1b98119121e0cc41cc87eb064201fc46c891506f6129c17780b70b06194208cc8fb0016)) (q (ReplayFast.packedGroup 6 0x3464148139101103164158139101502960d281a70c3d019601286750d0a19dc05086730bee021c40a8817103206340d284f6805f009405c866b0cb6197c2fa85d30c2e13640e4801505fe00a432a802f028d00a60fe8163005a01944048029101500be2118285086e19b433083a704020adc0178946812b010446f40938bd618bc017802d0dd60ab4342408188360106001800b006a0f841b4800f0622113c00183e100160da400780950082039407380e90126055a020c0c50082000c1f0800b06d2003c18880e9006a0c2c040842f096212cc435805b0482130a040c3e100160da40078251049e02940948080818b01040cc8003012a023400583e106d2003c185831101a2128c21d80c501760352062c147001600d41518031063209c403e80a9108a210c42382ab0cf10106001800b07c20da4007830b062200fc077843b018a000c1f0800b06d2003c185804101de0c4421d8423005603a41938095011a02e417780350476128c07980f5008e03dc08085690e22183437a80fd0dd1040605c85eb0b9a178c2f080fd86ca0f1401040f78bce15a438540f384760394078c15f089d03be00183e100160da4007830b008200fc1088311006a05140b6844e81d7001c089800281d3001c001811301a3000c1f0800b06d2003c1888035089502961b48293001d01f603e80a50c35025600183e100160da40078095050e0d4a057c61101a217c2051c00307c203c414880f7069d025600183e10016028a047c00307c2002c04781b1012a028e1b48197001d0256001808f036208cc0d681cd0916108203fc00b080202bc261404585ba09da001c399008a002c051800f00fe000c18e857d027e0dc43c08753012a0dfc0da86d3048a12b44ae84c281c7004400c80150cb217640bd812881bf02c421040798c3a19d435b86bd0bb60bfc03c83a5002a0952064c5f10bee00b42e640c188de07b205cc10101fe173205bc215014d029603e82d90bf5028e03f804500060fdc1f283db07ce030415384ab045a08240f780b907f603ac07481ad0926028c25080b68147112c005817f050a00f4051803108660b3a051c0a510ad01fe02280030016091c12b807f0146037c1bb80c881bf01fc00381d90841028e03f824f048e0114001800b085e030400780a301e50326064800e81b718342fb84270c2103061ed83e7096501fe0608007008a01fc210407d80fa09a430340d9800e1082060c24f04ae000c12380c107b60f9c25981ef019303ac0ab87de8183000c0e6824707320dfa022c0c1060e011415740c1808a030400140c581860672041c08302ea12b41098008813b091439c40318062027433c40c3817602e425940c1889a112c16f8237060a055c0b7841e816f02dc08c8704816f0474384847b0d7d011626680448137072404d40a18c3219cc03b85f6813b00c404e8618806300c401680a08063173c0188622815302a409c813b108d02ce2ed81810bb9029e05d80b28143178404ec24d00661752043c5d5002a17da022c465000608ec002800704ae011402380b6808b001400380450e2202741278257010e1a140a28143084600ac2b44087800a001c0228711013a021c06186ea810f00c42148568808b02740808005000e0c9c001823b010e093c12b840505de002c050859f0b36140c05382a90182011c16f8317018a0d641cc8321008a128c0a2804101b20cac1f983c90cf61bd40188758818b093c12b87030eb200ac01881430cfd0306001823b000a001c12b80b782ae113c182841a814f0284002824f04ae029c05b8679028a10ec2518320816f001c06140a78b2e16d4001823b010e0014003824f0186029a059c0b90961029e099800b0dd2010421f84c30dda109c0ff82b70976188c1ce893b0dcd028604e80050142223400380c30dd1028604e8005000608ec043824f04ae0bbc00582a9014202cc09981630062029c020843f0b76130c27a835d00c22544429804702a6055c34b40b38552093c12b800b016625442128423028a130c34340b3849e095c341870b02a20512053c2a9001604cc0188041087e130c1ae8951109a1c4c09b83a7097502861bd8320813b0014001823b07f2021c1278257080a0bbc2f285e9013a17540a281430846040c21d85e10946179c1e1839b0142167c22a40a1800e17ac19382ef022a17340ec8080813b001c2f585e9049e0bbc005813302ca02742f684c3084610fc22c83030616165422785e30bbe14e44a08047022d027621381ff0e9a165c2da84b708da06642ec4087862a021a04bc16d02ea0b8415e409388ca107420d816f060a0af2002c465080a1284419841d000a0c140b7844e810f0c240438051089d022e25284a3018d022610c81e8810f0c24035c063089d00a60d18944804309841cd896a803b0b7c02d8315089d006e16f815500d6016a002c465083a106c149812880070074014893300060224002809d0362047c10d8086800b001426680a1012e022400180291266101400e81b1010e02040ec80a70022008400d809301161adc2ed841b060e0bd435d4093812618f43278641037e106c17783070c8a09cc14040a18052001415d8057088a106a04ec4cd0009015e02b830900bd025e01480050112000c49984cd023d0226044800481270d641ab86de80eb135c35786a70c761a8423581fa8093) (q (ReplayFast.packedGroup 6 0x156300862112ae1b6a029c25901a6145c28d852109e6014c32386930de21b3c02783d1015a0742029c26500c101462238050807f00fc0588053049e001c4ae8262807f005400b803f00aa014403480030016107c210828506d600a4007403f802e016c00980030016015c02f83dd007e003a030c0ed0dd5016e0bb896500e60c2422740538162001c20d403f86d600fa00bc003002e0da41b5836d004a00fe01f842080a3057c19284d300970a14225403f86d20dac05882c30836093c1314017802a04cc00980030016005c25a82850426006c025814b02da057c11c81450b0a08ac169803507ba12cc09e841f08360dec087811b092a01440298411025a247401f890c80a704b4481803f11e901460288411025a2382028c12d11d5012e001800b089e09d401a8832807f0634239810c80370164175832e802f00540058029001e005c18685a5007e08442308144802f002c014800f002a004c00b809d00360c0c02c80f0808b12ac05e84ac803700540148017007e08440a2800b012e003a00bc10308750056009800b028e005421b84390052006c00b800f00960164227832502bd006e00b801a80830424166402980060f5414a401b828e005421c800b02ee0c3c14d831b001d005e0a38015086e005c0014015828e117c0a38003048200541ee844e802b000c0058015001e005e1b58369083500560a3843b0426025c0a14013802e0e4c00180150036004c16d8766802b006c009800307c2002c184800f002a0d0c3e740158016000c1f0801300360c240148035051a003c00b839501760ad41a2826f002a0bec2268285041e010a00bc00b00060f840098017061200c6007802f86ce0c7a014c00f06da00ba00bc01b0062004c11d8003129e00a41f0800b008225940bf809f024e005a020c0310036004c11d806a8063004c00d84b3045a018c228402f80e201bc0bd809e8053006c00183e101ea21ac11684b2803b0b0c261401b80060f8400d801d0476079200ec01300a60144228401b8026014400183e10016007400740178012017405b80c68027023c00183e100160104009808d06da003c00b801b008a15541a9401b8006004c04680a2802f000c009808d0435005612f800307c206d436984ac8027005c2968013002e030c00a82150082000c1f0800b020e130c01484690835005e009819d002b004c02080a7004a000c00580d70b0e0944127801680270104012800307c2002c009803f007a00540bc8437061a0514007824f06d6037a00ac01b02ea107a009c19900260054020801b804a106c00cc007058d004e020800307c2002c0098367001e0c34136832c8027004c00c8133011e010403c81bd00fa039c00a80250016006c1228247045a08ec09484ad098610cc018818f03e9006e03e801900060f84005801b001e1184054401b80060f840f24015802a010400183e10016092407a801b02fa05cc02d8307001e00b61b584208037005400183e1049203d4020800b08360dac00d800e804700943ad40198082008c00c817502f2107a011c0130082009404786750cee17540438363033218640508673102e206440a878d03f2068c0c081c70169006602080250006051c0a1829b049e130400bc129095a044c2104013802a010401280b9011e000c1f085fd0c0217342f880190bee051c21180230bf606e40fc801302860a6c12784c10bfe04a430882190bea135c15b81670861004e0ac817502da05e42fa8013002e1832011c20b0282050a00cc6010b9a0bfc2f88025017200b401780610bea008c0dd801880c3074c0a08128805f17342f8802d02c604cc30082ff004a02e42fd8089004617d40178129048e093c00380f5085e183c02385ff09b2018427a8148805f09440b7842f0ed500560208025011e000c1f0800b015600bc003836b001e066400a85fd0b9a17c42fd81b903f202040998163005a022401185f5082a04a40b7860d04a217e426d8221019a14a403e807f01b50206020802f0332020200ac041005e0664001808f002a0206075825f000e009403b82850162107a03bc0250cee19cc043819a80cb0dac00384a08053001c089401587c2002c1b5800f05de001c01280b9002a1a8434e861b0bb2038c0de802d00331e240144015800e02ac0128019002a188401685de802b0f84005836b001e04cc0188303061a07dc0e182ef017203941b18065002a00b406280d1054a189431681a3034e121c1f7863280cb07dc05585cf0bd2178c03b84db01ce02cc05f85e7073e0f1449a80ce803307dc0e18025010203940448019002a174c2e7812900ee05640324089818a201c0c58804810307dc0e186b70c42177c03b816300cb1e5c073883f03460332017c0ab008200940478081012a00bc3aa817d049e074c0a1806501121b7c30086b70c42177c350802d00ee039c04d883e8113023c02080ab0102025401780250eaa074c0be824f02860194044860f0bd618bc04986af02c608ba044c08f008200940558081012a00bc3aa81b703a605f4127814300ca039405c84d906c2029407485cd019217ec0b180890bfe02fc305824b0c26022c057846d0c2103a600a85cf0bb201dc073809b107e04e443f40e7908204e4440409b834a069c04d40e58bfa176c30e869d00ee12ba052c0d1018a0d8426c80b9014a17342f882ff0051) (ReplayFast.packedGroup 6 0x18001000e0f7c266800904ae0012003c007000200640098003006e11441ee801a800f000400c801302de001c0048037003e006a004c0010032004c001800b07be134c266800e800f00640b780010026000c005800901ae001c00683df09a6003e01d800e801b000c00c816f0016002406b800700ca02ac0008013006e006c3f2805d004e0f041ee80290056011c26184330041001e0008019099a00dc02e8007039a1552004c001049e014c00b84cd0009000600081990032000c005836706da0da403e800909a60074012817b001a055c033852d01a9003600a80010332000c1b3836d005a004c011801d002201f4005800d03e20142016c6730bee01ec33e402381f603fc2f9401d80060db400c800103320d9c03e836906d6002c3aa824f00a1003600484cd0032134c164800306da0dac0cc8013001a18ec34e86af0bf61a2c111808509b2056c07c400d8026000c1b68009099a006426982c9012200040cc836700fa0da41b583550016066c01280dd067e14b406a819d05fa00e402682b5001a17f430886070c0615342fc400d80f6191c35e86db0de21a4c37f8223010a0bcc0278049038900260018367000206641b6807d0016005c02840018002002400b80190026000c005800d006e006c01481050055005e1228044801b000c005801d0012000400584ab0fca12b2004c0010032004c001800b07be134c266800904ae093c01d800f06ce0142004c003099a0194006801904ce134c1ef8001002a004c002836706da0da404887550332008c008800908360b0c0f88215088a12c40268393002e00b444d888910fa229c0f6835e805b00b4065846b0d5d005e33e86470d7a181c349822302b60262002c00b000a003a006c4d30002081c0f78019017a133400183df0026002c0068257007600c2006c00307be0064005805d02de05ec0be844f006a1d54012836d001e0c0c136858b063d00060018001001a12a40178016801b000400c80130006007c00d836b007a08ac00681cd00820b22006c03d0006004c00a8019000204d401f801f00360da42028109001a08ac031836b00460d9c00580dd0aee07bc127812904b60b0c3b4803300b100f60098001007a091c127857703dd00f6228803d05ca000c00980150032000409a803f003e006c1b48405021200341b5802306ce002c094825b05861da402c803303ae08a4020c347035900ce048848f006500f622880030026005400c8001026a00fc00f801b06d21014084800d06d6008c00580710086010412282c3098600f2020c0150032000c0098001003e006c1b4803f06d6008c2028135021200340388043089a2594228800b024e002410482c3007b12ac15082ca801b0da41b58367080a002c01e802500ee1d540e682c30122123c168800d00661b9200dc00b001e006c013805a80370b7c16a801a807f000400c80130006002c1b681d9002e1fcc00d801f04a61134013c22b0321007e00183dd00a6009c02540178032004c001800b07be134c2668055001d0006001801f006e0da425984ad002e005418c80dd000100de25980170032004c001800b001e015c1228251069200ea000c001001610141b5833f06820d0c01b803f0082083c3bd803c807f06c40cc80430066017c3674033808606c40cc803f001a19d434280c10ce500360d8819901ce003434e861d0066063a02fc67d0d4e1af40c080e680b3010c054867c806f101400582ed08a20a2c00e401f8026005c00c80030016134c2668055001e0dac1b4841b0006005c00580130032134c2668055001e0b241b680910886111402f8059003e00da02cc865081e218a011c25702f6008a02ac03b04ae001201dc4050592002c00281d9012200ec09e8352809b135c26c87168033066400c403b806a0da401d800f00b20c4439540218042190c377810b0e4d0066001800b003200d402a83df0052014c02684c28043018401080e10a4a149c2b985c909921bec130870e80c31914325839b04c20a6416b8570804303ec11f822704461bec38c870f0d920bc401081cf06ca184a02ac00b000600641b4800f006a0c440cb80130576113c4a08004805b11c406540198016006412882c5083e118c2618029001e00b400140518a5a035a00cc00300320db4028805300a90146001801906da002c06c800909a6018400783dd00a1018626980570456016e226830708a1015e00a800b095a130c230844b060610fa025c01300060f540254051802e009e11584508033006402880270012000c029802d00ab002c162800e80a700a41048016808b08540224027800e077a00cc053004e006420e405389a6091402880030016014c247836b08ca144c00784c30051014e123800312ce1082028c00304861082025c297002d00fe0cc86a30d720304375403b86d20c4c007401780060f543a040158006002c00b8015006a0da4189800f07be012c01440378c7a1aec027868c803f003429d889c802b005400b803f00da000c005801f08360dac007802b87ba0be200fc015002e00fc0338051000601b400582850052003c1b58421024e0db401b8367033201f401d82e306aa0044015801305860274131801f010607c422180530d4a18ec35186b107a201d2029c26d00aa014c44189711129)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15153 : (runProg 6 (evenMask 217) (s15153,get4 s15153 0) p15153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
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
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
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
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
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
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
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
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h67 h74 h85 h89 h105 h114 h116 h119 h122 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u121 := (R u125 (R u113 (R u105 Z2936 105) 113) 125)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u81 := (R (R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117) u121 121)
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have good : Claims4 f s15153 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R Z6618 u122 122),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,(R u32 Z1535 32),(R u112 Z2478 112),(R u81 Z4082 81)⟩,⟨⟨Z512,(R (R (R Z7204 u74 74) u82 82) u89 89),Z512,Z512⟩,(R Z1843 u52 52),(R u51 Z3017 51),(R u81 Z4350 81)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7607 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2050 48),Z3395,(R u81 Z4674 81)⟩,⟨Z1255,(R u105 Z2326 105),Z3758,Z5746⟩⟩,⟨⟨⟨Z187,(R Z6766 u83 83),Z187,Z187⟩,(R u32 Z1577 32),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u81 Z4150 81)⟩,⟨⟨Z600,(R Z7252 u74 74),Z600,Z600⟩,Z1899,(R Z3101 u122 122),(R u81 Z4430 81)⟩,⟨Z992,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z3460,Z4769⟩,⟨Z1368,(R u48 Z2359 48),Z3832,Z6062⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z6906 u74 74) u89 89),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1639 32),(R (R Z2785 u114 114) u117 117),(R u81 Z4214 81)⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z7345 u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1962,(R u125 Z3193 125),(R u81 Z4494 81)⟩,⟨Z1121,(R u105 Z2218 105),Z3531,Z5093⟩,⟨(R u32 Z1424 32),Z2401,Z3880,Z6285⟩⟩,⟨⟨⟨Z377,(R Z7028 u122 122),Z377,Z377⟩,(R u96 Z1658 96),(R u119 Z2869 119),(R u81 Z4278 81)⟩,⟨⟨Z748,(R (R Z7493 u82 82) u83 83),Z748,Z748⟩,(R u119 Z2015 119),(R u112 (R u96 Z3309 96) 112),(R u81 Z4582 81)⟩,⟨(R u32 Z1212 32),(R u48 Z2259 48),Z3654,Z5217⟩,⟨Z1466,(R u112 Z2434 112),(R u81 Z4014 81),(R Z6414 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z6718 u83 83),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1549 96),(R u112 Z2485 112),(R u81 Z4098 81)⟩,⟨⟨Z522,(R (R (R Z7212 u74 74) u82 82) u122 122),Z522,Z522⟩,(R u116 Z1852 116),Z3032,(R u81 Z4366 81)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7689 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2065 112),Z3432,(R u81 Z4690 81)⟩,⟨Z1312,Z2330,Z3762,Z5955⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z6793 u82 82) u83 83),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1599 96),Z2750,(R u81 Z4166 81)⟩,⟨⟨(R Z617 u74 74),(R Z7294 u83 83),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1924,(R u125 Z3147 125),(R u81 Z4446 81)⟩,⟨(R (R Z1036 u82 82) u83 83),(R u105 Z2164 105),Z3467,Z4912⟩,⟨Z1376,(R u48 Z2363 48),Z3860,(R Z6114 u82 82)⟩⟩,⟨⟨⟨Z308,(R (R Z6914 u74 74) u122 122),Z308,Z308⟩,(R u96 Z1645 96),(R u119 Z2833 119),(R u81 Z4230 81)⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7374 u122 122),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1970,(R (R Z3235 u55 55) u61 61),(R u81 Z4510 81)⟩,⟨(R (R Z1146 u82 82) u85 85),(R u105 Z2226 105),Z3613,Z5147⟩,⟨(R u32 Z1432 32),(R u48 Z2406 48),Z3885,(R Z6338 u122 122)⟩⟩,⟨⟨⟨Z383,(R Z7057 u89 89),Z383,Z383⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u116 Z2878 116),(R u81 Z4298 81)⟩,⟨⟨Z763,(R (R Z7520 u82 82) u89 89),Z763,Z763⟩,(R u119 Z2022 119),Z3323,(R u81 Z4606 81)⟩,⟨(R u32 Z1219 32),(R u112 Z2273 112),Z3668,Z5272⟩,⟨(R Z1489 u61 61),(R u48 Z2456 48),(R u81 Z4034 81),(R Z6420 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6737 u89 89),Z141,Z141⟩,(R u96 Z1559 96),(R u51 (R u49 Z2591 49) 51),(R u81 Z4114 81)⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R (R Z7224 u74 74) u83 83) u122 122),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u116 Z1860 116),(R (R Z3049 u115 115) u121 121),(R u81 Z4390 81)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7707 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u112 Z2073 112),Z3441,(R u81 Z4710 81)⟩,⟨Z1327,(R u105 Z2339 105),Z3813,Z5994⟩⟩,⟨⟨⟨Z263,(R (R Z6807 u83 83) u89 89),Z263,Z263⟩,(R u96 Z1603 96),(R (R Z2759 u50 50) u53 53),(R u81 Z4182 81)⟩,⟨⟨Z628,(R Z7311 u82 82),Z628,Z628⟩,Z1934,(R u125 (R (R Z3156 u117 117) u121 121) 125),(R u81 Z4462 81)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z2198,Z3495,Z4953⟩,⟨(R (R Z1410 u83 83) u89 89),(R u112 Z2377 112),Z3866,(R (R Z6182 u74 74) u83 83)⟩⟩,⟨⟨⟨Z334,(R Z6963 u83 83),Z334,Z334⟩,(R u96 Z1649 96),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u81 Z4246 81)⟩,⟨⟨Z695,(R (R Z7420 u83 83) u122 122),Z695,Z695⟩,Z1976,(R u125 (R u119 Z3251 119) 125),(R u81 Z4530 81)⟩,⟨(R u21 Z1159 21),(R u105 Z2231 105),Z3617,Z5176⟩,⟨(R u96 Z1446 96),(R u48 Z2410 48),(R u81 Z3982 81),(R Z6362 u82 82)⟩⟩,⟨⟨⟨Z403,(R Z7119 u89 89),Z403,Z403⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2965,(R u81 Z4314 81)⟩,⟨⟨Z772,(R (R Z7578 u83 83) u89 89),Z772,Z772⟩,(R u48 Z2032 48),Z3328,(R u81 Z4622 81)⟩,⟨(R u96 Z1235 96),(R u112 Z2280 112),Z3682,Z5304⟩,⟨Z1519,(R u48 Z2469 48),(R u81 Z4050 81),Z6534⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6753 u74 74) u89 89),Z161,Z161⟩,(R u32 Z1573 32),(R u116 Z2674 116),(R u81 Z4130 81)⟩,⟨⟨Z586,(R (R Z7243 u74 74) u89 89),Z586,Z586⟩,Z1873,(R Z3078 u52 52),(R u81 Z4410 81)⟩,⟨⟨(R u51 Z956 51),(R Z7725 u89 89),(R u51 Z956 51),(R u51 Z956 51)⟩,(R u105 Z2110 105),Z3452,(R u81 Z4726 81)⟩,⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R u48 Z2349 48),Z3828,Z6038⟩⟩,⟨⟨⟨Z288,(R (R Z6836 u89 89) u122 122),Z288,Z288⟩,(R u96 Z1607 96),Z2780,(R u81 Z4198 81)⟩,⟨⟨Z647,(R Z7322 u83 83),Z647,Z647⟩,Z1954,(R Z3181 u61 61),(R u81 Z4478 81)⟩,⟨(R u21 Z1101 21),(R Z2211 u41 41),Z3521,Z5061⟩,⟨(R u32 Z1414 32),(R u112 Z2387 112),Z3876,(R Z6226 u74 74)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6987 u89 89),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1653 96),(R Z2864 u55 55),(R u81 Z4262 81)⟩,⟨⟨Z721,(R Z7442 u89 89),Z721,Z721⟩,(R u119 Z2006 119),(R u48 (R u32 Z3283 32) 48),(R u81 Z4558 81)⟩,⟨Z1201,(R u48 Z2248 48),Z3632,Z5186⟩,⟨(R u96 Z1456 96),(R u112 Z2430 112),(R u81 Z3998 81),(R Z6394 u82 82)⟩⟩,⟨⟨⟨Z472,(R Z7186 u74 74),Z472,Z472⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3005,(R u81 Z4334 81)⟩,⟨⟨Z777,(R (R (R Z7585 u83 83) u89 89) u122 122),Z777,Z777⟩,(R u48 Z2044 48),Z3339,(R u81 Z4642 81)⟩,⟨(R u96 Z1242 96),(R u112 Z2287 112),Z3719,Z5455⟩,⟨(R u32 Z1531 32),(R u112 Z2474 112),(R u81 Z4066 81),Z6570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z6702 u122 122),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1546 96),(R u112 Z2480 112),(R u81 Z4086 81)⟩,⟨⟨Z517,(R (R Z7205 u74 74) u82 82),Z517,Z517⟩,(R Z1844 u52 52),Z3018,(R u81 Z4354 81)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7609 u83 83) u122 122),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2058 112),Z3397,(R u81 Z4678 81)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u125 (R u105 Z2327 105) 125),Z3759,Z5800⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6768 u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1578 32),Z2734,(R u81 Z4154 81)⟩,⟨⟨Z601,(R (R Z7254 u74 74) u122 122),Z601,Z601⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),(R u125 Z3134 125),(R u81 Z4434 81)⟩,⟨(R Z1011 u52 52),Z2136,Z3463,Z4775⟩,⟨Z1371,(R u48 Z2360 48),Z3842,Z6066⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6907 u74 74),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1642 32),(R u119 Z2821 119),(R u81 Z4218 81)⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7350 u89 89) u122 122),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1966,(R Z3210 u122 122),(R u81 Z4498 81)⟩,⟨(R (R Z1142 u82 82) u85 85),(R u105 Z2219 105),Z3553,Z5095⟩,⟨(R u32 Z1425 32),(R u48 Z2402 48),Z3881,(R Z6298 u83 83)⟩⟩,⟨⟨⟨Z378,(R (R Z7040 u74 74) u83 83),Z378,Z378⟩,Z1712,(R u119 Z2870 119),(R u81 Z4282 81)⟩,⟨⟨Z749,(R (R Z7499 u82 82) u83 83),Z749,Z749⟩,Z2016,(R u112 (R u96 Z3310 96) 112),(R u81 Z4586 81)⟩,⟨(R u32 Z1215 32),(R u48 Z2260 48),Z3656,Z5230⟩,⟨(R u21 Z1477 21),(R u112 Z2435 112),(R u81 Z4018 81),(R Z6415 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z6720 u89 89),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1556 96),(R u112 Z2487 112),(R u81 Z4102 81)⟩,⟨⟨Z531,(R (R (R Z7216 u74 74) u83 83) u89 89),Z531,Z531⟩,(R u116 Z1854 116),Z3035,(R u81 Z4370 81)⟩,⟨⟨Z894,(R (R Z7694 u89 89) u122 122),Z894,Z894⟩,(R u112 Z2067 112),Z3433,(R u81 Z4694 81)⟩,⟨Z1315,(R u125 Z2331 125),Z3763,Z5958⟩⟩,⟨⟨⟨Z247,(R (R Z6795 u82 82) u89 89),Z247,Z247⟩,(R u96 Z1600 96),Z2754,(R u81 Z4170 81)⟩,⟨⟨Z618,(R Z7296 u89 89),Z618,Z618⟩,Z1930,(R u125 (R (R Z3152 u117 117) u121 121) 125),(R u81 Z4450 81)⟩,⟨(R u21 Z1044 21),(R u105 Z2167 105),Z3488,Z4916⟩,⟨Z1380,(R u48 Z2364 48),Z3861,Z6130⟩⟩,⟨⟨⟨Z309,(R (R Z6948 u82 82) u89 89),Z309,Z309⟩,(R u96 Z1646 96),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u81 Z4234 81)⟩,⟨⟨Z676,(R Z7395 u122 122),Z676,Z676⟩,Z1971,(R Z3236 u55 55),(R u81 Z4514 81)⟩,⟨Z1148,(R u105 Z2228 105),Z3614,Z5158⟩,⟨(R u96 Z1440 96),(R u48 Z2407 48),Z3886,Z6342⟩⟩,⟨⟨⟨Z389,(R (R Z7082 u82 82) u83 83),Z389,Z389⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2958,(R u81 Z4302 81)⟩,⟨⟨Z765,(R Z7531 u82 82),Z765,Z765⟩,(R u119 Z2023 119),Z3325,(R u81 Z4610 81)⟩,⟨(R u32 Z1221 32),(R u112 Z2274 112),Z3670,Z5280⟩,⟨(R u125 Z1502 125),(R u48 Z2457 48),(R u81 Z4038 81),(R Z6432 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6745 u122 122),Z158,Z158⟩,(R u96 Z1560 96),(R u116 Z2671 116),(R u81 Z4118 81)⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7225 u74 74) u83 83),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u116 Z1863 116),(R (R Z3051 u115 115) u121 121),(R u81 Z4394 81)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7709 u89 89) u122 122),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u112 Z2074 112),Z3446,(R u81 Z4714 81)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R u125 (R u105 Z2340 105) 125),Z3823,Z5998⟩⟩,⟨⟨⟨Z267,(R Z6808 u83 83),Z267,Z267⟩,(R u96 Z1604 96),Z2774,(R u81 Z4186 81)⟩,⟨⟨Z634,(R Z7312 u82 82),Z634,Z634⟩,Z1943,(R u125 (R (R Z3157 u117 117) u121 121) 125),(R u81 Z4466 81)⟩,⟨Z1095,Z2199,Z3510,Z4957⟩,⟨(R Z1411 u83 83),(R u112 Z2378 112),Z3873,(R Z6194 u74 74)⟩⟩,⟨⟨⟨Z335,(R Z6966 u83 83),Z335,Z335⟩,(R u96 Z1650 96),Z2840,(R u81 Z4250 81)⟩,⟨⟨Z697,(R Z7421 u83 83),Z697,Z697⟩,Z1977,(R u125 (R u119 Z3252 119) 125),(R u81 Z4534 81)⟩,⟨(R u21 Z1160 21),Z2240,Z3618,Z5183⟩,⟨(R u96 Z1450 96),(R u48 Z2411 48),(R u81 Z3986 81),(R Z6366 u82 82)⟩⟩,⟨⟨⟨Z404,Z7143,Z404,Z404⟩,Z1770,(R (R Z2968 u50 50) u57 57),(R u81 Z4318 81)⟩,⟨⟨Z773,(R (R Z7579 u83 83) u89 89),Z773,Z773⟩,(R u48 Z2035 48),Z3333,(R u81 Z4626 81)⟩,⟨(R u96 Z1236 96),(R u112 Z2281 112),Z3684,Z5305⟩,⟨(R u32 Z1520 32),(R u48 Z2471 48),(R u81 Z4054 81),Z6536⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z6761 u74 74) u122 122),Z184,Z184⟩,(R u32 Z1574 32),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u81 Z4138 81)⟩,⟨⟨Z588,(R (R (R Z7245 u74 74) u89 89) u122 122),Z588,Z588⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R u116 Z3086 116),(R u81 Z4418 81)⟩,⟨⟨Z989,(R (R Z7730 u89 89) u122 122),Z989,Z989⟩,(R (R u105 (R Z2130 u97 97) 105) u121 121),Z3454,Z4742⟩,⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R u48 Z2350 48),Z3829,Z6042⟩⟩,⟨⟨⟨Z289,(R Z6837 u89 89),Z289,Z289⟩,(R u96 Z1608 96),(R (R Z2781 u114 114) u117 117),(R u81 Z4202 81)⟩,⟨⟨Z648,(R Z7323 u83 83),Z648,Z648⟩,Z1957,(R Z3182 u61 61),(R u81 Z4482 81)⟩,⟨(R u21 Z1102 21),(R Z2212 u41 41),Z3522,Z5064⟩,⟨(R u32 Z1418 32),(R u112 Z2388 112),Z3877,Z6234⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6989 u89 89) u122 122),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1654 96),(R (R Z2865 u52 52) u55 55),(R u81 Z4266 81)⟩,⟨⟨Z724,Z7453,Z724,Z724⟩,(R u119 Z2009 119),(R u48 (R u32 Z3284 32) 48),(R u81 Z4562 81)⟩,⟨(R u32 Z1203 32),(R u48 Z2249 48),Z3635,Z5203⟩,⟨(R u96 Z1457 96),(R u112 Z2431 112),(R u81 Z4002 81),(R Z6410 u83 83)⟩⟩,⟨⟨⟨Z475,(R (R Z7189 u74 74) u83 83),Z475,Z475⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3006,(R u81 Z4338 81)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7586 u83 83) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2045 48),Z3378,(R u81 Z4646 81)⟩,⟨(R u96 Z1244 96),Z2295,Z3733,Z5720⟩,⟨(R u32 Z1532 32),(R u112 Z2475 112),(R u81 Z4070 81),Z6572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),(R Z6714 u74 74),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1547 96),(R u112 Z2481 112),(R u81 Z4090 81)⟩,⟨⟨Z518,(R (R Z7207 u74 74) u82 82),Z518,Z518⟩,(R u116 Z1847 116),(R u51 Z3019 51),(R u81 Z4358 81)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7624 u83 83) u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2061 112),Z3412,(R u81 Z4682 81)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u105 Z2328 105),Z3760,Z5879⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6776 u122 122),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1579 32),Z2748,(R u81 Z4158 81)⟩,⟨⟨(R Z614 u74 74),(R (R Z7269 u74 74) u122 122),(R Z614 u74 74),(R Z614 u74 74)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),(R u125 Z3135 125),(R u81 Z4438 81)⟩,⟨(R Z1014 u52 52),Z2156,Z3464,Z4779⟩,⟨Z1374,(R u48 Z2361 48),Z3847,Z6070⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6909 u74 74),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1643 96),(R u119 Z2822 119),(R u81 Z4222 81)⟩,⟨⟨(R Z668 u69 69),(R Z7351 u89 89),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1968,Z3211,(R u81 Z4502 81)⟩,⟨(R (R Z1143 u82 82) u85 85),Z2224,Z3559,Z5096⟩,⟨(R u32 Z1426 32),(R u48 Z2403 48),Z3883,Z6314⟩⟩,⟨⟨⟨Z379,(R Z7051 u74 74),Z379,Z379⟩,Z1723,(R u119 (R u116 Z2872 116) 119),(R u81 Z4290 81)⟩,⟨⟨Z761,(R (R Z7514 u82 82) u89 89),Z761,Z761⟩,(R u119 Z2019 119),Z3317,(R u81 Z4594 81)⟩,⟨(R u32 Z1216 32),(R u48 Z2261 48),Z3661,Z5253⟩,⟨(R u21 Z1480 21),(R u112 Z2436 112),(R u81 Z4026 81),(R Z6416 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z6734 u82 82),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1557 96),(R u51 (R u49 Z2589 49) 51),(R u81 Z4106 81)⟩,⟨⟨Z545,(R (R Z7218 u74 74) u83 83),Z545,Z545⟩,(R u116 Z1856 116),(R (R Z3046 u115 115) u121 121),(R u81 Z4374 81)⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7697 u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R u112 Z2070 112),Z3434,(R u81 Z4702 81)⟩,⟨Z1316,(R u125 (R u105 Z2333 105) 125),Z3764,(R Z5963 u74 74)⟩⟩,⟨⟨⟨Z261,(R (R Z6803 u82 82) u122 122),Z261,Z261⟩,(R u96 Z1601 96),(R (R Z2756 u50 50) u53 53),(R u81 Z4174 81)⟩,⟨⟨Z621,Z7305,Z621,Z621⟩,Z1931,(R u125 (R (R Z3153 u117 117) u121 121) 125),(R u81 Z4454 81)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R Z2188 u74 74) u122 122),Z3491,Z4924⟩,⟨(R (R Z1407 u83 83) u89 89),(R u112 Z2375 112),Z3862,(R Z6170 u74 74)⟩⟩,⟨⟨⟨Z310,(R Z6954 u82 82),Z310,Z310⟩,(R u96 Z1647 96),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u81 Z4238 81)⟩,⟨⟨Z692,(R (R Z7412 u83 83) u89 89),Z692,Z692⟩,Z1972,(R u125 (R u119 Z3248 119) 125),(R u81 Z4522 81)⟩,⟨(R u21 Z1149 21),(R u105 Z2229 105),Z3615,Z5160⟩,⟨(R u96 Z1444 96),(R u48 Z2408 48),(R u81 Z3974 81),(R (R Z6350 u82 82) u83 83)⟩⟩,⟨⟨⟨Z392,(R Z7097 u83 83),Z392,Z392⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2959,(R u81 Z4306 81)⟩,⟨⟨Z768,(R (R Z7543 u82 82) u122 122),Z768,Z768⟩,Z2025,Z3326,(R u81 Z4614 81)⟩,⟨(R u96 Z1229 96),(R u112 Z2275 112),Z3675,Z5298⟩,⟨(R u125 Z1508 125),(R u48 Z2458 48),(R u81 Z4042 81),(R Z6494 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6750 u74 74) u82 82),Z159,Z159⟩,(R u96 Z1561 96),(R u116 Z2672 116),(R u81 Z4122 81)⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z7238 u74 74) u89 89),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1866,Z3052,(R u81 Z4398 81)⟩,⟨⟨Z941,(R Z7710 u89 89),Z941,Z941⟩,(R u112 Z2076 112),Z3449,(R u81 Z4718 81)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R u125 Z2341 125),Z3826,Z6030⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6816 u83 83),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1605 96),Z2775,(R u81 Z4190 81)⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7318 u82 82),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1948,Z3158,(R u81 Z4470 81)⟩,⟨(R u21 Z1096 21),Z2208,Z3515,Z4980⟩,⟨(R (R Z1412 u83 83) u89 89),(R u112 Z2385 112),Z3874,(R Z6198 u74 74)⟩⟩,⟨⟨⟨Z336,(R (R Z6968 u83 83) u122 122),Z336,Z336⟩,(R u96 Z1651 96),(R (R Z2861 u52 52) u55 55),(R u81 Z4254 81)⟩,⟨⟨(R Z719 u74 74),(R Z7435 u89 89),(R Z719 u74 74),(R Z719 u74 74)⟩,(R Z2001 u55 55),(R u48 (R u32 Z3274 32) 48),(R u81 Z4542 81)⟩,⟨(R u119 Z1184 119),Z2242,Z3619,Z5184⟩,⟨(R u96 Z1451 96),(R u112 Z2428 112),(R u81 Z3990 81),(R Z6368 u82 82)⟩⟩,⟨⟨⟨Z405,(R (R Z7175 u74 74) u83 83),Z405,Z405⟩,Z1796,(R (R Z2971 u50 50) u57 57),(R u81 Z4322 81)⟩,⟨⟨Z774,(R (R Z7580 u83 83) u89 89),Z774,Z774⟩,(R u48 Z2038 48),Z3335,(R u81 Z4634 81)⟩,⟨(R u96 Z1238 96),(R u112 Z2285 112),Z3688,Z5306⟩,⟨(R u32 Z1522 32),(R u112 Z2472 112),(R u81 Z4058 81),Z6538⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z6762 u74 74),Z185,Z185⟩,(R u32 Z1575 32),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u81 Z4142 81)⟩,⟨⟨Z590,(R (R Z7246 u74 74) u89 89),Z590,Z590⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R u116 Z3087 116),(R u81 Z4422 81)⟩,⟨⟨Z990,(R Z7773 u122 122),Z990,Z990⟩,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z3455,Z4751⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R u48 Z2351 48),Z3830,(R Z6050 u83 83)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6903 u74 74) u82 82),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1630 32),(R (R Z2782 u114 114) u117 117),(R u81 Z4206 81)⟩,⟨⟨Z654,(R Z7330 u83 83),Z654,Z654⟩,Z1959,Z3184,(R u81 Z4486 81)⟩,⟨(R u21 Z1105 21),Z2214,Z3524,Z5072⟩,⟨(R u32 Z1419 32),(R u112 Z2390 112),Z3878,(R Z6250 u89 89)⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6996,(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1655 96),(R Z2866 u52 52),(R u81 Z4270 81)⟩,⟨⟨Z735,(R (R Z7491 u82 82) u83 83),Z735,Z735⟩,Z2010,(R u112 (R u96 Z3300 96) 112),(R u81 Z4566 81)⟩,⟨(R u32 Z1206 32),(R u48 Z2253 48),Z3639,Z5211⟩,⟨(R u96 Z1458 96),(R u112 Z2432 112),(R u81 Z4006 81),(R Z6412 u83 83)⟩⟩,⟨⟨⟨Z478,(R (R Z7199 u74 74) u122 122),Z478,Z478⟩,Z1818,Z3009,(R u81 Z4342 81)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7588 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2047 48),Z3393,(R u81 Z4650 81)⟩,⟨(R u96 Z1245 96),Z2304,Z3735,Z5744⟩,⟨(R u32 Z1533 32),(R u112 Z2476 112),(R u81 Z4074 81),Z6584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R Z6717 u82 82),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1548 96),(R u112 Z2483 112),(R u81 Z4094 81)⟩,⟨⟨Z519,(R (R Z7210 u74 74) u82 82),Z519,Z519⟩,(R u116 Z1850 116),Z3031,(R u81 Z4362 81)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7630 u83 83) u122 122),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2064 112),Z3417,(R u81 Z4686 81)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u125 Z2329 125),Z3761,(R Z5902 u83 83)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6777,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1582 32),Z2749,(R u81 Z4162 81)⟩,⟨⟨Z616,(R (R Z7284 u74 74) u122 122),Z616,Z616⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),(R u125 Z3141 125),(R u81 Z4442 81)⟩,⟨(R u116 Z1035 116),Z2162,Z3465,Z4909⟩,⟨Z1375,(R u48 Z2362 48),Z3854,Z6094⟩⟩,⟨⟨⟨Z300,(R Z6912 u74 74),Z300,Z300⟩,(R u96 Z1644 96),(R u119 Z2823 119),(R u81 Z4226 81)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z7368,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1969,(R (R Z3233 u55 55) u61 61),(R u81 Z4506 81)⟩,⟨(R (R Z1144 u82 82) u85 85),Z2225,Z3591,Z5116⟩,⟨(R u32 Z1430 32),(R u48 Z2404 48),Z3884,Z6318⟩⟩,⟨⟨⟨Z380,Z7053,Z380,Z380⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u119 (R u116 Z2873 116) 119),(R u81 Z4294 81)⟩,⟨⟨Z762,(R (R Z7517 u82 82) u89 89),Z762,Z762⟩,(R u119 Z2020 119),Z3322,(R u81 Z4602 81)⟩,⟨(R u32 Z1218 32),(R u112 Z2269 112),Z3665,Z5267⟩,⟨(R u21 Z1483 21),(R u112 Z2437 112),(R u81 Z4030 81),(R Z6418 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z6735 u83 83),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1558 96),(R u51 (R u49 Z2590 49) 51),(R u81 Z4110 81)⟩,⟨⟨Z557,(R (R Z7222 u74 74) u83 83),Z557,Z557⟩,Z1857,(R (R Z3047 u115 115) u121 121),(R u81 Z4378 81)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7703 u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u112 Z2071 112),Z3437,(R u81 Z4706 81)⟩,⟨Z1317,(R u125 (R u105 Z2338 105) 125),Z3810,Z5990⟩⟩,⟨⟨⟨Z262,(R Z6804 u82 82),Z262,Z262⟩,(R u96 Z1602 96),(R (R Z2757 u50 50) u53 53),(R u81 Z4178 81)⟩,⟨⟨Z622,(R (R Z7307 u82 82) u83 83),Z622,Z622⟩,Z1933,(R u125 (R Z3155 u117 117) 125),(R u81 Z4458 81)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z2189,Z3493,Z4932⟩,⟨(R (R Z1408 u83 83) u89 89),(R u112 Z2376 112),Z3863,(R Z6174 u74 74)⟩⟩,⟨⟨⟨Z320,(R (R Z6956 u82 82) u122 122),Z320,Z320⟩,(R u96 Z1648 96),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u81 Z4242 81)⟩,⟨⟨Z694,(R Z7413 u83 83),Z694,Z694⟩,Z1974,(R u125 Z3249 125),(R u81 Z4526 81)⟩,⟨(R u21 Z1151 21),(R u105 Z2230 105),Z3616,Z5163⟩,⟨(R u96 Z1445 96),(R u48 Z2409 48),(R u81 Z3978 81),(R (R Z6352 u82 82) u83 83)⟩⟩,⟨⟨⟨Z401,(R Z7118 u89 89),Z401,Z401⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),Z2962,(R u81 Z4310 81)⟩,⟨⟨Z769,(R (R Z7558 u82 82) u122 122),Z769,Z769⟩,Z2030,Z3327,(R u81 Z4618 81)⟩,⟨(R u96 Z1232 96),(R u112 Z2279 112),Z3680,Z5303⟩,⟨(R (R Z1513 u85 85) u89 89),(R u48 Z2460 48),(R u81 Z4046 81),(R Z6525 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z6751 u74 74) u83 83),Z160,Z160⟩,Z1572,(R u116 Z2673 116),(R u81 Z4126 81)⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z7240 u74 74) u89 89),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1871,(R Z3077 u52 52),(R u81 Z4406 81)⟩,⟨⟨(R u51 Z945 51),(R (R Z7724 u89 89) u122 122),(R u51 Z945 51),(R u51 Z945 51)⟩,Z2079,Z3451,(R u81 Z4722 81)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z2348,Z3827,(R Z6035 u74 74)⟩⟩,⟨⟨⟨Z287,(R Z6830 u89 89),Z287,Z287⟩,(R u96 Z1606 96),Z2776,(R u81 Z4194 81)⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7321 u83 83) u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1950,(R Z3180 u61 61),(R u81 Z4474 81)⟩,⟨(R u21 Z1100 21),Z2209,Z3517,Z5058⟩,⟨Z1413,(R u112 Z2386 112),Z3875,(R Z6202 u74 74)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6969 u83 83),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1652 96),(R (R Z2862 u52 52) u55 55),(R u81 Z4258 81)⟩,⟨⟨(R Z720 u74 74),(R (R Z7441 u89 89) u122 122),(R Z720 u74 74),(R Z720 u74 74)⟩,(R Z2002 u55 55),(R u48 (R u32 Z3280 32) 48),(R u81 Z4550 81)⟩,⟨(R (R Z1195 u83 83) u85 85),(R u48 Z2247 48),Z3620,Z5185⟩,⟨(R u96 Z1452 96),(R u112 Z2429 112),(R u81 Z3994 81),(R Z6370 u82 82)⟩⟩,⟨⟨⟨Z471,(R (R Z7185 u74 74) u122 122),Z471,Z471⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z2999,(R u81 Z4330 81)⟩,⟨⟨Z775,(R (R Z7583 u83 83) u89 89),Z775,Z775⟩,(R u48 Z2041 48),Z3337,(R u81 Z4638 81)⟩,⟨(R u96 Z1241 96),(R u112 Z2286 112),Z3708,Z5436⟩,⟨(R u32 Z1530 32),(R u112 Z2473 112),(R u81 Z4062 81),(R Z6558 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z6765 u82 82),Z186,Z186⟩,(R u32 Z1576 32),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u81 Z4146 81)⟩,⟨⟨Z591,(R Z7249 u74 74),Z591,Z591⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R u116 Z3098 116),(R u81 Z4426 81)⟩,⟨Z991,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z3456,Z4761⟩,⟨Z1360,(R u48 Z2352 48),Z3831,(R Z6058 u89 89)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6904 u74 74) u83 83),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u32 Z1631 32),(R (R Z2783 u114 114) u117 117),(R u81 Z4210 81)⟩,⟨⟨Z660,(R Z7344 u89 89),Z660,Z660⟩,Z1960,(R u125 Z3192 125),(R u81 Z4490 81)⟩,⟨Z1114,(R u105 Z2217 105),Z3525,Z5089⟩,⟨(R u32 Z1420 32),Z2399,Z3879,(R Z6282 u122 122)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6998 u122 122),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1656 96),(R u119 (R u116 Z2867 116) 119),(R u81 Z4274 81)⟩,⟨⟨Z747,(R (R Z7492 u82 82) u83 83),Z747,Z747⟩,(R u119 Z2013 119),(R u112 (R u96 Z3306 96) 112),(R u81 Z4578 81)⟩,⟨(R u32 Z1209 32),(R u48 Z2255 48),Z3641,Z5213⟩,⟨Z1463,(R u112 Z2433 112),(R u81 Z4010 81),(R Z6413 u83 83)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R (R (R Z7202 u74 74) u82 82) u83 83),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1831,(R u51 Z3016 51),(R u81 Z4346 81)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7589 u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2048 48),Z3394,(R u81 Z4666 81)⟩,⟨(R u96 Z1247 96),(R Z2319 u61 61),Z3756,Z5745⟩,⟨(R u32 Z1534 32),(R u112 Z2477 112),(R u81 Z4078 81),Z6594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15153 ok15153)
