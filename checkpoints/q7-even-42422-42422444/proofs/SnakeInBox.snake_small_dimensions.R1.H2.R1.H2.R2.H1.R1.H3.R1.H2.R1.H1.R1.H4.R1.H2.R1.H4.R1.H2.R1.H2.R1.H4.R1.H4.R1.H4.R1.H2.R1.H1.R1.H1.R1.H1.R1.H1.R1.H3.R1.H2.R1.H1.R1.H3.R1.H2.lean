import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s34596 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3424599) (lf 8560235114981610897478) (lf 548875)) (node (lf 7583703081) (lf 8855148809891132719132) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 17248141326) (lf 7583965201) (lf 7583965201)) (node (lf 132506789224625) (lf 9076680866765797359628) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 17043571204107) (lf 3539327) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416622745) (lf 9150548923247225389096) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003799) (lf 2105452) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950943288) (lf 9076680867865308987406) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118209782210711) (lf 954858784151855150) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548465) (lf 9298077843139431333934) (lf 1548465) (lf 1548465)) (node (lf 1126021967399051474) (lf 1157560359734657128) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105599) (lf 1108000964973576212) (lf 2105599) (lf 2105599))) (node (node (lf 126455515512999) (lf 6862963493724590800912) (lf 126455515512999) (lf 126455515512999)) (node (lf 110514274869385) (lf 9298239993616737894484) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 9224254817156718952456) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 137452107808836) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188989885655154697) (lf 3260771) (lf 1098993765584830546) (lf 1188989885655154697)) (node (lf 12550856851) (lf 7379517370382741323804) (lf 12550856851) (lf 12550856851)) (node (lf 120410953392339) (lf 1107974028549603342) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 9224416948942327840780) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837190414786698) (lf 783709902542848024) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8389107771) (lf 7600869300864496861228) (lf 8389107771) (lf 8389107771)) (node (lf 122609976631447) (lf 141302814277668) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979451) (lf 1107963581578444814) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 972878685320454280) (lf 1144016568389754938) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1459212463588810818) (lf 9372062977818008420398) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 16980353237) (lf 630578721870413832) (lf 16980353237) (lf 16980353237)) (node (lf 3416479) (lf 1044917583901655062) (lf 3416479) (lf 3416479))) (node (node (lf 128104447402121) (lf 7379508356586416799760) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 1157502079175065608) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 7231763265011608305676) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 16778215532) (lf 3326251) (lf 3326251)))) (node (node (node (lf 900812294652502148) (lf 3408241) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1499191) (lf 8043618172535514284062) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 127554154201108) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513076) (lf 82472901722126) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 97316511015049) (lf 774706001822973982) (lf 97316511015049) (lf 97316511015049)) (node (lf 16980091037) (lf 8855337969871575646252) (lf 16980091037) (lf 16980091037)) (node (lf 8120901719) (lf 1157559255793827878) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034554964132026) (lf 11140382740) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572614550765582) (lf 1080981565829988419) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1026937276964839556) (lf 9371909859828724056118) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 14967070927) (lf 891787497707831304) (lf 14967070927) (lf 14967070927)) (node (lf 3408145) (lf 945838392368316438) (lf 3408145) (lf 3408145))) (node (node (lf 7315365933) (lf 9371657641756916432920) (lf 7315365933) (lf 7315365933)) (node (lf 12249124504285802504204) (lf 1044923633363648520) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 128108474212521) (lf 7231799293808627335180) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178821) (lf 115455969345572) (lf 3178821) (lf 3178821)))) (node (node (node (lf 86321394720901) (lf 3506553) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802505322663) (lf 6641602578033813061672) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679573217476) (lf 1157560354231730198) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204444672183) (lf 135249460641806) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1243039680132481045) (lf 837764093187670060) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 17114325167) (lf 9298140892434703007788) (lf 17114325167) (lf 17114325167)) (node (lf 14564270233) (lf 1044943976006484038) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606779068) (lf 882796790993436692) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319057) (lf 5829873768000938803216) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 9371909869724328706120) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 115457848393736) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 16375513124) (lf 3490073) (lf 3490073))) (node (node (lf 3154436111) (lf 9371765728147973521432) (lf 3154436111) (lf 3154436111)) (node (lf 114912858267791) (lf 1157516373094875148) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441600868428) (lf 137448349712396) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3539273) (lf 891820485607211076) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 9224317901636362715206) (lf 1204363)) (node (lf 11879702673) (lf 6420241642551826022428) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 891801246435426318) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011328954544) (lf 891789699281633292) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 43432789794827) (lf 783705504496336912) (lf 43432789794827) (lf 43432789794827)) (node (lf 16711622809) (lf 9372080988917983051816) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 17248993398) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 891790798793261070) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 963870386419851410) (lf 1116988373153112110) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1515681) (lf 9298086850338686091310) (lf 1515681) (lf 1515681)) (node (lf 8389369947) (lf 141304022384748) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 135247849947156) (lf 3162371) (lf 3162371))) (node (node (lf 26940786663461) (lf 7895981161854204739600) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 9372026971011221946454) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990887) (lf 9002902895471056437256) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 134153707094086) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92918464454789) (lf 3211625) (lf 9224471030620763357266) (lf 92918464454789)) (node (lf 133053122248850) (lf 9372080982320913285148) (lf 133053122248850) (lf 133053122248850)) (node (lf 120410953375891) (lf 141297310679060) (lf 120410953375891) (lf 120410953375891)) (node (lf 1675407239156768852) (lf 9224470992137856385036) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 9346855575561) (lf 1080947480969371672) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094009373) (lf 8855247897879028072492) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068487) (lf 137449758998564) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702429936633724986) (lf 10066509844) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10478164998020239958028) (lf 1135017065582231619) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 112713432342661) (lf 9372026952319524274228) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826911) (lf 639585915219591176) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 7748515298953851863062) (lf 3547567) (lf 3547567))) (node (node (lf 1044936279962468488) (lf 9150485859658302554128) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772377293) (lf 141296371138568) (lf 15772377293) (lf 15772377293)) (node (lf 66528037642281) (lf 639588120148426764) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 91266713174052) (lf 3359031) (lf 3359031)))) (node (node (node (lf 106507) (lf 3178869) (lf 106507) (lf 106507)) (node (lf 11437260579666835849238) (lf 7600959365160463040542) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 64327135043605) (lf 141303753916436) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 675618016679084046) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7674638256168252850316) (lf 1080950779504255006) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341883) (lf 8043699245025388494892) (lf 8523341883) (lf 8523341883)) (node (lf 5973385241) (lf 1157533969039278148) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084845) (lf 15570108436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 999887088878010510) (lf 1135026961187029059) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1468216364308684866) (lf 9372080996614564446262) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 17114587351) (lf 1098953083653881864) (lf 17114587351) (lf 17114587351)) (node (lf 3522833) (lf 9076843001849941131286) (lf 3522833) (lf 3522833))) (node (node (lf 103365905588364) (lf 6641602569237720039448) (lf 103365905588364) (lf 103365905588364)) (node (lf 14832738501) (lf 1157559253780561928) (lf 14832738501) (lf 14832738501)) (node (lf 136904835670185) (lf 675616917167456268) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342661) (lf 7748515307749944885286) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112710479126669) (lf 3244411) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655833) (lf 7895990182247599030312) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 17248337958) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 945833992576598030) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47830836387863) (lf 954857684640227372) (lf 47830836387863) (lf 47830836387863)) (node (lf 516145) (lf 9298276000423524368428) (lf 516145) (lf 516145)) (node (lf 67626206978131) (lf 1157559257941311558) (lf 67626206978131) (lf 67626206978131)) (node (lf 8523833439) (lf 891820483057057812) (lf 8523833439) (lf 8523833439))) (node (node (lf 160532187643941) (lf 7600761199080276983824) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259986953) (lf 8855419052257054507084) (lf 57729259986953) (lf 57729259986953)) (node (lf 1826977) (lf 135249057988616) (lf 1826977) (lf 1826977)) (node (lf 3440925) (lf 108862791794726) (lf 3440925) (lf 3440925))) (node (node (lf 104465417232550) (lf 9371846792941266337816) (lf 104465417232550) (lf 104465417232550)) (node (lf 122609439662223) (lf 891789696731193356) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751503) (lf 1044912086343516172) (lf 8523751503) (lf 8523751503)) (node (lf 3440975) (lf 8560235113882099269700) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 13221601413) (lf 3440993) (lf 1098987168515063878) (lf 13221601413)) (node (lf 16174686381) (lf 9297933718055750565916) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 1044923633766301710) (lf 16174948553) (lf 16174948553)) (node (lf 2007283) (lf 8560235083095773691916) (lf 2007283) (lf 2007283))) (node (node (lf 96217938927759) (lf 963849490866397200) (lf 96217938927759) (lf 96217938927759)) (node (lf 1414197357364871227) (lf 7822203208151649861676) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 103367511432038939215052822) (lf 141298384551972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238745) (lf 945833994321805326) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84628054252200188107210772) (lf 1080962874132160564) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105505) (lf 9150548926545760272430) (lf 2105505) (lf 2105505)) (node (lf 8389369933) (lf 5239505895649074839560) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 108861718052886) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 9297933711458680799248) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 9372026973210245202010) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 9076743914961557405704) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 14093746258) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261111941) (lf 3195245) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339638464533) (lf 8043555122140730982430) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089988771796639890) (lf 2105364) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104664576213) (lf 747675606019375118) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175837705) (lf 774704902311346204) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685107373) (lf 9371765739143089799212) (lf 12685107373) (lf 12685107373)) (node (lf 8191327264458147414166) (lf 945847192018108454) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067229403) (lf 891795194289242132) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 990895282853224588) (lf 1144026463994478659) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125908377247941) (lf 9371846809433940754486) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087583) (lf 7748272096877392019464) (lf 6376087583) (lf 6376087583)) (node (lf 3293449) (lf 9076680872263355498518) (lf 3293449) (lf 3293449))) (node (node (lf 3154485259) (lf 9372026932528314974224) (lf 3154485259) (lf 3154485259)) (node (lf 128657491869900) (lf 1157516372826439688) (lf 128657491869900) (lf 128657491869900)) (node (lf 1621361844068098088) (lf 882782497342128140) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3350935) (lf 107759387836452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171595) (lf 3211639) (lf 1171595) (lf 1171595)) (node (lf 101717107859607) (lf 9371909846634584522782) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 891795194289332246) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440148023) (lf 9529753614) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14161207443) (lf 783718698635870248) (lf 14161207443) (lf 14161207443)) (node (lf 12819325111) (lf 9298086849239174463532) (lf 12819325111) (lf 12819325111)) (node (lf 14564384981) (lf 141300398391364) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792886373586534460) (lf 16778215444) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1318945) (lf 1144046255204073539) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 9298239979323086733370) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114587295) (lf 8559964864919107715080) (lf 17114587295) (lf 17114587295)) (node (lf 3326229) (lf 1125982378402873366) (lf 3326229) (lf 3326229))) (node (node (lf 12617883788) (lf 7379481339386699038744) (lf 12617883788) (lf 12617883788)) (node (lf 990906280989720716) (lf 1157507577001721868) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9150634525732254580904) (lf 91268860657676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260743) (lf 7748524314949199642662) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825541145) (lf 7379517376979811090472) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254343) (lf 13288874054) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372063017957968363702) (lf 7231871352502177021966) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1252047979033067543) (lf 1116987273641484332) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1056817) (lf 7600896323561772761134) (lf 1056817) (lf 1056817)) (node (lf 1558312547588472923) (lf 141301337915474) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 9445881521099733975230) (lf 1044943972181000212) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 161631296618535) (lf 7526983229984559317008) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135754527527676485877828) (lf 9372081008709192351820) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1810593) (lf 7231871349203642138632) (lf 1810593) (lf 1810593)) (node (lf 3359007) (lf 134151559610406) (lf 3359007) (lf 3359007))) (node (node (lf 104465350049934) (lf 9371909843336049639448) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436465225) (lf 1157540562351046668) (lf 5436465225) (lf 5436465225)) (node (lf 201219084517454) (lf 7231871351402665394188) (lf 201219084517454) (lf 201219084517454)) (node (lf 3195219) (lf 9224317900536851087428) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 40133852274697) (lf 3539297) (lf 1044950569519480914) (lf 40133852274697)) (node (lf 12550856885) (lf 7527055294175667142684) (lf 12550856885) (lf 12550856885)) (node (lf 50033618231379) (lf 78073983500302) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 9224317869750525509644) (lf 16846315731) (lf 16846315731))) (node (node (lf 113810124955787) (lf 1134986279256612880) (lf 113810124955787) (lf 113810124955787)) (node (lf 1548349) (lf 6715425585324827770924) (lf 1548349) (lf 1548349)) (node (lf 119311441649815) (lf 141300532297764) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302006923448) (lf 1044913186124136462) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 828750302635278472) (lf 1144014369366499382) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 680003) (lf 9371927869829187059758) (lf 680003) (lf 680003)) (node (lf 14832853197) (lf 7231754255613330292744) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 135249997512726) (lf 3293443) (lf 3293443))) (node (node (lf 97318121824393) (lf 7527055287578597376016) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906121) (lf 9372081032898448162936) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 639588114242846732) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 15570141288) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110512261243017) (lf 3211631) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363716799950966136852) (lf 8855220868584682405918) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 48933972369477) (lf 108862456250388) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461493) (lf 78072573493262) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 82209907429036952849055752) (lf 954848888547205148) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058205) (lf 9297996777246626889772) (lf 12685058205) (lf 12685058205)) (node (lf 9076798001593970114710) (lf 91266713174049) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578660539) (lf 1098960780235292692) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10551816850933027094542) (lf 1135020364117164099) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1026937276964864197) (lf 7896161326730020814902) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8523604047) (lf 675614712372822024) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 9002902903167637831702) (lf 3211535) (lf 3211535))) (node (node (lf 163831125229578) (lf 7379409281792660979736) (lf 163831125229578) (lf 163831125229578)) (node (lf 128657491869834) (lf 1157532865501102088) (lf 128657491869834) (lf 128657491869834)) (node (lf 136904835915945) (lf 1098955282677137420) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473729) (lf 1044943972181000228) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42334217707533) (lf 3408249) (lf 42334217707533) (lf 42334217707533)) (node (lf 16577454263) (lf 9298239963929923944478) (lf 16577454263) (lf 16577454263)) (node (lf 134704470319301) (lf 945838393777602582) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684412239320891446) (lf 115458251046926) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46732801155093) (lf 1116985074618228776) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292335) (lf 8855401020266358947884) (lf 12819292335) (lf 12819292335)) (node (lf 14564368585) (lf 945864778902454305) (lf 14564368585) (lf 14564368585)) (node (lf 139104664395965) (lf 115454224138260) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270353) (lf 5829855753602429288464) (lf 270353) (lf 270353)) (node (lf 117661570236615) (lf 8855365006862502707272) (lf 117661570236615) (lf 117661570236615)) (node (lf 761937) (lf 9127100424) (lf 761937) (lf 761937)) (node (lf 3326231) (lf 13288128548) (lf 3326231) (lf 3326231))) (node (node (lf 3154436111) (lf 7379517368183718068248) (lf 3154436111) (lf 3154436111)) (node (lf 5302181903) (lf 17248124940) (lf 5302181903) (lf 5302181903)) (node (lf 68727060930637) (lf 127552744914956) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408201) (lf 9002956955159259398182) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7527046286980976582794) (lf 3383707) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416639145) (lf 8855337967672552390696) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907539) (lf 17248698450) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372058511608756486326) (lf 9002758783581515202574) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985504407) (lf 819750794189783086) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564849) (lf 7600959373956556062766) (lf 1564849) (lf 1564849)) (node (lf 14967070931) (lf 1157562557281550418) (lf 14967070931) (lf 14967070931)) (node (lf 1056895) (lf 1126008766681628692) (lf 1056895) (lf 1056895))) (node (node (lf 127005338443943) (lf 6420223621556246741008) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485861384) (lf 9298239990318203011150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105553) (lf 7305793433487435923464) (lf 2105553) (lf 2105553)) (node (lf 3490079) (lf 127556503011396) (lf 3490079) (lf 3490079))) (node (node (lf 7583703087) (lf 6862900449926877265948) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 88520215658510) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 7748515293456293724172) (lf 1974385) (lf 1974385)) (node (lf 3391829) (lf 1098986069003436100) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 17314627594) (lf 3359067) (lf 945864780647383110) (lf 17314627594)) (node (lf 7583703057) (lf 9297870667660967264284) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 88520215789582) (lf 14027448525) (lf 14027448525)) (node (lf 140753663492304) (lf 9224254819355742208012) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 25840603766799) (lf 684626312694005776) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622837) (lf 9371909852132142661672) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907527) (lf 16375881844) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955258445950812216) (lf 9224254820455253835790) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 819742003801809042) (lf 963865983540813870) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1548449) (lf 7896134300734210031662) (lf 1548449) (lf 1548449)) (node (lf 1810525) (lf 1157562558757945448) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 1126015363751493652) (lf 2105597) (lf 2105597))) (node (node (lf 126456052383911) (lf 7379472327789397770256) (lf 126456052383911) (lf 126456052383911)) (node (lf 128107132035271) (lf 9372026969911710318676) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925349) (lf 7748524298456525225992) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 115462009143366) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188989886728896521) (lf 3309923) (lf 1108000964973789266) (lf 1188989886728896521)) (node (lf 16308986039) (lf 9371765730346996776988) (lf 16308986039) (lf 16308986039)) (node (lf 118211795902611) (lf 1157560353694859278) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867061) (lf 1098955282677858316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837191354318991) (lf 810731500307120152) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094074925) (lf 7822230229749414133804) (lf 4094074925) (lf 4094074925)) (node (lf 135804116164807) (lf 17247862820) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727731871803) (lf 1125977980356362254) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 927851479636181059) (lf 1286173) (lf 1286173)) (node (lf 1459212463857246274) (lf 9372080992216517935150) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14832803997) (lf 9002641686692668473352) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 1098960780235407382) (lf 3449251) (lf 3449251))) (node (node (lf 828759099802173576) (lf 9371765723749927010320) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14698537165) (lf 725157614459142152) (lf 14698537165) (lf 14698537165)) (node (lf 1108013067185733798) (lf 7305550241306580729868) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3391789) (lf 882796790993436708) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900812294652559497) (lf 3441009) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 31339772698647) (lf 8855274911780210950174) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 141302814277652) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618382004) (lf 675618011847245838) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 114908697059465) (lf 783713201077731358) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228341815) (lf 9150485875051465343020) (lf 4228341815) (lf 4228341815)) (node (lf 5973401625) (lf 1157560355305472038) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 13153894420) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 105014031999119) (lf 1135024762163740739) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 9150666024534118629430) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 945830694041583624) (lf 17114587355) (lf 17114587355)) (node (lf 3440913) (lf 9002956946363166375958) (lf 3440913) (lf 3440913))) (node (node (lf 7315234829) (lf 6420223625954293252120) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114897932) (lf 1157552656710696968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803273) (lf 7305586270103599759372) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195205) (lf 1098993765584617508) (lf 3195205) (lf 3195205)))) (node (node (node (lf 95117487743109) (lf 3539321) (lf 95117487743109) (lf 95117487743109)) (node (lf 135801968320663) (lf 7379481348182792060968) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854716114) (lf 1318948) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775440087) (lf 137448483930126) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1243039680132513813) (lf 900814488306475052) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 17114325151) (lf 9371927868729675431980) (lf 17114325151) (lf 17114325151)) (node (lf 16711884953) (lf 1157552660871446598) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609204125884) (lf 891803990382395412) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 29140078370853) (lf 6346382602065745772560) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 9372026963314640552008) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827033) (lf 127552476479496) (lf 1827033) (lf 1827033)) (node (lf 3522841) (lf 16509747236) (lf 3522841) (lf 3522841))) (node (node (lf 97318524477583) (lf 7379535382582227583000) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972615) (lf 882794047046451212) (lf 14966972615) (lf 14966972615)) (node (lf 1639378441600868396) (lf 882782497342259212) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3391821) (lf 9002902928456405270596) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 9799024772) (lf 3318163) (lf 1044943972449714246) (lf 9799024772)) (node (lf 16174686383) (lf 6641602571436743295004) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 1157533965415399438) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 9002902897670079692812) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863667727) (lf 810727102260609040) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 6641611587432091074604) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 16778535034) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554777) (lf 9002902898769591320590) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1253401) (lf 1135002771931029550) (lf 1253401) (lf 1253401)) (node (lf 2105529) (lf 9371873826633658515502) (lf 2105529) (lf 2105529)) (node (lf 6241869853) (lf 1157560360539963508) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 10066624534) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174565) (lf 8043555114444149587984) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 9372062999808240975958) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 8560235080896750436360) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 135253218738246) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499205) (lf 3309929) (lf 9224480037820018114642) (lf 110510650499205)) (node (lf 133053390684306) (lf 6420223629252828135454) (lf 133053390684306) (lf 133053390684306)) (node (lf 133605092909203) (lf 270356) (lf 133605092909203) (lf 133605092909203)) (node (lf 1675407239156768820) (lf 675618010907705358) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 26939175854093) (lf 1116976278525206552) (lf 26939175854093) (lf 26939175854093)) (node (lf 8389107757) (lf 9150395803058917769260) (lf 8389107757) (lf 8389107757)) (node (lf 122609976533143) (lf 141304022384676) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204713140467) (lf 82465788182548) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 85837127663781805736230924) (lf 1144024264971190339) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377215173) (lf 9372080995515052818484) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087639) (lf 5534662808028219293704) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 8560172038198548529174) (lf 3383707) (lf 3383707))) (node (node (lf 8560118009301034123400) (lf 9298059812248247402512) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14698520715) (lf 10805641224) (lf 14698520715) (lf 14698520715)) (node (lf 62129453998121) (lf 9076437672385918910476) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506487) (lf 891820483057057828) (lf 3506487) (lf 3506487)))) (node (node (node (lf 122891) (lf 3277173) (lf 122891) (lf 122891)) (node (lf 12416639143) (lf 7600977379558972555294) (lf 12416639143) (lf 12416639143)) (node (lf 102762974726248130400632900) (lf 141304022384660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 9002686725987477143566) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252850312) (lf 1134993975838007326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309039) (lf 9371864818334892130348) (lf 4228309039) (lf 4228309039)) (node (lf 8120901705) (lf 1157540566109143108) (lf 8120901705) (lf 8120901705)) (node (lf 68727732019293) (lf 884756) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 999903581619609750) (lf 1144034160575987779) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1468220762355195970) (lf 8855355991966666555450) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967038111) (lf 82472499068936) (lf 14967038111) (lf 14967038111)) (node (lf 3178773) (lf 9224416954439885979670) (lf 3178773) (lf 3178773))) (node (node (lf 12617908397) (lf 7379472332187444281368) (lf 12617908397) (lf 12617908397)) (node (lf 13758931085) (lf 725157614727577612) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052579048063176) (lf 9002686724887965515788) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162439) (lf 8560172046994641551398) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112711552868493) (lf 3277179) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 8855220874082240544808) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587207) (lf 13154656324) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310192311) (lf 78072573624334) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447000599) (lf 963864884029186092) (lf 47832447000599) (lf 47832447000599)) (node (lf 1056831) (lf 9372080991117006307372) (lf 1056831) (lf 1056831)) (node (lf 67626341195859) (lf 1157560357452955718) (lf 67626341195859) (lf 67626341195859)) (node (lf 115457138711704186634616894) (lf 945863679390810132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 160532187676709) (lf 9371648630159615164432) (lf 160532187676709) (lf 160532187676709)) (node (lf 44535120437257) (lf 9298140910026889052236) (lf 44535120437257) (lf 44535120437257)) (node (lf 1810649) (lf 137448081276936) (lf 1810649) (lf 1810649)) (node (lf 3473693) (lf 115459861659686) (lf 3473693) (lf 3473693))) (node (node (lf 96768768655502) (lf 9371864807339775852568) (lf 96768768655502) (lf 96768768655502)) (node (lf 999913480378695822) (lf 891789700690919436) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8523751471) (lf 1098955282677268492) (lf 8523751471) (lf 8523751471)) (node (lf 3457359) (lf 945863681135755332) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 107761535877253) (lf 3473761) (lf 1107994367904022598) (lf 107761535877253)) (node (lf 11879653521) (lf 9371720694350722990108) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 1157552657113350158) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 945832894810177548) (lf 16846348531) (lf 16846348531))) (node (node (lf 113810124972175) (lf 981863889644314640) (lf 113810124972175) (lf 113810124972175)) (node (lf 16845873339) (lf 8855220876281263800364) (lf 16845873339) (lf 16845873339)) (node (lf 119311441748167) (lf 107762944606244) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360920) (lf 9002956941965119864846) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84628054252200188107210760) (lf 1135006070465912884) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9445588753034933305504) (lf 9371909855430677545006) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 630578715964833800) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 115458787917846) (lf 3252619) (lf 3252619))) (node (node (lf 26940786647049) (lf 9371720687753653223440) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502109321) (lf 9372081016405773746266) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 9224317867551502254088) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 134154512400466) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92919001391241) (lf 3244397) (lf 92919001391241) (lf 92919001391241)) (node (lf 64325255864341) (lf 6715398556030482104350) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089990970819895442) (lf 91270269943828) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 139104933028053) (lf 891790796242714638) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361882121) (lf 783712101566103580) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107357) (lf 7379535393577343860780) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061571222) (lf 1157540564095877158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067163867) (lf 945838390622994452) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 990895282853224588) (lf 981897974504865859) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111747289221) (lf 9371864823832450269238) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054863) (lf 8559928836122088685576) (lf 6376054863) (lf 6376054863)) (node (lf 3326217) (lf 9224254824853300346902) (lf 3326217) (lf 3326217))) (node (node (lf 163831125229612) (lf 9372080975723843518480) (lf 163831125229612) (lf 163831125229612)) (node (lf 119860593524874) (lf 882780298318979080) (lf 119860593524874) (lf 119860593524874)) (node (lf 1621357445551554600) (lf 891789696731086860) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3375425) (lf 1098986069003108388) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 8855419026968287068190) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771155) (lf 891795198249058326) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826975031351) (lf 91268994875406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1728659) (lf 900812289283219496) (lf 1728659) (lf 1728659)) (node (lf 12819325103) (lf 9371873825534146887724) (lf 12819325103) (lf 12819325103)) (node (lf 14564384969) (lf 1157559257807093828) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245789) (lf 91262015537172) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270367) (lf 1135043453861691459) (lf 270367) (lf 270367)) (node (lf 127008023060679) (lf 9372026955618059157562) (lf 127008023060679) (lf 127008023060679)) (node (lf 778333) (lf 9002686722688942260232) (lf 778333) (lf 778333)) (node (lf 3211543) (lf 9076897045045469675542) (lf 3211543) (lf 3211543))) (node (node (lf 103365905588364) (lf 7600842268271616311320) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695823) (lf 9395511308) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 107761535320076) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293511) (lf 891803992932794406) (lf 3293511) (lf 3293511)))) (node (node (node (lf 6346382602072256233604) (lf 3473789) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8120639529) (lf 8855256902879259574312) (lf 8120639529) (lf 8120639529)) (node (lf 48934106488855) (lf 13288611910) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372063017957968232630) (lf 7305658328797149446158) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1252047979033116695) (lf 1135001672419401772) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 96718788214909369626001440) (lf 8855274920576303972398) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853203) (lf 1098993768604794962) (lf 14832853203) (lf 14832853203)) (node (lf 1153061709118423230) (lf 108858899480596) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 161631833489447) (lf 8855148803294062952464) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135164195684672269221896) (lf 8855401038958056620110) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777873) (lf 7748380183268449107976) (lf 1777873) (lf 1777873)) (node (lf 3408159) (lf 137450094542886) (lf 3408159) (lf 3408159))) (node (node (lf 3288719405) (lf 9372026936926361485336) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 1157552656979132428) (lf 7583965263) (lf 7583965263)) (node (lf 201219084517422) (lf 7748380185467472363532) (lf 201219084517422) (lf 201219084517422)) (node (lf 3277139) (lf 1044942872938086468) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 40134926016521) (lf 3162467) (lf 9003056058540317540434) (lf 40134926016521)) (node (lf 12282405011) (lf 7600842270470639566876) (lf 12282405011) (lf 12282405011)) (node (lf 1522263958689046594) (lf 141296774512654) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 2056435) (lf 1044912086612508684) (lf 2056435) (lf 2056435))) (node (node (lf 113811198828687) (lf 1143993478645571600) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124085) (lf 6862999537914772619308) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415255) (lf 115459526115364) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854496202495295672) (lf 9003056021156922195982) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 972865490711134344) (lf 927843783054745658) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1613893) (lf 9150666020136072118318) (lf 1613893) (lf 1613893)) (node (lf 16980353243) (lf 7305541231908302716936) (lf 16980353243) (lf 16980353243)) (node (lf 3318163) (lf 137449020801046) (lf 3318163) (lf 3318163))) (node (node (lf 128104984289447) (lf 7600842263873569800208) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 141296371245064) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 5534662810227242549260) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 135255500439656) (lf 3244331) (lf 3244331)))) (node (node (node (lf 756688309946753156) (lf 3244399) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16443187381) (lf 8855256897381701435422) (lf 16443187381) (lf 16443187381)) (node (lf 64327403610195) (lf 141300532297748) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664330421) (lf 1098956382188765198) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 79724190736521) (lf 1080949679992627228) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091061) (lf 9371783753541599313964) (lf 16980091061) (lf 16980091061)) (node (lf 1777753) (lf 91270270517286) (lf 1777753) (lf 1777753)) (node (lf 9372081034555501134042) (lf 1107967979624251412) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10551960966121102950414) (lf 1144027563506122819) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 954875284611965060) (lf 9371900852629469298742) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6375989279) (lf 9126969352) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 9076689879462610255894) (lf 3244303) (lf 3244303))) (node (node (lf 1417261) (lf 7600770210677578252312) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 891801246032773128) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 1125976880844013580) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506497) (lf 108858899480612) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282290327) (lf 9372026940224896368670) (lf 12282290327) (lf 12282290327)) (node (lf 134704738771141) (lf 1157540563022135318) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537855774774) (lf 127552879132686) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 46732801187861) (lf 1144006672785104936) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292319) (lf 9150548925446248644652) (lf 12819292319) (lf 12819292319)) (node (lf 16711885013) (lf 945864784204152902) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606975708) (lf 127550328438804) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319071) (lf 6420151563962208682000) (lf 1319071) (lf 1319071)) (node (lf 126457663258823) (lf 9371873840927309676616) (lf 126457663258823) (lf 126457663258823)) (node (lf 1056861) (lf 91268592222216) (lf 1056861) (lf 1056861)) (node (lf 3408153) (lf 14093533220) (lf 3408153) (lf 3408153))) (node (node (lf 385063) (lf 7896026202248525037592) (lf 385063) (lf 385063)) (node (lf 12322848423588720590862) (lf 88520081571852) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930605) (lf 9396125708) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424585) (lf 9224317884044176670758) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7527046286980775231620) (lf 3408255) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639129) (lf 9371846801737359360040) (lf 12416639129) (lf 12416639129)) (node (lf 52232641470487) (lf 15570575464) (lf 52232641470487) (lf 52232641470487)) (node (lf 2039929) (lf 7305793436785970806798) (lf 2039929) (lf 2039929))) (node (node (lf 118208171548823) (lf 900815587818102830) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564833) (lf 8855337970971087274030) (lf 1564833) (lf 1564833)) (node (lf 138003676356819) (lf 141302814310504) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056893) (lf 1044950569250865172) (lf 1056893) (lf 1056893))) (node (node (lf 127005875314855) (lf 7600815242275805528080) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 9372026966613175435342) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 7748515291257270468616) (lf 1712289) (lf 1712289)) (node (lf 3522847) (lf 13154222148) (lf 3522847) (lf 3522847))) (node (node (lf 3288702993) (lf 7379409283991684235292) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 141296773791758) (lf 5436448785) (lf 5436448785)) (node (lf 7584194665) (lf 8560172032700990390284) (lf 7584194665) (lf 7584194665)) (node (lf 3424597) (lf 1107993268392394820) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1138821) (lf 3391835) (lf 9002956972751445442630) (lf 1138821)) (node (lf 11879702701) (lf 6420223628153316507676) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 747686058359308302) (lf 14027448521) (lf 14027448521)) (node (lf 140753663492272) (lf 7748524300655548481548) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 43432789811215) (lf 756683906732064784) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416524441) (lf 9372026945722454507560) (lf 12416524441) (lf 12416524441)) (node (lf 52232641372183) (lf 17248977012) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643749955258445145505848) (lf 7748524301755060109326) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 963857191877664914) (lf 981880382318731310) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 2105533) (lf 8855364992568851546158) (lf 2105533) (lf 2105533)) (node (lf 6241869909) (lf 141303619682412) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 127550597431316) (lf 2105593) (lf 2105593))) (node (node (lf 126456052433063) (lf 7600833256674315042832) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912455614601) (lf 9372081013107238862932) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990885) (lf 8560181037701221892104) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 127556637229126) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188989886728962057) (lf 3342691) (lf 1126015363751706706) (lf 1188989886728962057)) (node (lf 102266796671122) (lf 9371864809538799108124) (lf 102266796671122) (lf 102266796671122)) (node (lf 120410819158163) (lf 1125988427059118094) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528305913909) (lf 1107962482066817036) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354310794) (lf 900803493190197272) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094074909) (lf 7896017206044386557996) (lf 4094074909) (lf 4094074909)) (node (lf 118211661586583) (lf 141303619682340) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243499579) (lf 9076897040647423164430) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10478020867438799912972) (lf 1080973869248479299) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117111747322053) (lf 9371765743541136310324) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 9076428662987640897544) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 7231871356900223533078) (lf 3482023) (lf 3482023))) (node (node (lf 1044936280432255142) (lf 7600959357463881646096) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 15772278989) (lf 88519813005320) (lf 15772278989) (lf 15772278989)) (node (lf 1908841) (lf 7748272099076415275020) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 891803990382395428) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 34638307581975) (lf 9297996769550045495326) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135158293) (lf 17247862804) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150688575524852891828) (lf 7231799294908138962958) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 6493974569610265067656) (lf 918821190502998046) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228341807) (lf 9371846803936382615596) (lf 4228341807) (lf 4228341807)) (node (lf 5973385289) (lf 1157562554328760358) (lf 5973385289) (lf 5973385289)) (node (lf 9372076526007534436538) (lf 13288128532) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 122606218043535) (lf 1144031961552699459) (lf 122606218043535) (lf 122606218043535)) (node (lf 47834058006599) (lf 9372026953419035902006) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 1044909887320129544) (lf 14967070879) (lf 14967070879)) (node (lf 3457297) (lf 9076743922658138800150) (lf 3457297) (lf 3457297))) (node (node (lf 59926403915789) (lf 6715371531134182948888) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432133) (lf 141296371859464) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803241) (lf 7748308127873434304524) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227973) (lf 1126015363751493668) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112709673787525) (lf 3187075) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076653869361651826838) (lf 7600842277067709333544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070630109380) (lf 2105380) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775308983) (lf 747675606019506190) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1237015) (lf 918828887084392492) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 9298239971626505338924) (lf 516157) (lf 516157)) (node (lf 9150562459341049888920) (lf 141300532609094) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2089087) (lf 1044926379994693652) (lf 2089087) (lf 2089087))) (node (node (lf 1315079681447624741) (lf 6420169578360718196752) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259987013) (lf 9372062992111659581512) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827025) (lf 9127690248) (lf 1827025) (lf 1827025)) (node (lf 3375389) (lf 16778215460) (lf 3375389) (lf 3375389))) (node (node (lf 105015105872015) (lf 7822320290746845429784) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893165199) (lf 882782501436162060) (lf 13893165199) (lf 13893165199)) (node (lf 1639371844329504812) (lf 891789696731217932) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3457357) (lf 9076689904751377694788) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 9463472261) (lf 3375457) (lf 9003056051943247773766) (lf 9463472261)) (node (lf 11879686313) (lf 7822194192156302082076) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 945844441963970574) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 9076689873965052117004) (lf 16846332147) (lf 16846332147))) (node (node (lf 9961593105863934074890) (lf 927820693310562320) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8254890043) (lf 7527055302971760164908) (lf 8254890043) (lf 8254890043)) (node (lf 103366625961301253300994070) (lf 17249026170) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775456473) (lf 9224263827654508593166) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13745439023113) (lf 1144009971319988270) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450145) (lf 9298113871936450363438) (lf 1450145) (lf 1450145)) (node (lf 8389369941) (lf 1157562559563251828) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 91269531746326) (lf 3195139) (lf 3195139))) (node (node (lf 22542605918217) (lf 8855211853688846254096) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 9372081014206750490710) (lf 128107132035269) (lf 128107132035269)) (node (lf 133056612319460) (lf 945830695786921992) (lf 133056612319460) (lf 133056612319460)) (node (lf 3227943) (lf 137452242026566) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325701) (lf 3342697) (lf 1108013059601694824) (lf 92919001325701)) (node (lf 133053390700690) (lf 7600815249972386922526) (lf 133053390700690) (lf 133053390700690)) (node (lf 1089990970954121427) (lf 1318932) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1675405039931916340) (lf 9529622542) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 44531361898509) (lf 1143997876692082712) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107741) (lf 9297969755648862617644) (lf 8389107741) (lf 8389107741)) (node (lf 135804116066455) (lf 882796797234806822) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204713140459) (lf 747680004065902612) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 120957017759884) (lf 1080976068271767619) (lf 120957017759884) (lf 120957017759884)) (node (lf 117111478853765) (lf 8855337975369133785142) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087631) (lf 78074452492296) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 882787997585014806) (lf 3178761) (lf 3178761))) (node (node (lf 1044936280432255112) (lf 7600977371862391160848) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 15772377295) (lf 141296371269640) (lf 15772377295) (lf 15772377295)) (node (lf 66527500509225) (lf 675616911396077580) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359035) (lf 945863679390810148) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597722763) (lf 3309941) (lf 9597722763) (lf 9597722763)) (node (lf 12416639127) (lf 7896161313535881281566) (lf 12416639127) (lf 12416639127)) (node (lf 102762089264516544363790356) (lf 10805755926) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69827109511255) (lf 9076473702282449567758) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252833928) (lf 1144001175226966046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228309023) (lf 8043708252224643252268) (lf 4228309023) (lf 4228309023)) (node (lf 5973286937) (lf 1044942876494856260) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658288700) (lf 16375513108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581619609742) (lf 1117024657037197379) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468220762757849154) (lf 8855364999165921312826) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 17114587343) (lf 7231799291609604079624) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 1098960780235997206) (lf 3277077) (lf 3277077))) (node (node (lf 11812577420) (lf 7822194189957278826520) (lf 11812577420) (lf 11812577420)) (node (lf 14832738445) (lf 1157503178955145228) (lf 14832738445) (lf 14832738445)) (node (lf 9150666052579048063144) (lf 9076473701182937939980) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211591) (lf 882796793678037030) (lf 3211591) (lf 3211591)))) (node (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825639449) (lf 9150368779262130241576) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254355) (lf 13154394180) (lf 65426915254355) (lf 65426915254355)) (node (lf 135805189939383) (lf 1098956382188896270) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832447049751) (lf 981879282807103532) (lf 47832447049751) (lf 47832447049751)) (node (lf 499761) (lf 7896026214343152943150) (lf 499761) (lf 499761)) (node (lf 12765696389844770185298) (lf 1157562556476244038) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1153061709118619870) (lf 107759387836436) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1368103) (lf 6346391609265000529936) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 9372026965513663807564) (lf 48933166948361) (lf 48933166948361)) (node (lf 1810641) (lf 882780298319003656) (lf 1810641) (lf 1810641)) (node (lf 3490077) (lf 127554489745446) (lf 3490077) (lf 3490077))) (node (node (lf 104465417232526) (lf 7896161310237346398232) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712209) (lf 1157533965281181708) (lf 1712209) (lf 1712209)) (node (lf 7583948847) (lf 1107962482066227212) (lf 7583948847) (lf 7583948847)) (node (lf 3539279) (lf 9002956971651933814852) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1122313) (lf 3490145) (lf 1126008766681940038) (lf 1122313)) (node (lf 16174686377) (lf 6862972507520915324956) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 78072573599758) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 9002956940865608237068) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198713999) (lf 1080943082922860560) (lf 113811198713999) (lf 113811198713999)) (node (lf 16845889723) (lf 9297942734051098345516) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415315) (lf 141300398063652) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360888) (lf 9076743918260092289038) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84628054252200188107194376) (lf 927841584031490102) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 565315) (lf 8855419035764380090414) (lf 565315) (lf 565315)) (node (lf 8389369885) (lf 5534653800828964536328) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 127553416003606) (lf 3260675) (lf 3260675))) (node (node (lf 57727112224777) (lf 6862972500923845558288) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 9372063014101892137072) (lf 128106595131529) (lf 128106595131529)) (node (lf 134155989721284) (lf 1044909887589253128) (lf 134155989721284) (lf 134155989721284)) (node (lf 3506473) (lf 135254024044626) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110511187435657) (lf 3309933) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538661720085) (lf 7379481342685233922078) (lf 33538661720085) (lf 33538661720085)) (node (lf 1089990970954113170) (lf 141298384551956) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905641074869) (lf 945833992576466958) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849072140) (lf 810733699330375708) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091067) (lf 8043618180232095678508) (lf 16980091067) (lf 16980091067)) (node (lf 9076770979996205891734) (lf 1044926383820439590) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067032763) (lf 1044917583901540372) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1302559) (lf 1080977167783411779) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 7896134305132256542774) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523604055) (lf 639585921125171208) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 7748524306153106620438) (lf 3244301) (lf 3244301))) (node (node (lf 163830319906826) (lf 7379400274593406222360) (lf 163830319906826) (lf 163830319906826)) (node (lf 128656686547082) (lf 882794046778015752) (lf 128656686547082) (lf 128656686547082)) (node (lf 136905372803303) (lf 945832893064839180) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408193) (lf 1126007667169984548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 24740957921293) (lf 3277175) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819292327) (lf 9298140884738121613342) (lf 12819292327) (lf 12819292327)) (node (lf 121510330785989) (lf 1157533965952270358) (lf 121510330785989) (lf 121510330785989)) (node (lf 1684415537923154006) (lf 107761669537806) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 29139004497941) (lf 927833887450095656) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 9150539918246993887276) (lf 12819325087) (lf 12819325087)) (node (lf 16711885015) (lf 1157560357318737988) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 107756703219732) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270365) (lf 1144050653250650179) (lf 270365) (lf 270365)) (node (lf 127008023109831) (lf 9372080998813587701818) (lf 127008023109831) (lf 127008023109831)) (node (lf 778329) (lf 9076473698983914684424) (lf 778329) (lf 778329)) (node (lf 3277079) (lf 11140382756) (lf 3277079) (lf 3277079))) (node (node (lf 1433647) (lf 7895990173451506008088) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 10805673996) (lf 5436465223) (lf 5436465223)) (node (lf 9150666052578913616040) (lf 108861046964236) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342663) (lf 8560235097389424853030) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7526974222789667537028) (lf 3506557) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639513) (lf 9150404808059149271080) (lf 8120639513) (lf 8120639513)) (node (lf 65426915254295) (lf 17248600134) (lf 65426915254295) (lf 65426915254295)) (node (lf 9150697582724241866934) (lf 7748380186566983991310) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100615582834835) (lf 1144008871808360492) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 9297996778346138517550) (lf 1564861) (lf 1564861)) (node (lf 138003542139091) (lf 1157559258746617938) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061708849987774) (lf 1098987168514752532) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 161631833538599) (lf 9297870661063897497616) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754491495030974873608) (lf 9150548944137946316878) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 2105561) (lf 747672312182259720) (lf 2105561) (lf 2105561)) (node (lf 3440927) (lf 108864805060676) (lf 3440927) (lf 3440927))) (node (node (lf 3288719401) (lf 9372080980121890029592) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 141296640294924) (lf 5436465169) (lf 5436465169)) (node (lf 201218144714798) (lf 747674511205515276) (lf 201218144714798) (lf 201218144714798)) (node (lf 3293523) (lf 9076843027138708570180) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 40134926082057) (lf 3195235) (lf 9076843034835289964626) (lf 40134926082057)) (node (lf 16308953269) (lf 8043564128240474112028) (lf 16308953269) (lf 16308953269)) (node (lf 1522266157712302146) (lf 1098966829294845966) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1990867) (lf 9003056020057410568204) (lf 1990867) (lf 1990867))) (node (node (lf 783713206245908618) (lf 702645109250031640) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094124077) (lf 7379508371979579588652) (lf 4094124077) (lf 4094124077)) (node (lf 122609976631495) (lf 141301337702436) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 9076842997451894620174) (lf 2056315) (lf 2056315))) (node (node (lf 972878685320454294) (lf 1080966172667043898) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 46734412161093) (lf 9298239972726016966702) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853149) (lf 7748263089678137262088) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 882787994900398102) (lf 3326211) (lf 3326211))) (node (node (lf 101716168335497) (lf 8855220860888101011472) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 1319041) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781959) (lf 78074720927756) (lf 16577781959) (lf 16577781959)) (node (lf 3260715) (lf 16375513196) (lf 3260715) (lf 3260715)))) (node (node (node (lf 900803498022609028) (lf 3285391) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16443220149) (lf 9297978755151535980574) (lf 16443220149) (lf 16443220149)) (node (lf 51132995625029) (lf 115459526115348) (lf 51132995625029) (lf 51132995625029)) (node (lf 134705544077493) (lf 1107963581577723918) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 97316511015053) (lf 1134992876326379548) (lf 97316511015053) (lf 97316511015053)) (node (lf 12684992669) (lf 7896107278036934131756) (lf 12684992669) (lf 12684992669)) (node (lf 5973401685) (lf 91268123033638) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134010) (lf 1125982378402168852) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10551960982613844549654) (lf 1080980466318344259) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1026932878649892996) (lf 8855401025763917086774) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8523603999) (lf 74769206771720) (lf 8523603999) (lf 8523603999)) (node (lf 3293455) (lf 9224263832052555104278) (lf 3293455) (lf 3293455))) (node (node (lf 3020201997) (lf 8855148807692109463576) (lf 3020201997) (lf 3020201997)) (node (lf 59928551661581) (lf 1157533965012746248) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 82472767504396) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522881) (lf 1098987168514752548) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9887797121270329483274) (lf 3449251) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16577388711) (lf 9298275992726942973982) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206597) (lf 1157552657650221078) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672243) (lf 9530343438) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1243022086335823893) (lf 783720897659125804) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 17114325175) (lf 9371909854331165917228) (lf 17114325175) (lf 17114325175)) (node (lf 14564368537) (lf 945864782056669254) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606975676) (lf 134148203511828) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319069) (lf 7379382255796850196496) (lf 1319069) (lf 1319069)) (node (lf 126458200129735) (lf 8855401035659521736776) (lf 126458200129735) (lf 126458200129735)) (node (lf 729169) (lf 107761266884616) (lf 729169) (lf 729169)) (node (lf 3424537) (lf 15570108452) (lf 3424537) (lf 3424537))) (node (node (lf 516143) (lf 8855256894083166552088) (lf 516143) (lf 516143)) (node (lf 14027448519) (lf 141296639705100) (lf 14027448519) (lf 14027448519)) (node (lf 62129722466349) (lf 134149814779916) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457353) (lf 7748524331441874059332) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7527046286980976582788) (lf 3441023) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622839) (lf 9371864816135868874792) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003847) (lf 17248878696) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 7748515294555805351950) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118209782161559) (lf 918829986596020270) (lf 118209782161559) (lf 118209782161559)) (node (lf 2105535) (lf 9150485876150976970798) (lf 2105535) (lf 2105535)) (node (lf 16846151899) (lf 1157559260223012968) (lf 16846151899) (lf 16846151899)) (node (lf 1056889) (lf 115455969345556) (lf 1056889) (lf 1056889))) (node (node (lf 127005875364007) (lf 6420241635954756255760) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125765) (lf 9372081009808703979598) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445732885817342951584) (lf 8560172030501967134728) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178789) (lf 134153572876356) (lf 3178789) (lf 3178789))) (node (node (lf 7583703085) (lf 7600770212876601507868) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 725162012908371982) (lf 7583965257) (lf 7583965257)) (node (lf 7584161873) (lf 882782500026875916) (lf 7584161873) (lf 7584161873)) (node (lf 3473749) (lf 1126007667170312260) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 1204357) (lf 3490139) (lf 9076743949046417866822) (lf 1204357)) (node (lf 11879702697) (lf 7379454319987958022172) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 1157516373229092878) (lf 16174948559) (lf 16174948559)) (node (lf 140753663295664) (lf 8560181039900245147660) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 43433863553039) (lf 774698305241579536) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622825) (lf 9372062974519473537064) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907479) (lf 16510099574) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955257345633878072) (lf 8560181040999756775438) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 963870386017198226) (lf 1080959575597277230) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1515697) (lf 9150512897748741242926) (lf 1515697) (lf 1515697)) (node (lf 6241869901) (lf 141303753916524) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 134148204101652) (lf 2105585) (lf 2105585))) (node (node (lf 1384489) (lf 7822194185559232315408) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 9150666042126304673878) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925351) (lf 891787500258377736) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 13288439878) (lf 3326245) (lf 3326245)))) (node (node (node (lf 84122371432581) (lf 3178857) (lf 9076897078030818508882) (lf 84122371432581)) (node (lf 133053390700724) (lf 9372026939125384740892) (lf 133053390700724) (lf 133053390700724)) (node (lf 133605361377491) (lf 1157562552718147598) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 9076897039547911536652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187857) (lf 927825091357073432) (lf 1187857) (lf 1187857)) (node (lf 8389107765) (lf 8043591158634331406380) (lf 8389107765) (lf 8389107765)) (node (lf 135804116164759) (lf 141303753916452) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702428837122097210) (lf 9224470993237368012814) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10478164998020239958036) (lf 1117002666804314179) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 125907840344261) (lf 9371864822732938641460) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353181) (lf 9224002615577585745928) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 7305793441184017317910) (lf 3514795) (lf 3514795))) (node (node (lf 1044931881915957384) (lf 7822320286348798918672) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13893214347) (lf 74775447896072) (lf 13893214347) (lf 13893214347)) (node (lf 66528037642313) (lf 8559928838321111941132) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506485) (lf 945847186716147748) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1006739467) (lf 3506545) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 9371783745845017919518) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995510293) (lf 141303619682324) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298262528114529304756) (lf 8559964868217642598414) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7674566190327676371080) (lf 927828389891956766) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228341791) (lf 7600977387255553949740) (lf 4228341791) (lf 4228341791)) (node (lf 8120901717) (lf 891820489163980868) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 14093533204) (lf 2072701) (lf 2072701))) (node (node (lf 855771900802154638) (lf 1080983764853276739) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12027664488512367419458) (lf 9372062982216054931510) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14967038159) (lf 74774038609928) (lf 14967038159) (lf 14967038159)) (node (lf 3490065) (lf 9003056025554968707094) (lf 3490065) (lf 3490065))) (node (node (lf 90673421238059478307602444) (lf 6420241640352802766872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432077) (lf 1098966828892192776) (lf 14027432077) (lf 14027432077)) (node (lf 132506789159081) (lf 8559964867118130970636) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293509) (lf 7305793449980110340134) (lf 3293509) (lf 3293509)))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655861) (lf 7822203205952626606120) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854716100) (lf 11141390374) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 135805995245751) (lf 891790796242845710) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238650343447) (lf 927836086473351212) (lf 30238650343447) (lf 30238650343447)) (node (lf 516153) (lf 9372026947921477763116) (lf 516153) (lf 516153)) (node (lf 1794139) (lf 1098987171535028294) (lf 1794139) (lf 1794139)) (node (lf 8523833463) (lf 91266713174036) (lf 8523833463) (lf 8523833463))) (node (node (lf 160531650773029) (lf 7379400270195359711248) (lf 160531650773029) (lf 160531650773029)) (node (lf 40136939708425) (lf 9372081006510169096264) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105567) (lf 134149546344456) (lf 2105567) (lf 2105567)) (node (lf 3391773) (lf 107763280150566) (lf 3391773) (lf 3391773))) (node (node (lf 855780697969049742) (lf 9298059816646293913624) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972559) (lf 1157532865769537548) (lf 14966972559) (lf 14966972559)) (node (lf 1639378441399271468) (lf 945832893064970252) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3539277) (lf 9224263857341322543172) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 13221568645) (lf 3408225) (lf 9224416980828165046342) (lf 13221568645)) (node (lf 11879686289) (lf 8043555121041219354652) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 1157540562485264398) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 9224263826554996965388) (lf 16443662547) (lf 16443662547))) (node (node (lf 96216999387275) (lf 954842291477438480) (lf 96216999387275) (lf 96216999387275)) (node (lf 8254906427) (lf 7600842279266732589100) (lf 8254906427) (lf 8254906427)) (node (lf 103367511432038939215151126) (lf 91270269943844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456441) (lf 8560235084195285319694) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31337759301653) (lf 918833285130903604) (lf 31337759301653) (lf 31337759301653)) (node (lf 2105521) (lf 8855401021365870575662) (lf 2105521) (lf 2105521)) (node (lf 6241820701) (lf 1157562559697469558) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 107762206408726) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 9150359758868735950864) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 9298239996915272777818) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 9002956938666584981512) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 127557442535506) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187370117) (lf 3178861) (lf 1126027458379612264) (lf 110511187370117)) (node (lf 1482805) (lf 6641602572536254922782) (lf 1482805) (lf 1482805)) (node (lf 981902380739747986) (lf 1056788) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1675407238955171892) (lf 78067741655054) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 26939175854089) (lf 711654507528044572) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107381) (lf 9371756731943835041836) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571270) (lf 1157533967026012198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140443) (lf 882787994900283412) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 120958896832669) (lf 1135019264605519939) (lf 120958896832669) (lf 120958896832669)) (node (lf 125907571875973) (lf 9150485880549023481910) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523604059) (lf 7305550239107557474312) (lf 8523604059) (lf 8523604059)) (node (lf 3211529) (lf 9002893895968383074326) (lf 3211529) (lf 3211529))) (node (node (lf 3959808045) (lf 9371864802941729341456) (lf 3959808045) (lf 3959808045)) (node (lf 14698537099) (lf 747686057956655112) (lf 14698537099) (lf 14698537099)) (node (lf 1621361844068098120) (lf 9395404812) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522875) (lf 1044942872669356068) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155211) (lf 3342709) (lf 1155211) (lf 1155211)) (node (lf 16577405111) (lf 8855401012569777553438) (lf 16577405111) (lf 16577405111)) (node (lf 102762974726248130400518164) (lf 1157516373765963798) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827109511223) (lf 9224047654872394416142) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1237139) (lf 774711499381112872) (lf 1237139) (lf 1237139)) (node (lf 8523341855) (lf 8855364991469339918380) (lf 8523341855) (lf 8523341855)) (node (lf 8120901657) (lf 1157552660737228868) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 16509747220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627843072142) (lf 1135039055815114819) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 118211393167559) (lf 9371873833230728282170) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 7748308125674411048968) (lf 14966972575) (lf 14966972575)) (node (lf 3293461) (lf 1107967979624955926) (lf 3293461) (lf 3293461))) (node (node (lf 103365905588364) (lf 9371720692151699734552) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724033677) (lf 141296639574028) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 9395535884) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227975) (lf 9224254833649393369126) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120639541) (lf 9371729708147047514152) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587159) (lf 13288128545) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372063017957968363734) (lf 1125977980355772430) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1252047977422454807) (lf 1080958476085649452) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1056825) (lf 9150404811357684154414) (lf 1056825) (lf 1056825)) (node (lf 12765696389844770185298) (lf 1157552661676752978) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1153061709118619838) (lf 945864778902454292) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1324087980348211239) (lf 7379409277394614468624) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259970569) (lf 9372062994310682837068) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105565) (lf 945830694041714696) (lf 2105565) (lf 2105565)) (node (lf 3522845) (lf 11140956198) (lf 3522845) (lf 3522845))) (node (node (lf 855780697969049742) (lf 8855401009271242670104) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465229) (lf 945844441829752844) (lf 5436465229) (lf 5436465229)) (node (lf 8523472943) (lf 1125976880844144652) (lf 8523472943) (lf 8523472943)) (node (lf 3162451) (lf 9076743947946906239044) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 22541666230281) (lf 3514795) (lf 9076897071433748742214) (lf 22541666230281)) (node (lf 16174686353) (lf 7379481341585722294300) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 88520216379406) (lf 1728595) (lf 1728595)) (node (lf 2023667) (lf 9076743917160580661260) (lf 2023667) (lf 2023667))) (node (node (lf 96217938911371) (lf 1116971880478695440) (lf 96217938911371) (lf 96217938911371)) (node (lf 137451705696443) (lf 9371729710346070769708) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804250415303) (lf 108862456250404) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 9224317870850037137422) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119307280507017) (lf 1080963973643788342) (lf 119307280507017) (lf 119307280507017)) (node (lf 581699) (lf 9298140893534214635566) (lf 581699) (lf 581699)) (node (lf 14832853205) (lf 76974940848136) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 10067214358) (lf 3285391) (lf 3285391))) (node (node (lf 89464347826477860678582280) (lf 7379481334988652527632) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035209) (lf 9372081028500401651824) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 1107960283043561480) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 137453047332946) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261177481) (lf 3162479) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987297813) (lf 7895990176750040891422) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 141300398063636) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 1044913185855012878) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 82209907429036952849072136) (lf 918820090991370268) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058221) (lf 8855274919476792344620) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061472918) (lf 1157552658723962918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578791611) (lf 82470620020756) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 52231030431767) (lf 1117005965339246659) (lf 52231030431767) (lf 52231030431767)) (node (lf 125908377182341) (lf 9371873831031705026614) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376054815) (lf 9002650693891923230728) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 891795196839772182) (lf 3293453) (lf 3293453))) (node (node (lf 163831125213194) (lf 6420178589958019465240) (lf 163831125213194) (lf 163831125213194)) (node (lf 128657491853450) (lf 882780302412906504) (lf 128657491853450) (lf 128657491853450)) (node (lf 132506789404841) (lf 1044912086343385100) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440961) (lf 945864778902454308) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42333143965709) (lf 3375481) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819292311) (lf 9371927861033094037534) (lf 12819292311) (lf 12819292311)) (node (lf 134705007206611) (lf 945838390623084566) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684415537923153974) (lf 108861181181966) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 46731190542357) (lf 1080956277062393896) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 9298113870836938735660) (lf 17114325179) (lf 17114325179)) (node (lf 14564384921) (lf 1157562556342026308) (lf 14564384921) (lf 14564384921)) (node (lf 139105067049149) (lf 108856349065236) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270361) (lf 1144052852273938499) (lf 270361) (lf 270361)) (node (lf 1035945575865450695) (lf 9371864833728054919240) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1056863) (lf 9224047651573859532808) (lf 1056863) (lf 1056863)) (node (lf 3293463) (lf 13153894436) (lf 3293463) (lf 3293463))) (node (node (lf 401455) (lf 7379508360984463310872) (lf 401455) (lf 401455)) (node (lf 6375989319) (lf 9396297740) (lf 6375989319) (lf 6375989319)) (node (lf 2056427) (lf 115458116829196) (lf 2056427) (lf 2056427)) (node (lf 3375433) (lf 945847188461338662) (lf 3375433) (lf 3375433)))) (node (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639157) (lf 9371765736944066543656) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470535) (lf 14094180434) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372063017957162926262) (lf 747675610717143054) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118207768879251) (lf 810743594935025710) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564857) (lf 9371783754641110941742) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 1157560358258262098) (lf 16846135515) (lf 16846135515)) (node (lf 2105473) (lf 1107994367903711252) (lf 2105473) (lf 2105473))) (node (node (lf 100617059377319) (lf 6346436645261274316816) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877768) (lf 9371909873022863589454) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777825) (lf 9002758780282980319240) (lf 1777825) (lf 1777825)) (node (lf 3473695) (lf 115461874925636) (lf 3473695) (lf 3473695))) (node (node (lf 3288719377) (lf 6346391615862070296604) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 1157562552583929868) (lf 5436448841) (lf 5436448841)) (node (lf 201219084238894) (lf 7305793435686459179020) (lf 201219084238894) (lf 201219084238894)) (node (lf 3342675) (lf 9224416979728653418564) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1188972293469110281) (lf 3228003) (lf 9224416987425234813010) (lf 1188972293469110281)) (node (lf 12550840467) (lf 9371729701549977747484) (lf 12550840467) (lf 12550840467)) (node (lf 1522266157846519874) (lf 1157559254183215118) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2007157) (lf 9076842996352382992396) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321764490) (lf 774702703288090648) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094124061) (lf 7527082324569524437036) (lf 4094124061) (lf 4094124061)) (node (lf 135804653068499) (lf 127554154201124) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979483) (lf 1098956382189486094) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7969822190145161576584) (lf 1135009369000796218) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1459208065542299714) (lf 9372026949020989390894) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14832804045) (lf 8559919828922833928200) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 945838390623109142) (lf 3350935) (lf 3350935))) (node (node (lf 128105521160359) (lf 9371729694952907980816) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 17247862817) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 639588115316588556) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 16509747308) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900812294115631236) (lf 3342703) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 134153036562613) (lf 9371765731446508404766) (lf 134153036562613) (lf 134153036562613)) (node (lf 51132995624981) (lf 141301337702420) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298276040563618513108) (lf 1125977980355641358) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 114908697059469) (lf 1144000075715338268) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091053) (lf 8043681230626878980140) (lf 16980091053) (lf 16980091053)) (node (lf 5973401673) (lf 141298385125414) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501002938) (lf 294932) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10551960982613844549646) (lf 1144030862041055299) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1026937276696404100) (lf 9150548930943806783542) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 14967070935) (lf 747672307484491784) (lf 14967070935) (lf 14967070935)) (node (lf 3375377) (lf 8560235088593331830806) (lf 3375377) (lf 3375377))) (node (node (lf 7315234853) (lf 9297870665461944008728) (lf 7315234853) (lf 7315234853)) (node (lf 12249052440094493409292) (lf 945844441561317384) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835899593) (lf 675616912335618060) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 1044950569250865188) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112709673787531) (lf 3473785) (lf 112709673787531) (lf 112709673787531)) (node (lf 16577388695) (lf 9372080983420424912926) (lf 16577388695) (lf 16577388695)) (node (lf 9003002018649834406084) (lf 141297311383574) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672215) (lf 134149948997646) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1243039678521868309) (lf 810742495423397932) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819226783) (lf 8855419034664868462636) (lf 12819226783) (lf 12819226783)) (node (lf 16711885001) (lf 1157540566243360838) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 137447141048340) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319065) (lf 7600743184681767469072) (lf 1319065) (lf 1319065)) (node (lf 126458200178887) (lf 9150548940839411433544) (lf 126458200178887) (lf 126458200178887)) (node (lf 106390194915959185433296928) (lf 108860778528776) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473689) (lf 884772) (lf 3473689) (lf 3473689))) (node (node (lf 385039) (lf 9150404799263056248856) (lf 385039) (lf 385039)) (node (lf 14027448463) (lf 747686058225090572) (lf 14027448463) (lf 14027448463)) (node (lf 68726792233005) (lf 135249326424076) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490121) (lf 8560181070686570725444) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 12416622761) (lf 8855401018067335692328) (lf 12416622761) (lf 12416622761)) (node (lf 47834326425623) (lf 1319020) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943320) (lf 882783599538503694) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 118208171532435) (lf 927837185984978990) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548473) (lf 9371846805035894243374) (lf 1548473) (lf 1548473)) (node (lf 16846119123) (lf 1108013062487457896) (lf 16846119123) (lf 16846119123)) (node (lf 1056881) (lf 1098993765584617492) (lf 1056881) (lf 1056881))) (node (node (lf 100067236446375) (lf 6641602564839673528336) (lf 100067236446375) (lf 100067236446375)) (node (lf 128106595147973) (lf 9150548947436481200212) (lf 128106595147973) (lf 128106595147973)) (node (lf 2900034) (lf 882780301003620360) (lf 2900034) (lf 2900034)) (node (lf 3195173) (lf 135253084520516) (lf 3195173) (lf 3195173))) (node (node (lf 3288670225) (lf 8043492070646436053020) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 10805690382) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279994892218925104) (lf 9002893890470824935436) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3359063) (lf 9224480030123436720196) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p34596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d143818b490af215bc59b85db0bb22ac45999153229a451c1e8805300d601c44d18a2302b2080c28a82ad22861d048aac7210ece04a28a9c7010e0a2d1c2ba8311061609d48a7913aa29b1c043828b471676131c3818b490c421c1c5a28b370bb22ccc2ed8ab10dee0c3c182868710b61c8c3a191532272268c101914ca2a71c043828b471676131c3818b490c421bdc343885b0e461d0c3838b45166e176459985db15620c3c1829149229b074c8a1c05300d6268c0ac9142966f1c043828b470e0e2d143818b490dee2f1467d838b072a452459b88430e46216c8a7914d167618842638686a29b1c043828b47178a453c67d838b072a33446728361123210dc8a684c106960c848a8d06f0f95453e139827514ee00e44f0514d978a33ec1c583950e021c1c5a29149166e210c391885b0e0a2d1c37b85750ade1a1c8a5c61f08cd2cde3808707168a1bdc2bc856f0ace17fc1fc83f308022ccc59b89a307a202ec1f551498402080c53b80371345451e3808707168a1c0c5a48325166617645e2839519f545161019143880202e2153c2a70da143ae8758a22a2830ab428a86870da244fe42c887110dd44f689c89a3002e44ee09089e0a27315e4188830f00d6033289bc785226b202c3e34b25847e2c92899c07f03d944c63948762a25f312433e8c42a25b1a8c646512b966e14ec51f5129863e1f062bf87c1224f219440d512597ea06f465151238ade0c4418281328fe716148344715883e000c3f9883d0e2944862bc8575002200341d0472d90ca1cb288fd08902e942ce3c990b306954476252835ea23708dc0b551198e0215342be511785aa053288ac50b0a56443a889c6fd098214ac2af511185e61a1487687b6a203102c880510f986a04aa886c56707d5442e17e85670299442615c910782ba04ba87fc15d0a3a43fa882c087010a26da881c205039d4406192839ca1ff15042be50fd89b2118a5f3c4050a8243e42be83a309b20d02304c707082218225f1cbe317ce0c4a87dc7070c1143e628b8519068126ee4dd808313a543de3da82f2a07b15fc81e81b4a1eb17ec2fa4a49845618743088462946b2924043808514692926524808315f143ce0d181ad0cef166c0c246738ce6162433b50f1898230d2877c729103143b6391885a986b157c3b38871101d049661a8124a1d701c4098481590e21fe2393c727102a157a43bc87910ed1d4e43387528f4b21c43d24c9589be1a62649cc9519260c4a874c591067d439e14a82550c3608b2872c5c90d352f6e5ee8bdb0625438e10682b7039132a66548cab06254386309858c8233057c08c414782b6051a61ac76d05e61c9c3dd4c33986630d418950df8a4a1b8a08fc15f023d43760ad82d5028d1cee3c688530e7511ee23d846f0abd1eb643c87aca1b721c43b350d98df61bfc2f150d790e2210286ac85310d1434e1bf8356a1a3185c2c647ff90f21ffa867c797105f2194417470b8f2e1c2c41785e6a19b42240b8481d903a15fa865c78f0eab20f43aa4b798e0e1c0c3808b7d0bd62de2580c70320ca2c02864c56f0ace0c4417e850101a2052a863c56f0ace034c28050c5861e0bf40f450c38022074a860d0b106911f4e40587d28e3f1e4c20f871f0fed42fe02581d9037142f605d809ea17741dc3c45081809a4202855c7070e0a42aa3d0c71f0f4142e638c879ea16f1c7c3c950b58f260d34859c71f0fa91c3e38783170f9a0d32853c319214d1ce64338738a1631f4c4058790a15f1c5400150ad801e002a5a1c7070e0a16ac2d68b42a1530c6485450ab8b5616b45c350a988fa429e1a6841f214b1f3443387f08e2f1c0c38085d70e2e186c35d509f86461e6e3e0870b0e131c2400147178bae1c0c38084ff0e2e161484f86bc8e271e6c0b387130f01428e18c8441210d1e1e38f8786a13f31e4145909ea14340fc0d9509f863232042bf881f03b6319438981bf0f3606ca38bc717213b175c84dc61b0b191c5e27f871718f1426600883cb06811c5e2eb87030e02162435e828b0b0215bc27f87050aea0c4418287170c7e1904117812f08c2425c5ec81db190231940e190950365425e1878305009e00441e581cb00f5107618c841ca12b05ac410d0770f2d1c5e642831909ce15fc41087170fe610742228c30a12741bc3f7505d800641740b5474b90ca1d2a3fac80b0fe9424641e87f2a11f0dfc2e5508d83b606d2845c3190afd42262bf878b10ce2072843c41d210b1fcc38b9078a10707840ba50818022002a83fc0d9188d41f62c087070e0a15e42ba8599073a175283dc70f0f1605ca83cc8210afd41de432877ca0eb06ec839d03f036d41c602680a0a0cf194c59050658e0e1c0c833906482df1c3c3c5816e8e231c44001506f90ca1f02836c7050e02128c337506b809a02ec050506981a608b2833c7070e0617742ef8b1ca0ab41543c55065952a176454950638afe208c38cc71b0e32000a830c0cf0015417e001905d8efa2194384505b809a002a82cc34d20af1f3482ac70f0e1b1c3400150538afe0d34828c81d209f219c3e6504d8afe40f40dc504b90a61e6a824c1750e261e32823c713208b207c2bf50438cde097c2585041894a10d25c7c5dd0bbe2e3a81fc57f207b1e6c81dc853103d40e63cc903790ce1e2a81ac59f0ce140ce0bb81a4a06315e42ba834f0735) (ReplayFast.packedGroup 6 0x16b4598c01d17851f1e2ec85df15cd1e8e38387050af215d4187830b03460e742cd85ca8e37188c83f40618e021c1c5b6870316e201842ed871a80c3328c03087a30e0224c438287030f8e2d14682858f0c22190431f822f086e2cc40c38b5719a22dbe1ca833c96af0c8c59dd13702d12cc63d187c7164e2d14682858f0e0a1844381863f00c21c1c2ba856f0ba60e5453ec461144b034c4f5c04f001526be38387050b3606842e647c7964e01842b78311060a268c89540618f461c043818b710e0e2db4382856f06220c3c18280610f8e074c56585db17ea2f140998a2500aa26bc431c0290056174a3e3c0610f461694382870116de1c0c5b8870716da1bdc2ba83110616014c0068b45178a2e6c09085db13d62b2c267827500c61a1c4d788630406100405c81c78e521d22030c7a30b4a1c143808b6f0e062dc43838b6d0dee15d4188830b060a0054593812113d6133c13a81c7135e018c0308acb144a176c622914101aa187c59d41c78e0a1c045b78311061600542ba8b27024227ac13a84cf0022014c3d18a7d0b4a24c43818b710e0e2db410184010032071c38dc9a31595071e37b85db038e17fc6688843063e1c8c3e3885b0e361a1c3c2862302d12c9e18787010e062dc43838b6d060a074c56585db224929f600a87010af215d4188830f061629f40668b3094fb1c143808b6f04e6061c00a87a30b4a1c0c5b8870716da1bdc2ba831106160c14008812120fa27ac2e684cf002e163c4d7823f00c601845938acb144a188c2ed91408f47268c380870516de1c0c5b8870716da0c3c1858acb0bb633ec2d385a916ae29f40d68037006226bc5588a252246013c03b42aba0a215fa0fec7050e0615d42b786410c86183c23041c783fa176c15581c70bfe435c3d1512b825e44aa899c0d3001544ae2bc8311061e01f403d804d019543ae188856f060a04ba62fc57906220c3c01b80cc977b1f041914bb9903615fa5cfc6bd1a052d1e2608686966326bc00b8b30968b1c143808b6f0e062dc418583050c3e188c59dc23f164d2cce3b388710eb52cc609089ea964b0c2c182861f047d2ac609181bb0bb6015403e8bf48bab1c1c38285cd0072172a2e9c5d50b02174a42fcbbd17720d945e147dd8d0e0de442f8649908a1f72321c6490b0a190a53bc00d0015288e187830b034921061858305047d04de09b8c85026e1c043828b470e062d24185830514ed04de3808707168a1c145a381371662169c1fe870316921bdc2b78311060a187c4d18ab103fa176c15585ff10821c8443786d10a2a450a4d1c30f060a072a286c57506220c2c830811c87871c1c38287030b1e18fc2c485ca826f1c043828b470e0e2d143818b490af215d409b80150a1a2ccc2ec83c3167618846828873074233442c7863f0c1e33c42218c4490e71c14381859321d50f0e2bc8137002a15d44d1839f0b4a288c18d87010e0e2d142868b3307f21c0c5a485d90a221c145a386f706160c1462f805307861f8c3f287210e4a210443985ff05da1b4430f8a778c462c924d1ca2306361c043838b450e062d242868b330bb22e7c1fc8511026e00543828b470dee0c3c18582fd06fe33ec2d48a77035616840c28c5f00a60f0c89d87e30e421d04407855f2256268c1019133016944ae380857906220c3c0658095012244aa62fc7010a1a2ccc09b80150af20c4418780cd228e268a511c137002a15d42bc839d0e021c1c5a287031692143459985d90ade0c441858c45024211844f0810d18be03443fcc4a5020d143609b80150e0e1c142bc85750ade14343fc8325074241f42e6858f08cd1fe63808707168a143453b8137002a1c0c5a4857506220c2c3fc85db227a2ac23fcc7030e022d243828b47167618843838b450a1a29dc2d48cfb1a0a163c89c450d826e005438085790aea15bc188830b060a14343fc85a507420c9459d8c450242278406b91428ff314343fc8d0519f6170451191398e0a1c0c875c6110c7d288e2868cfb0b8216ec3fc8d05026e005438085750ade0c44185832522023114090846113c2183c086858d18be0e9488e47f98e021c145a38703169215d42b7861f0c422cec19284668a1b04dc00a87010e0e2d143818b490af215d42b785db22a62ac489c89a30a1a0f441d0805300e2169451190eb167644ec8a587f8a27704dc00a87010e0a2d1c2ba83110616133c89d47f98e061c045a482ad0a2a05643828b470dee1fe2875c7030e022d24156851502b21c145a386f70c42131c3fcc68722aa2162286c7010e0e2d143818b490bb62ac48a98137002a1c145a386f70aea15bc188830b060a0c6c1928b3b0c42131c286914f0b4a1a1c42c87210ff2113c09089e101ae43aa8a7c137002a2cde187830b035904de3808705168e1c1c5a2830f06162cdc2d285a914ee04dc0d651498e421f8c1e051478e021c1c5a28703169217645fa805722ad04de3808707168a1c145a38b370b5229dc01b89a3007227848a79149026e451c8a68ab100aa455e8918a22a29b0c3c18281d2a28f1c0c3808b490e0e2d14187830517ea176c0e48ab0826f1c043838b4508021c145a384cf02ae15bc188830500a602e43a187450e461c943ae87b91026044c09b9143825e288a09bc0e50e061c045a486f70ace0c4417e8515055a157c1798137029628fa59bc7010e0e)) (q (ReplayFast.packedGroup 6 0x1c145ca86f7054e1b445928b28815f070c57340978e021c1c0aa80630e0a2e542bc8311061e1d6c42c80af1652025c4f984cf04ea044c00a80cd1362005c54286f7061e0c2c182823f035a187c2d28686812f15d4188830b023a216403187010e0a1c1c5ca86f70af20c44187811f1712130404b89b1019a215c0198035150a174c1398bf302761a1204bc7010e0a1c1c5ca811f171202bc59480f7012e09cc2aa8a84812f1c0438380af1652047c5c487b502aa1c0c3808707172e0ab437b88590e0a2e5426080f705e6203c2ba831106160c1409080970f5208fc30f8686812f143438087050e0e2e542608703172e14540aa80630dee025c52d8537164e157a04bc7070e02159c18880f9026e0b0c1658b53163e025c88b455586220c2c2ba8121002a1c043828707172a130440787410e062e5c28a81550dee00e45b183ff0abe02dc29b807f2216296a08fc7010e0e1ed43818b97055a05543828b950dee03ec07e8a5b026e09ac16682f30e021c1c0578b290ee60554031857906220c3c07b89b1019201fc09c40f780c61c1c38081ff03f62a148718ae6815f1ed43b9875b0e061c043838b97055a05540318705172a1bdc2bc8311061e09bc38d89f301ee155426084cb17122d8c8a580fb01fa296c09b82cd05e6050403f80c9136202bc38387010aea0c2c17481ff01562a140a0803914b603ec08f40af8e021c1c3828b9501ee132c5b184c1171215543ad871b13e609bc3da87730e062e5c156815500c61bdc5e880fb01fa296c09b82cd05e605040ff80af150a00e45d040f78e021c1c3828b950eb61c6c4f9826f0e062e5c31188590e82055437b857506220c2c34186870242047400a87a901ee002c3fc885713622dec5a280b896f7018c593c3fb16f62c9a5a2c0630e0e1c04187830503f607245734857806600d482847f986220c2c38087070e0a2e543ad871b13e615d408e826f0e062e5c31186f710b21a0c3da8773055a05540318579061e04ec5c480fb01fa296c09b82cd02720bcc03f80ab0ff104ee40787730e061c043838b970a2a05540318705172a1bdc2bc8311061e194409b80f914b614dc2af813b00fe02b43fcc0c9136103de38087050e0e2e5407b80f51712194409b47a9805e00b4828471b84de055426780d50221018e383870122a627cc0318b290ade0c44182915901aa30c2031c7010e0e018c8a989f322aa1d744f580cf01a6086c8b1871b026d1e8e8978c468ebb1c14380859f04ba1cae30b86708e47055c895471b8e021c143838b950aea159c63084b319450a86382870308b2183c31f41f390ba1d72031c7010e0a1c1c5ca915313e60044150861f04ea133c37b830f001a0c2c5a281ad0b4a1a1c42d87230f6e215c39587a90b1e07f40f98a5b22aa05b4031813701ce0b3412442a18e061c043838b970e0a2e542ba856f06160c1438d41f3a2b61c0438381f7001600448a989f30e062e5c3828b950aea15bc185830503e61c6a0fbc56706220bf4067814a83e74594308861f0e021c143838b9522a627cc13a84cf0e061bdc2ba856f0ace0c44187830b05fa001c0068011168a06b42d2858f0d0e18fc3d1885b08c21c8c3db80630ff2052a031d1550e021c143838b9522a627cc13a81570e062e5c37b821902ee2d4c58f82a1058a0bcc0fb81f31362018c5734b45802200348a987070e0a15e42ba8b4522420e742cc858f0b994596308915b22a61c1438185750ade0c3c18586430c82163c2c9846101a6002c0069121035a2d128b0c4610c85457e3db82f2a2b70c44026910aa2ab45548af804f20c14556380870722a627cc8ad804f22be002c3818b970e0a2e542b78311060a458c594862322aa311c06a9159825e289a8aad15322b61c0438389f322b2013c8af800b22c645843828703061e0c2c8aa86410b1e069401d80bb1801458638187010e0e2e5c3828b951652188c4f985790aea0c3c18581a3150a2d148b0864322aa19042c7832b0741455638387010aea159c18582fd0c16183c13284b322a9458e38387010ace0c4417e821b026e052c0738a5aa2c33304652818d1791457e380870722a627cc3818b970e0a2e542bc85750ade0c3c1858305001a00440d18b4522420e742cc85cd0b1e1c6e233823f17061c6c5945159a2b231a28aec5910b9545663838701061e0bf403f9158a2b7431462787010e0e076c58f515983ce076458f515782ae045405c875d10ba1d0a8aacb8901d604da8a9d14b22a61c1c3808705172a03dc07a8b89026e19cc3288c88a2a727ac8a7c57506220c2c0068120a2970c441858575023930d661a812896f71c1c380857906220c3c02883a70192442c5bd89b114b60214600514790c2450e40b8760a28307e42ff507d80a2002a664c0fd023d0a9e31182a696db09bc343485f96da217c6648369199d4146383870120a2169c83e50518e0e1c048288b62a27b157c05a8725102544ee89c880c8e4b1c943a2513990f21dc2895c115166604aa428c86710a1448e4d187c696db217c1b78b6c97373394678847d1a0d1f1e38387030e021f1c5cd8b96a1af162c31f507f819a26c283ec5ad15092cc654485a7166141462d48a7a994719445c44bc58e0a1c0c3808b990ca22e325cdc5dd15d51f1e38387010f8d2db61b38ce2968b1c1c38285d30e022e544f98a8516c6) (ReplayFast.packedGroup 6 0x4844fa82750062169437b84cf0d0e216c42e8843143e018c38385790ace0bf41ce82a10962184431f832516e20fe423c877b169209942cd85cd02ee2c8c891914088f31c1438085970cdd0b9e382830b0062287c383830f0ba6172c2cd81a280630c442b78305025e1c0438187051732018c18885790aea0c3c18582e7006204841d08a2680630b9c38087031452055430f87051732018c37b85790aea15bc18582fd002a11e413a84cf18fa169c2d48b6715120e6c01880370da226cc02982030802455c05c80d70e8e1d145c28817108a1184430875f0d06044c32580e501a6002c8ad8a5f01d2039c5c68b49206209940bb868196fa121e2f68b2288f3005417387030e0228a40aa861f0e0a2e6403186f7062215e42ba830b13ea047423d839b006a00e436889b31512014c10184010b5209cc05c84790e8e129440b8b8d10c22d1a23dc7010e061c145cc806316ce169c63e44798e061c042ba856f08c227cc5c242e78e021c0c51481550c3e1c145cc80630dee0c442ba830b06360a8423d8b6707fa169c2658cef090e00543ee837905ce09ac13a87d70fbe2d244fa8879102e04743b8886101ca03f407c867f171a297c23c813c890f018c38187010e0a2e642d383110aea0c3c1858121178627d400e81ad151111ee18d87010e0628a430f87051732018c37b83110af215d4185847b02420e7c4fa86d104ea133c02983cb16e20fe42898b37151216a4343885910e21f8c1df447b8e061c043828b9908f609cc13a8a89007227d223dc381002a0a8430f87030e021c145cc80630dee15d42b3868113ea133c23d85a9151200dc4d9820308022c7c341864b095e2e342438b71064a2e1406b8c3f163230ea243c1550a26015c05c87490e8a1efc42288190ebe157c2438112963f018c20082030e061c043828b99099e055442d886110ba205c3a187610172045402b80d716e20c945c2447b8e061c043828b990d0227d42678381002a0a840aa861f00c61bdc2ba8567188633bc34380d710b621845c2885d102e0c94408876116e2044c1fc851301ca11ec2588b8c8d030e0400a82a102aa287c30f87030e021c145cc80630dee00d401c89b31512080c20085a919de338c58c8d010d02182c42d863f10ba0c943a18b7100ae02e258cc7030e0215d42b3864b08fa12bc5c647dd87fa169c26587dc950b268c5754a1f8b1e2c645428a1e9633164c55dc7030e020c442b78305229a21bc0998aeb16e204ec02d8a28950b1c0c38087051732018c187830b2242453c0068a2796ce27d40d68b30943f287c381870501a6163c2c987011732018c2bc85751346002c5758a2707362d9c2d38a5b994206fc67d4a27809e1b4250fc58f0b261c0c38087051732018c2bc85750ade11845c289f30b4e16a45b38a8907360e8401c8037002a27d44d9820300c6100438187010e0a2e6413a84c7062215bc18286d100a6455c509c0d7025e28a24f9cc43199e110c67749b18ef62d224cfc60b0b1e165c2c645bb8b7616324c9c4a5020904ee09d806092d7003c1c0833c90df15e42b783d08543164c150477b8e061c045e2877b1719215e0ab8275099e04448a386868edb205c3b647f986be0d642cc83a08f8f1c1c38285990b991ea61c080408ef703ac63046d1860a0bf4368829700c61c5c306877b0f52175c2bc856f0b1a164c1e847a98b42166465b85fb197d1dee8a6877a8e83164c2c646d18e821b4438187010c221ea42eb86bc8f6b00ac06647a9860a0c3c0e4856f0ace1404863800b0ece1dee03087c719011d9e2bc856f07a20cd415047418e820c1418781c90e061c045ec8c8d18ca06f45758ae30d462aea3a0c7030e02183435f4729864a0f42390c7290ef51b46028856f060a0c440988579061e0bf4064914d05960e9c0f686d10ade0c14188813100c61c0c38087211452176c5094721862215e418780c900c61c0c38087210bb626cc5918b7d00aa021c5e6472180c61c0456985ed152d1b4618782fd03da15e418880c90e022fd460d81df133e287c02a8a96859701843e382ca8ccf0e0401f45558e061c045918b19225a2bda165c701061e0c145fa81cf012f025c4b5805b1325025e02b80591425018e38387010ade0c441828063012e04cc51342a7870200f209dc7c717e903de0aa80f6823f131c0aa827501ae03de08a8b33024d02be2ba856f065a118204bc09701ca018c38387030e02159c18882fd0296296c0578b910a622f6408f89f301ce04dc07b80d5165204ec64685d704321b0209dc7030e021c1c5cb86a304322d4a07bc7010e0a1c1c5ca8275099e1c0c5cb82ad0a2a055403186f70af20c4418781270ece1c843ad880f022a157c00a80b320fd02be04b80e50e021c1c2ba8311061603dc380870705fa159c04b80e50622052c52d87030aea15bc07480e7171204dc057813b1706108428084b30bae199c35e40af8e021c1c0578b830277035c618411f812e03948a540f7823a27ca057c7010e0e0bf42b3809701ca0c440a58a5b0e062e5c3828b950dee15d42b784cf04ea03a40738b89026e108425985010c961a74057862304322ca2057c2ad0a2a1b3489f8682812f018c3838701061e0c2c18282fd03a62b9c04b80af037e2f6a057c0970e021c1c0318305061e074c05740978e021c1c04b872110de1c0c5cb82ad0a2a))) (q (q (ReplayFast.packedGroup 6 0x2d9c2d3806703fa0b9e0168cfd19421c0c380830b060a0b9a0fec0630e061c045b383fd0e0a2e6426580310686169c1bb87df102e218401687070dee0c2c18285990b96164411f80af16da2caa033c7030e022d9c1888579061e005406589b30152019a09dc61520d9019e380870306220c2c2ba812113ea00b43828b9900c6006409d8bc903fa2ea2018c7030e020c442bc8575061e0c2c01880cb1366019c09089f500d22f3c5d480a917f5065e1e5804f00e9019e381870121d628a42bc830f062200c406589b3212e019a09dc4cf0802080c0ac85a7003202e41bc8749025f1efc3f040678e021c0c188830b0aea04844fa802d0af215bc1ce846716ce2e1400c80d7175100c638187010e0a2e6403183110ade0c1400a80310b4e16a45b38a89053a00e401b89f5136609d426784010276455c097802d0e061c04185830500cd04ee02980630e021c0c3828b990062169c5b385a9151200e44fa85a5061e0c2c0d2806900df00b438187010e0a2e643ae87a280d300b43818701062215bc18583050266019e11f8a2901aa2caa018c13b053a01bc1ca84790e021c0c03389b302b2005401888170e8e02e402987030e0215e42b7830f060a0f440e98b7100b22baa018c7010e0604ec037829d002a1c145cc8795006205b40d08a8904e6065a033c13b00de0e5400a802d0e061c043828b99062215e418780c9006e00d40298a8913ea09cc26780690ab22e142ae8aeb00ce28a424382a510822caa2aec7010e062dc401680630bba341466881fd18891566016806d8aea15bc23340698e061c043828b99099e014c01685750ade01ac0348aeb14520aa4036848781ae143c3914479802a00b438187010e0a2e6403183110af215d42b7830f0aba156420083f913662dc40648037006a01ac0348053151227d45758a2904e60aa439180d700d90f0e1e580c885cf310c11f823716550a7603187030e0208041018a89006e26ca09dc13b00df304c67187030e0215e42b383d900dd07f601687030e0215d42b7831b089201b209dc7050e0e174c0d080318af2159c18782fd006102be01687030e021c145cc85750ade0c2c182823f08ce2cac3128b8480df0fac5be406d88ce2e12018c3eb03de1c0c3808b7d090e018a017c203080202d2016c0310b4a287c30f87030e021c145cc87070dee0c442ba856f0ace0c2c18282fd00da00544d7802f071600b40998a2902aa01bc4fa8275099e1a1c42d886110ba205c3a18761022603940578c5f0b9a165c25b8265136102be0aa801500c61c0c380830f060a26cc1018401015d01be3818701060a15bc188802d026628a4018806d005e0e541878035136601bc2bc856f061e0c140e983d1027500b6018806d005e0e540168a1f135e00542d287030e021c145cc8063062215d42b7830f06160bf402981fd13ea04742ea8035007216244d98a890c7e0564101840104e6118405c80d10e8e002c40b804d0f2a079c0cb81db164507f6029806d002a00c42d2861f0e061c043828b9900c61bdc0ab8275099e1a1c42d885d0e8607f48a289b283fb1c0c38087051732133c13a806d002a055c30f80310b4a1bdc3438861102e1d8408980e5005e0e2c50f8707062215d42b382fd017600dc0a785cd14be165c07484b7171900be0168a1f006201b44d787030e021c1403187070af2159c18782fd0b96166401781fd007a02ec1f581ef0d0107f6027850c805f0c14018806d0e0e1c142e987030e020c442b7830f026628a401789f5006626cc0e487030e022bac02a8bf5037e2f72017c03100da1c1438183c30e022d9c01680150c3e2e6403186f7062215e42ba856f061e042c13a803d0fba032418d846101a641f2016c06d002a00c42d2861f0e061c043828b9900c61c1c37b83110ade0c140068133145205540178b670ba60ff4265802d005227d44d9827504061a1c42d885d0e8602e402a8a84805f1c0c38083050ade0c4400681331452055400a80310b4a187c3828b9900c61bdc187802f005627d44d98275099e080c200868710b621743a180af817201be02a81d315d501b601885a5143e187c38187010e0a2e6437b83110af215d42b7830f061604844fa82e700da039442b806f073a1b443e380af000e068c308825b0c7e041c2528460815f1c0438189f5062215d42b78305025e28a406b8b8508c20344252800b22b60412037c7030e021c145cc8311061615d409089f5099e09d430f80310b4a1bdc3438861102e1d840ab806d01ca044c173885910e21f8c2bc856f061e0c1418d806f064a2dc40578133019a28a44d9871b002e015c5958a8921c604ea057c06307f21c0c38083110ade0c14029812f1452144c1df406f8e061c0437b861f00621694188830b0aea04844fa8705173201b407288570ade0c145098b8480db0b9c2bc857508f201b41ce832d10e501b623c82e70e061c043828b990c3e0c441858575024227d413a80310b4a1bdc267868710b621743db881102ae287c031830f0da20dfc3e381fd034618443ae863f015e01bc3bd8b49043205dc5aa8b2303f20b14179829f053a28a40368aea80df018c38187010dee0d3c2108b7d17260fcc296855f0a16141c514806f16e111e6018847905ce0dfc36887030aea287c382856f0c2229f431f447985ce1c0c38087051732187c188830b0aea) (ReplayFast.packedGroup 6 0x1aea534c71718d128a667b847f18c1289e53f90ab16b920e6382870100c6414441c85ab16c9287e3278a8121562d7a50ed0f3001e118431f823e942b313c23f8cb293631c1c38289b0942716a42d58afc93eb338c18b834d0f9a219c3cc8a5b036527ce58d8a6b0b5a2bea3f1c7050e02018c5c585a915051ed63f187b50b3e323464486e700c617ec64049b38dce018c2fd8ce493632c4453485a9161d1ed63da859d060a0bf414b8863048231a463a81db062e447a4d7c77b0e0e1c045a685eb169d218e2ce85890e0a1c042ba85670ce626c411647b5861e0bf40f487e30b4a168c60081310b0e0c442bc856f0ace0c3c17e83e507720ed405080a50a02052c86484a500160d6403287b48fc71f8c2cd8c7c8fc71f8c2cb8c7c8fc70c3c17e81e918020c1414b87e318fa166443189af18d20f4c64489b304821b9c2fb90491075215e23490528fc733146878d030fc61664676831710ae26ce2c485750ace08b432889b1819e034c25848638262161c3838705062215e418783b9076a431c050800b00ca218c06649af83b631a24d6c31720b12696383870115e22bdc2f48af2933b11f44ccd085083d26563838705132a2d0c59685a9165d2656383870514e629d42d38a7092e342240b948578482447a421caf30d422c7241cc7050e02414454347e383b633123dbc6e70bed194638287010ca11c6e5bb85eb16e5194638d86510c9e193457646518e021c1438d81370ca22c4a3d1c86710711dc685a81748ec720942bf473d826215e42ba839b215a0e7a2aac6a50d4600b2165c58100220cf2098c5890b0e1c1c3818701062215e42b78567061e0c1417e80050f6e01fc0f682cb0d7a1aec88b804f075e0eac0648131039e25c2165c30f0f6e01fc17e81ed000a1c1c38183110af215bc2b38305052e1e8c02780c9026215541f583a70b42210c0ef87630f6e159c2bc807f0f4615541f585a1009e0c3c17e81ed074e0ebc1828297062203242b781310596210c42b81df07a6011400480050b1208b4120873d210515562b783050622013c098807f061e15e406482fd052e07b400287070e0626541d581df0ee21554439899b14362bc43f1805517ed26562b78305062204c403f830f0af2032417e910b03da1c1c38189718596077c4398971160a2c244cd8ab1143525c62f4899d010a28e2439ca930bd22a3a3b8c5550e0e1dc42f48b1490b70c5481f476395e6285457a8ab113291cf63c8880b0e7a02343b187070e062c5458b8ab11439215e5f081c3197d210e63481d9151a419464047e3835e1a8458447c78d3e2ae23dbc05118011e8e182804f061e073a3cacab50d422b823b8c7710ef717bc2f680628ee31c1c2aa85e915e61d8e3528c8c8ec326644d6808b12e11d265b58b690bb62b223a3caf916b617ac5ac4745946a2692318c15501ae09c408a412f822a0ddc09787628bff18c431b858c84031bfc10085ab0bfd1d0e10780c88e7f150c37a471b95de419c588425784ae08b416a81028def105410b80ca85db04fc3b888790e7e1d9405a82ed02511b7e20585190af91b460af80fb029d1a0e20980c88d0318ec29086de8267057409945d58c2e157606984348ab3003c2c88b6e8a1b03f413d803088f7134c2a384050af90b9e2af913b02810a760aa829f024d07f626180e9022101c60ac80570a2604aa037c071057a440a033c04f076500c626b811c805b01bc381870100ce00c402690eb145200b4005406780ce00340fe406f80ce2aea016c067005a1c0c38085750ade119c5c2806f01ae14344fa406f8e061c04016857500ce15bc2338b85188e30dc22080d3187d019e018806f00a2019a037c02d0e061c043828b99062215e42ba856f061e0c2c182800f002204cc066823f024228a44d98b2b13ea03546238ba90c4a00645c2832d16cd019e033800a80d342cc0b94067853a019c01687030e021c145cc83110aea0c2c0378c47072a04844fa8069170a1894595821b019e07dc5a48c2901ce297a14ec0670e061c041888575061601bc1ca812113ea01a45c280d721d628a2034c02d0aea15bc034406f80ce164401685750ade0cfc034c0d308c5019e018807f0e061c043828b9900c60c442bc85750ade0c140338069170a131c17385a70b522d9c544839f006e00e400a829d136627d40ac8401016e09d43a288450ebe284c08a406985ce01a4033803100fe00b438187010e0a2e6403185790aea15bc2d385a916ce2a241cf8325065a00dc00a829d16e2002c4d983f902b202dc3a487bf1032118c2118425171a2e4c283911280d3019c018807f0e061c043828b9900c60c442bc85750ade0c1402681311452055463e85a70b522d9c544839f006e005414e8039136627d42008275099e02dc3a288450ebe01a408a406788f60e0438187010e0a2e64031830f061606b454485a905cd00c638187010e0a2e64031830f061600c4033806f08f2304c2d385a916ce2a241c081ac88f31c1c382859902770dfc8ae40af8b3a04ea037c02d00ce02bc60f40678062019c037838b06fe07f601687030e020c442ba856f06160c1411f8121015e119c59589f503fa311a037c067006200b438187010e0a2e6403185750ade0c3c1858305047e0b9c59585a9151206b40d28381007201bc23389f503fb03645c240678e061c043828b9900c6)) (q (ReplayFast.packedGroup 6 0x19c209bc9af134904c609b817b02f201fc09885870af2159c187830b01a619442cd85a107d6002c0d6800f001a21bc1da4651826e0c3c18586510b320692328c79302f2077c2b3857900fe0fac38182fd061e07bc584870116160c14336829715e2268c3508a8f149a342209bc66d026e05ec069873d061e0bf40bc807f03da16842b3857907d6167c2cd87010ca2087c5098d011a061b9c585465183be05e209bc767061e0bf40bc807f03ce1c0432885990b3a077c65b8d010e2e04dc68182410dce05d448690888ca305e40ef85670af201fc1f5817b01a60c3c17e81e70b121c0c38083050cda194414b8597045a09043c98b0b16122bc43c586a11a1d1e4e0bc83d918e91e2e381870116162c24578878b0d4233143b88cec8ecf169418782fd02f201fc0f3817b026216242c385750ade034c3c981df043e0d441a9800b0862448419683b50ece119a3c9c5a5061e0bf40bc807f03ce077c3284311862215e418780cb001a032239ec5a10b361cf2328c17b01a61cf410f8c7c826f16640bd865106a6129410f81371a0519b6538817a87871c0c3808a6a83ef20f442a417d907a21aa0bdc17d02f616842cc8a2282fb05e40bd85a103be05f403f82fd061e07bc2ce859903ee0f0c38b866c87871c143808cb71986209443183c28cdb07dc0bc817b0b42077c03f82fd061e07bc2ce85990262161c2bc856f0cda1e4c680821f076a0ee4863800b22420ca41e848258e0e1c145328b070b522c123c9c1f702f205ec2d081df02fa11a403f82fd061e07bc38086510482420c3c987b1104a1e2c431890d0afd218e38387050c9a17a458d478b8e0a1c04585864d160d19b63828701196e330c66286e70787018c59085a914dd07de0bc817b0b42077c0be846900fe0bf418781ef0b3a16642c485870e061c041e98351043e32dc6808651048205d43c9878b0f62219c41f87990bee42fc373828b173d05f60bd85a10b32288c0bc817b0b42077c03f82fd061e07bc2cc81310b12161c38187010ade159c0be835506a6087c65b83b9143e28520bec17900fe168417e830f03de16742cc8701162626c465b8d010dce1c5c681417b82f201fc0988587062215e42ba8567061e0bf4336859b0b3e0fac25781ed02fa218c0fb81df144e0f641da8ceb0ca205ec10f839b078627d2513c1790cda167c0be81df0b36218c18782fd00fe07b42b3857907d61c1c58285fb1735285635e850082fb05e433685670af201fc1f585750b3e12bc18782fd03da05f43bd8a2693eb15e42ba839f0e7a27d407a803a94270f6467149f58af215d4194839a843f1c1410f49f399da27cc687486399c6340423e8cee8cdb05e4509859703be2854234866d10c6288c14589f514520f646574a298b0e159c2bc817900fe0fac09883b909ce28a46718cdf06321c7c0b8818f193128a61ec817893eb05e40ef807f05fa0c3c0f785670af20fac3838705160a2c1c53285a913e928560bc8a1303be01fc17e830f03de159c2bc83eb0b2e16242c387050e061c04339824104be289c50a81750f261ec44128a1f0d7a29a438387050e061c045828b0b160e2c2457886a119da340c2d38868943f0c1417e8717052d285650a8cae942705e403f85790ace0c3c17e8a1f19d6330c18b81e707d60f6438b870302f2076458487011616343c350903f217d087e10f8a1314da169c5314a1f8aea159c257817900fe15e418782fd03ce0fac0ef8651048228a450f804b21061e4c3c587b110ce20943cc81b517362934534c3d92116337a526c7070e062c142ed8b089453159c2bc817900fe0fac513c7070e022c0c58785e91625287e657847d1965287618b834d209e1e624f9c47d19f11f3643387cd13db0c5c1a4483982d61df62bf91270ef904de3738137107232dc1238c5c933b1f8c3e7481f8d9215fc35390d5103d1dc618b8770932b1c1c380874690d30c5c86081748fc7214c41d47b590ca1df40b3471ba06e1f0a354c361030e174a110c6a9208e21a210fc7070e0a27ca0fbc1f7150633aa0fbca81145105f638387010e362c0a0bcc7b502f2167c53441798e0216242c387030f6a1aec35e85810e0a15d42b7856714e6166c2d0899d14e212bc0be80070442087c0fb80cf0c82118c4ca8c7d02f2337c62a8ce9187612044f641798b4215d42b384af0b36139c2c08579150205e41e983a306820e6c3f18a1d0bf642a467847e38e0a1c040318b8b0b4e2d820bcc1310e0a02940bc87e3143a17a459a864f16e928763838705170e193c59e49ed888a19f45bf49958aea15bc2318311061604742b384af19d633dc6248c611a16111423f8a4d1672039c4f6417d8b4215d42b38a71095e166c382873d191229f41e98a7f143a05f40bc8839132a194c50f4a1d8b42287412d817b144e2a04541ccdf09023152513c839136217ac5134a8188fa122462d4a278e0e289a50ec131001616242c087050e0615d42b7830f06160c141148a1d02fd29fe38085890b0e1c0c2d0859b0d76139c67190a919dd29f62cd85a10e7a1c1c3828a7f02fa05e453e8c7c94ff04c400583110ace0c3c18582fd014a02840a5825b02fe00a4879499d8e0216242c387030d76139c6118c0b062e13fc4ce8c0e94fb265441c86530c9e2e1c2f48b7494eb11fc4d64a7394d21ed2538c7010b12161c3818a6b89fe) (q (ReplayFast.packedGroup 6 0x6f4439c77b10e62a5a569c30f06160c1417e8ca119260d9464c4acf861e0c2c18282fd17e62fb41b28be28ef71dec3838701159e17ac56949958e0e1c044ca877b15f617a457f4c29809206d2605c1bd103530061b28bc297f745444f64bc393da2cdc3e54bb186ca44a210fcc911942076c10f4bad826202ec0c08bb1175a32440c88ca097632fec5e1818f17612fee0c68195196d2fde13e869897eb001406480c7042601025f8c5830b0e0e1c1ae84d50b952f86105860697b707ac0f6820703052f6616f814c807300e4142812097a3164c22d837d00220cfa5e7c5fb169e17925e6c0a5013e2f2610480cc978b076c8664ba98902106a5d0c24702e52e7e2348b9b886e10c25ccc54f02992e5e1e9834c972b052c0524b9397e22fbc1894b9198f231dc1894b8d888218ba315c67d0c552e2e20690fa9713137408e4b87881a2e1610886068f1f07dc3c74b8386ce358a5bfc47d069503fe2a580ff09652df6207874296f7070c02e4b7988362dde1b0846906b92dd62c0835a907f1e8441f4b0f8b320d6a03ec395161d01e603e800500f12dce36186bd05ba1cfa5b8c6c50d760ad43714b6f834200340204b6d85761b8a5b5c27d0d2d2da6069822a96cf44dc0b34b658f02412c0db4b6386ca0c7a5b0c59106fe0cf25afc59308b20d025aec37916b719244074b59968610ca5aacd37223634a227dc4f509f615f25a9c6c30dc60bd437a4b4f905e2ee25a6c59306792d2683b8b14968f11645a2c4311687001c1a04b398c3210d259bd06f063d2cc62cd8b30966b1e6c18f4b338fa60d32598c19f04a2060a597c4070c0d2cb63e9834a96571b1c2f14b298bf616ca593c19b03012c96222841a96471834590c58f0b1929f68258a7c963f19ec2e64b1b801e0e0419f4b1984ea1ef258bc37b06b51b062cc837f06b51afe360858b0d7d2c560c681669627077c0da4b1183be40f2587c00f21d12c162cc8b049617091c0ba4b078fd6203a582c37f06b92c0e155834a95fb0a1c57cc4d50d2d2bde273841e95eb20840da4af38b221632578c361086e0cfa577c18d21992bae145824104592aee0ec81b4956b06fc0b54ab186ca0d2a549c0bb007d2a3e1b4834a951309040c38182950f0dbc6af485d90ba15fa542d0a508352a0e08680f10eaa42ba540c80f0c920dda53fc527058204ca53ec28b036d29ce054805c94e306fc5344a6f86ce0d2a536c441088a3b52535cfb308863b72534c19502cd20ce3888709209641dc0db816b051620ca526c9af02cd28a60c38180944f1fd43c24a1f8e6e1e7a509c185030607540c38a12942b0f4c1ad4a138e2606d24fac44310911cd605487110e6a01724ddc7190f0a1e7c4d849b38c36033c12d822c9363059c0da89af830e07540c047418c1a1d0243cc8510cb121c615881ce90cf1c9c43f48658632000a42ec7f50835214e1b083bb0679212e386904f0695212620d8845a1260c8a41ec22f02d520ce117822a90530c64831471f86321c7a176c15505d904be266812e902f0554887412582aa0492405c15522291f7637e87dc890f1324243411f8a1e047a403d105137518c6264863084af033c12b47a9801e1ea2333c00f0ccd07f60ab81fc8f7f1c148724323862a0c8a343c6fd0d0d1a1637e86848cff1bf433f412982aa04a2093c155024d04ae0aa812a8dd71be43754321862a0c8218fc315063d0d1e18b834686970c5c1a540b982b202e205ac159016904560ab81148223055c088411382ae044a366c6fb0d991b3e37d86ce8f5f1efc3d7476f8f7e1dba3efc817100d1ec640b87de8ef3205c3bc40038f62000a3acc7b10eb11d463d887508e671ec4399475790161d5a3a7c80b0e9d1cde40587368e63202c39847eb908a1faa3f2c8450fc9200642e88008ff721743fd47db90ba1f6a402c8711009200e43c8802904f20f4425474d907a1d32411c85310651cd642987349033219c414472f90ce1cba409c8651091204643288268aff208c2bf455f9032157a407c8130abd2036408855e8f77203c2af47b9901a157a179c7bb05e51c763dc82f280071c74001441b8632106a20fc319083d04f60a9813c827f054c09f413982a604e205bc159016d0d3618b834c8283054c0a0420187fa0802368c54b0da11cfe380873e8d031c0c34049a58e0a32523a1c1610e851a0e0b08682832f00440cb403182be00c2437c2b1220500be0ac802e853b142c14e486b89b24402431c70321bd21563bd8b78819b058406640c782c2031a062c1610189032e0b080ca81930584064412d82ba04b20a7c15b029d052e0ad814a8c0f1c1c30346058e0e1812301c7070c0504860af81208237057c08d411d82be0472371c7030dc51a6e382869a8deb1c0437a46998e0a1a6234bc7050d2d1a5638286948d271c14349414982b605220a6c15b02991bce38086f28de31c0437846ef8e021bba376c7010dd91b8638186e08dbb1c0c36e46db8e061b6a37bc1610ded14360af850c9077147488447bd85e6157c87787bc903715fc3da881a8f671ecc1794825809a02ec03b41f18afe40ec41d41eb83d60be40f84069862e01a23c9c1770b991e2e827877e82f304c438287010aea159c0bc4767862e0aaa110c6e704411cf63648cfc8cdb33ac67189b319d90d2682b83488ca318f4233417b89120d320bcc6172086) (ReplayFast.packedGroup 6 0x19b4640858502621c1438086a90b22163c2b785db0d92177c0318cd30dce342c33784690f2915be35e802d0dce15bc354858f0aea01b42c8845f063219b464087070e061c5c6858cd508822e045dc85dd06211c5e03681790632161409887010e0a19c412086a910ae1d743b188430e2e30c242bc75d0e2e215c8628995805a1c1c3818b1d1611215e38b856f0b1e15d4036859108be1c0c18782fd07ca07bc5f98b0c8e2f21541f28afe8d53296c336c6bd190201b4336912310ae1af40368c810cda018c2fd802d0d921c5c891858502621c0438286a90cde11a42c8858f19a61e564fa8c468e2f33bc2c78cf48cdb01b464086bd0f2a1aa4336869d0b0615bc2b3899519de17ec2f283bb0e2d265603687950b22163c6658cf5193a0c545dc9077223630fa336c06d106240dc3a9870502621c042c28671048219bc2348c4f0cda05e48418c5b181e03cc02883e502ea04d40ea80a48f2b1aa435e8c810f2a1f1c34f85e71046317a42fc8230bc9210e65b858f19811f1e2c281310e021c14337846910851e562c183bb0ade1af434e806d0ace1c5e280869d0e060c3c18282fd076e013c14b81cf0f2a15543e346a98d7a3204036869d0d52448c5f683190dce1c0c2ba856f061e0c1438b8d0b0d92217c2c88cd508be11040e58ad690bf34042fd8b4f0bc51c5e38287030aea15bc2c98ca7107208bc8b046a98e0e1c1438b86e7005a1b2442b85910b1e334c6528315177241dc83781670d520c7a42bc0630bf61c14381873d19de164c18c8ccf19422ee483b906f02d60c8c11784370c851c5e67b83190e2d1cf6031802d0bf61cf238bcbb9179e20bc68085e70b1e1b2468546bd8b0a160c38187010d7a1aec64646bd990201b42c285830e061c042b78567061e0c2c18282fd0a021af438b8b9105160c645dc904520ee412c0988c6918ca06fc0b389af0365210e18c89988fe70144052466d82621c14380825f0ce115e651d865a878712044cc406d80da320219bc31720c501b62bc85fb0b060f0c381830f060a0bf414b806d191a072c63e8c650b1e06fc3368c8480db160c1e182fd060a01b43818701061e210c05783e503da1fcc0ef81cb066e2a5c54a86a11919210e2c2858307860bf4182829716d208bc63a831717720cdc6328651a0ee05aa2bcc06d07a6160c1e1858502621c1c38287030e020c1417e8063052e15e41d188430ca2217c37386a118ea32244a788570cdd217e2c183c31919210e3838703061e0c145a88b4b0bbe072c55b45798ca2034c2bc46518b060f0c17e8305052e018c036830f015e0f940f687f303be210c64645798b0a10cc2c183c305fa0c1414b806d0af215d42b7856707d601441db83310ca22da23f9cc1b184e308c3738063005a17ec3648c130b1e307a336c6c915710c46837832281fb1a7c523406d8b060f0c18282fd052e16141858305062201b42b382fd02961614098830f06160c140698b690fe603f4057826506b6217c4ca81ed0cd926560288c5490bf160c09885790aea0c3c17e83a10b8206040f68051013e0ed4005884180ca033207ec0d300da03f2336c1cb10e60cde64081bf18c903f62bc857506160c1407e8acf073503f607e89a3066e18f60278a76866f160c2bc856f061e0bf41e8833681fb159c17e814b0b0615e42b7830f060a03f41e881cf066f0ed402881ed17ba21ca07ec583061e0c2c18282fd009e0ed40058065047e027c2c781ed132901b619b858307860bf40368305052e03442bc856f01fa1fcc028825b076a002c86283d100ca41c219bc58307860bf418282970b0a0c2c188c593047e2da210fc04f07960ed2036c21f01a2161421a8431075e002c19b806d0b0a0344218863d0b060f0c188406d81a216140368430843f33a46758ce9045e1294253846907a603442c183c30b0a15e42ba830505fa21042c7863d073610cc1d7800b052e1fcc12d8101218a288c886866d043e027442f8bdd02d61c3c3bf485f8e0e15e4886857507361c040068bad10be29e453d85eb14c533a62c183c30b0a0c4618282fd052e2da207ec0d10b060f0c2c2813106160c1417e911d052e2da43f98ce904b603f46758311159f163c11f4311861e0bf40f685790aea0e6c5118acf0622010c4ca4acf8016013c567499590be2652675c30b060a164c11f4ce981a216141858305086218f411f4ce5839601ca671c43706411cae09887050e021caa66fc30f06160c1417e8d09037e32a25eed125037e070c5ee42a982aa0aa402d8c3499a304f4390855e998711a420f4cbf8dce1952659c13106b528560988a14995f2d3c2f34ca3831e05c264cd0b9185130de11b816897e72fcc6658445186d32560c78167217605c2416c171216e20b2649c24118f308bc1144c61860a0bf414b4c5f8632411262eca8506990f0e30c83c298ab002c015809e989f1d746594c4983c205c25bbcb7706411f063e08320988b076c0b847138e2606da421c7070e06210a621c3191877076c88f4c31a16e05d2603c1db02e92c762f48b1c8caf19f43738657147707dc83c49dd93ba03a451d4bf38882112461f4a73808e29ca39ac0470e692fb667b86e719f12f8e0b3907b0efd2bfe0ef81db180d21ce383870110e52bee0ed903c95a733b466b83651a052b3e182830f039215d42bc839b0e0e1c044ca8acf15a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f52655c36f06ca2eea623c409188d32a613f82770305329e1c5835a83a3033c084810309ae12bc30e8229055e41a20e6c1cd0602074225cc0410076134c2098130896b12e42b184b4994b134c257414d81a61874653822d21ba0b540a684a11949329e30e80d305b604040a68ca58a8a10d2165c3cb059532862c58587030a060c114822d05a6081c13f823d015d327626c84d106b9324620d8c8da1260c82644c2dd0a9219ac37a468185761a02642c05107ca0ed21d0c5a115c60d7c26983a0990301440504c7d89aa1a4a63ac47f083531a63a887c898cb15041f54c61881a2f8262fc4070c05316e17185510299315628d86e0989f0b743794c4b89be19ba623c209012a03225f9c2e117e5310e35f86c50c1a1b8a61fc54d05ba1bc2618c35b06be2dee29f8b7a984f17ec2f24c2389a212da60fc0a90045306e3e588111651304e28f8130981f15343794bf38a9a1bd25f6c28502052f9e2d0818497bb0434012403989c200e25d6c5410a8e10d25c7c4ff1671287e50f80f0970306840c04b7b89a611ea5b3c2b3220d2d461e4837d0261040616d81010a96053a5a7c44906412d2e2c081809087056c0af8842963b2c741914b4987760c8a59dc04b00052c76849841c961b06340b88b490f112c2630e84309603101c10590fa95ff0d942d989ed0fa620aa571c5a106b52b4e208860295a3152c0a44a1f8eb21f5250ac4d113e7151c0984995800e413c3979037069600940b9846902160904083487389fe0eda42bc61b0455215616a85450295206e30d82288f8f013405d800d104a1efe03a879b857a441a3cac0510bae0eda3bdc66516d51d7626a86988e93134421084b28e7b0344253861508611cae14387be84cf0b0c13390f681f303e408e47058a921c12383c54b02020b6c0a5470585ba19ac3784703857e1b82380c4e30512048236fc2170199194627184d70ce5190e26984e1020d1706271811c8b7717042dd4465823a04842ac846508ce034425386150a2e10d22d7c1c316f6287c614457d89c61a6a2b7c3910ba1159e27f86190aab0edc004843289f7146428f843284a701ec03a820f0195067e0cf8253030500b601684fa88f700b436f4313805a11ea185c02d17cd0c1601690fe826300b42be40af805a0c4a036c00d022e2ae2031c47d068d01863cd8320805b00b42eb806d0262426a016c0610c2202bc185802d00c60c1418c806d02621c1c38285551a0a176c39e85cd030e1d8c3c3816719491556057830b005a1b24640430b80c2185c185430f87760f4c1da430b815e1b9c644430580c2187418280610c2e2fb2182c02d015e01841828cf10d92184467a43058c3a018217ec0470e3101860308c80826f061c40d406180da04c42c680af026e155417e869f00c6176c03083a50e020c3c18281cb11ea1dec85042fd815e04dc2aa8703061e0bf42b3856f03d20c2c48583a5160206ec850456f8ace02bc09b85550eba02bc01686e70e060c3c18281cb0ade06cc479903e8acf02bc01681370aaa1c1c38185eb18c22d42185c855132904de18782fd0b5e1d740f4870502621c0433880af00da16342b3830503960c2c43981bf1922076c4ca86c90d4204da2d7c0af00da04c42c685670dce1c14381830f060a329c0e5856f06161dec2d786c90d42342c0d986410f2e08bc32845af8e061e5456845678e020c3c1828063005a01842ed85668aeb0ea42c645678752072c571413780da04c42c68305061e072c3828703061621cc09b82190c821f1c652430b874a0eb43a442a196760c82057c30f06160c1417e80af195105e60258b12815f02bc67683171a1205e468687630f0e06fc42b4179815e33b418b85af0afe44d40bc82a115a6190c66b4179860a0c3c0e58cdf195602bc67683170b5e340c3b1878700da1c1438185750ace05e430884af13e6190457f8adb045e16a40b4464380da1c14381860f19c618fa2d7c7050e0e04c403685cd030e02bc67683170ec61e1c6558cdf02cd11e61e58558815f01b409887070e0a1c0c187830b060a0bf40578d030b9a172c23c818706c2335c18a87630afe1e1c89a8321086e16bc6868643045e05a465445af88f2335c2248c4a815f342450a858b0bf616bc57f8d0d0cfa343c057875d0e5633e4662824118852bfe03687070e0a1c0c18783050c8232ac66f81cb045e23bc41c45af9a1217ec3838705129a16ba572c3e50771285668485fb00da04c42c686110c2e18746868d0f19f219f418c85afa08a20743f188190b5e0d846598a1507ca43d40ef8c2695c30c548314acf89ce330a564c81d10322ca255cc0bb00792ade0948a97805e2a56392876a80c3448c03047498e0e1c0c3a48ac915c2176456f474983761c1c3818b8f0e91296e0df8166948f1e840db4a3b837e284a511c67d0bf625324d1c04b2099215e88d8c4a8e931c1c38187489087096c0814825801a20923e3c1bf1a091ede876880c8f2b1c1c381802d0bd22b920f8c1f10f6d1c5e51d8cbe8d7b16ac0b346a996ce0c82336c04b011915be38b8d06835f012c81e406d80da06bc3368c81037e32720d7c66d0d7a32042c183190ade17ec354904510461f8c86a85e107762f7402783b7076a0f4c27385f5035e1a9a354c6bd190215bc2fd80630dce19b43548717837e329a354c5fb00c61a7c3e3456f8d7a) (ReplayFast.packedGroup 6 0x3f429882c7132313c440487af8f5e0a423e6c161060615c43708c8b0d4626420a8c0fd18fe05840af815113ca0014027805113fe2f545ff8bab03860ef40418085007a31ac6148361054e1e643e68c7093cb0eec0b0815d060615c418682fb076e0ecc2eb86e11916303c4f28c7f02c20574181830d17aa073c02b81c3012e283c34f8a1093ff013c0288bd501522ffa0a8cc7f13f20c3418181cb02a106be0948a950171054607e81af17aa01244ff815111c241ca500c019156527fe0d78bd5009228044ff8c290f3e23b438c4a0191da01245ff8083193106be0b0815b02ba014c0cb804f18d601cc18a800d12ce26845ff8083035d259e63585770af6259c385c39d00c1054607e8531058e31fc5ea804902a22ffc09f8773100a10ec4ff870b036927fe028816102b63b7221dc5090d4613c20a8cbd5009203f42988c7f010602b40da879f0f2e1fd441785e70d4605442eb8c8a82a3322c5ce830902a20c0c18682fb0d8e142436184f10c1a1864309880319062e4464387b9087611b420d49bf82c20574181830d13c91eb63d6876492eb163c34485ca8d7f163c34485cc8cc31b9c364895681fb1afc07e8661137e25d24fcc1bf18c526fe2b883030dc631fc2fd8d0318f525d633080fd0ad20bec680497384ea133c888466193fe03f60ad856905f6322c33086f301fa1a8c3508a5681fb03f4520466182b631fc645857106061b8435f89f9173a2954522850b0d4a0a7c52f8661051e056c0b089750406232c0a882f30eda04a402a8057195d19860af815b137e09a413a8a3d0cc2297235fc15b060615ec2b8830d0d7e1b8464586071486294c3518a588d7f27fc35f89f90ad20bec37a861312e61b1c67e497398fe056c0b0857b061a181c4b986e502ba17c441b882f0bc2178c1dd8057037601e45ea49ff860615c462146bf860615c435f8c430af60c3430383d302c2056c4b98a590d5a27fc51c80a31a1927fe3728c7f03aa0f4c2f98837105e17841dd83b08d7f15a417d86c70d7d27e60ad815d0af60c344fc8607140127e60ad815d13fe27e42b482fb1a1e280c3518c8b0d7f1afc680cd010de93b760ea809c9a1f31fc2fd8c7b060615c437086e31a06310a686c08717fd342e37186c29887175c6214d0990c21a1a683c65f0de919862b482fb0cc21bd2682c60d0bae1b12681c56905f61ab44cf86f49a03184c67ec5d70d8533ee2bd830d0c0d175630b80d3045a19ac2ea448f901a20042474cf98dfa09d426787b70d0933de2e290fa8e3b1c9438e4cf586060c340e54cf18796004410f83b706160cf2677c27704c933b623e8b2499d700242eb84ff10e610b428f8ce9993a04c2536c35b06be0d842348c9094d729b4535479b8a3a1e6a672c0cf0a9e052c17a82f705b60b5411f822699c70c6418a8d7a99bf06f40b34cd786320c547f44abb80962aea66ac15702a611fc0774b03862e0d945814cd3897e14cc2af4635850618d434d420f841e0332667c45b08ba04c2665c35d080a0d7a661d095036d33061db8403077132de007833a99671b4426b80fb05ee04725dec36f032a29a42d98b7190321dfa5a0c40721f52cf61c0835c967315443784a51845609dc1164a4f87960eca3fcc5630aca1fe2524c5d716e12856201861909f6186459c8a1508652886221841c8f071d343c14a17801a416a503c315177927ee15f85210a4a430c1a049f18b2e2bca4f7d0450fc643d24f4c319210d279e2cc837f0b22173a4f2c1cb00f1278e0f4809c8e1f1c3c3f849d9838a059a4ebc1a50085272e0b0815d06060c3467249b982b6057c59e8a4f01ce27ba4dac15b02be2d0452880e713e126ae2bd857115e60f424d4c16102b6027a4d3c16102b626861f2809e932742ec0b3495d808a012c5ff804917aa0c0c18681cb12b9259e6388367175525760b0815b02ba01e41d1809e914b0d9c03042cf82b6057c068899282c71a2432041398d9232ba030c57702c205742b8815f19662f54006806112ce257461680d701aa269c4d084670c6a18ec30f89a9135609d426782ad0a2a04a46358bab18c61da466090ed032a1a1a05ac53d059e04fa030cc2d196631ac6318bd5001a01845d5408182522a5405a406182be056c09c89b919662f54030808106060c3445289b506421f0c3e4872f0ea2009407081630396272a4dac161000a056c0af8139137205744da8cb317aa01840408bff013e001c18182fb086e143c22480db0886320c4eb8c770c1e10cc10c89d9059a278c09482ad13ce1ad414b49e382be056c4dc82fb0eca44e409f853d13d21ae460748a582be056c4dc815d136a001c4f182c7053e229421b850f0892110c0948c8318ee1d943078b0922721eb4116813f052214f434e870513d122962bb857102be279419087c90ea203841178a4880c331ac0af815d136a229463189fb01b601824fdc70920ee05840ae8b3502d60eec0dd80788f5715dc2b4859f0b4212da09cc139196d09262c786890ba104e6002800717aa003409c8017175504e618a8c630612056c0ae830d1982330c4fd8a07034605b450b81771442039c13482cd04921c243d58779010204e25fec6110451285e0ae815b13f6058404e8a1701062e8c086884317f9331616282f2998741bc83b832101b205a2660c0d701aa0a8265fc6070b9d32de6358cb38022)) (q (ReplayFast.packedGroup 6 0x472863c431220a10d2862c5850b02322c72590c72189441628b8466a203124c1c3903ea1ef0b8437950c98a361b6a862c0d3035210cc26884670ac212da725c0d31c9542e65f085d2a1170f4c85c503187764322753d06f20613a8e3c38ab49c970974114438ba1360e2c65381a107ba06040c18be10ef6174a71ec1a100812d2618a857f226a2d2271ac2870d3538c612d8aba9c5f0c542bf91351c5e2d262c18b49156515e63df8e3120da15e421b83150b0a38d483c81f7161211a425184a51d4a392c123865b053e1b9452b8ea69c6b10dc18a8585089241e40fb8b0908d2128c2528e3d1c56091c32d829f0dca295c71f45799c6243dc21b83150af23a9c83c857f03ee1f4c5848e8b009e2fe42c18469069a0d2c1e9836707720ed469b84f309f20f1c85a81311c9612548628247053d15e621b85791611313e0ed8ca28af30c542bf87d321ee013c2c1857908d20f4c2a383eb069a330474484e7220115e6224804f17f216142c183b9076a13cc27c83c70262125471f8579218930768458e6c903f034c11447bf9c6a39443df804f062a160c2c0857f140e44d41dd832113fe0ed41b084f309f20f7440f8c1d2209207e3df804f0b06281c1dd89ff09ce21cc18d85850b2a207c60b8ea3189e15e4750481f862a209c11b881f1c7d4416098849306b943de02785850b06295c27f83b9198215341f547bf809e0c542c1857f140e44d41dd832113fe0ed427984f907d615cc20490f71d160d9c3df8d36a1ef013c2c18a07077627fc27983150afe44d419090f71d120d9c69a87bf801a1efc03b50f7809e160c50383bb13fe139c18a857f10e61f4c87b91019d1a207e40f828b16d143de0278583076a0f4c1a6846921ed43fe3428628a1ef160c4ff84f30636119c5844c4f8946013c2c285830b0227fc1da887309e613e41ee81310d1a19bc6278674a1e742841ae50ef8afe2dde42e913516ed43ae23e885ca1c70e1c24c835c9c6b438c8438e931c6a43964138e909c6b08dc71a50e3a10e39a25a4c4e71691340e18a85830afe27a489a84e71a0639aa86fc5170a3e0eda86ec24115752fe660e844917f141b68368e3b1d2541b6220906ca1ab3a2c2248e32a193139c4ff50c78a7e12da862cea5089238f2853c4e7214d430e2c190790afe42443e990c1869a2bde1e98af7077142e61b28bfb97f60c8285ac0d114ed285627f8873142a0ee2824c5830fa644d48244e319c6239e2855c31521564332859c517026142a60c78315215242ae3b190630f0e06c40b350a9831e4332850c46910b9426e1c5835ca12f12b41ae471b8e360c82413c31520f21d8c50388270f0e18bc2ef816aa12b2d1c3b1509388fe2c0a150c18f06ca0a82845c4491c5d38c62248e30a10f013c8324b4996920eda833c04f0b0a160c83383b6a0ff0d9c0c682a0a0f70f34098505188fe4142839cb7b077141b62248e34a0d3034c71a84491d25295e027906885670c0415882b3009e160c1da8a5700f141a627f887320cf0f3452450658b064162828c58320a12c761da83b90776139c58e505993d2281c27383bb076d048e2248237062a41e43b18a070e9a1e1c1dd80e381c6446c09181bb00f538ee22084431c75414620d87f10fde413c837904986460c3c1a64a3d82b228f23e6c1570f99217618c885c966b0c5459a475b89921d6a4b9c15712e516be02485ae88cb137423242a98a260aa2097c157025d33e60ab8cf899e3013c6784cd387e2334a133c29b04cd2d461bd8b5096af0c545ab4b9d88062e725a0c60f16812d1e18b800293f7164c4fd456f8b2215ba55cc00d1571290e2c98b4682f70c5c0bd4975899e290a35fc59712e915762cb86be835318742ae41a783520c1c0d349a180a22682820c0d12081293e0278a4e81f309ec07c47498a7e1d220cfc597033d21ce2eb88729087033c4215047838630a22b3c5d70acd297e0678a5e8d730b5c35c463589b618d24d3c051134d410e2d0835e994f16646534b3985c62ce281fc5a106b91cae26f872a8afb0a242be477b89aa1dea36fc4150dbd2c260698b088b830a242e047038a4a1c0a81ec61d20d12da630e8b68a0771104542cb7f08fa2a122bcc6e701a60c545b4822905160904110857909ce11a421a503186de0c82687c2850239343620480c89a070c8c1dd83bd13fe367a680c2bf0a421b8267ec5a10b19322e12d8c8b19522aea645c25b019e2aec1168c43855e08fa5cec56d0ae6101419e833b0b26118a5a0c4590862001c19f4b1987b207843b84abb819e08a2559c44513d12a56244834a8f1b1f8c3c642638b3e098c0c24a5f8c2e097c1144a5d8996169c34245b7842a16dc5a04a59840e0b640bb81e694af10240658a77019129562c38581078a0cf420283b48d731ae4529c5430de529162b482fb0b2e1bd2521c2750d091d6e06b8115089e20543ad4a4182ee07a251ec3fb00ae28e68a487ba94232ee4507c8130c5d280e0ad815f000e04124ffc04f076d27e6822904b157527963558af2826f04dc0c049638c2a128c21a47cd899e2c6214fc6e70cb503f607e89f918fd03f6181830d039603f20a8c8030ec903f64f2805302a2057407e81611302262c4b185310f9a142c14f81290d3a1d9440184f093cb05740a8830d0606073c63f8bd5038605844c0898b0f9a1a744b1829f0a16) (ReplayFast.packedGroup 6 0xc64004858120ca20745dc84430f4641dc77990f5037e07540ed816714523b8a5dec5fb037e2ef26bbc0091cda3bc22d8cc4b0b620d1a59bc009166d1af635e85e497630da40ca8bdc933311fc1a645f1837e2f3a2d8c58f0b62164c4cc80cf1e1e160c00483b909ce17c24ccc0090b060ee42738319169217c40048583076a0eec0678bb11d6917c618c89988b630f4c6bb85930b1e0c640678d531e563cb42fd8bb91022207482787a30be21b941a685850b0211a423e8f310cde19e433d825d0b62063c7924d778b02033c2c783d30632399c6a98eb51d6e0d944f78ac903aa061c0c781811d59354e18c847f20a5312e1a380cf0b0a354c7a3906b19ca160c7de89ff09ce41ac1ef83d30632001c0048ed518963f8c8069011177227bc40881d5103a27a404e87a3086e02ec6bb83610675312e2c189ff09ce0c6400380090b0a16047d98eb11dd23bc477985fb20f227bc84881d5103a27a420f809d0f4610dc2348481017617c419d8ef7073e1b946254fbd879616527d9c44513fe139c20e87ef0e9641dc071c007001208dc0714f479aa616447a38f749e9b11042218ef49e8f00247338ef5088241926a9cd53068d35de2c090f5165207540c3818f032a06046bb4d538b0a3ef48358ce507a60c6406780070012160c6a9859507963ecc4ff8eb51d6e139c5dc89ef0e5a07544f4809d086e029c05d833b20fe34e26a9c5851f7a41ac67283d30632033c00380090b0641ec2ca83cb1f6627fc7a38f4d09ce2ee44f7872d03aa27a404e8437014e02ec19d8d5320ff0d840ca8022a0f7001c0048583046e11142ca83cb13fe139c20e87ef0e9641dc071506b8b06087c2ca4fbda0d6160c0048fbd0772139c2c88319019e41ec757899988fe266283dcfbd0b2241ec2228f7ca0f7160c00483b909ce27a27dec0cf0b220c64004907b1f7a3aba83dc0090b2241fc1e9844520f541fe18c8fbd1e5d41ee787870f88fe1c3c63a506b9cce0c64067800920ca110475c8fbd88fe430a1a3c3471e43034c7ad4ab387a62fea1a3cab3068e3c82791c3a309ee1f1a790c5931f563b5c733c4431cf12cde05d906b163a027a1a3cab30b26163c18c80cf0b060d1c7d782ab1e3a11fc0048e2b069a0da41e98d6d077241ac05d809f0a8a2c7616f814a868f033c2c18b1d08863aac76d847f06ca38ac1a387cb07762cda58ec0cf0012414458e908b1e412d262218b1c9567160c7338fbd1dae2d2476a8ab31f552d2676b8445001216445a48faa963b00242c18b1c9ccf033c2c18e671daa41ec78e8f231d562ace1e58ab313fd41ee2c185951f6711fc10f83cb07a6429c4ff4ed586361652733c0cf0012160c2c88a6b1cce3c747d98ed508fe31d43f8904f069a0f4c1dc8ab389ce2aca733c59114d60024828859114d6033c0048f2316923aaa57fc44510b920ae2fd83650b062ca457f882b07a644d473383b4a0d30974509504988860d94751c32122a238aa74fc36520ee41bc408816716c617742d94e2b88fe0d2a159c2b30b26163c72a80d31cb200247158e331cdb110c8324e2b819e00247368e790886424c7154e7980124192736ce371c5e391a733c3bb16c5319610381ec8567160c06982b3000e395410f8b9d079631944ff4e2f8886414269bc119023a138401f4d3389a21182681c469208532360c7818d1a6530760278e3b02620f741da4c19852e08b253bc211042e01da512c3b9076a14fc28c850094230f8c71d4473856e072a159c2b308e629dc50890d501a6161421b843108d20c54512800d0afe44443e98a6e80e705740b080729423284472f822f104e397260ac4d108cd28460278a7701a608bc18a85831cda300c7358a151cde1b245084c098bf2174a53bd06d14ee421c7494a77845e29dc73388271d1129de53b804f045e16142c08c8b104e3a448288e4894ef39a40278e2e8af331d41b38c8c88e70acc2bc84728d4f1b24353484f82d6179c41dc8230f0115e660e822f062a2ee483b816b037e3972239c2b30af2034c2398e671d1630241178583009e28547468e890f7f1b243178ea3109d1ede1b2862d862a1f02239c579056608bc3df8315107611cc74f8485977241dc55a4473856608bc83f831b0b2a169402788271832305469a90b51c920c545038bb90afe41dc8378813209205a4190862d0c5e1224239848503160d8c34285110f6d20ee73c88271ced1efe7358e6d009e0c545dc906f10260c8c31783bb0d9221cc7374579a0da0acc117804f0af21efc41d8e791d1641fc53b8d3690770acc3df822f210e43923dfcd031cd115e602780cf0af21efc18a8bb88f7f001c027822f0b0641dc837816b064606ec1dd89ff107601ea2bcce691cce414472142b38af20acc3df4347809e27fc1da84e707a6107c852834697f30aac53742b3a0da0c6c2ca8bf90b06160402782b322020e2c5b78e3b13fe0ed427983dd026138ee1e3907a96df0f8c24e87f8856741b471d831b0b2a10dc18a858520d208a4584850d21aa431415984d3077615fc89a831f06ce2dbc888cd29089234da887c2d1221d2fb62c2858117d9443e1698be6a21b1e1c0ea8a2902d12fb62498c9d08610ace02788730b0a034c5b482b316d208a412a829693e70ee466089f284a309445f68182a21715842b18466a21315b42b98466a20f15140a4510584f6))) (q (q (ReplayFast.packedGroup 6 0xc541de8047213d447e2c185811daf00246184ecd837e2c42536ca6d1dae3b3260ed13709fa13dc60e4ed79d7e06fc76b88271d813b5e61685830b0200244dd911f1c59209e0c781db104d3b3653684851dae16042f883bd1b66048c4dd90a91dc529b689d85811d9a44b4536831507ca450659d8e2c9d9b3b342c78ec8a277121489d8ef5088239e289dc485227544fe18a909ea277163c778512d8b0244b289bc3b914220eda618cc8507ca269c618512f934e447a896c7f70f922de65bc8320a1e7110c18a85810f8343cc3e0512b89022172879c36121e544a61dc9125076926ee0df8315009626ea893c2dd181d44961d18ae316f6410a891c49706b91cd60e28734986330c41dc5121862a414a88fcc8507ca2b8c8399042a117034c845511786d204340c880249f3b3dec2c98f9c883b111420e505181a641423c6c5fb0f1944567ad80d11e153c1677685911e0942f609a90bc8ffb19243fe47c188861f02889c44110b9415e18b90571c5544463e98e2aa203033c79f50a78892427a833cfc30b263eb2755c0cf1e811216242906721ca3aaa84ac049037a4172828c0cf1e25412606980cf1b893ece0c390a69d6f153c0a54e1d9d6e37ec2c98e1c9d6f163c2c88dfe9d6b3e642c78f9c9c2b38542c78e109d57034c6eb4d0f81a63b1a242cfb3090a2f0e0678f0a8fa3033c78744859f661f4483380cf1786439418b8dad1b9208dc2424bc3862e343c5e14e2f8efa446a687c04921292f0e6e585931b812d260c78cde9567011c72849938092418a413c99319451f463e888270b1e39e422184411785209e73380cf104e1f4418b8eb51d563adc35ec1bd077a1af2413cab30b1e209a559d06715661f4623f8b4900921f448248d0f0b1e3b325a4cb490b1e38ba5a4d0671691412623f84431a1d2d266ec90491b5d209e8338b491c5e44040678dcb1b7e209c6e44e2fa0ce002482847d1801238bc3e88ec895674404221911106ca2aca888c0cf1b8d44060678daca0a32d248284eb5819e3ad2872c049066d429671590a518e943562c98f569a1b084c6864f078886110478348758fbe21d2862c21121f52d2622184411b712ace5598b48a187111463a50b59f263d6c7638fd91f21429e12e81828eff00243bf83b8a117033c794482d8bf6064441685b2a10f1124413c237104d30061dd8c00a0ff0d943ea87c913da0c3c5b1507b88a610b2751c4ff07763a8a835c18f02d1419e1a1906502453ece18b85831f6615fa832c31720a7012c8314fd9837e446a7dec18504f206027d9c47f00121f4c3fa8af71331343e18b85830012427c18789ac9787033c75c47d186ca38ac3e8909108fe160c0048af70b06002468784e717860eda5c6c6c917193b362208ecc84d303bc079826902293d1e3ea87f72181343e23f8d0f1c553c8e08580e097870eec5e14eff8302061413c81ac9def0c5c2bf4c1b86d2065460d89ec9d5b110c4f445f1862a17c235ec57f208a2ee489a882320ee1af418f483b90761792751c3b918030f4c6004d0fa14a107a159c237088a0aca679ca27186d1e0e0868237088a0654159c0e10f0630da091c123056533961b38c6988860c82625c4411d4521a605d800710d12d5e224902090d32ae42d8cd0f007d0d1e11b844901c231a4191412381a616c40918f82827334dc01d41238b620d1c06780d30012160c091821f07720ed41dd877f0272163c7bb8ec71ac20d9c18f87c31f1e3c4c3978bb08273033c2c1800907721dfc1da83bb01a641ac09c8ec71f26112411b83230f921d440708d61021a3c4a3bfc0091aed048e2d8834701a6048c3bf882b8b263dda3bfc5b101a63b1c1a385b101a621a4091858302723ef42ca89ff10563c8c1e98f8f0efe30dc88d8195037e36323bfc77f209e27b41b48d60905727fc1f383df01a6001c0048eac8273034c2c88f768247034c091858f105604e4763482b81a60f4c004858316ae3c8c4154b579f1e0d944f687cb20ee28a67c88a711ac104e6069812307a6163c0048583027220ae1db83bb1055217e42f87c4905730047c7413981a6048c06783d30b1e0f9c0048cf3017604e479f8f411a9e065441541399f1e0d944f687cb0e5a2ec46b0412381a63b1c1e980d310d2048c2c28ce50012160c51483b720ce0eec37280090b02112411b832316ae1f0c0c387a30bee075404e8181017604e40ed8fd69453048c79180d307a621a42248a291daa3632514c0d3027311240df911b0f0a44d419083671ac1048e18d859507ce0f4c18b80d30012160c09183b707763e5c5148c4b02723bfa514c0d31f2e0eec18b8869145204e677e81bf027121a60698f92826f417c88d412387ce0f4c18b80d3000e00242c2858107461404679851d0176025405e807b08e606ec0e582b1044e090409b80d3000e002443481231d8d21a67ec8d8f03b60d9c43447bf889208dc3df4ed586ce2fea3c6c5f50f1a328a756c50119e615ac86f80bb073e0cea736c18f032a35ca679c0d3000e00241d185010a3a01d2625c317019e034c0038009103a048c827817b1e8528a61e9831701a6001c00485850b022074091904f19e6409c1a68e3b08d21a3412cc6750cde0964607486390c61b0a2d8cc4b0b2616c45148f749aef02ec59b8545013d28a62d88a2916923b12514c3d30b62312c2c783471aee) (ReplayFast.packedGroup 6 0x14fc09850b5a16a0cfa86accc122320ee285ecb7b07920c4c1dc50b586822dec2194c13867e0cf42688c12a1530f2c19e509b837e3252624c04b18912b3e2c78acea12f013c6e750858b2e4632016c619005941ce202918299d733ac5c75059809e44da82ac3170e311d6e287875a8e2b0c6438a4f1780a241ca78ac599231d3b5e86a8f60942b175c50a4a578c32295a0b1c58f02c509862cf82609c9718547254b418b262d02153c00f054d290e3078a429da316648714ea98b32426a66ac59d212d2a4e0068a9298bb0b7c0f74c31870e11ea5f1c3d107652ae60c78be2933b10445c2438b8b360e2a3d2c59b0342060a175c05118610a96028912e82c7182c0b1408981120bac78c87a522a611f4754844308361fc482782a50bae0024768834c85d702243d291531d520a942eb8a6d00123c44175843c84d311f4134883a887b033c78a4439873201b21b1d0f5133a27b2175c4431dad09a61e98c5c81132ae40448443054a175c1b14089957211fc152869d062a217483c857f20c610f421c875521221f4c66a841f133238ac29683f106ce13c4404880322621c843dc826905d6022409f4ab9854a175c8c58ab89e23165c8704ed786ca2fee5fd8ed187a620ea32cc6591d9f0d8433d85d081bf05540ab80de84c309840f2818498df10343874c2b8a9243da59dc3611c552ae63d28ec48ea31744387c2150c0d11be23e841a86c711fc0048849061e1c3a152c2a51da21e947628ea908fe30bc6158009062a217440e876320f215fc21e8439209e1d4c84889991c56107c1e9836706c613ac69d855f22821c64898804904d242f46d742a5854a110c18a846f210a31d2237c2a50886033c004831520b21d8c5dc89e910ba161c2c5906f09ce11a423e8f1706460c8478c83bd07760d841b38dbd0766352c59d82591c82170455c42a58f4a3e346398c6f019e3c442218009062a1d8c5dc89e910ba462c3a88b3b20de139c27484eb08d2120423785870b16395c19183211f163e1c1dd836107ee0ef41d987bb1baa096486d85c11572357c08680e101be0a940944ec78426032a5bcc5490dd92b3e308858c8f4b1e9456787c10f490b8e17186f4959f161c8c5483b888620ec1da4a4d88860f94642883b87720eec273883a9377012484f4845a0aa420a41dc84514411f163b781288f4f043407842678c16099a3d2c18b1d951e4e2208b788ebb167489346418dea1aea2f8c83b02cd09f613e875c8537110c89542398a921bca0c5c0d3031641448b78315047216842ce85991ed642a48b4901c8473062c8b781bf062a08e47b581db208a27e43b1904b22961e1c85b81b31dae05ac0ba828b0b1608bc12082268473062c11c905101ca45bc5368009063606fc4dd914b225e0f942c58ae320860d8426984b30ac214fc23083b307760c7c3e287c910461e1c2f3816b22aa42d211cc3150ec645bc0df87871f66059a0c5c18b0886462411c42678d1245e4320852108c108e63e0818b81a60c547638ea90be23b040c5859d22d23b3a0c5c18b22de002418a81bf13f230c4716418ba2de0c542c38763216e1e1c3ac90ef08721104822882320963aa483181bf03b6012c58a90d902d6059c0ba81b31c5a062c0c4829b07ca08e41af87a70f4a11a48a1917704cd17c62f885a122de00244dd912f1c5917c676385a11d5245bc18a81bf0bae3b442f88ecf09021d8c83c878703ee059c544829e8be33b1c2d0916f00120c543c985a50be215fc52683bb0fea0d7c56783b28f2716848b789bb1d9238b42eb85a10b163aa40728a6d063600241f2912906b60d7c3328707230602945f08792a3230f941af518f870e1a442e550ef8b0e43ba595c22f1656191a526d16f037e0f4c52689bb07ca38da526c315177227bc83b8a4ca31b1a2435f85d1042a2cba2f1c82f0bc53c660678f18a317110c82c516f9e423afc221916f2313161c82cc00920b1461e83c81f7053d44a65f3818307ca399c0f2835b02961bcc4d08671006e1724894516fa2de3afa129c52304a546162eb83b8a25300241ad83a10ada15942bd840b22520ecc2eb8500a30715b42b2840b230314041d94ea7862a3a9c5dc517f8c1645e278dc0cf1e3545f61dd83b2a2f7175c87051798d121912839c9a707ca41cc642517782a609a28bac10d045e03828b9c441225545c6344866ea1df0c54877516f9e421f0622183150f8145b64d381eca2d70e0c3035169903a091c8b3d037180d45960258e40a2c70f9465351278cea19bc893835ea2c30b5c37a515d8c8e18fc141875c983b175c60e515b8eba19128aac6c722a945660ed8b0aa2af175c30c858ca2ab08bc3235153819e3c42754c0cf1d5131260c78c48a29f033c78b510181a6440235ec3150d7929b65368485229e3d628a8c0d31f05453e5368ae10096447c728514da23e397a8a5c0d31cb145262c0838b0b29451e1b78b34a19f001c3028ad3042e066401f4ecda19e1792536cecd01a629b42428f83223e39628a2c1bf03693b360698a6d062a012c7668f90a2770dbc5ee4b7196e22ca2016c131005a115c21650f383be06e2624d055189139e61f483e10261399e25483e906bd33ae2c0835f199616141f18cea9c73152c04f4a6d9cce448453690f3223e38e2733ce671cf128f62898a3c9ccf29b424284431de529b67338a6ca25b)) (q (ReplayFast.packedGroup 6 0xeac17e80fd0ad2056c181857105f6057c4b48105020609041118061009e0a5c2eb81ab076206940f38ce116461fc20f3c0fd05f60c0c14b85d707620c340f385bb0736168a2ddc5770af60d3c1cf45a3980a300c6088bcb037a2ae21cdc30d0606072418481a302c20e6c65d8baf191e32d45ef81bf238e02a44bb439b861a0c240d1816102be07645d5871f03df298c4bc80191385069617e80fd05f60c0c03082970bae056c0af80cf020600141118843061205841868a7b007616ec0d241ab85fa03f417d830300c20a5c0ad815f019e040c0278223020a25a442185770ad215ec3a281ab0e8e07bc257839b059f0c948c741ef82c215ec2b8815f054e0f420d5c84305fa033c4b4815f02b6041407e81030446018402782fb06060a5c3a281ef074e0eec2eb83ab0ad21bd435d86c70b460b3c18682fb03ce06ac6068c1718060c640df8cae83570c2418681ab175621146588cbb191e2f7c18c8734908b05840ad871f108a07644bc8085145521160b0815b133625ec0418a2c8b4715dc2b484af0b4627848c783310b191d162eb85770ad215c44d58599148a12bc8c78a490af615c422c83d083df01841d382fd01fa0bec18182970bae056c0af80cf0206013c111810512d20c341d5884303ce15dc2b481ef135616642578bff231e21ac3a241ef8bae21142bb85690af615c417d86f503de0f441cf89d30e8121162b4857105f61fc637a8a488e3f06340c88c9e80c30bf407e82fb0606056c06782970bae0edc1dd83b90016057c0818223020a11a44b483ab0ad20c242bd8571061a0fac37a82cf069e0d542c6833507a22924029800d159e01845c88c6b130a21221d5c16102b60c3417d8051013a210c0f442fd82c2056c18682fb1086278c5ff82fd019e0eac16784ff0c3a0bec1818297045a0904638895d062e21121d5c84318cd0bf6067815b02be27dc18682fb1086079c06785770ad20c240b0815d060615c40af83ab140625a425782fd054e003423081c90e3e25f46068b93187a326c0ec81bd1522271c06b8a088e3f0c3418181c90ae215dc230830902c2057417d8cb117be32b46198c8f088606f44fa8a0d00ae261a17ec57710862574273816102ba15c417e819708c21c7c186830903460bec0f3896112fa30f464d818d0fe2076460647f182ba057c53389c301ae281217ec8430fe20bf44b0c97d177d0bf618682fb1086079c0ad815f019e040c120830902c20c0c18682fb12fa30345c981d9015205d444482fd0f211fc64ae84e70e3f1c5465843ab819e056c0af8ba3019e27ac53280cf061a0bec42181e70e3e30145ef83ab075e002a1d5c0cf0ec20eac005471f819e0c3417d884303ce139c00583ab075e1c7c606841f22ce1fc238fc7610e3e2fba3b0c16102b605744b0876114962a3402a8a189497020c0438a4a8e3f1c7c8414c41a39642fa5d1c241020522962bb857b06860e744524a7b82c2057c01e49e380a2278a425c317109529e622c8a4893af0ccc219473b811a1cec0b8474786120584186815f13ad07be2bd830d21f60c240d582fb03de1d146028ba318221d1c0c88a790bd229ea4fec60d0bae33f24fbc469020926162218ba506de31024bec4e712ba1c524b6c5d70e8125a60ad815f199925960ec90cc92c305840ad8969130a258402d896d011625f24b0c16102b605744b2808b12c126160ad815d00b2021402b89f692d325a402b89fc92d305840ae898500b625a25dac1df03e127865da8a35198d276e4ef89db0c9a2782666c25f02052ed651a8ccd06d22ed28e5d0392105286e00e801b12b526de07580ed136d27f60ad815d1436020c4fe4a6586060c340e749d382b6057c1a980cf0209266e0b0815f13a6266c00b8a64a3930c6482e50a7862a429a8e3c1950322323a670c5690af616641f5474582c2056c3a24cab99de16748684bc180962ffa51accab17820d9c670496f852e03f23a2ca350e8a265c045896e8e8b05840ad87448d6f19c435b91c585ae0a5a8e1c2850061470628f8462a37f16442e851778a8e12ca16ac61d01a60b548bb51bda35204728ddc543035146e60d4918f09a2151c25b51b78b3e09748d751b58dba1b8c8d9c4f50a42463a8d8c4b7218d46be0c18207030946b60cc81e3030146ae36e8c55232a1b8239fc6f50e7e15240d451a989ae137421851a789ba44128d2c0070306162411451a3842603328d0c4d10a4204c28cfc2d905a60bdc17a823f0c2208b25a6c461169a118a42bc29310ad4676283919b8f7620142785199883213ba8cbc5890301450e20a9142a32b115c89b4a8384f62a0a8bac3190e313b3676681b4a15f184411549bb877a26ea664ce3104b616240c14a8389ae33223a6c0d30c3a2a0c85782410e9a45d41144ce999d20faa8c9c59f0b4212d28c7c61d231b034c21950efa1be43ba55dc40717c1093612580cf04a2093455d518b8c2e09742cf867899df40f46778b68a3131b9c7b15183a1f21402126c24d0502040a8bcc4b50966134c1ad517785b608b275bc09d1d6e028240fc61d103d45be30b822c9577162455d515584b605fa8a1c217019145060a580a2a26f183c219512f89be1a4a141c60d0c8e18fc26f82830d3144a630784590861449e2c48587076e10cc21a851f21df13444f9434986d20d22871c517084234ca870c51709a2) (q (ReplayFast.packedGroup 6 0x266e7768f071df9263e10281e8931b06f46fa498380a6070c4c1498b842e181a4c1cf5f130306f40df8dda901714b41f7919c85df07e4662426d897615cc0ab846904da035406b8aa715462a74554852b09b61bfc2af880d15561dbc89890ed0fb609d42d3812914ba014c4c1811309120dda136c4bb0ae609b400a82ef15be262c37f80cb019a014c40b85370a6628c40498acc85df005425d857302ae14ac617880b0abe014c3b780cd053a28044c0426d8976055c4c6852b04da157c17780f684db1dbc898829d022a09b454d498d89762a9c13680f69313080c05b498382ae005406689891306262c285852b131a1bf43dd90db024e035454e801912fd26365618019131d262e55f80191315260e4c68ac10802260a4c6c01907fa26324c4cabd003226224c2c5a12086332c2a0813092fb00241af8589086125ee0de816a92f312142c649778a8a152c0d4419d83320674057496f8c2a034c12e822c92d3100c1c6833c92cf151c19e840310910186307845900c125862eb82ea80c30184218417182e22576858834c914b08b4114910f055e02ba030c061216921260308c12908b01848d0484380c243ba3fbc06121a91eae03089f28e8f0184893474580c2438239ac06121791c7e0308ce88e2b0184618466f80c24492016c0610059168e0308e788af7018460e457780c233aa2b8c06120b115a60308a148973018471d44b180c2284223dc061199d0eae0308cf08737018425c435180c22dea195c06119410c4e0308b50861b018423d430b80c20c4a184c06106150c0e03091188263018409840af80c202ba17dc0610b020d7c2a08ccb08622fb48594223878a088c13dc0050769088e1bd83c516ea0cf20b0c06100a20d6487083b881eb1e9471e80f5234d057e12f916e82bb01ac107415b84f6048207ec59f21a103ae2cc90d280e716041a8833c80c301cc0ae8161032e2f540248061066e31c204bc00f20f901862b480610aee088c07e84b302be01cc0b082a706120c3418181a306120bec030826500e615a418686f503d233ec4f3832b02b603ac2f5809682b70bec2b486f50756056c4da85eb15d9056e17d85690dea056c1cd8a330bd628fa1cdc57706121a641d5815f01d20e6c4ed89c50b5233fa195c3ab02b6057c25889dd1371025e1d5815b02be0cac04b40eb8756056c0af89b501da03ac4e044b18756056c0af89b901da03ac4de432b8756056c0af89b6860715a40308577044603f4259815f00e60584153830d05f61684582916d1dfd03f60af807302c20a9c111806106060c3417d832b0962161c14b80fd19de269c1d681ed0d823bfa258c32b0c3a01cc030830906060bec258823f0b2633f414b8caa896312c4195c61d00e6057c0b082a70446018418483030ae20c3417d84ff231e06a422c823f103e09943d585d70aea33f477f832b0dc62b8c5f986ba8aeb166457942238aea168c06985690af613fc2eb8b8f231e128c11183b10f2a0faa111c0730662088c84e45a38aea185c039816102ba057c63b8319032e175c5ea89f118f61d1c2d18c71054e2eac38c8c6318fe1e140e28a688b4701cc0ae8161032e1d1c1d5847f135a0f4c1ec874517fd15d618182fb0e3e0c0c17d896f01a6185c18182fb0aea097460c457585f615a42ba86f312ba0c0c14b903d0482319c2d18c71062e1cd22d1cb690c2e01cc03082fb1956167425183ad161219bc1ab837f0c6912c618182fb096115d618182fb12de01cc2c9856906120c0c2b882fb0a0208fc2584347800e275a0f3c007084a0d02046c437214901ce0f38715011a31ac67a8315077615ec2b883d1009e168c0398007213e10dc6168bab214e110c8a38c8318ee31ec2c7860f226e16642ba41e78e2a02346358cf5062a0eec03085770ad215ec2b883d100a6013c2d18073000e079c51a8347114a427c5d28437088611245df87f7178d0d1e0038c6b062a02341dd80610aee15a461c8bbb192e0d1c84f84370886336c3fbc60f226e10c41d4899f096d1c5638a874780922f5238ac04519ea014c2d1807312ce269c5e0434798d602341dd83ab021a22941a38ce68837013c1e84097946e039c4ea408d98d61c543a38097011a159c21b912d18fd023638a8747008e0c541848303061a0bec5c880030fee023461684430835023618a804707561c3439c8469090211fc6438c710b3a0d741af836107a6077c5888b3500b2023238ac747012e0eac1848303061a0bec5ff8051134e1e54024887318e2139c38a8b908fe306f46144761830e337a38fc2970e3d1d1602889a8812f025c63541c9837a2d9466f40978e8a1d1c3f881d510861d1c02983150e8a15a4181830d05f6025c0e486f3039e305c0e183bd158e17bc56541c9809241d43b0409783aa210c3a385690af60bec37983eb03be076c6128c0517ce097461086e700a605840ae8303061a07246018097037a2b2a421c7470e8a05840ad80511dba1fc6024831520991d1e4df8bd48e8b31ac14580fd12ba2b8239ac7190f22301a38fc0fd0ad215c4280471588fe1c52385c28b045e42ba2ddc0a91111168e00689ca89630a5c5b443ab80c231321cdc9df01d22cfa17ec6130ce9088e30980610aee15a42b884b1084219a453c41e780a615dc2bd80110e1506ae2218c90834b10dc5844105831a05a2030c0cf1086) (ReplayFast.packedGroup 6 0x44e1388035026214a415f82bb0602118487e83250ab2187c3198a9f21f62aac55486fd0b52133c1fc89f51a1101ee01a813105760afc24889c900a601ec00a80370176298413882bf05760a641608a0b090e2a8c17a81290eca1da489c880303e61064517854b028e2a9407284c30225106629482bf056a0aec54d82c7027a03a45048aa480f700d415d82bf09220b0415a82ff05320c04065807b009a01fc0988a0b00164204032839d07d22a7c24e877908c21dcc86d854c80f700d4098804d00fe014c29482bb057e27241608a0b056a2a6c14c800700f618c45518983099204ac3b2876922721fec3bc8aa507d20c6c227844d0c3e106436d8aa70d5e15145578a2f059204fa1f4c3e907391de62948a9b0a9628bc343c2c7027d18c6412886b064a0fa61f487f889230bfc2708490806b0b0415f82bb14160ad417f829906020bd42b0856b0a4a1b5c290851b153e15343b4876b03e61c9401a849114162a8c4e48631019a032c026807b00220e741f283b28c63005401b863114c100d65058a9f006a2a6c553807912fe015c6dd86a50d0b1bcc55740359306048401c8015006a29844bf805707f607fc05c454d8252049c02b898312fe124601a812081b7046415f82bb008e047c55082b515360b1c1608a0b02aa0a643b9877921b621fc09481270a9a124454e862f026214942908a9f1546015c06d897e8c5f136427089828923046415f82bb0582282c39080470dfa055418084cb05cf157c1fe887482330afc15d8047023e2a841608a0b0a26142c54f83a3154d011e15f82bb0582282c17a8565008e144c2858a9f154e10342018aa9154217a455780ab8d5e1bca023c3ed057e0ad415d82c114161bf40aa82ff0d8e0b9c02391390f72132c26084cf153a2a944e4840b0062046454f404787da15b454d82c70dfa055409f804721b61eec26584c1153a2a941858413154202144bf404795360b1c09f813d07da0b9c21b86fd11be0a640948127008e03b438c89c9109a1f34267810f13ea02ac430897f082a104c5548a9d0b4e18bc34342e78dfa055414c8aa3098e1eec2af90db0e42049c0768982823f0afc15a82bb15360b1c1608a0b0dfa055414c830109222a9434282e70eca436c89c8803027e01fc042897f019600545048aa3098e047c3dd89c907e200d454e4a09857e0ad415d8a9b0e8a211455385490eeb2abc35284f08d0b0aec15f8491154a0b04505850f141a134455142e785760afc2488aa5056a2a6c16382c114161bf40aa82ff0532049c3428aa31306131c01880ed01ca036c173897e8d0b0aec15f8491154a21142a48a0889230afc15a82bb15360b1c1608a0b0dfa055417f829906021304508877322721c8486d84910252334c3dc8053153a0fd41f983ef12fe2aa454f80cd0d0a1494394449186020bfc15d82bf0582282c15a8a9b058e28443ba880109820bd4287850b15462a9c506856309ba13644e48a9d01d20d14248864b0c9a2abc35786f0941b0afc15d82c11416142c5538503141a04c2508c4c10dfa055409f813d00fe021407280e912fe27240658033002a00d45308a9d0b5a0fc41a283770c92203c2878b891545283615f82bb0a86282655782bf05760c044e6454d8a5215342a08547155e2a9c55286a50c9a1baa4e6c5e910eb181c55447b38c661a5a08cc0e5057e0ad415d8a9b058e04f43b990db0e4244e42b983ed0ada0b0450581550532144c094805712fe1054209840915522a7455086ff19a61ee455284cb099a2aac4e486331402129c23140db85321dcc86d812900a61dd43ed872122720afc15d80db086e260c17f83010232048401a8a9d098a1ecc2af86ff155210548a189cd0a4a21d41e847b3857e0aec18083ed07ee0ff454f8aa90d0b14945c5807d07a104662b984e309c2135c0668aab153a2a9401986fd14c2334c1398aa10f66311c0fa8a8a81db2a6c163815305fe0a64180813d027e039403f811d023217040188573097613845558aa5153a1bf40768a99141225fc01980c914c2014c13985ad02521da43b6876f21da0bcc669868503ea2a84325864d15162fcc5574a098dfa01fc54d82c702a60a6404183ff15161eec86d812901561ef41398a5914c128161fb87bb21b604a40298057019225fa4e6c98301b62a7c3b9913921b604a402980cd006a32dc54e83f7063a131463687b89307260c4e480d71545260e06d80d513990ba64c0898285cf054c1fa80850a760b9a172c58321ad0aa629b82a881030ba417280809407147c2058130904b147c4358325081604c424e8d3282bb103c0ae42bd801a013441282bd00e9280627182890d2d27de32986ea93eb055c26787268cbf197c2a486f4931310044c449f393c63eec0e18de493c706fc0de8e0890eb131421b8361002a0c6c0078373067e121483e46cd8a121b3443a84ec93c3185424f843493bf077c73a49dd855e0b4c05749db8b36096c2c78611065616324ebc4510261275635181b693a742643a28a4e939706545b88a7085570c5c1558b7e938f091c24480f0938b10248d149c389be27062028130937f1a4c1cf89bd89520d7a4dcced303223b6a4dbc18f1a7d26d6218853f086526b60de8c989307260c6e749ab94d63eb47e184491db126a60248afa934f13dc1db499b934e266c7838b56934f3fac7fc84451dd9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c2a9850305320c0417a8119145e151409884d909ba272443a8a9d154a193454d82c90b4e25cc10181f912fe2a2c04881ec81270afc15d82c1141600d42858aa705ea150c0554035857e0aec17a80ad01262abc05882bf0576024c5578035153a02dc55483fd015a0b0450582b505320c0417a856b016613542718aa5139209b435786f10d161b6a059c2bf0576036c55184bb01262abc01a8a9d016e2aa41fe80ad01660b04505815505ea2aac2d381130abe1ee43b7880302222a9437982bf05761a743579199154d044616082bf0576282c15a8a9b05320bd426b89c913060a7408886af154d044e15f82bb01262abc05682f50de61bd43578aa70a5614c45528a2f0936052a088c6f10c96044a07bc0ab154d036e15f82bb01262abc05682f50156036a049c2bf057602dc55480ad006a2a7404981310222136c55585a701ed0446056809302620afc15d8035153a02dc55483fd01660b045058299023e2aac2d38110823f12ec0aa84d509c62a944c18535022b157c3b78126812702b405982bf057600d454e82c114160ad454d829906021494290851b153e2a8c55384c50125044615f82bb006a2a7426580ad01660b0450582b515360a6418081110262149428d8a9f01262a9a088c2bf057603dc15a8a9b059200d454e84cb016e2aa41fe80ad01660b04505815505320c042b580f9154a135c4e48983022214f451787071532193c089c97510b2436c093411184ea055440687cd102e07cc1018053022a25fc00a80cc81f314d4326872710fe2184375867f0d3a187c36d40f7857e0aec01a8a9d016e2aa41fe80ad0a4221140988aa509ba14d43268cf91391036e15f82bb006a2a7405b8aa907fa02b41608a0b056a0a641808845154a137413689c8806303ec018409387ee0554352880b0a5e2814550855f00fe1dbc3908687025228bc02b809312fd02de180860681670aec15f830105ea1bfc37c86fd15522abc55580b3016e036c2da868d0de21aac356858c81b70c0487d40b78b7a43ea059c2f5016304c436b86f2815b0aec15f82b515360b045058529006a2a740aa8299060202b44bf80b1145e0b1c0598881016e0b9c15d82bf0ac6158454e83010dfe1be437e8aa9155e2aac181854921f62a8455285b5068a0d5c63940b78ac614a415f82b505762a6c17f84c5099612fc5518aab154a1ecc29f85490c962a9c55786a50dd502ce14c83010ede1c84094868700a601fc06440b182aa15142a8854f0a962a9c5578aa1154a1a9437c82c90f5e334a056c2bb057e0ad454d82c1141614a401a8a9d02aa0bfc1ff80ad0162272426680b3145e15142a88aa7155e1a9437c919a8167158c2948561058e02cc0428aa10606151c5578aa50df203a466840b3827e1ddc89c87250f720bc405b40b185820afc15d8a0b056a2a6c01a8a9d05fe02b41ff852902aa0c040598a2f01da02c43bb80db0e4a2aac4c480b7155207fc67b8a608167158c29485450aa2152c07c8aa7155e2a9454c86a50df20b2425f886713ed02c61ff85630a5215840aa808501da2a8489c83030a8e2abc55286f9097e1ee2056c56300f7005400c8121139100d616082bf0576282c15a82ff053200d403d897f016202cc093812900a6015c54f80ad002a04843948982815b0a6415d82bf056a2a6c1608a0b02aa00d403d897f016204c40598129015a14a41808111155e154451782c7027e1ddc39280f682230a6415d82bf056a2a6c1608a0b02aa00d403d897f016204c4059812900ae2a7c05685290df204442a2854106a228bc5508aa5016a047c1fa877722722aac3dc8725097a130c4c48aa313922aa431985c30af9044614c82bb057e0ad454d82c11416055401a807b12fe02c409880b3025202b42948aa70d4a13c415f82bb060220240e380f7931221d2056c1310a5202b407b8a2f0a8a15445538aaf05921a944c840f7826214a4163808515420c2c1818541154a2abc55386f90d4a13c440488030fbe1c843dc887f027a11d437540b3953604c4294876510ee44e440180b301ee28bc1638085027a2a8418583030a822a945578aa70d4a1bac24084ee81ef14a42a285510eea2a9a059c765100644e443b876f1536282c29481550ef22a943438a2f0a8a15442a78aa7155e2a8437c82c90d4a1bac1fa84ef08da157a058c2bb057e01ec4bf80350582282c14c830105ea158c25d84df09a613843178aab154a272413a80b300fe02c4391811500a6015c3af8a9f0e4a262455490fb07220f42059c1270ed207cc08881fd01ca053c51740b185760afc27089c909be2aac13a86fd09a62a941608a0b0c5e12ec0aa82b515360a64180807f01ee02c405981270ed21db486d81f305e61eec0fe82c50a6628bc545809b154103de27089c9002e2984317812b0ed61c940178aa90197171c304407b85820afc15d8a0b02aa0ad454d8299060212444e4807b0976137c269862f15562a9437e827501ee005406680cb00a604ac3b4876d0ede07cc0fe8a2f0122024c5458aa1058a0bbc29982f31552157c0fa83ef14c22a7c2e38b8a81ef09d407b407b85760afc24889c9006a0b0450582b505320c04098807b0d06033403f8015006e298413881470226260a0a3ca0b01ee049c2618765154a44e43bc4113857e0aec180807b019a00dc53084911392044c15d82b516d1) (ReplayFast.packedGroup 6 0x2dca0f9c5a10305031610980c4835f02a42d74147813a2714052414182820d945c14141950e3e1209fc1c5109d04f62348b9b064104ae3e9913513da0c3c18f41278d9218aa092c58505f610d208fc4ff0865047621884f3061504660d48843231d045612d8be68227175c4d34111850a068a080c2950d8a0b7411640fb8a2a0ab409440f9859a14ec0a040f78ae6135481f83ea81db0bd418081ec81b7440c10282f503d9032e4b5838116e902e610480c8816f0dfc3608b051da2151c1ee80b388f604c41e48338815b164c3078b5881271154049834116b200142c583b6812711542c185850aa901ee19d8339000e16142194071885a10bc2c28b42808f0ec41d98583000a0d0201ac591211e279c1438af9160900ce10a80ca80630afc15d82c105fe0bd45058155006a0fb42b980311546143c023807112fe10542098409081e2aa454e8aa1153e1bfc18e807b130604740908093002a00cc4078a610c9216ac1bc407b857e0aec01a807112fe00c4551841515521bfc17a82990582282c023850f07da055408a82bf057600d4038897f08122a842b282f5016501c6018803505760afc1608a0b056a2a6c17f829905ea01ec056855700e22a74205840508222a7c5508aa900ae14e4299852d04062abc5528aa70d5e197c3828aab153209ac161812480e30bd414c82ff05820aec15f82b5006a00c403d80ad14162a8c28783ed00e2049c3b4876b21da1f9405b8aa901722a842018a9f00ae0c741df40b9806a159415d82bf05ea14e4299852d0a762abc5528aa7145e1abc32f81010de22aac54c864b04d6297205bc29905820afc15d8a0b00622a8c28782b5006a01ec17a81270ed21fec17f80ad008e101c2068aa1153e14e4296831d155e2a9c22786af0c3e4322038c2f505320bfc16082bb057e0ad401a803100f602b42b28a0b00fe01c455080b38a7214b407b8aae80e3100c2038a9f1552015c54b807081630d141ed40ad9416011c551850f0ae602b409089c901621bfc5d38aa90032104454e40b187da055408a40ad94162a8c28783ed02aa02b455486ff022902b60538aa3141610442068a9d196e2a7c03c831d00ae36c203dc0a705ea0a6417f8a0b008e2a8c287857307da05544c1811d024201ec5548411080e103454e8cb715422a7c03c831d0126015c5f28c3480f7260c17f85730242005408e80e505ea0a640238aa30a1e0fb40aa86ff00f6015c54f840b08062a7455080930f72203c89c87ff0c9203b451780fb154a0d141b984430919024e299853b154a03ec517407b84062a8c28783ed035d011e55184c5098e12f454e8aab154a1014208865f154202cc5544031806a15cc15f82bb05fe00c45548411081a2a7402384cb099a2aac4e486330f6611942be404785820afc15d8a0b006a00c4554840d153e144c20a897f00ae0fb414c87c50fce011c18d83be808f0a6415d82bf0582282c01a83ed00622aa420a897f081a2a7c02b85130ae6104454e87c5080e2a842b68155221211843198aab0dfa157c669852d154a10845534031806a15cc1f682c1057e0aec505815505fe1bfc0498aa70a1600c4207840b080625fc54e8aa10a5a011c55284bf068a20343ed807b06e60ddc18d85a7221218cc5554047857e0aec0498aa7006a00c42018aa10a5a102c54e82c11416142c37f85730aca0fb42b6815505ea011c55584cb0f72200c2f48aaf0de61a7436a80ac808f0afc15d80350062100c55082f50cbe02ca018c2bf05760b045058093154e142c01a83ed05320bd454f80310a5614b42988aa5154228bc204840512fe2a7402b820302522adc3b5807f0e4a1b4405c8019139100c615f82bb153e0b045058093154e142c37f803507da055414c80b11556011c517803112fe015c05b812921e22a92018c2f505760afc1608a0b006a159437f8093154e00c455781550826102454e8aa10996202c34e86f2816f1bfc0aa805702522adc86d807f0f7632cc26789c881630afc15d8031155e024c01a857305fe0bd431987b30cbe1a6c32e85730ada118c23384350b220e34003833c80630afc15a82bb15360b045058093154e142c01a85730ada0bfc16486a50a5e00c455586330f66192c375887b100a02b6277841708c500c629782bf056a0aec54d86a505920b04505850b0dfe00d41f6815505fe011c51780ad10fe1c9c4fa84c1139200c455240ad8dd6193432785e90bd62a9454c8aa11516026c0804093806a15cc2b682c1057e0aec5058093155602c436a86af155e02dc54f8513015a2a942108462816f100c2f48aa081630afc15d80350162100c550856505ea1bcc059c5e9155d02c615f82bb012600d42b2856d0582282c54f85130162108428040b1857e0aec55580350aca0bd45528685015b130437f803507da15b416082bf0576282c0aa82b515360b2407c85a70bd22a742028aa081271bfc01a856d0c66024c36d40ab82ee173a049c2ff006a15cc3d9864b0c661a6c1f6856d05820afc15d8a0b02aa0ad454d869d0d5e1acc3588f11155e27c42df82c908be2a7420b8421154a12fc29a86eb10fa21fc40087270916144c1a28a9f08062a8201ac2bb057e0b045058301006a140c287850b15462a9c0498aaf01562aac26d81310a82273455040ab857e0ad415d8093155e0b0450580350a162a9c2878aa30e8a)) (q (ReplayFast.packedGroup 6 0x2c92071c3cb01c520061be91228fff2b4c62f835a8f1b0acc2c98485229a3e22245c7ff0915194e12080f0856729b415986528cf329b47ce465381a63dda159ca6d102e201432981df0cf20acc18c89ef1ef519e641288108ca729b47b38817100a0784329881114da3b5c7ce8f7d0b1e2004412878c8ca7201c4048445102e20140f08811063229b42c28581208a21743b187e308d242dc1af908307a609042fb86e50ca619e47bf482587a61fea1c5c44507151076679841c902f447c408ca6d090a3dd2402ca6d1ca913260df85be87170c642c08bb910ba2044234835d06be0d841e984c916510ace53687d1100a20042c7880914da12142c080d31eea3ddc7be838b088a3574895810d1efe3ecc159480b82ee42e2404ca6d1d85201e5368f66900b29b47ab480194da3de23fdc58106b6160c2c0800906be0ee41a883b48ff300241af8e390c111f9e2e88c6f0b951d463a885ca83df07bc50d8997002e27423efc1df03b639c23e6c4f3026119d633d85d284db1a24136867505ba294a3e2c4c10459026604c8b988f7b36940de8e688f77081c0bb81a28f7303c4865817487d31dac19283e88f67145c64e89848f5f1a242c785970aba1744208839c8f3716840078b3d07021e6c14e835a8f372e7458b4793832a05a21f4c56507d11de602489ac84cf163c133477780962c4207ac04f01e916fe02585be88bf0c5c22f40f789be03da058c533016105861f281608eeb163c84240b78b2202da080c61b02011556205855484db182c13640ad88b202b208fc619023d1dbe00890a88edb163c78a4553856a154a3b5c4d91405057e067815e8aa3166c5c042e38aa20b8a176c59d1ccd020604082ec8ed31a24305858f0c7e0aec8bf47678cea15243384765882600dc763408b91ce2304042808b110e02e446e475f862a26ea320c61b0202190235fd07d001600f40278bf48d73001c20cc5990831118619e859708c21afc34485650e1e46fa231c0070012029404f84630d722f2239fc4d502611cb60248db68e53012c0248d988e4f104c06344638012118c5e64725881e2f22391c10d0e5e1d4c5ee8a8901e11c760e28b148df306b40d3827917cd19fe33f81bd037e36a2064c0c900791bc6269841302611bae0ed8e728737125c09840c98262135c06480c704260e6a0f4c30103d11b5e0c68243837a090a36ac1bf1bcd1b466c385fb1b091ae6207833c8d6b0d7c1f181308b7b15248b044e389c616f44dc46b38a3214fc09846b1900e257c4ac808b12b50f0e18c83c28d5f15ec6be818f1ae11ab62a084f707ba04c2355c31707b22ed234dc59d09460d5a31acb2d1ded14d6069825f02be129c35c853489e3392c12e859f09e114d640f861d03522c2429a86790b2e18d2345c23b047a02ba343c5d709fe0ec2342c9051126103c05c467f9b3e070c73546738d5a279232fc00700120edc2c183408cbb128c1f1859d13860d72318d1350fea1e4a317c28117110c8612083208b67081c16c8a40854712240868369143e2a52122c5a10301090e622903903f107ee0259144805f12241238b18804706441b4847f1c5601a43e5824504861cb483b8811004629a40b485b303f600bc151871c86930c5c1a4441986fe1062315c8730bae3a8a304c09f163a02822e3c009000a01862c980608b7f077c589883f21e916f60c681951dc916be75885af1d7516d62da8eb91e5e110c7a145b58b6a3acc2248f288b6b11142208eae8b5f11f4759457d8a020ec22bdcd6d1f5e06447d1455f862e0c547d5455b8ece2a52271cd45136e34f2144c4e305121a6211ac2350f79155e29286e08aab00ac42045538d6a31522a7c41513151536068861d04b613c411445438bae0ec229dc3c5026114e6897869308a20cfa0d5c365035503d62eb821f2152426420280f48a6b40f435c86728a5f00142a085450149145634485830b0e1afc2e882150345144e18c8bb88a1f07844f7450b903e13c6260903c89df13e42b285610352151c5f144e188b244da111c3dd044513264d789ee898719d433882d7047113068d7818519522772243c2af0b42443c8d78486892b01442b44491893a123622a813080ef0f241e283e306261674891813080eb01d43cd8076890f32a405744758e7e1aea236c5830b161912233c5810b121912232c59d1379118e2028413013d118619f86bf081a11ea22fc57f07b22cca09ec365027a2ac2226c3df076910662c8835d06b625a42c8829c87f30d748bb835a868f164c22c860f06720d1c19f43efa1320f2c02783bf8b060ed21bcc22f21b90d8e06789da868b12140054321845e2ff218ec59f04c246bc057430f86ca0f641b1430386ca2dfa02fc1a100bd0bee1af8b1713a50bce2a282f30a02014404d851907690bce2a28bd885e3014457242ef800a0cfc19d8581074e0d6a173c59d09460b3621a843106be332c2a08517193a04c2164c04f0af50b1e37685430a9210ba161c4df0d2d0b062cc85d122d6173214ec54710910a562c8800f1d5201f44b58ca709a2147c2a3896902610a16027856884e30e54020426d8b2e45c2135c4ab07c60d6207ac5d708f60c9427e83b680bf166c0c08395001e01f42ac80f5007e103c005808f00be02e210ec1e302fd07fe02590f283fb1854219843109e6125409841f983b630a20fac219043a) (ReplayFast.packedGroup 6 0x2bc463a412781a6125208ec0e30b0a160c09380fb023a10ca093c0e30b0a2eb207dd0df09b204c2015c30f0432160401581810332061c3ac825505f6154412e80e30b0615f42c9800f001608ac11782bb024e03ec0fa8dee81f71d6412a858100560bec14c8ddb039a038c2a88181030e066410c830f0afa003c005822b05720aec2c9822f024e06fc0b28781209606dc0da82c50efa23cc45882910f5a03ea093c75904ba376c0e685810302061c3dd81271772425c0df88f30d923772093cddb20ee204c0b28ded024e37aa0b2c1bf02c908ae3ac825d0496164c34a8ddb0482038c2c2822b10ae0a2c15a88610b2a37b46f78deb0cfa1b244a986568b2b376c2c08181030e023a2becddb01c6378c2ca81bf0d1642bc1458712861f086407180450016003c6e942198b0200ac0c08199030e1d6412a85511bb61d84071831b0b2a1a2c857828b1b9e023c022804b001636740148eb6811f06fc389402b8eb2092c3b0808f1ba61d643b080e3005609742c08219235a095412982410b060c546f082eb1b7a377c6ea8489230d023e0bb80e3011d08663ac824b01c605dc3b08219011f003c047800a8433038c2c2802b04560a2c0ea82191bc6367c18a89a28433376c0df8dd303aa038c2c2802b04560a2c42d81b2805707543ac825501c608bc435800b001e00ac8a4868b03c615f46f191211b3d00ae071886b0016003c2c1875904aa086411781d51bb609742c2802b0b1e1a2c31c81e316e621842be8de31b3e0c3c6f2457d9bb606fc0b58781209607ec6ce402b81c621ac005800f0b2a16943ac824b047e0aec2c1821904ba09043b0858501da2dcc015857d06c2219c70e8315109915f60bb857d008644142e08573101515f6071800b001e160c62380c310162dac2b5856307a215f2426ce151b96389c240884c8057038c3ac817704ba092c3b08585237a00ac02180c310162be45b5887789b62c22015c0e30016003c3ac825d0ec216141cc802b218e12dc4bb88758a8e027a435c75902ee092c3b0808f811e1a0a433c8671b82370c6e6903b1b89219e4338e011c1a312c70b48678ab638148b98df690c31eec710408f800a441469b8573011e02e242ccc9302d121368c38e28909342dc0b48173045e090440f484185a2099417f8296907f08ac1168cef04ee0bd411f482589f213cc4eb8b0890231e4c3c5c78b151d069623481a4824b038c09248078d16094a341c005008200ec04782090d0509b62cb826c9003034c8da82bb10ad1fee85f8aeb210508760cc821c8f771d6412e8e1f04821d846e387bb1c0e122418b91868f771fec6d387bb20a51fee2c1858105d51fbe3828c3f06bd1eee18a87bb1bf507fe1ec8a1d03fd1f1623f80f28c6318c42bf47bb83be37a470d81bf063638740fd879720ee446c6db412589460492314c6fb0dfa18a23c6c1d504891d8612d8758879f00441e7833a8eb3038c2c285810c5f1f14114448589ba18bc5c4910505ee0bfc242470989ae1aca2dcc40f0d6513960358b7c82430a0409044c984f21eea242c81b052d119620780c6885317ec2d283bb078a309c301883511de1c621c5c2f910210bee0ce818084e3160412e8270856735bc73485fb1bce031c054889520c509c68d780e30b0a2294654822884a7215c40d824b015d086e071800700120f2c84c876f0436019c4b58073193a0dec1f283e304a604c210dc0e30756161c1d682fa826f038c00490990ede087c86f84d902170f9c098402f9e4200bc2c38137000e00247ac8f5d1eae165c2cd8f631eaa11f47a38759216e3afc5e18247138e2e843d3810b030e09c46ac402f826e02247ae8f5b0112165c7b1859b222a3d647aa802f0f224562017c089222a165c7b1859b1eaa00bc72884890b0e001c00487d30eae05ec54a8a6f138e0f4c1b08d5902160ee4020803d0852109427984f90b72030c2728130826f04dc7af818b1ead04de35c8f5c82472004071800700120d6c2328313026243e41d940e381c63afc07182b30b263d840698f5b063216447ae81370246447c3fd8e5107a6086c2878f5484370e2c091413781c612147ac41239ebe038e1598593090a1324091804b01a6086c779901120060c64222813722ea1c243c2874b01c5086e26482b30b2612147c481bf01a6048c02584c9090a086c77783191621086e0df80d30246012c2648485046e47247c141238246086a09bc4c9090a278c09b421b89920acc2c884851f09048e3c684c90566164c242858101a6048c4f181cd0f061d8418c90051dde3f4411b8a130436237a3b0d045090a132415981230f06278c3c6859320961d847178f888ec3132424289e30b023b8c6d981b51772075483b876103011e362648485031e048c4f181670f02412c84687838092375233cd12b1f15132633c82b30b221e0c764911f0ff6132471647838cf206fc3c183190fde1ddc3c647ef8cf206fc3c183191c5d1e0e33c80d3056616447c781bf223e1fec403914a8cf33b2c06982b30b021e0c33c8f910fde35923c1c0d30566164433c8f99229e1e0c7c847ef8fde2cf240bc3cb06751fbe23487ee9023084c75b46239022188c56a862715d1188e312862315ad20465568aab0c422a8a404c781209605e2403c3d30b7d13261e984c88fdf111411b8b25100a1fbc0c3874b1e461ea2402cc37144e))) (q (q (ReplayFast.packedGroup 6 0xc5473e8bdb03be2404484862112150b8e09f85d709ee05e435d83190d86213418a811307620d3c1778f7682f304fc2b582c90bae1ed427b8319062a149c292852102260ec42b383d3069e0bbc7f58e7d1bf2070c0ef81790f321ce433681cd00a904fe09f82190c320b8c27a85d723661aea171c2190c3204fc0598a4909fe0862115c38f026104fe09f82188383001c071833e827f04fc2a481c1000e038c0688423096e134c19f822b22ad070630c813f0a9202cc2eb8569023e0a1400284d105c6070429d84550d0e270419e42e38b020c5418b81cd13e63dd47c58af30d263e14478867d1f1104fe309866b0cd245ec0718c79027d0706059831506320c5c7ee811f092a3054884851f07d61a1a09fc6690cd60c5c7ac917b01c6184c18c83170382400c09f828b04590706000831709fe0a144f9816b0f0229f42ea41b980621b8a09fc001037e330a07ac1db0b8102ce2eb81b90c1a0c5418b80b301c6164c07a84ff023e18dc361884d1ee903d618c8315105602ce2eb81b90a92183418c83170b1a19a424282e301ea02cc702813f095d02ce17180f50bae18342c681b90a92088c1a981c101650b8e0dc85d70c1a16343348549062a0c6418b8feb1fba21ac4fe83550dea0b8c7f482f905c217ec30287f30fbe241a242c5d7062a0c5c27f84651eea13fc2eb8465037218342c6822b08a6210c0288c5b090a0c542528f0e890b06e42eb860d0b1a19a42a4831501ca12dc4fe81eb19121bd43ef82f711f2230c5c480e7114108ae27f85d7062a0c5c08f8009090a0ee20dcc1b90456034c142422b8372183418a83170bae13fc35d846504561a1c2b385ff090b0d547ba422b8372175c27f84650c1a1aec36986c50c3e0c5418b83d10816103c2068cc10012014408f86370c7618cc7ba8cfd094a1f7c0f584851112241c45088f711f6242400c822a88cb171c0568735068d03d600880f484cb17bc48341b98372086618b83191f0504fe18a831706323f742c9900309a6135426883390c7e119c1dd86c7045e04fc7db41b98372125c24c84d509a615cc18a83190bae21ac30181c117a23fac7f78fe90bf62544492894d0c9e16b448b88d704f20864571893504ca17bc16c8906843309e418a83190bae21ac7f48feb0bf60f9473e821903be241a0e0c315063207041aa896d1eed07062eb886b0932135c26884d509a6158c2b9860d0c3e2b8c3dd859316360bbc31f833914fe46140e082758c1203345e482f9172907060e683bb034e000418c81eb220e11940d781c10f7a10a474841c1862a077c35888b3121207bc48082750eb506e643385610aca151c0dc85d7059216520dcc8670956151c29f85290aca158430f869d063221f4145887f0776175c164896d05e21eac4358353000a002417784850d7e06bc18c81b91f2106be80c8e8f1c22362c0ef81ae8373000418c85a50bf6180c4a88935128e17bc0dc8ecd0f2e070441786cd0bc121fe2a3853f0a8521f6433853f1a09219e433853b10f70c5418c8f7690d71664591453b879214ea433c60d0bae219c1d886bb07ba1b4c09848678bae0c5418c84f70262088c7bb4861862a0c5c1fb837090bf0c547be485b8b4a19f4349895490af0434441405590ae015402b88e490af22dc02c88b0909b128c2de480b8a7e151c1d8444d80a211323eec093026109ee19c8341080a09ea342c31506320edc1788e7d03be1a123e6c50523351eee18a831909263dda3dacc850a320bc2357c56d07ca014425284ab06a6102c4b0918084d70f9413583c50d5e0d623d9c85d15e20aaa357c499026115ee2d084310f6610d204ec599199602741ae42c58d5e15ec16281951f951eb68668bb903621ed23c7c51907a11df6220875e8eb30ef438e4737845a0abc114471d90be0c7a34ac4f90f99195e46088cb0bbe23122e0c2470b822c2a31cc247174217063c7865a8b2b04c41e8853f076115f60258e54861f012c72c42db80963942162c18d0af50a660e181bf1bc505960df8af502c902761c3813080bb402414c901f013a3fc414a805c813b0c5404e8fdb037a26a214cc09d1fb606f4104c04916921e04825908c80bb364c02e9024813b06f4029809d030e337c40482091d2d0276029809d04130b141878ff0813b16840c081d503060b640f69025041201746c986671fe20c543bc405d837a012402e879f0f2e41dc4178a7102ce407c0c3809d053217947f885f913ce15f204ec05d0f2e41dc38e8fdb14e2407c3cc8739077a3fc404e8e970152077c33683d307b240241bf8ae2813b0ef47f8805d0f2e41dc38e8fdb0f3e01242ca405d837a012402e83bd0c723fc418b9009013a0b148468fda813b05e474b405d809206f40da81d500ba1e1416d405d809206f40da81d500a6073439b805d14e6029c74b809d05b706f42e0409d8f02208c2f2907700a201240da81d5184e42342f5901f1fb6166c0c280a1013a0b6c60788f5177118e6024905f037a01240da81d50b8329c438e8167203e3f6c0c3859b03011656162857da0aa4022187c3150b4238643b182fb837a01243c387a113610b161f28ae30d8240941b08381203e272c6c942bd819e096c19542b981760af214cc79f0f2e1cdc89a907700ba0c7c00d816685231a5c50084d5020d09be19f91c1067908ae13787dc8433081c81941999c56) (ReplayFast.packedGroup 6 0x418c81c9011e15d40c3808f095a0b9427382190276059418a8001063206dc3ce817d0d4e419c25b87490e8a167458b44b7843204ec0b283191636073478f8d6f23863b64086889e895b0c6410c818700020f940e681c9011e379c73481c303be238446e82d318c9072670981c91f810b9618c821902ca0b941d983b1019601442c3835b0d820d847c88187000212b40e181b70f321cbc40c8b2906323a3c60f8d8a895b0c646eb42e5863208640b2818701660f241e2839b0e1e2de425682e5096e146c04785758386379a28dce13037a3f0225bc8ef11ea17a447344ad923a246c2f4892085cb0834438413b862e0c647c182e50276059424c84ab07ca14ec36080cb034d0b9609d805102ca086424c84ad09560f942d082a50a761b0458b83b30b06162c09887450a364574645413b82760c5c18c8fb702760c5c18c82e51c0a3a14801818713b2071440442e582ca00441e5804f027602cc4f580e30ede1d9417280750a8e0eca172c76f00220f2c0279183076610141f5413b8166059424c84ad095614ec0cd813b16f2031617280c50632066c2ba86e70c9d031618c819b1d2a121431c8e17096e03146c844b7896e24b2327c319203e17ec49686391c32193c25bc00f0702032c65b8d0d169a148c25b88948c9f0c6470c8e971b26031606280a9112915d681186e720490b9618c819b126225441728e91203215d42c9896b1b1a18e40628e130152226a31cc21b0c3f00444f545758632408c42d9020827712b42cc813b016e2bf2172c5dd0bb223d44ab820d057e1b744fd86e082cb02cc18a831902ca15c42dc861f0c723ca42568b791fde1b9c1728e7d03be24342d981eb0b4215d47d642e582ca15c418c85b90c720c5479484ad1fde1b9c0598b790956126430f805107ca0b94357835b0b0e2892172c3e500a20c6418a870f026225443da85fb0b0e3fa41ad85c905ca24c41d985d90a36255a172c315063214943b582e512ae1b247f6463982ca15c430f85b901660c54249849d094612945bc8f3103361b9c4a885fb1e56166431c83e506b6329c31dc38300a21a541d984b904e918e62cc83151c8a077c48685b303d615d478e461f862a0c647f584a51e5916e6059831506323fc42528f32811f00040474595862a0c5c18c8fdd051625ba0b2c1650ae30c5418b8f7482cb059418a831909463dda25bc057117505960b283151efd05960b280b3062a3e020b2c0e502ca08540cd8571096e1594303457182ca15cc387419b842a00cc5978b0f0c090596072818701660c5418c846916f2066c2dc8feb0dce18e44a88fc90bf63fa430f82a50ae212cc2b984d309aa1db40b245718ac215942b1853f0a8e15c42ca461f862a0c647f589510bf63fa47d685a117e212cc2ba854702ee24ec309c5ed121916e60cd80b316f2039424e85b90b0e187c1d684f30c25187e2c58587093a039430f856d07ba184e309863380a21824378835a8c3f1274249813101a60c548ca843310be211437389570d923dea2dcc19b092602cc5bc85b905d618cc1ee86950ae2343430f80b316f2039456886e7119a226c48680830cfe18de0e688f48c6716e417586138c26187e10385b303da07ac887903c8c27157c373860d92a217b449d45b9893a124c072831506aa16842dc80510c1916e618a83b9076a16e4304860d83d61f7c2afc6e7121911ce17885b91341066e0598b7901ca061c18a831708d212d47f086e70c7225447e385fb1fbe066c2af8317062a3f8400081bf0e2623d4145847316d117562c9860f22ba149428d80ac8b7f08dc4274575800228ea27ac1d921350b8e171894d124e16ac46c42e385c6234c2d388d685c716b42d4892482f323bc47885a9119d02ce09f80b30bae05e41718619093a128c27f83f5949216f45a942e382f204fc2eb80b310f6088c17184230c060e6c13584f50aea0b2409885290a7e151c2a4854b101629242c4820909560fe2104c6fd06320c5c1c08727064a0824293893d112a251c49a88c9098e056428283f5010a203c3f583da8aeb04fc0bc887b04d613d42eb8223073602cc171842309a6134426b81c10aea16fc00888168b7f180c18c80c70412149c49288a9112a00646c8867d1b1d082618c901b1d1e38446c580a9041115d600786be8a4f12142fd867d204109ae2eb822300a20bc41f282eb190a3c5c0b0853f043e16041358b1b04e913d6059813f0bae05e443d82e30446108c301894d09ea04c42a38549126e13de2f4895489eb04fc43d85d7044602cc0bc82e30846180c4a684d309a2135c24c81c105de22ac18c84f51e7e0c640058efb001e04346c544f58bf63d040058efd001e04346c6439b89520e6a242d0230bf64072211c59906fe16443a842e384461354098854709521b0463e416582ca174c5f0824482cb0c5418c8fad1cfa3fb47f58001030e077c775823702c9082644786250c42222c5b6889882f304fc0bc85850c3221ec27b856d0bae0f2408983b1000a0d3c14e4179827e15ac16485d70f6a13dc18c81790d761b0c64482d7109a16f42ce82e30a3e0ec45ed83d317ce21ec2ba84231cea3a3c3de8da5041239a2211cf9105d216fc7c7438f8632195c46288af1182016c70942e38bae04fc27b81790d760c6436185bd0b3a158416b8d07109a32243da80b3062a0b8c1e48fed0632)) (q (ReplayFast.packedGroup 6 0x12e414c408b80320c5418b8fe1037e3eaa00cc3c500320d44167808a81af0c5c7c3408b878a0064045837f0431022e18c831701ae3e0c00c835107920c2c269853b0a960f2c06b839f064a0c9c194805501660c5c24f80e70a72463421580970c0607344f9817901163a1a07cc317039a27cc31181792019039e307915d0aae0bfc15d915a81af05f400c84d301ae12a429d40d78032134c0598319079614ec2a480d71c22407c80c901d03861b9c31b40d781ce0c64301801909a614ec2a585490a520d3c1e4835107960c941938b1b00aa02cc07c80d7027605e410789a1041224dc27b894c81f30c64381813b02f1035e192832701ad039e00c84d30a760d4c1a783c9064a0c9c58d80b3137e269417f86e101af18448ae40198796006428f84d1026215243a280b301f2035c07c80e7062e0c648018e050386400400081cd085103e600c833106660a7428f80e709a204c42a583bb00aa0c642488ae30736180c07c87a905120d6c17185871c2240640e6847303860ffa07cc60309a2124414e80f9018e04be231907c81f30c6402a89a1035e073409d88cf11c616ac47740e780320cc4199829d161e0f2c00c851f09a204c42a4874501660c6418b80e72012400c70281c3039a23b447a869f0d4a23cc47082b50dc1039e2a4851f0166035e1a386db00bb0c5c0e689f311da23cc47a869f1f19006607383bb00aa02cc1e583c901f205f400c828d0d2a1c2426a812f067e04b42c9805d01ad04be07c80e7051a1a5426a81c10a7e07f4384842707960f2400c817d077601540598335025a035c381915d00b9035e18b89f3062e239c46788e911c623c444f88b107e209cc2d6801d01ae04ba146c1c10866162c2c283b9000a0cfa00cc17d038243a400280190d2a1eac2c58432803301f42c881c100aa02cc26a84d70ade174c2c4854f0c0e0c0418391ab0c7e08fc00c40f981ce03e4360821881f30f241e580e70776015418a8319062e03e429d86b30a5207341468cdd19b23edc80089f311ce233c47688e911c6065428283f1098a2d6c1b9428d85de1eac0ddc58706b503e602a8319062e135407c9003051a3eda07cc4d709aa0154059831915c60e6c3d48b790c060b8c80f8d8b1f7e40747ea86e7031a236a073c05506320c5c2a380e70a76135407c8fb706aa108c3ff82e31f7d03e62a3853b09aa03e426b83c907960eec02a80b3063206ec1468355073612643d487ff16f20b8c80f8d8b203a3cfc3738efb021a22b2146c319062e381480081c505c617e486285f111c616b447841bb89aa01540598319062e15bc2e983550b2e2e1c8048e05200e2de40e286e711e903e602a8319062e400c1aa84230ffe0b8c80c40e7874e0a3202ec31703764314171900f20163bc48068fb90d9216fa02ac05d01ce03e402a828d874a0e8c08c4019862e07344f9862311c6221c44f80191b1101560b2805d01ce151c14683cf00aa134c185869501250f3e268848c80ab059414680e70a8e01740be80b3062e070419d807b067232dc0fe801109e6164c2c891a318fa04b486481cd13e623cc474888711e2188402a8e0a851b039c0b2805d02fa15b420284090806101c14682e586720f3c2c8812d062e07344f988870a3623ba146c16501ce100c202840708120f7c2b680f900ba05f4059831708b2108442186db0b061dbc19e81cd13e6003c47988e5110e23bc2ec8e091b0e02a474440f981ce151c0b2805d02fa02cc18b804f00a2171c1d783a71a1a024c18586db00f607344f984d111e623944438131025a0154203819b1c11039e0b2805d01ce15cc1468583043e05f407c428d80ba0594073857302fa274c07cc70f096d039e02e8165051a0f1435980e708b2463a073c05d02ca0a3429d84a10a96152429483c50d660f240be80b3062e1b6c25691c30aea0b9403f864f1276233445683f3099a0f6c2d987ed12321c8407380f88c9f0c5c2f585e90c2623fc46388a71e7a16cc073891485cb02cc0b2805d02fa0a341e286b30a761524256854b07960c5c172893b0bd6184c47f90151d1a036c2ed808a85cb059402e817d062e133406d89f305c9184e34f85e9126515d64ab85e9127112b60598165051a0f2436d805d0a7615241e286b307960eec0be8001062e1c3c49a8947129e254434f90151c1e070c2f78ecc851b059414684ad0766001419e805d02ca00cc033817d096d146e18b80551c1217ec70344cd8bd2184a25bc317039a27cc14744ad82ca0a3402e817d062e108434a9099067207344f9841988220a3e47382e511dd0a360b2805d02fa02cc18b85830b26164410f83b1076a432471a81cd13e6108434a800511ca23a447988f106761884208901103371764477417d82fa1274249853b07ba0d3c248869500f505f624e84930a76043c2c38b17093a124c29d84910d2a011a087c2230d2a0ec202ec165043218e40598319062e043c70c805d1f89043e0e68319027605f410c8165051a0a3c08783190336106447784ad0bf63e421ffc31903d62374101c1db13bd04ee28d81c30da9043e09d81652386086418c819b001e0c5418b88ef113e1bfc172815711ce0f941a78d0d11c6221c1ff8019099a080c6a783731a86043c3ed915e895b0c647c7417d8632061c059817d204a023c7e242e5816617a42f688f5039330ac46e417d830e) (q (ReplayFast.packedGroup 6 0xc5c7ee801920863f2403581db11ba06fc7d642b184e6102c18a831901160c5c7ee8019056239f43c782a685630c5404583191bf20c5c7ee80770032410c7e4807f03c23fac0f581c3039a2372139c3150632022c18b8fdd00ee00641ac408b80ee0064139808b064a0d620bcc5fb203d057618c8f3f1d1e362c70881791df504be2288694811709cc03b8019051a04bc27c808a825f006403b827306b20e0414683c5063203ac301904307960eec097854502ba0a9e17881af8b0e4642097c01900ee09cc1ac8329064e0e041e5812f003201dc139835907020f1418c80eb0c06410c1e583bb02bb05740d7429d9d2e1b9c74a42999d2217ec747428d86260d62144c317117a22e445a889d01b23bcc77c86c91de909ce00c82190352006410c83c51049099615d86e0811710bc21680090b160ee203bc07704320e8c0454259862e395a104c4590c1e10b2100c8a9115a17ac45041cf928203a446441c78b3a185432e825882f302a442b408b803206a203bc01900ee0e8c0d4407780ee0f941f18319062a0e8c00c83bb011640fc1898e7d03be071c66b81791fd5071e18c831507c60064045903f06260e9c1d283e51cfa077c03b869d0746100c754809d19c60f3429281c71bf1022e03b869d07ca0f8c18c8315074a0e9c1d1840300320eec045853b096204c47f58e7d1f9237e429281e102f23fa47548ce3038f031c05486851112226487b869f1135022e03b83e507c60c6418a83a30032022c73e8fc903c20c5418c840307763fac0bc8fe91d520e1c67181c70e1e318437b888911f6006c46841c7862a0c647f483871fd612ec2b5869d062e1db47f686db0d92252448589431252253c87b852b07fa255c1b886e709161f5a0bcc69d07a6169487a85fb18be20dc4a38907105e43dc2f0869f12a1022e1f283e3074e100c00c83cb06262c14045800081cf0c647498e910cc23a52045d0ad038213743d48d0d054d01de1f283e3074e0e8c201801901160f2c189853b207e039c03b90ad160a00061e980010632317c0ae8e8f1c223f546c58fbf03c202a40c6873a82bb0c6406381a702ba36347488fd71c2602a40c8888482bb000418c82b30bf639b446b415192aa24242f5894c80ef00641d1808b07c60c4c29d80e707920e9435c81c100ee0d7462f84db08b616240948a490dea0bd416b8d0a82530c64812901f2056288c81440e788a20704217408b874600640d4887a80df45ec37a4019862a02cc00c8f810032039c0bc8319062a05440ae83e307460d3c037808b0dce071c7f78497073604a42588525039e1a7c36489471fda17ec3ba8fe8839f23cc4a789490bd61a94485886f123d071e18a84a31efd05760a88319062a05e403786e50116006405981c70bf20a3c0e78ff10dce3fbc24b87030d6605742ba41cf82f2054424e849302621acc28f918e838f01bc04581c70bde239c5c38934838f022c07383bb00023b320a8c319062a05e403780e70116006402a80b30776100c205840d081e2b8c147870302a216e47f88fcf09463ffc0e385e5126a20c42f790371615071e18a85e90bf6223446a89231fee006c6538d8082a30f1c206840300de1b9404581c7051e05442f485eb0d42246c43788fe838f0f1c206840300de022c4a788ef126a1a8448e886f04c905e600c857082bb1a7c309894682a315d44a74129881a2e1c359813111da149434f88f280df00640378129062a0c5c18c8fdd01661c1411c82d7207904a62a480b30e0a022c00c8055062a0c640f9823921ee2de417a82f9092e128c25c8fc9039e076c46e406f811623d40378b8712a101be0598019062a0c5c0378fe7011623d438189570252252c35180e70d923f8c2fc8001036e1e6442881510bf63f7a0a8c019062a0c5c18c8fdd0c1e0154234855d0b1e3f9432a867b0b9a174c31f85870816147c20d8842825302cc04588f50e06255c0738019062a0c5c0378fe70d961b2418c8fdd00aa236c1d18351084224ec495893f07e616ac26283710ffa112a037c08b11ea015446d801908d20c54037812907460d44337893b125616ac0a882eb161e167466b8ff51f9612942f685c11e5505462d583f3062a0c5c272889b00360dd43f081c71312021426688cd040a3172094c06f0166022c47a870312ae1bec02a88db01ce006418a8319062e0bc44a584e50a12226c0ac840102520d3c1d3892b1086006c2d5893f06ea13143ec8649102a203c22585310d9223346c08cb3008504a617883150772013c06d82450fbe2432037c0b3011623d41d283a91276252c29684cd12961c0c4ab806f040a22fc0e680530252248415881ca82530ab4284843b02a204a2073c08b003202cc18a8319062e3ff47f08feb093a128c2498b791ff612e437388f50e062e1c4ab895101ce0e941d4893b12961334351886f1241039e18a80b300323ff418c83171fc23fac2518ffb0dce2de404588f5170e254402a88db093a124c25c80e7002a0574495834f1e2e24ec06d84cc82bb0c5418b85ab04020ff442387b106e9039e0458319062a006418b8fe101663fac2518b791ffa3fec37388f500aa236c24e8493097237f46bf815d113602a400d8e7f1e2e24aa045c319062a00640bc81bf1f5a022c00c831502f21274073417986320c5404580191fd6127424984b91bfa06f47d840e78926) (ReplayFast.packedGroup 6 0x27cc0624031811e003c0568031002200e4045813f0066075400c831701261b6c0858b69103e2c2402a870515061dec5b38289040203e42e982e301aa3bc207cc08b103e2c243bd8055231e00e409f8019011e024c36d803305de1a541c680f8815b022c01c808f0032164c22c80ad067100c6117808f0022022c01c8033062e04444f980c5006246d2088c2b7047e0c1c0e9410b8032042a087c38d0671042e48789110bb217740dc891281cf0f7c08540c5803223cc0cd88e4811700e410c4083826e420201cc08f0066006418c81af011618e401c8c8507ca161c0658083162e083c04cc13b051d00e60478019035e00e2045c01900ee00e601c81d5048a0c64101408383aa00e412283191902080a037ce751a620644747403980aa022c81f801900ee1d94047837d021e075431c9043160a078418c86f905f2083401c80e3065e002c04c806f03be0a62037c03311de020c33f4039811607545f385a100aa410c1f1806f011e2c1400c903f06fa01dc087803913fa462c062403980aa022c81f803903aa00cc5f385a120860f8c0378201011e2c1400c81e10df2083418082f919960df4098850300ee1d9408786391c6a054437e84cf01ce001408986dd0222192c131875d029e05742c583b7060a0e3c09489511262251445f88f50bfa0aa2094c1570066006418c85eb0a7a24b44a08895039e0fec24741118032023c02a808b207e0df40878077160a0312073c08f00aa022c81f837d160a38d40ea8be70b42410c1f1806f0032078437c82f90072332c09880770eca043c31c83410a42045412e803303aa054418c814f02ba427429381290106039a037c2dd00de303a041c033112a020c464408b8032023c043c055010d00ce047801902ca022c02a8033010f078458281a680670064047808b0066099410a805502ca0c6418b8087066a181413983b70b2215642038541067204440d1847b025e09e413f90051b063edc7778107046e3cd408688a281170594047801906620014008800f0dbe022c196832706660ac40498347061613e403842b186320c5c1584347811e022c2088019012604c41c88ad2864f023c1a3808b86620594047801906320c9c0dd83e501160d740be82028117023c2cc808a837700140dd83b4864f023c198800f00221b7c0028165064e2cbc199c1d5062e02841994327811e00641a8859106720cc40078011000e00140b2830704221804193845908aa114409781310e8e278434b875086a3023c198800f00221b7c00281d518be02840ef8258866305940478019062e0cc419e85830b22317c1a8833507690d46047801906620cf42c88c5f16e90cc60478331068f0dfc569433182ca0c5c198833580a20cce0ef86ea8663023c00c841102ca2b4c4ce86070ab229dc00580d3064f0c6418b8fd1200638146c18fb7038a063446742b183b63f420b2c1d505620154198816503aa0ac402a808f00320c9a0b2c1d50562015400c81648563075400c82b106660596002816486670754158808f00320c9c198c1810b362b4a193cb4b06790b061a0859115a50ac6019903f011e006410a8087165e09ce10a8033076a001430285910679021e04780190066085418b85830c0e1dbc597860507da10544f981cd0b4a1714478888711ca23ac47388e30996021c29983db04e62182047c08f0ae105960c085870b36317c1da408f811e075400c831502ca1f7c0288c8507ca01dc2c3858306b6028402a8ad3042e170c1604165811e07541228165006640fa047c1d5062a023c2f585ef126a0ac41f283310fbd0ac6047831506320c5c7ee813f03b63f9c7e386e709e23f92047c31506320c5c04782b10c3a3f72158c58b0032321430e8326811f075418a808f0fbe0ac4198c24502ca0c94193c3150632077c73e42b1862a0c5c0ef8e7a811f006418a8317064e023c0ea831506320c5c2c385d706623f747f081db1f8e06040c2816505620b7437742b18bae0064158893112a224ec2ee85d9075a23d44ab8d0108590cc600c83e500ee2de4306408f83aa006418a83190662161c0478077094601540c081db1f91023e0ea8315062e3f840ed8fc70b2a06040c3808f1f550cc600c8315062e0c9e6428f74864b1874069857a862732141f280770b0e447431942ef89b2134c58440ad8032024c2c98a43015a4264269830b0d2a104425b4265800e038c19e413f803204fc109c87300122e3a049c4f3012507864b58581167906be087845106fa07045f68338821f06bc111810f0d2a0f8c3ee41af82fa161c2c1858b168a114422a81af06f61ad20d7c58706b9022e2c382230c0501de0d78c8480d7162423382650c7d00a6109840f00ca00a4066401980ee01ac00c81a909f2022c18a831716121dac0f042cf85aa052a159c315062e39ec741869b0dda157c74042b18bde17b44a842738fb61fa20f0c3591ee901ae045807700320c5418c83171fba410c7e4827306c20ac47f5806b03aa07848c882a70b32335c4168d7b01760e244d085450971078603b8319062a022c18b8fdd00d6006482181ea80d70ac402783150632022c18b8fdd00ee006403583b90b0e0d7a035c06b062a022c18c807705623fac139840b062e3f7400c90431f9241c473e81e111fe222404288c30a8a1c5466b86030bf6241a035c31501160c6403b82b11fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1be18c806f112a226c373848480f705dc2d087ef063240fc8218b0506fa2c045fb807500de224444b8895113622142d4864d203901d618c807b1b16236c4a885a912a901be18c807501523a3c14e806f1cd101d618c8e171c22379c373806f832a236a00bc0470036168402e8639018e015c01987ef063200e40188fbd002e2434444903f160a240c14e807b0152269470b864d1211006e0f58047007200c418c8017003616042c385990756088c0d380c711a222240378075015237cc0c88e10802f015c0238033063200e401880550c721c1454188d1121a228403d8017003a222439388fa80f71b9c6c84057808e0c6401c803104ba18e40f581cd00ad006e0338071008e199c03d81eb003501ee023803900220174582800106bd006e0338031111201c446880470cce0c6401c801916c201d400d801711f622841be815a80eb35cc6c5818f1add01c60238019010d019e0238639008e017401c80b90e86016a02ec3dd162d016e018831900af04ec46e403386320c5401c80190bae02cc0198057076a00141af858106823dda02bc3dd006602cc34e83190072006402381e1160a18e40638c5f000240fc1be86ad039a04ec47488ef11d623b444386ff080212f429581590f99011e18c831500723dda019c0190166175c01983b507ba0f8c07d903f03d600e405980190bae00cc1da90df07ba0f8c01880fb11f60edc35684db12120c6404e871f1f1e00c42d385ad120e16dc468403381660c6418a80390062013c019851709fa0ebc821835903d61364098837b070a104c73e8ce30b7637e2019c04f000a0064059869d0072150c1ee83e3008e140c290852300ae0c6455d80331f21015e0188019063223f44858903120a22cc29584ed055a200c43686cf0bbe00cc5c288dc808f006418a83190e3e01cc7bb40398032011c02b805b007202cc109405b80ee0f940288421076500e601c80570d022da440f82b505a20a5a01cc0310072011c18c8019035e015c485805b07ba0f8c02e890311fa144437d81a9029a13cc1d783ad0d2a230c0e380fb0976136c26e81530a6e1bb447d89091142023c486405d80620c54251805c80b700c401c890b00ae006402381af062a016c251849d00bb10843768905121a1a7c7c0405b803200c401c890b008e06bc00c803111fa0c5402e890700b623742ef8f7a80bb006401888fd062a17647bd405b933a08441ab85990c0900e602d8abb00ba00e410280ed0395017618a8019008e06bc7bd405b80ae006402381af062a07ac8218055084207cc03382d901b607b410580391ef5015e00c8047035e159c8c784f909e60c4c02b83ad00ba016c03881eb20862b8c02a849303e604c416c841103da081401c4071808e00640d78567231e13cc27c831300ae016c1d68587223a01740a4803111fa23fc461890b0bbe176446e8907170a10542088889010a0aca02dc55318aa0aec5b440578032463c279804709f20c4c2b381af0062015c1da804f00ba016c0198c5501da0afc47e88dd0bba241a019c031003200e406d803280b7011c00c8567231e13cc27c831300ae0ed4004804f12fa1294568805b092604c40d780312286104457181eb056623fc042888880bb0c547bd405b8062006446188c501da036c09991ab1182195c457805b1bb5015e8c7804707ba1a542498b08808f0c5418b8f7500ae01741f7805d00ae006402384f9012604fc0188317039a27cc46e88e721ee23d403883b5000a0cec16085e911dd01c600c85830b162d1419c84d3083204c202ec057027e006418b8571012601c402e8f8c80e301c4185807a80bb04fc00c80570ae201d402e80b1058e024c04586db00620c5c27c8695075e0fac25d80ad002204b40e689f311ba239445888f311ea2aec04a86fb0dd200e451e8886816318544da81fc80eb038c0f3865e80bb015c18a83171eea102420284070ada00641724057827e006418b857108aa116436d805d025e02c41d78407081201d409681cd13e600e447288b1110e015c7044075802201d2058c57100ba04bc00c80c500a202c400880bf00e902c62b8805d025e031403f83ed0842109409f845508b21b6c096810b00320c5c0e689f311c6239445888e711d623cc25f80b10a22055429986fb160d042e196907c81d30b4c0f4829681af013c03a40c580ba15c409784f908b2115409f8019018a0356008810a818b1b6c0188317039a27cc46e88e717b2230412c8085110e105401c8f8680bb04fc2b88019018a0ecc52783b10012162c21a845508b21b6c0188317039a27cc0e4805c818b04fc2b8845108aa039c06281a90a8e03541e7840908b21b6c5b3819700b9035616b86f2818b116422a8031062e2da481e81a904ee14343bd80550a8e0f3c185840708120b8c2e98043047e361407681ee811f193407483f7091d022e2c9845914860c2c19c40398032031401c85db0bbe24b201cc019125e17744a7403391fa242c2ec8906806300c401c80d68063022c01c8033011e006401880d501260cec1a085830b0a038c218830b043e12da06ac08b011e00640188b5f007204fc019831708aa1b6c06a810b809e042c0978075082610241df833c8217114422a81a90f56293c18580f98b060cf2056c33b0682101408e40318072022c09f808f015a00c422a86db002200cc18b80d5839a) (ReplayFast.packedGroup 6 0xcd402885d703fa374c19d8dd51b5e175c22181731bbe0d1c6ec8365031e41fc35490b7168e0d3e0d88ca2868f175c4cf8ddb210e377219dc05107ca20ec6d742a19ad2267c6b34067831e019c1bc82a0866b07f406d8d9c86670124042433180923672197c44317f50c361c4830c84cb0f2c132863c865b16748bd43279dee0c7e3fa87d308fa430218cc36702550c5e3c18030862b1664175407982c601e40cb431383b6023c57581f0805f00bc4bc430986c219d2182c191010d00ce123848900650c0602785d706020ed41dc84fd09710c0602783e701ce12e408940838022087c5ce808284d31dfc50b41fd83b607f20b9c44304d104162eb818d06ce04ac3c2879102e60412102c3d904090bd62378af116fd016e30c83c50a3e13fc17a800900b50b9630d85d709fe034c27082e485f30f6450e81f885eb13fc2708b8f079e152452442e59002040423a416f85d616640b7428d8f2231120b7c06d07ca3214027816d02de20ec271416f8776158c044905b00ca41c430481d509320d641b08643063e09040b787c280db0f942b1863d071201b2135c5d705e213f43da83e5190a09ac14642e38cfe059a09bc3cb089a04da16fc0110796087c4ff859106120cf2132c07504c90b76652804285b306fc4134173845e05cc120881a8597160416580110796087c18489fe83cf3a3c0de81e685af0f94006863d20c235da036c06d166d0b460ed8202859313fc2eb82c914ae27fc2b182d0805b162427f82d70bae0ee4660835507c600b216bc49320f50826232820885a31bd417a82d710c50b1e08f8b8f0c3213fc2eb8963093a0b1a160d15701c62e3c24e84ff12c6047c2eb82c10c81084e0c38212858f0fd429086c3109a1aea160c5ff100101a60c783691022324c03442bf9eda16847c242b79ac2396450b8dd6856b06f40d3412989e204a435c80f88567033c07c42b1846e055a156c78b14d10aa60f18b26853b0bec0cb42998d1208fa037c0cf0c36096c03789b2851f0a2c41e8b68851321e40ad427f848207aa13ec787032d09e6523819684c7398c1318d6a84ef185c261822c84e7110c75f42718f42065a131ca171bc109660af825f098508ae0ed8055831e0152111c16520ee296a110c1bf034d08661178a5e842b076c0f8400180021eb2109c0011815083e0008992841b0004624420b80022592102c0010a1d080e0008aee8403000484441fd80021de20f8c001209907be000874c83d700048c341e9800245a20f3c00113f10786000877683bf000482e41d3800242520e7c001195d072e0008ac8839300040f841c780021c5a0dcc001179d06be0008220834f000441941a380021c320cdc0010e21065e000876282f3000483c416580022ee20b1c00120890576000857e82b7000440e40038002000a0abc0011071055640f81492079054e0078b3d0702259c1ad412f80021d8c3c3818d10b204ba0a8c001037e2754657414f80021c620a4c737029105361578149852e0bdc11f413f9cae357c50b8dd4807300e41ae413386c22a4a059c18f016504be0c680b2825b0da4155412984ba185c2cf827103e646dc3cd80fd035a0bfc65482870d6e089a08ec59f0ce21d9c87b8184823711f43d94111a1ce201a085c27101f903ee8888ef681f3185c12e862e81d7000412281f303aa09040f8918707a6340a06dc00120a5032e23e8a6e818f1a2c85740c58b2e182c344899f0a2a46fc17b827904fe1d9c33881630ce61bca05cc37f19a902ce00089708163000431840a98002063440e8bb9206e41dc0b98321020902660008bf8812b171c899408f800230ea01cc03906b5022e00081f1221a1d8a043c001178902160008afa80f70dbc4164079a09642dc3fd4075872608aa039cdcf0f26345a038c1df0002268a037c4c10451019e0b983650e35016e30c83d108b211442eb87f7149100f62d8803c80b314fc39f405580024332023cf4906d23cea01cc4930b4500ce4ae817280630004831401b870a04c200cd1a90235000601c831706323e0c00c800100ee32141f2805100aa161c1d9835b0a7e134c00d89a101420b7c018803302621474383807903e6263a019c019000201dc01c83e5190a161c1ad8051016641ca018c019000201dc059805107ca32142c3835b007241cc00083e500a2006c050801900ee0c6401c8be1039a026200dc01900020f94642858706b600e4209803110f6032c1078bc900b5005e31c8f7680030064023805d0036000431c80c68003000400b80552086011c075801b034d005e00b81f303d600c401c81cd00b500c631c8046800300c400d8017008e2c1401980010b422f9c8d78057835a0bdc5ed4033802e07cc000c04700622c1400d801900ba00e431c80008063006c00b8019008e017418c80390062015431c834f03e600044f3842315762e1438088fd111207bc46e80591a39006e0238019001e032c0f0807300aa019c3334017808e18e400c8047003600cc18c8039002e364c74b805d0062386406380a91112015c0bb807080af0064023801b006600e400b805700bb0dec1ee8223037603e202bc3191b263a5c70c80a9204a00c4063888917c2279c0bc88948037003c4b580cb0702078407183dd0a1a1afa00bc057008e00cc01c801b0b42017431c87ef018e005c0bb807b17c2279c037827d00e9)) (q (ReplayFast.packedGroup 6 0x25c1788d591e160da40c882d685e3356475f815b0e5e445a173cd591ca2064410542d7932a056a163c2c71eb9069631a81a50c590b1e06982b70c7a3d5c7af83651b9e17ec1748758856f0c146ac412b82560572132c0d30c3a129c29a8434849306fc09d90811d2106de83b851282fb065c11187a1030e1e34823410588862dda064c00f0702006c59e835b0a8e0fe42b980c881a306f40db40c989ae15ac06440b18b4202c201ec3bd0371006e00d80d1094a00f408283e5232201dc1ac858904ca10c2082c01b094a00f41f282a702fa01da00dc249020a006a01ccdc71a2a36fc5388dc8803700e400d402d848218ba00dc2b7005a00f400d8127058d0b360248312847708ec11442cb825e3462164c61d0b1e115c11e8646856f00f4093802d056e0b1e069861d05960b22161c1e3040e091215bc03d16de0f942d08325074215b431940f58dce03d204ec1eb1926074a00dc0d30c3a00f42d0801b00a20f9427984fb076500e601e809d0b320f948c88b0f194e127431d402d8072161c01e805107ca0bc43da83b5005a13e4304840f0d2a124c229835909be01aa01cc60f007a01441f282eb2322160c24e863309e6115c1d9852522b9006e166849d092600f400d803882fb0d6427c830c8033034c30e8018807b00f4082c05d02fa20940d4403d8492036c730803d020a034c30e82db0625041606d803d1cca168419281050a1611a413f8e6e807b036c01e80d30c3a04bc0fe8d9d035f18f4696403d81b600f473180d30c3a065c3c382b7035e139c0d4846903d60904114822d045e121c0b581bf1ced0ade069861d051608b47298241056e0c92160c3dd07062b8a0f7cb7923761bb201ec0d30ad2047c5c78023020a175c27f82c1000a011421b84690926127425284a306aa0d4c3208687108a0eec207803d227e07ba092c2c30b99041627f85d70c32168467e812501c615dc08f81050bfe0b1a02bd1af00ae07ca165c84102910b26069861d107d05260a482288493034c12442b788d207aa04ec56b0ac6124c04e42b383d638fa150c1eb1ea107d6125825504a602bc15d81f484b3185c12c41298b4204a2035c58100d50a3622c85d4840f081c1c541238b3a048a142c0e308c509ee1e2827a84a7439c129426589b20fa207bc56301ed092630a82e681f3167c07c40938792024a123c59f056501761e2805c806b166401a8423165e0c1c34b41ef9e4a35c40f78ee0843f0f8458b4201942e350200fc10d003d066e0cd8db683f70bbc1cf41e99bf6285c6be41d9840205d203dc47f01f601ec42e41cb831e00020cdca171a8904e600680bb027101ee1b0807a82df1f9c26d826e826706340004113830e04ca082c6bb0b7a1b0a080c58f072a003c2304083837e055a03dc437038101b61b080c480671f4c547402f8b2e0922011c5d70066008c27f807b00da0a144ff83cb005d01ee01184ff0066175c03d849505e2016c017cf59005e3d5a03dc02301a6008c30c84ff006610d42b48469212e394403d8f5905d20be203dc0330046186427f85d702da41044b18f0b1ec6091c6208101051633ba02dc61909fe175c004800701c621cc1dc805b079210b4185833e805f18642eb80090c5600ba011c03300463d6a039c1fd1bf1019e0fe8d1c807f0d3c0b3403380ce049c03380230bae00cc7bb81fd0106375a019c02300ce014403f85d703fa375c180856b0ac601cc7c1803f1ac20adc01980bb0f8e033c7c78c010c1100fe2eb828c8067158c6eb807f1ac20adc05d800d073210e40719051007e1824788818707a600cc7ca407380a20c5417882d71f1e35840ed807b1f2101b614280e322ae1864027832d005a0b22033c335009e019c2eb84ff0231019e0118e59009607640cd904b03f63e42011c023082e175c033807300da020c7ab406d80ce3afc033806d1eb2008c0398089142e35641b3804f0bae0cba036c02300e60c0403385d704d60c540368f571eba35641b78f5f0322072a039c07300cf008c20b85d700ce020c2eb802300ce0f2c4ff84fd009e044c13282df020a087c1e9816f031a082c72e8c1b1cb505be6968d6509ea358a082c5d7079627fc165874109ce0b7c31c8f851f12063c20e8ec480cf008c199816f00ce0c042eb810502e63c3c23f80bb001a09a41e989990f9e1f540ed87e3216e05c43b885f71616061c12086e51efe194401d410580460ccc0b78067020a05ce1688d5c820b03943e88a1680cf022450b804f0bae019c1468d4b020a11fc6b18ab1031e1f2c74f8d64820b175c6a5847f03d2444c15040678112285c0b98089009e186c082833b1a76110c0334173809e022450b817306010a361b3828c82e702242eb81051a7605cc6b4849b04be165c34682fc82df008c19983010bae05bc0b68f75062a01b4162808682df008c199830100fe014c2eb808902de0b4409f433b809e18f40828d6286670ccc011428d82560634146433381b6395472e8089037e18f4696818d162a42ec62241f9838607e2011c023062f373c024821985d20212039c2db1051008e18b833b0bae186c011800701c60ba4199811b1bbe27c44138dd88047186c18b833b066a014403f85d7012e0d1c68b818d188a345c5e98bd70f221e2418f90771bbe27c46ec802300e608646de43478092186c1894317866a0cec13583168677) (q (ReplayFast.packedGroup 6 0x2bc0ec83e7013607420ebc5910b36060c0c0824104da2aec58f8288835705e4848815b10a2166c240912b03ae3ba477c81ab1e99075e2cd8443164a3f9c7f181ab849e0a7a045cf3d1d623cd46298c511e4e3cec22182390dce281c316815b10ba139c29584e907760fdc25f87a307660f4c2fb808b03ae0774118823483273ac46e1804903a6069c11b86111e71027623e8193042606ac6d6809d1d79084e6e0809d1e65064e7a5809d1b8d02860508f488133012415a4047813205740cb91350f0e011c87584431e5a3cac5388d4c808f3cc46aa804718d104d6244819282173d0479f81ff1a9d00e607c817921221d5400c8051007211fc17c8d53083e162c1e984e70c5e042c12081350f8900e60cb878702f207dc01c82f3042609041788ebb1e9e3f647a942138426060a17cc47f02f2354c8488af685e73d447a58a711aad0bb60ae87d302f207dc0cb859b00260a740d087a504820bac17d8e1685d7122432c8a948553166c15441938f4e07ac6c940219e523acc62c8c571e8a3d046a7819702b606fc11183670e661e1c827816b03260d2c4f6862d08e2120c1ea844701b244f401042d7854e408c81390871fdd0a9e0ad904f09122a541848288853b0a746e240ab815600a404ccd391d5e16bc04c40ab854e00a623f859b20fa01440ad815d1aa6413c3fa83d31c56107c1b084e707720ecc2c1858b00523184055862e854f03e40b2906f04fe3cc46728d5484ff166c23e90eb088616d47998acf04fe0caa092c1250b9d0a9617d8dcc84db16442cd805107660ca40148c61015509ae0ca822284c3182c871826c847305e484883c314423ac2112c58f05f1030e3f88dc4808715cc1cb80c3220a010a0ffc3691395076602883b9076a1464280854502110586028809f05e60ee2050cd5505ae3732014c0a1005206020a9d0730739042e02880a5013e1c941d9410980a215941f38bcc81730c2c05c40f58482076205cc0b900463d5405b80b90bae1684037810b01ea3d6c75f8f571ec60a6c78540f5816e02e408480230bae09ac15240b99eb607fc05c80b702c2089407a859d07ca0d6c1b081531d7d03d61128f5501ea0982112c0e51eca08942ce82ed043e08e2112cf5501eb03d47b14161816e089478580cf054e285c75f8f571b9e110c0b042a7854e3afc7568f56854f139c15383e500a241f42558499076612e400942619dbe3ed40f9c051149a110c2c381f284730f94028805d0c7209d2112cf551e16033c840831683e742848c840f5890203d205cc0b9016e07cc04481091ead07ce05b80b9022a03e40848f0b1ec607cc05b41098c7204220f9c48103e61684317824101b607ac73741f38c2226ac89541158b42096c08a8bdb221e467c11240b9816e0b0c06780090b420f943fc832d006f0f9457185a105d6162c8c8812904ba09840f98239006e40d405c86890e550cb62d0919107ca02248bc854b1eae0a161f2805d0c720a12161c0f90b4241f4175919107ca01442c58ae30c5e134c12d870709660b0c4d0853f0aaa0eca192c4950bae04dc02d42a587ca0a940288fa31f4e20ec769431588863a9a186c5a112c10c2e00c801b1eb1017602e80e3012d05863af8f5e82a706447ab40b995c641cc1d040b780323d6202ec38102a62c6c02e8160806b017436080b701723b4401a41618b0e0582183c3c708990b9e2eb83268033040c069801902063d5c0448f5a85cb0d9413942db86ce09ce0ad904f06962e7c31641a98b361532081c1ff0206285c1734117a31e308c0d44103820609cc08b412b86ce04aa084c109006109ce6ac81a586ce06920ffc2db0061050e23481fe822f00647ab4027848e096c028907d043a009c0a1868b17f9042602580491b3d040e139863d05cd009e0818109022e009c43a84ae84e700641728f571eb6356478582730af10b9600c8f5b1ab23d5c1a18367060e002c7aa80231d7e096422182e4860f091c1b382ab1ec50b3e1b38190800b001429782cf01490c1622d845d08f6039c27e918485fb164c2b9839105f31a443a842f188fa0a7a102c1650d92178a0a4c1490459006600c82050b220b9c7ad9099086e1dbc1b08011214a2f0c4f542e7841e373a127c24f159d02363b7909906c20232172cf5b150a3d8a080c5970b22003c1ca855902021f9c346826e856f1a2426142598b2e096452f815f0d1e1a2462141ef891203d200cc0ad040a0adc278859b00be0b940f7854d0032073475f8f652312356478582e9021a273a15bc0ad01a618746e7804906263d52102c343040a002a11dc04920a9081611d8205056e3d6c071800702350ade7ae823b1eb611f40ae845f0fa62a3c72880971ab1081611d8f63048e03e41028f5a849f0904195423b847613c41728f64847713c411d40ad809e02b211dcf5f1eba17ec34e80d303de46247b186ab1ca2025c8408d59039a0ba41b48ae715a62b1210cc24f0475035630b831280173d747ac8f5500160adc06a815d226a3d5c1b28c691d7d035600780d500a2025c830820580f63c2a06ac0d5009e0b6c10c40d5801e418406a820507b201ec72142059ebe08146a98e4285af01241a442c786ca0646221862c81ab42b4173400b80163d62056c3cb0022035405683ee80173d6c7aa80d3058e187c005861d1b9e2acc189400b9eba034c028800b058e) (ReplayFast.packedGroup 6 0x7430d9081012e042c718822f04fa026a03ac01d0bae0472031c0a101c60074031859f2139018e0318f8b00c6028404480cf016e00740b6864b096a03440b2815d20ee1fd48a984811752107c21b84e701c600242eb909d0f2a33048c283bb0c060f9c15f80751fc206fc0dc4075826e07041e481cd13e601d456c8a690da1034606880a08157196c428815a8143018c05b801d0c3601fc2eb811d1f0e3e140b281bf20ee069c5348049027d018e07f80ab016e007403180e30012175c07e82f91e31018e23e80cf01c6001c004801d0c36175c84e80a105f221742da847d10ba056c0ae8437209e1fd419f841f06c2018a050c5d708fa0224071800901420be442e81651e5a3cac21b9077105e06fc2fd8b2b02d502862eb864b01c6001c0048a55060a0d0419f83bb05061b1c00482f90142453a07fc0ab01a30074071859b2139030607c90e702fe3adc06081f48123096c07c821d033a02bc0bf8281049a041c0a2809105b902ae05b801d01f2186c2eb8051023a02ac09180ff05f2034431e81088247186c718822f01f2020c7cf411d81f2186c2cd82a903ea18ba084cf4903fe3552068c0d101ff0be47a740d1837e0be40d380491b99032e30d8e3122aa08bc0c380c784fa05a2061c1bf0bcd02ae02882e680c7018c27383d3230902860df81ce813705ac0de8e110f263472045c0370116057418c8d1d0d7a362a045cd7b03fe3fa201bcfeb0256363200ec08b006e026c00e8f77013b062c7c8409b8116007401b803b1eee3e0c828809b0b3e09740c1818704463e4204dcf971f2a05740bc84890fa607dc14f8b0314de09047c787a51ac1022e00e809b003a00dc06780e31f063c4c01880491bae04dc1e5876f0b0e162c1b0809d0ab63e5201bc0a10116168400e808900120f948c88ae308d2134c1b09073019e1fe401b84b30ac214fc1d983d101763c3c7618d5d0e46056a050c01d0116026e2d0821f07ca46441428ae30246134c07f408b803a02dc044809b1eea02243e88ec308fe02240048f7b10ba05e428982f9037e088c3aa808a8137007407180ab013604dc1e590990ede161c2c5809d086e19e48a9409b8156026c00e80b713e63e1c6ea9153009202847c58197078644ac3d084e702a210dc1dd865e8157007407180ab026e0f2c84c876f0b0e162c1b0809d086e42948758f18815701ec06790e51b79026e04d8f8c8143167c834409da36e097408e8183050e172418e82b90359026e00e807b1e35022e2c39077030e05ac0c180d90ca5011e1178187199100ee00c8fb6803b0b0c00e40278092030a010cf291e7e16d43db400d8176003401d401d81f2008400e80b700fe009c0b290771f0a3e1c7ba86bd14e204fa013d0810f06278c7c381630446412c0c381b503aa465c0d3401d808e008400e801902ca41dc0458a17004d022e7c78dd71f221af47bb40478042007400c8029812e059483b802794523e3a00ec02920fa00640108027142e022c00e902d1b2e3fec18a8f08803b059483b815b0ea6413c0df822302d6061c1178cc9234a011c120847f1c5603c40a0801d1ab9022e0138a170052008483e801902b6413c045809b1afe36541638d46813711f40658a8f1fe5022e0b2907702b6413c23e81bf044605ac0c3822f1992469402382411c5607ac0a08f80804f00a40108019004e3e7c7cd8ddf0d7a3dfa013d07d0052004c00a80210032022c83e8013003201442c3858905f2027412d80270291022e23e808b013618bc308899b21d5026e23e824104b607ac1508ffd212640ba045c163209601fc11181870306060412081d503d6411c131403980920342014c097210200640108051005200e42c381d907a616242c3816505f241dc0508e31045e074c0b581bf1c4900e6014802100723e7a014d081012e11f40ad904f0052161c5cb81d88053008484080970052022c25a801908fa42040e6803903c9022e04b908104b618bc0c28183235e162c0d681d90136094201cc16520ee058c8258097210200640df822302d6061c11781830302332412a81d503c600e40d9828b018d008601080b7015604247c1805101162cc450b859b00a2096c3b083630c5e054c148858b060e1d42084c0211f0641f405580130042014408480b701173e2c2cd81ab0115042612d87a4815700840558f82818706f413c40ab8042074484080b713e63e2c840907d032605941e1848120ee139c0b3818703ad00a659c81090dd9008600c81dd018600a40558a1700a601fc010815b1f2a413c50b859b00a241f40bd83d3026a090433b862f0b160ed40328160826b12244288753026a0a7c78140ab83ba030c0148a17015500a683e82a9002606843d2804300520064303859b053a004c3d2824103420bb4153858f05ae3c02014d07d0026006415487a50342010c30382130b3600a4152819684271e9412081a108fa0a9c0f5827f1d79030e83e801904261644840807f04923e540b2907702c6412c0ad8851209e166c0b3816b030e08bc8d281810482075417580c28427084c840802902ba08ec6e64213a10241f400c847d02ca05e483b9091083e139c0eb818705d2059a0f2c9811f421b9c56e41dd8b3641f40288b3103a2096c3b083630f4a18bc14880130b160c1c3a881538c86054a0e8cb310552166c840809704b619dc31781e50b16)))) (q (q (ReplayFast.packedGroup 6 0x12430b816d08fe022c0c681db188a05c43c883d707aa1f4c398874f0eae38ac1b080c5010201a43964081821a1ee41208229003e03bc11780e101ba10fc040408b809205b407d81cb06c2031468f406d8c2e297c12f815f047a471414b82570ca20482012c16d004a01246da8d1d1c0a37140c68c450f221cc45ee911706c2031470840258c2e00940454059812e008c30b810f00da016402481171c1636cc11b84450191045e085847f020e04561688d12820f041c0c688050446388a083caff1a45016630b805880db041c036410f94be05340af4107809203fe1688d1c80db0cdc04540258c2e05b411081a31b1a3d0477e872f031a445c086802500da406202cc337020d008606980f500b203fc27084590b26008c01b858700420bf400e40ff820603fc50b81fd1ba503fe081861d025e357207ac0230c3a03d202cc0d3022e045430a80b700b2285c05e831280b301640b680ff04ca35747ba8ec31e1e31143c8873117622f740878f78822f008c30a80f583b603d4088411580a204540079132822b02dc30a80d3015a00c4024812f1a2d04460698154821f0d8428a899e8207040c7d5410b85a23452084c615207a2da4332823d235618fa083c9f3034d03fe0b68187058a00bc17787ae81fb012c198857d20da03ca07bcf9516163c4a079ca07206227a2078c4410c5a281c1b083bb037502c605890c31bfd02ee22180ba81db01246d740eb806203960248dd6817702ec0b29113214643ac316874b102611dc23584e907ee0d9406f8629101a203c87687e507822e34364823321fd03660ed85f48193383c0648e0881af161c65f40d1a31e442c04840cb803646c2064c6c9141e0592061c20f1a3103060258330817b01246e940bb82ca1124188405780ae04aa05ace87142e3612058cf2d03f23702055d0171c1a404c3be900681433a2450b8e08813715cc11240918036045a037c6d9059101ae00d91b880b3182c10c40479f4e0026004802c8073056489e40378c1e164c22c82090b1a09ec049869500d6137c02c8b4080673bdc2448032805b02e4008c011007200da008c011005a006c72b4037805a004430e80d3006e18f469682db1ca900e60168011015a00de0b18165209641dc6ce81bd051e00e2016d065005900d630e80d3013100b6008801b03c206fc7c34011805a004401b8011006a4484730815d0fea11f420f84e708de110c0ad904f14de2b841558303069a01141b08e3707a60c7c694859b034215441d9858318c2173a01bc08901f100d6008808901f2036c72b8011006a02240588ea51d4206fc0cb82230f0e1e840c3816b048a08bc0ea90af051606ca01ac011006a00dc0488e4f01d6061c1118e48806f1684240808922560a6c83686110c5e090415940359cc216840378e41053638b2008c011006a036c73e4035802215f44144011802200b606d8e588023004401a802d0b3e185c12e91b7030a060c0f6818705a60284113402d81b6003c05a815d0fa61fd40188045215a0d1417a807b1c99004601a801120ca026c123802d1c8e39240ff8d2a805b01ec07c4011806a004406d851302f23bdc83b9091008e39346a9814f18ea0f4c024843707de36aa008c0db0156164401a8011032e05748758787086e011c84c823b1b3500462c8859b006a00dc2c5807b0236004401640b584fa011a055c035032e43ac3c38437008e02d403d8d53006e0f4c2c3858b07de00b633f802d0155011e067861f0cfe059c023816a816b391c0968d2a806f00c402282f8806b036c72b8063006a04a406d8031012202ec01b80490c72369201bc091017a02d401b40bd809218e46cd40b5848204a431c867f01563a840be8daa815712040b2815b02f22174055828920ee1d4c84884c702d603cc078841f0c4a02d406c85050ee6205422740bb8b4218e4064409b84ba185c8db819f0cee03b40f682e105a6026c81a40a1845e06dc0b4409b8532089a01ac2c10b421644360837f025200d41fc80f70ea1024606781148117088480140758f921f5409e406381b63952030c6890c1e18fc3b491aa80af162c16d40418b26116484c403b8022018201bc5a100ae2f9a014c59b0c1e2c82010c59308b2183c27091290752457419c91ab0576134c17f869908d900761d4810f0d29002600e830d00c63e0c01080630076033c071801d0bae427407e859b232600247ca801d0052122401b90cf00ea04ec0208f9080eb175c18082690ad60f4c3e3817b07761f2c8378f7716c63e3a020c1cd15b217ec7c740379f2206fc7c782ad1ac100a60038eab2202042c84581bf0bf60d943ac871d20920eec05d80d70f2900262eb8007001204dc52a813b039a3e542eb81370c06414407180070012122456c8f910052065c0ae87870fa605ec54a83d306c246140e0826f09fa136c26e827515b601042d3818719be3842014c0e3000e002418281c106820d8414183bb06961b1c3e5882f018500860318f8300c600ec01080e50052014400e85d700ea065c3c3808b04a608bc01b816b0c7a04ea045c0510bae439c0f182071d6e030405e808a805301d4014402180c600ec03a801d0136028401080510bae439c30d89b31c620a4c1178091006f020c01b40a180c600ec028801d0bae01d408881e30142081c060810a8143007408881e300c6032c01d409b80ea) (ReplayFast.packedGroup 6 0x72c835870b0429008e00180b90002005c1f28ca703fa02e4001801b0456384200bc01b041e003468e81f31a2500360c690aa8003000c000800d0c72018a006c0030172000400686390062072c8b18f78801b18e40b94001801a02e4001802303fa000400b80db1b41008e00180b9001a083c000801703b6458c02a8dfa802f083c02e8295032e1e1c00b818f041a0b8a000c00101861b5c00080c3031a088c6fe401781b6369a000c22b002e06340cb800110c9005e107801701b6344200bcd1f07ca1b02006c0030172006c0128017003601cc00d829500ba00340f38022801b063c121800c804b000c05c801b004a0b446bd4025800602e431c82d10036019a011c01b1bf20a54708400d84163692001c0b7001a000c017808901b6009405480230072083c06d8163104605743fa874f0112110c06f8a21140e18b442e83f70a0e12fc2958021037e088c86c818f150100e61008e328047022401280a9041e036c0b187e302ba1fd40118e0f17d22fac6d180511b66110c5108a070c5a217427384e909d60eec1fb84bf076620341e987db01b238242fd8376804b065c10780db02c6208c3c38089004a013c01f8045140e18b407989e910ba0eec1fb850706c2161c2c1858b09ce12fc29583b3025e00840df822321b205ac0c3818f031208bc05a80390452173c2e88b6b165e084426d8217130d011606d808908823a2c50b8ae10266362201fc0db0112185c0978197041e42dc3c3806d0041009610780db0112105c0118e0f1b46382c02884412146281c27381db07760ecc1e98025039202aa017c00d000602dc8a8802f00a6036c5708001031a04fa017c003001a1e0c57040258c2e04bc06d8023041e382c7078db30f7e00860508d86801b00640018021001a0094069808900f9009603a8611015201e40d7400d8042000c00c815b206e059483b8023004a00bc01f8089019e0b446b081db001a03da01fc61102b640dc0b2907702ba1fd40548069142e35843088d631a76301c221824108de08b402c8d68805f00bc04480ea805f18440b2907700d207f40ae87f51bae37646d78443010e18b4237818706c200bc6ef40258c22056c81b815d226a034c16d8273004a014c50b80d300a201fc308802302da098c0a0804503b6301c6b48241007d00960ae861101a60b6c012815b206e44d40fe80d300a201fc308802302da098c6ec81db180e01141208ddf007f40f439b81c901d20a5c1e982d5014900860018019007e0184010858b00f5008603e80890046008203ec30f15c101ee18d8ae101fa0c3a03ac0c115c101860ad903702ca41dc011861d01a6044403c824102ea2b840d88e2d2236397a01fc0030032057489a80f5007e018404482d115c23e4c0008d0f1ac2044c5a7406180a603d4028807f0046285c010858b025635846b38263017634ea010c15b206e00840a4403f81ea2b84011804901da03946ee80bb1bc100360678089063601d401f8f8f188a165c03081870732003409c828104cd01d60448085037e3e42030c09b10d100fe0c7803e808b163c028831b00c210dc229845704c2039c8be8322804b034c0c780750f0e2122001c00300c6003e00180db001e3a2405c8025044607f40c68da308f234ba012c0b905b23a1a007c00f000e038c06980cf02ba0cdc3e987f5061e06648b2400f804a011403d85890b16184416f816520ee164405c867f162a2d540078559072a05bc03e407b808a02e40b2815b013204bc83b903700f636a423c8d3480f702e4036c1bf02d608bc0108228808b011430b861102ba1fd40368e8f1c6e3a746768e9a80db02e40e58336808b011405c816520ee3a64034c18f10b202ca022c0b90442088c02290ad19190096012861d017202b404c8da8804b02e40df81970f0e42dc0b5822f103e00861208c06800702dc0018021004a3ddc7ba87d1006202f4168808b1ab900960128f87037e083c6ea81db010e32540c68f8508f2357a012c025019e0cdc02481cb00f610f46de847905a2352a012cf83004641447cb8f91037e076c0f78b0d192a3e546b081011f1d000e010802500da000c0ed81fd1bee285c1018d7880b3165c15b4003800601640348a1702e501a61078023032e42dc0b187e31c02380c23e82ab03b61b9c0e38087189e0d842f9867b030e30246fd405983b607f40348df8804f09c40da40038046185c064800314be097c0af82af0516016412c8027142e04848e28650804f08ac01340038006285c30b8081032e04bc0ad815d216e2ecc5db8d4d209e1fd4627847f1aa638ac63a841f07ae0f5426284e916b902060118d8103b62c340df8ffc8007185c0408023018a05743fa81632096065c028801505f2083c001808f0b0e36c40e5824104ee02c434481e8818b185c06240c983b6185c0648069942e35ec0348fea81930b346fc40c581320b2a045c00102b6061c8278b3b1525009e0138dfa810302646e0406d804a040a02cc257052d00960108025016e420402c4069837e2c3202cc09700d201b4107805880db439404b8115012e01440118031039601b423e81070b260b4423e8d1f1a4e348411183270c6a071c0c385871d9d01b6692818d04463892034c097041e03fa012c021016e420404b80d50092009402ccd1b031a088c704402581aa025c02c802300da009403f80490216)) (q (ReplayFast.packedGroup 6 0x8f400b800501a2022c30380c7030e003c2e98399010a14fc033400589e2092c00b8003005a0aa412a81a90b36164402f8004803b13c41258017000600b415482550352166c00e81a10045003600f8003001a166c285401f801a13c4001800d0b36006c125802d0552007c0228551034227cc0ea8021002e007401582711851009630382ef0ba5008600181a10aa2017c022825504960aa405781a90c3a163c345806f00da010c02d868309de04c200fc00d04aa092c001802d055202bc0d4801f0016163c345806f012a016c034805101ce004c04f80bf00ca1a541d9401f80060034125802d055209540d4859b002e007c2c88005807e00742648005019a014475b4005800616442b2838d01221f9c2e5833d165e001200fc00d0496005c001802d055206a430e801f0116003e001801b0c0e003c2e9401f800600340d48255099200940c3801b001a00b403f800303520254019806b075e3adc0a380a700a602dc00d815d04461cc479b8021003e3bca019c0a3014a01348d140258c3a022a011c0170c3a000c00e84c90046022c3a8402380360bbc1ce8405082615948a0401d824a00942e8400f85de0e72001c0230002006c001801d001600cc7b8800f037e0ac477140338036000c00e80ab0c3a026c011807b016d008e000801b000600747e98fbb015600d4704401d8066006c00e8023000600e4805801b00a60574398802d00fe008405b81951de602a489d825b1e6d00e601c80db002900e6019801b0046000c03180b71abe2ef47c240338036007401180031fbe3f84019801500c635e413580b6806701fc01640238006006c7ba801b1f0a3e1c01e8dd4803b000c006c01b000f00047b44003800e00b40118075000e008c00180330142002c30e8079003213c401f8047010e090412a809500a2024c047800d0072039c03583a308a20ce42c08981003a0602019c61d000e13c42b280230016000c03c8033103e09045b4828b012201a41ef808f0076001203cc25b010d00ce1178007004600fc001856500160064278861d011208fc03c824104b6024403483df000a0754019808f8046001c278803f082e012404e80ed011e345c1518dbc811318740234003800e000c011403380f600cc4bd8821012d00e610381ac806737246908e1b00663892011c039003202240318022811300d46e940239aba3dec0ff8f78800f001c000802300320264044802f05623db477385fb0409022601c80070002008c0b290770032018c05981bf011102ce0568fcc81130ac47728a691a7d001e00c803900023dc4005860f1f963f340ff8d71000e01ea01cc08900023db405a80890166006401681bf0c3a02ec01c8e308177013403184f1003602ec0208d5081773e6c0a0855a816b083c6ec80898c3a0222008c0111ca502ce10780b3005a01446ed805700823592059c0011edd02c60178fa8808f0bdc17f8297008d02ae01f802c8153207c11780c6806f25dc42a8090801f0c6c00d8417001e00da050c01b03f502760248dde807b070c01e409b80361e0a04cc1271ee5025e0de81b4812b25dc0a5408f9bb202b47c7408d82ca41dc0e283bd0ebe05ac31381ce811715942b98084804b10443034007800e0092044c00705c9021e00381488043001c0104085800e032a040c007013101f600382da80f7001c1104079800e1cda03ac007012d01ce00390ae80db001c8de4069800e41f2033c007218d018e0038a1680c3001c5c7405d800e069a02dc0070c1e114c32284d50861016601f802280af001c31e40558b06035a023c00714a101160038a17005901060038056807f001c840403b83aa07c2003c0d30012010401f803b0002033c07180071e1a3da402280271ba241543cf88351ede411c0e18a750bda17944299056808b033c0008f0d008200fc01d8f6901c60232020c03b011200047b3403f800200fc0138030807f00ec044800104363d9a01dc0010076034c7b5403b81a60022012c049009600946f84037808e006c7d240278092374200ec1d5004d002e00e845901a600fc11e8b09006e1a743078593001603e48ae828d0dc1002e22c801d1612164c30780d3007e08f401b869d2356457439e918f021218fc331858d09aa002c04a853f08d200ec1d6853b01d20ce400283610182212a005c01d007e08bc069803b0036002c4f9878303bd007622c803f047a2c2401b869d0c1e164c00e856b09aa1b8431f401d88b2463c01b869d003900fe22c918f0c1e164c323855316d100de069803f006e024c02280410b8e183c2c9845909c210c41d484f9075a00b419c86f10c110116020803f057a00da00ec59308b2007401b404180023dcc01fc459023e010402d4039845e055a017c1bf1319009650b8e528047036c729401795f221dc34b4015805a0004729400d80a22f32001c3250059000605c80010006005400b80db02ba008c00680890c7a021c6468599020a34a2011c0310092072c6d387290b321f0200bc0150006036c00d8e58802b02e40008003002a005c0448a1720b6065c3c390b707ca03c40f982d11a92351c0ed81bf02ea0c840b540178006005405c80010036005c50b82d1032e1e843c38d431b1a06fc84381db02d606cc3858d8e802f006c04e4015800602e40008017002a008c04481970f0e07cc1f2907d194e03c40fe819b1b72) (q (ReplayFast.packedGroup 4 0x3d9a004c0310096004401f8026800b002c0df800902ba1fd46e88ec1009e110c0028a21140e217402584e7077611a400883b300ee018c1e980071daa356a005c0031ed50026024808d0015001e0018009000d00360018008800b055c158800504f1002e7b8861100f500167b8822f051601ca001c003000a40f440f800b0b361302005c001000a40f41458071001a001440f822f0026059483b800f00163f3455a8018801f003c002861d010d00561078df48027394c028800d000a207c11780410026020c00c4013800a40f41458d7500c6009c0588278801f001481e828b001a049c030814300290016000800d000a004c00780190c3a015c0408df48027003400c81bf0c3a004c00a804b00b9004e1078005001e018c6e8400f800a356c00781a50019003e00780051ecd003e000800d0032002c0028f710c3a02b4017827d22363b9c076807a800b000c00d81a909e20954125802d055202bc0078b69006e0014005858f00520084037805b00d201440738013013e1fcc05f8177073a0152002c00309e21874125800d0032005c002801d003e061c0d0800d000616940b2822320ee3ad461b8f0500fa351a00fc003005a0aa427881a90b06187400180510232022c0128694801f0954125800309e200b415480af001a00640d4861d045e) (ReplayFast.packedGroup 2 0x2003405c800b000a000c02c8fcc800700c4002800b0012001c001804b0022018c6ba82cf1dcd002e00280148013083c0028df5041e000c0028ee7000a015c6ba8cbd197205e484886391f9a110c0c88a21140e21741b5836d0a0e14ac51c400380063f5c002c009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34596 : (runProg 6 (evenMask 217) (s34596,get4 s34596 0) p34596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h21 h50 h51 h55 h57 h67 h74 h77 h82 h85 h89 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s34596 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3719,Z7776,(R u1 Z14 1)⟩,⟨(R u32 Z1219 32),Z5069,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),(R (R Z6112 u13 13) u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2885,Z6999,Z2885,Z2885⟩⟩,⟨⟨Z302,Z3886,Z302,Z302⟩,⟨(R u96 Z1451 96),Z5405,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2205,(R (R (R Z6332 u13 13) u77 77) u118 118),Z2205,Z2205⟩,⟨Z3074,Z7135,Z3074,Z3074⟩⟩,⟨⟨Z557,Z4395,Z557,Z557⟩,⟨(R u96 Z1649 96),Z5557,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2344 u77 77),Z6668,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7276 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4802,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1848,Z5848,Z1848,Z1848⟩,⟨(R u113 Z2506 113),Z6847,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,(R (R Z7452 u13 13) u77 77),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3771,(R Z7824 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R u89 Z1292 89),Z5128,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2110,Z6162,Z2110,Z2110⟩,⟨Z2958,Z7026,Z2958,Z2958⟩⟩,⟨⟨(R Z349 u67 67),Z4067,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1523 32),Z5435,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2228,(R Z6380 u82 82),Z2228,Z2228⟩,⟨Z3109,(R Z7165 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R Z617 u74 74),Z4551,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5585,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2386 112),(R Z6726 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3331,(R Z7314 u82 82),Z3331,Z3331⟩⟩,⟨⟨Z1025,Z4828,Z1025,Z1025⟩,⟨Z1870,Z5956,Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z6891,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3525,(R (R (R Z7482 u13 13) u77 77) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3827,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1360,Z5263,Z1360,Z1360⟩,⟨Z2144,(R Z6210 u74 74),Z2144,Z2144⟩,⟨Z2994,(R (R Z7053 u13 13) u77 77),Z2994,Z2994⟩⟩,⟨⟨Z385,Z4195,Z385,Z385⟩,⟨(R u96 Z1561 96),Z5469,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2248 48),Z6440,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3155,(R (R (R Z7189 u13 13) u74 74) u77 77),Z3155,Z3155⟩⟩,⟨⟨Z749,Z4679,Z749,Z749⟩,⟨(R Z1763 u97 97),Z5697,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2429 112),(R Z6755 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3393,(R Z7378 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u21 Z1104 21),Z4936,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1948 u37 37),Z6006,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2670,Z6922,Z2670,Z2670⟩,⟨Z3632,(R (R Z7547 u82 82) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z284,Z3863,Z284,Z284⟩,⟨Z1404,Z5314,Z1404,Z1404⟩,⟨(R Z2184 u74 74),Z6288,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3032,(R (R Z7080 u13 13) u77 77),Z3032,Z3032⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4327,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1607 96),Z5501,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2286 112),Z6578,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3208 u118 118),(R Z7217 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4751,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z5778,Z1818,Z1818⟩,⟨(R u112 Z2472 112),(R (R Z6786 u13 13) u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3437,(R (R (R Z7408 u13 13) u77 77) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u55 Z1167 55),Z5001,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2010,Z6052,Z2010,Z2010⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6945 u13 13) u77 77),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3660,(R Z7736 u118 118),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,Z7781,(R u65 Z28 65)⟩,⟨(R u96 Z1235 96),Z5088,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),Z6134,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2892 u118 118),(R Z7004 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z315,Z3995,Z315,Z315⟩,⟨(R u96 Z1458 96),Z5417,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2209,(R (R Z6344 u13 13) u77 77),Z2209,Z2209⟩,⟨Z3080,(R Z7140 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R Z564 u67 67),Z4411,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1653 96),Z5564,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2351 48),(R Z6688 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3317,(R (R Z7285 u74 74) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z990,Z4807,Z990,Z990⟩,⟨Z1853,Z5859,Z1853,Z1853⟩,⟨(R u113 Z2512 113),Z6853,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,(R (R Z7458 u13 13) u77 77),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z179,Z3794,Z7831,Z179⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5192,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2122,(R Z6172 u74 74),Z2122,Z2122⟩,⟨(R (R Z2967 u50 50) u57 57),Z7035,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z354,Z4107,Z354,Z354⟩,⟨(R u32 Z1533 32),Z5439,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2232,(R Z6398 u82 82),Z2232,Z2232⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7173 u13 13) u74 74) u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z695 u13 13),Z4583,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1751,Z5649,Z1751,Z1751⟩,⟨Z2401,(R Z6731 u74 74),Z2401,Z2401⟩,⟨Z3339,Z7355,Z3339,Z3339⟩⟩,⟨⟨(R Z1039 u82 82),Z4865,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1905 101),(R Z5964 u74 74),(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2646,(R Z6896 u118 118),Z2646,Z2646⟩,⟨Z3572,(R (R Z7496 u82 82) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3842,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1381 u25 25),Z5269,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2156,(R Z6228 u74 74),Z2156,Z2156⟩,⟨Z2998,(R Z7063 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z403,Z4239,Z403,Z403⟩,⟨(R u32 Z1576 32),Z5476,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2255 48),Z6536,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3163,(R (R (R Z7196 u13 13) u74 74) u77 77),Z3163,Z3163⟩⟩,⟨⟨(R Z772 u77 77),Z4703,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5707,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2433 112),(R Z6761 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3399,Z7386,Z3399,Z3399⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4953,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1955 101),Z6020,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2674,(R Z6927 u118 118),Z2674,Z2674⟩,⟨Z3641,Z7590,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z288,Z3869,Z288,Z288⟩,⟨(R u32 Z1419 32),Z5334,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,(R (R Z6300 u13 13) u77 77),Z2189,Z2189⟩,⟨Z3042,(R Z7088 u82 82),Z3042,Z3042⟩⟩,⟨⟨Z519,Z4343,Z519,Z519⟩,⟨(R u32 Z1629 32),Z5506,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2301,Z6592,Z2301,Z2301⟩,⟨(R u55 Z3225 55),(R Z7248 u74 74),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4760,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z5807,Z1828,Z1828⟩,⟨(R u112 Z2476 112),(R (R Z6791 u13 13) u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3454,(R (R Z7414 u13 13) u77 77),Z3454,Z3454⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5020,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2021,Z6065,Z2021,Z2021⟩,⟨(R u55 Z2795 55),(R Z6953 u82 82),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3683,Z7748,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3760,(R Z7788 u118 118),(R u65 Z68 65)⟩,⟨(R u96 Z1242 96),Z5100,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),Z6146,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7016,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z334,Z4027,Z334,Z334⟩,⟨(R (R Z1489 u13 13) u25 25),Z5424,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2214,(R Z6352 u82 82),Z2214,Z2214⟩,⟨Z3092,(R Z7153 u118 118),Z3092,Z3092⟩⟩,⟨⟨Z588,Z4455,Z588,Z588⟩,⟨(R u96 Z1657 96),Z5574,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2362 48),Z6713,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3321,(R (R Z7298 u13 13) u77 77),Z3321,Z3321⟩⟩,⟨⟨Z999,Z4811,Z999,Z999⟩,⟨Z1858,Z5865,Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z6867,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,(R (R (R Z7469 u13 13) u77 77) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z183,Z3811,Z183,Z183⟩,⟨Z1321,Z5217,Z1321,Z1321⟩,⟨(R Z2133 u97 97),(R (R (R Z6176 u13 13) u74 74) u77 77),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2978,(R Z7040 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z365,Z4131,Z365,Z365⟩,⟨(R u96 Z1547 96),Z5453,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2237,Z6422,Z2237,Z2237⟩,⟨Z3137,(R Z7179 u74 74),Z3137,Z3137⟩⟩,⟨⟨(R Z721 u77 77),Z4619,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1755,Z5671,Z1755,Z1755⟩,⟨(R u48 Z2405 48),Z6741,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3357,Z7360,Z3357,Z3357⟩⟩,⟨⟨(R u21 Z1045 21),Z4900,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u101 (R Z1918 u97 97) 101),Z5980,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6907 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3613,(R (R Z7526 u82 82) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3852,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1394,Z5302,Z1394,Z1394⟩,⟨Z2164,Z6257,Z2164,Z2164⟩,⟨Z3009,(R (R (R Z7068 u13 13) u77 77) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z447 65),Z4259,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1599 96),Z5486,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2269 112),(R Z6552 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3184,(R (R (R Z7201 u13 13) u74 74) u77 77),Z3184,Z3184⟩⟩,⟨⟨Z777,Z4719,Z777,Z777⟩,⟨Z1797,Z5748,Z1797,Z1797⟩,⟨(R u112 Z2437 112),Z6773,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3420,(R Z7391 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4969,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R Z1976 u118 118),Z6040,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2678,(R (R Z6933 u13 13) u77 77),Z2678,Z2678⟩,⟨Z3647,Z7598,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z293,Z3875,Z293,Z293⟩,⟨(R u32 Z1430 32),Z5353,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2197,(R (R Z6314 u13 13) u77 77),Z2197,Z2197⟩,⟨Z3047,Z7097,Z3047,Z3047⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4359,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1640 32),Z5534,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R Z2319 u13 13) u37 37),(R Z6636 u118 118),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3260,(R Z7259 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4775,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1839,Z5816,Z1839,Z1839⟩,⟨(R u112 Z2480 112),Z6808,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3460,(R (R Z7420 u13 13) u77 77),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5046,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2035 48),Z6076,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6961,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3699,Z7753,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3764,(R Z7818 u118 118),Z159⟩,⟨(R u89 Z1281 89),Z5106,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2084,(R Z6151 u118 118),Z2084,Z2084⟩,⟨(R u113 Z2936 113),Z7021,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z341,Z4043,Z341,Z341⟩,⟨Z1519,Z5431,Z1519,Z1519⟩,⟨Z2224,(R Z6368 u82 82),Z2224,Z2224⟩,⟨Z3103,(R Z7158 u118 118),Z3103,Z3103⟩⟩,⟨⟨(R Z612 u74 74),Z4511,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5580,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2376 112),Z6721,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3325,(R (R Z7305 u13 13) u77 77),Z3325,Z3325⟩⟩,⟨⟨Z1021,Z4817,Z1021,Z1021⟩,⟨Z1864,Z5872,Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z6884 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3519,(R (R (R Z7474 u13 13) u77 77) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z187,Z3820,Z187,Z187⟩,⟨(R Z1330 u25 25),Z5231,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2138,(R Z6198 u74 74),Z2138,Z2138⟩,⟨Z2990,(R (R Z7048 u74 74) u118 118),Z2990,Z2990⟩⟩,⟨⟨Z379,Z4163,Z379,Z379⟩,⟨(R u96 Z1557 96),Z5462,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2241,(R Z6429 u118 118),Z2241,Z2241⟩,⟨Z3147,(R Z7185 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R Z745 u13 13),Z4643,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R Z1759 u97 97),Z5687,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2409 48),(R Z6748 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,Z7367,Z3384,Z3384⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4927,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u101 (R Z1923 u97 97) 101),Z5992,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨Z2663,(R Z6914 u74 74),Z2663,Z2663⟩,⟨Z3617,(R Z7533 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z263,Z3859,Z263,Z263⟩,⟨(R u89 Z1399 89),Z5308,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2170,Z6267,Z2170,Z2170⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7075 u13 13) u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z4303,Z475,Z475⟩,⟨(R u96 Z1603 96),Z5495,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2279 112),Z6573,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3203,(R (R Z7208 u74 74) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4734,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5764,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2462 48),(R (R (R Z6779 u13 13) u77 77) u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3430,(R (R (R Z7402 u13 13) u77 77) u82 82),Z3430,Z3430⟩⟩,⟨⟨(R u21 Z1160 21),Z4992,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u55 Z1996 55),(R (R Z6044 u13 13) u77 77),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2748,(R (R Z6940 u13 13) u77 77),Z2748,Z2748⟩,⟨Z3653,Z7615,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z297,Z3881,Z297,Z297⟩,⟨(R u96 Z1444 96),Z5378,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2201,(R (R Z6324 u13 13) u77 77),Z2201,Z2201⟩,⟨Z3051,Z7104,Z3051,Z3051⟩⟩,⟨⟨Z544,Z4375,Z544,Z544⟩,⟨(R u96 Z1645 96),Z5543,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u101 Z2332 101),Z6652,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7264 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z969,Z4785,Z969,Z969⟩,⟨Z1844,Z5833,Z1844,Z1844⟩,⟨(R u112 Z2484 112),Z6839,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3465,(R (R Z7447 u13 13) u77 77),Z3465,Z3465⟩⟩,⟨⟨(R u32 Z1210 32),Z5062,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),(R Z6102 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2840,Z6994,Z2840,Z2840⟩,⟨Z3708,(R Z7760 u118 118),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3733,(R Z7777 u118 118),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1221 32),Z5071,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),(R Z6114 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2887 u118 118) u119 119),Z7000,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z308,Z3975,Z308,Z308⟩,⟨(R u96 Z1452 96),Z5407,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2206,(R (R Z6338 u13 13) u77 77),Z2206,Z2206⟩,⟨Z3075,Z7136,Z3075,Z3075⟩⟩,⟨⟨(R Z559 u67 67),Z4399,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1650 96),Z5560,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2348,Z6672,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7277 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4803,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1850,Z5849,Z1850,Z1850⟩,⟨(R u113 Z2507 113),Z6849,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,(R (R Z7454 u13 13) u77 77),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3773,(R Z7825 u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R u89 Z1293 89),Z5137,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2113,Z6164,Z2113,Z2113⟩,⟨Z2959,(R Z7028 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R Z351 u67 67),Z4071,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1530 32),Z5436,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2229,(R (R Z6384 u82 82) u118 118),Z2229,Z2229⟩,⟨Z3115,(R Z7166 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z671,Z4559,Z671,Z671⟩,⟨(R (R Z1737 u2 2) u50 50),Z5586,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2387 112),Z6728,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3333,(R Z7317 u82 82),Z3333,Z3333⟩⟩,⟨⟨(R Z1036 u82 82),Z4848,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1899 101),Z5958,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2626 u119 119),Z6892,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3528,(R Z7491 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3828,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1368,Z5264,Z1368,Z1368⟩,⟨Z2145,(R Z6212 u74 74),Z2145,Z2145⟩,⟨Z2995,(R Z7054 u82 82),Z2995,Z2995⟩⟩,⟨⟨Z386,Z4199,Z386,Z386⟩,⟨(R u32 Z1573 32),Z5470,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2249 48),Z6444,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3156,(R (R (R Z7192 u13 13) u74 74) u77 77),Z3156,Z3156⟩⟩,⟨⟨Z767,Z4687,Z767,Z767⟩,⟨Z1765,Z5702,Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R Z6757 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3394,Z7380,Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1105 21),Z4938,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1950,Z6008,Z1950,Z1950⟩,⟨Z2671,Z6923,Z2671,Z2671⟩,⟨Z3633,(R Z7549 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z285,Z3864,Z285,Z285⟩,⟨Z1406,Z5330,Z1406,Z1406⟩,⟨(R Z2185 u74 74),(R (R (R Z6294 u13 13) u77 77) u82 82),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3033,(R (R Z7081 u13 13) u77 77),Z3033,Z3033⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4331,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1608 96),Z5502,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2287 112),Z6580,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3210 u118 118),(R Z7218 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z894,Z4753,Z894,Z894⟩,⟨Z1819,Z5785,Z1819,Z1819⟩,⟨(R u112 Z2473 112),(R (R Z6787 u13 13) u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3439,(R (R (R Z7409 u13 13) u77 77) u82 82),Z3439,Z3439⟩⟩,⟨⟨Z1180,Z5002,Z1180,Z1180⟩,⟨(R u101 Z2014 101),Z6062,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6949 u82 82),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3672,Z7738,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3756,(R Z7782 u118 118),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1236 96),Z5089,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z6136,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2921 113),Z7006,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z320,Z3999,Z320,Z320⟩,⟨Z1466,Z5418,Z1466,Z1466⟩,⟨Z2210,(R (R Z6346 u13 13) u77 77),Z2210,Z2210⟩,⟨Z3081,Z7142,Z3081,Z3081⟩⟩,⟨⟨Z565,Z4415,Z565,Z565⟩,⟨(R u96 Z1654 96),Z5565,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2352 48),Z6704,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,(R (R (R Z7293 u13 13) u77 77) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z991,Z4808,Z991,Z991⟩,⟨Z1854,Z5861,Z1854,Z1854⟩,⟨(R u113 Z2515 113),Z6863,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,(R (R Z7459 u13 13) u77 77),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z180,Z3799,Z7832,Z180⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5194,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2125,(R (R (R Z6173 u13 13) u74 74) u77 77),Z2125,Z2125⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7037 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z356,Z4111,Z356,Z356⟩,⟨(R u32 Z1534 32),Z5440,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2233,(R Z6400 u82 82),Z2233,Z2233⟩,⟨Z3132,(R (R Z7174 u74 74) u82 82),Z3132,Z3132⟩⟩,⟨⟨Z697,Z4587,Z697,Z697⟩,⟨Z1752,Z5652,Z1752,Z1752⟩,⟨(R u48 Z2402 48),Z6732,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,Z7356,Z3341,Z3341⟩⟩,⟨⟨Z1040,Z4866,Z1040,Z1040⟩,⟨(R u101 Z1906 101),(R (R Z5970 u13 13) u77 77),(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨Z2647,Z6899,Z2647,Z2647⟩,⟨Z3578,(R Z7522 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3847,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u89 Z1388 89),Z5277,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2157,(R Z6232 u74 74),Z2157,Z2157⟩,⟨Z2999,Z7065,Z2999,Z2999⟩⟩,⟨⟨Z404,Z4247,Z404,Z404⟩,⟨(R u32 Z1577 32),Z5480,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2259 48),Z6544,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3166,(R (R (R (R Z7197 u13 13) u74 74) u77 77) u118 118),Z3166,Z3166⟩⟩,⟨⟨(R Z773 u77 77),Z4707,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5721,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2434 112),(R (R Z6764 u13 13) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3412,Z7387,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4956,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z1957 101),Z6030,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2675,Z6929,Z2675,Z2675⟩,⟨Z3642,Z7591,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z289,Z3870,Z289,Z289⟩,⟨(R u32 Z1420 32),Z5336,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2191,(R (R Z6310 u13 13) u77 77),Z2191,Z2191⟩,⟨Z3044,(R (R Z7090 u82 82) u118 118),Z3044,Z3044⟩⟩,⟨⟨Z522,Z4347,Z522,Z522⟩,⟨(R u32 Z1631 32),Z5508,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2307,Z6596,Z2307,Z2307⟩,⟨Z3234,(R Z7250 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4767,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1831,Z5809,Z1831,Z1831⟩,⟨(R u112 Z2477 112),(R (R Z6792 u13 13) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3455,(R (R Z7416 u13 13) u77 77),Z3455,Z3455⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5028,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2028 u119 119),Z6067,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 Z2796 55),(R Z6956 u82 82),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3684,(R Z7749 u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3761,(R Z7789 u118 118),(R (R Z87 u74 74) u82 82)⟩,⟨(R u96 Z1244 96),Z5101,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),Z6148,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2930 113),(R Z7017 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z335,Z4031,Z335,Z335⟩,⟨(R u89 Z1499 89),Z5427,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2217,(R Z6362 u82 82),Z2217,Z2217⟩,⟨Z3099,Z7155,Z3099,Z3099⟩⟩,⟨⟨Z590,Z4463,Z590,Z590⟩,⟨(R u96 Z1658 96),Z5576,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),(R Z6714 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3322,(R (R Z7300 u13 13) u77 77),Z3322,Z3322⟩⟩,⟨⟨Z1001,Z4812,Z1001,Z1001⟩,⟨Z1859,Z5868,Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z6868,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3506,(R (R Z7471 u13 13) u77 77),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z184,Z3813,Z184,Z184⟩,⟨Z1323,Z5223,Z1323,Z1323⟩,⟨(R Z2134 u97 97),(R Z6182 u74 74),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2984,(R Z7044 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z366,Z4135,Z366,Z366⟩,⟨(R u96 Z1548 96),Z5454,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2238,Z6424,Z2238,Z2238⟩,⟨Z3139,(R Z7181 u74 74),Z3139,Z3139⟩⟩,⟨⟨(R Z723 u74 74),Z4631,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1756,Z5679,Z1756,Z1756⟩,⟨(R u48 Z2406 48),Z6742,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3359,Z7361,Z3359,Z3359⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4903,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5989,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6908 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3614,(R Z7528 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1395,Z5303,Z1395,Z1395⟩,⟨Z2165,Z6259,Z2165,Z2165⟩,⟨Z3018,(R (R Z7069 u13 13) u77 77),Z3018,Z3018⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4275,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1600 96),Z5487,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2273 112),Z6560,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3190,(R (R Z7202 u74 74) u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4723,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1799,Z5749,Z1799,Z1799⟩,⟨(R u48 Z2456 48),Z6776,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3424,Z7395,Z3424,Z3424⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4971,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1977,(R (R Z6041 u13 13) u77 77),Z1977,Z1977⟩,⟨Z2679,(R (R Z6936 u13 13) u77 77),Z2679,Z2679⟩,⟨Z3649,(R Z7600 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z294,Z3877,Z294,Z294⟩,⟨(R u32 Z1431 32),Z5359,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2198,(R (R Z6315 u13 13) u77 77),Z2198,Z2198⟩,⟨Z3048,Z7098,Z3048,Z3048⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4363,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1642 32),Z5538,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u101 Z2326 101),Z6642,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R Z3261 u119 119),(R (R Z7260 u74 74) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4780,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1840,Z5824,Z1840,Z1840⟩,⟨(R u112 Z2481 112),Z6811,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3462,(R (R Z7422 u13 13) u77 77),Z3462,Z3462⟩⟩,⟨⟨(R u32 Z1203 32),Z5053,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),Z6080,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6964,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3703,(R Z7754 u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3765,Z7820,Z160⟩,⟨(R u89 Z1283 89),Z5107,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6152 u118 118),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7022 u118 118),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z346,Z4047,Z346,Z346⟩,⟨(R u32 Z1520 32),Z5432,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2225,(R Z6374 u82 82),Z2225,Z2225⟩,⟨Z3104,Z7160,Z3104,Z3104⟩⟩,⟨⟨(R Z613 u74 74),Z4523,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1712,Z5581,Z1712,Z1712⟩,⟨(R u112 Z2377 112),Z6722,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3326,(R (R Z7306 u13 13) u77 77),Z3326,Z3326⟩⟩,⟨⟨Z1022,Z4818,Z1022,Z1022⟩,⟨Z1865,Z5874,Z1865,Z1865⟩,⟨(R u113 Z2605 113),Z6885,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3521,(R (R Z7477 u13 13) u77 77),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3821,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u89 Z1337 89),Z5254,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2139,(R Z6200 u74 74),Z2139,Z2139⟩,⟨Z2991,(R Z7050 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z380,Z4175,Z380,Z380⟩,⟨(R u96 Z1558 96),Z5463,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2242,(R Z6430 u118 118),Z2242,Z2242⟩,⟨Z3152,(R Z7186 u74 74),Z3152,Z3152⟩⟩,⟨⟨(R Z746 u13 13),Z4647,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R Z1760 u97 97),Z5692,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2410 48),(R (R (R Z6749 u13 13) u74 74) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,Z7368,Z3385,Z3385⟩⟩,⟨⟨Z1095,Z4929,Z1095,Z1095⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨Z2664,(R Z6916 u74 74),Z2664,Z2664⟩,⟨Z3618,(R (R Z7534 u82 82) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z267,Z3860,Z267,Z267⟩,⟨(R u89 Z1400 89),Z5309,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2176,Z6268,Z2176,Z2176⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7076 u13 13) u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z478,Z4311,Z478,Z478⟩,⟨(R u96 Z1604 96),Z5496,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2280 112),Z6574,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3205 u118 118),(R (R Z7209 u74 74) u82 82),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4737,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5767,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u48 Z2463 48),(R (R Z6780 u13 13) u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3433,(R (R (R Z7404 u13 13) u77 77) u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z4996,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R Z1999 u37 37),(R Z6046 u82 82),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2749,(R (R (R Z6941 u13 13) u77 77) u118 118),Z2749,Z2749⟩,⟨Z3654,Z7617,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z298,Z3882,Z298,Z298⟩,⟨(R u96 Z1445 96),Z5381,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2202,(R (R Z6326 u13 13) u77 77),Z2202,Z2202⟩,⟨Z3052,Z7128,Z3052,Z3052⟩⟩,⟨⟨Z545,Z4383,Z545,Z545⟩,⟨(R u96 Z1646 96),Z5547,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2333,(R Z6656 u118 118),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7272 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z971,Z4791,Z971,Z971⟩,⟨Z1845,Z5834,Z1845,Z1845⟩,⟨(R u112 Z2485 112),Z6841,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3467,(R (R (R Z7448 u13 13) u77 77) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u32 Z1215 32),Z5063,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),(R Z6104 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u55 Z2841 55),Z6995,(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3710,(R Z7761 u118 118),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7779,(R u65 Z20 65)⟩,⟨(R u96 Z1229 96),Z5074,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),Z6118,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2888 u118 118) u119 119),Z7002,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z309,Z3987,Z309,Z309⟩,⟨(R u96 Z1456 96),Z5414,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2207,(R (R Z6340 u13 13) u77 77),Z2207,Z2207⟩,⟨Z3077,Z7138,Z3077,Z3077⟩⟩,⟨⟨(R Z560 u67 67),Z4403,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1651 96),Z5562,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2349 48),(R Z6680 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7278 u74 74) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4805,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1851,Z5852,Z1851,Z1851⟩,⟨(R u113 Z2508 113),Z6850,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R (R Z7455 u13 13) u77 77),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3774,(R Z7826 u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5164,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2116,Z6166,Z2116,Z2116⟩,⟨Z2962,(R Z7029 u118 118),Z2962,Z2962⟩⟩,⟨⟨(R Z352 u67 67),Z4083,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1531 32),Z5437,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2230,(R Z6392 u82 82),Z2230,Z2230⟩,⟨Z3121,Z7170,Z3121,Z3121⟩⟩,⟨⟨(R Z692 u13 13),Z4575,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1749,Z5597,Z1749,Z1749⟩,⟨(R u112 Z2388 112),Z6729,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3335,Z7322,Z3335,Z3335⟩⟩,⟨⟨(R Z1037 u82 82),Z4860,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1900 101),(R Z5962 u74 74),(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2628,Z6894,Z2628,Z2628⟩,⟨Z3564,(R Z7492 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z194,Z3830,Z194,Z194⟩,⟨Z1377,Z5266,Z1377,Z1377⟩,⟨Z2146,(R (R Z6216 u74 74) u118 118),Z2146,Z2146⟩,⟨Z2996,Z7058,Z2996,Z2996⟩⟩,⟨⟨Z400,Z4219,Z400,Z400⟩,⟨(R u32 Z1574 32),Z5472,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2253 48),Z6448,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3157,(R (R (R Z7193 u13 13) u74 74) u77 77),Z3157,Z3157⟩⟩,⟨⟨Z768,Z4691,Z768,Z768⟩,⟨Z1770,Z5704,Z1770,Z1770⟩,⟨(R u112 Z2431 112),(R Z6758 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3395,Z7381,Z3395,Z3395⟩⟩,⟨⟨Z1114,Z4940,Z1114,Z1114⟩,⟨(R u101 Z1951 101),(R Z6012 u118 118),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2672,Z6925,Z2672,Z2672⟩,⟨Z3635,(R Z7551 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z286,Z3866,Z286,Z286⟩,⟨Z1411,Z5332,Z1411,Z1411⟩,⟨(R Z2186 u74 74),(R (R (R Z6296 u13 13) u77 77) u82 82),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3035,(R Z7082 u82 82),Z3035,Z3035⟩⟩,⟨⟨Z512,Z4335,Z512,Z512⟩,⟨(R u32 Z1627 32),Z5504,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2292,(R Z6584 u118 118),Z2292,Z2292⟩,⟨Z3211,(R Z7221 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4754,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1821,Z5787,Z1821,Z1821⟩,⟨(R u112 Z2474 112),(R (R (R Z6788 u13 13) u77 77) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3451,(R (R (R Z7410 u13 13) u77 77) u82 82),Z3451,Z3451⟩⟩,⟨⟨Z1191,Z5014,Z1191,Z1191⟩,⟨(R u101 Z2016 101),Z6063,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6950 u82 82),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3675,Z7739,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3758,Z7784,(R u65 Z62 65)⟩,⟨(R u96 Z1238 96),Z5095,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z6142,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),Z7007,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z323 u3 3),Z4019,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u21 Z1475 21),Z5422,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2211,(R (R Z6348 u13 13) u77 77),Z2211,Z2211⟩,⟨Z3086,Z7144,Z3086,Z3086⟩⟩,⟨⟨Z567,Z4419,Z567,Z567⟩,⟨(R u96 Z1655 96),Z5570,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),Z6708,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3319,(R (R Z7294 u13 13) u77 77),Z3319,Z3319⟩⟩,⟨⟨Z992,Z4809,Z992,Z992⟩,⟨Z1856,Z5862,Z1856,Z1856⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6864 u118 118),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3501,(R (R Z7460 u13 13) u77 77),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z181,Z3800,(R Z7835 u118 118),Z181⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5200,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R Z2130 u97 97),(R (R (R Z6174 u13 13) u74 74) u77 77),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7038 u13 13) u74 74) u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z357,Z4119,Z357,Z357⟩,⟨(R u32 Z1535 32),Z5441,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2235,Z6410,Z2235,Z2235⟩,⟨Z3133,(R Z7175 u74 74),Z3133,Z3133⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4607,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨Z1753,Z5668,Z1753,Z1753⟩,⟨(R u48 Z2403 48),(R (R Z6733 u13 13) u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3351,(R Z7357 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R Z1041 u82 82),Z4868,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1911 101),(R Z5976 u82 82),(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2648,(R Z6901 u74 74),Z2648,Z2648⟩,⟨Z3589,(R Z7524 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1389 89),Z5292,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2158,(R (R Z6234 u13 13) u77 77),Z2158,Z2158⟩,⟨Z3005,Z7066,Z3005,Z3005⟩⟩,⟨⟨Z405,Z4251,Z405,Z405⟩,⟨(R u32 Z1578 32),Z5483,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2260 48),Z6546,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3181,(R (R (R Z7199 u13 13) u74 74) u77 77),Z3181,Z3181⟩⟩,⟨⟨(R Z774 u77 77),Z4711,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5728,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2435 112),Z6769,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3417,(R Z7389 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4959,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z1959 101),Z6032,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2676,Z6930,Z2676,Z2676⟩,⟨Z3644,(R Z7592 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z290,Z3873,Z290,Z290⟩,⟨(R u32 Z1425 32),Z5337,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2192,(R (R Z6311 u13 13) u77 77),Z2192,Z2192⟩,⟨Z3045,(R Z7092 u82 82),Z3045,Z3045⟩⟩,⟨⟨Z531,Z4351,Z531,Z531⟩,⟨(R u32 Z1633 32),Z5526,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2316 u37 37),Z6600,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R Z3258 u119 119),(R (R Z7252 u74 74) u118 118),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z936,Z4769,Z936,Z936⟩,⟨Z1833,Z5813,Z1833,Z1833⟩,⟨(R u112 Z2478 112),(R Z6796 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3456,(R (R Z7417 u13 13) u77 77),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5036,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2030,Z6068,Z2030,Z2030⟩,⟨(R u55 Z2797 55),(R Z6957 u82 82),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3688,Z7751,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3762,(R Z7790 u118 118),Z141⟩,⟨(R u96 Z1245 96),Z5104,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),(R Z6149 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2933 113),Z7019,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z336,Z4035,Z336,Z336⟩,⟨(R u89 Z1505 89),Z5429,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2218,(R Z6364 u82 82),Z2218,Z2218⟩,⟨Z3100,Z7156,Z3100,Z3100⟩⟩,⟨⟨Z591,Z4483,Z591,Z591⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5577,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2364 48),Z6715,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3323,(R (R Z7301 u13 13) u77 77),Z3323,Z3323⟩⟩,⟨⟨Z1005,Z4815,Z1005,Z1005⟩,⟨Z1860,Z5870,Z1860,Z1860⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z6869 u118 118),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3514,(R (R Z7472 u13 13) u77 77),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z185,Z3816,Z185,Z185⟩,⟨Z1324,Z5225,Z1324,Z1324⟩,⟨(R Z2135 u97 97),(R Z6184 u74 74),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2988,(R Z7046 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z377,Z4139,Z377,Z377⟩,⟨(R u96 Z1549 96),Z5459,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2239,Z6426,Z2239,Z2239⟩,⟨Z3141,(R Z7182 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z724,Z4635,Z724,Z724⟩,⟨Z1757,Z5681,Z1757,Z1757⟩,⟨(R u48 Z2407 48),(R Z6743 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3375,Z7363,Z3375,Z3375⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4911,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u101 (R Z1920 u97 97) 101),Z5990,(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨Z2659,(R Z6910 u74 74),Z2659,Z2659⟩,⟨Z3615,(R Z7530 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z261,Z3855,Z261,Z261⟩,⟨(R u89 Z1397 89),Z5305,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2167,Z6260,Z2167,Z2167⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7072 u13 13) u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z471,Z4283,Z471,Z471⟩,⟨(R u96 Z1601 96),Z5491,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2274 112),Z6564,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3191,(R (R Z7205 u74 74) u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4727,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1808,Z5752,Z1808,Z1808⟩,⟨(R u48 Z2457 48),Z6777,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3427,(R (R (R Z7398 u13 13) u77 77) u82 82),Z3427,Z3427⟩⟩,⟨⟨Z1148,Z4973,Z1148,Z1148⟩,⟨(R u55 Z1983 55),(R (R Z6042 u13 13) u77 77),(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨Z2680,(R (R Z6937 u13 13) u77 77),Z2680,Z2680⟩,⟨Z3651,Z7612,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z295,Z3878,Z295,Z295⟩,⟨(R u32 Z1432 32),Z5360,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2199,(R (R Z6316 u13 13) u77 77),Z2199,Z2199⟩,⟨Z3049,Z7100,Z3049,Z3049⟩⟩,⟨⟨Z541,Z4367,Z541,Z541⟩,⟨(R u96 Z1643 96),Z5540,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2327,Z6644,Z2327,Z2327⟩,⟨(R Z3262 u119 119),(R Z7262 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4782,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1841,Z5825,Z1841,Z1841⟩,⟨(R u112 Z2482 112),(R Z6813 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3463,(R (R Z7444 u13 13) u77 77),Z3463,Z3463⟩⟩,⟨⟨(R u32 Z1206 32),Z5056,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),(R Z6084 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z6966 u118 118),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3704,Z7757,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3767,Z7821,Z161⟩,⟨(R u89 Z1284 89),Z5110,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6158,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7024,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4051,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1521 32),Z5433,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2226,(R Z6376 u82 82),Z2226,Z2226⟩,⟨Z3105,Z7161,Z3105,Z3105⟩⟩,⟨⟨(R Z614 u74 74),Z4539,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1723,Z5582,Z1723,Z1723⟩,⟨(R u112 Z2378 112),Z6724,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3327,(R Z7310 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z1023,Z4822,Z1023,Z1023⟩,⟨Z1866,(R (R Z5895 u13 13) u77 77),Z1866,Z1866⟩,⟨(R u113 Z2615 113),(R (R Z6886 u13 13) u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3522,(R (R (R Z7480 u13 13) u77 77) u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3823,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u89 Z1340 89),Z5256,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2141,(R Z6206 u74 74),Z2141,Z2141⟩,⟨Z2992,(R Z7051 u74 74),Z2992,Z2992⟩⟩,⟨⟨Z382,Z4183,Z382,Z382⟩,⟨(R u96 Z1559 96),Z5467,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2243 48),(R Z6431 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3153,(R Z7187 u74 74),Z3153,Z3153⟩⟩,⟨⟨(R Z747 u13 13),Z4659,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R Z1761 u97 97),Z5694,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2411 48),(R (R Z6750 u74 74) u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3388,Z7369,Z3388,Z3388⟩⟩,⟨⟨(R u21 Z1101 21),Z4933,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1943,Z5996,Z1943,Z1943⟩,⟨Z2665,(R (R Z6917 u13 13) u77 77),Z2665,Z2665⟩,⟨Z3619,(R Z7536 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3861,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u89 Z1401 89),Z5310,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2179,Z6272,Z2179,Z2179⟩,⟨Z3026,(R (R (R Z7077 u13 13) u77 77) u118 118),Z3026,Z3026⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4315,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1605 96),Z5498,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2281 112),Z6575,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3206 u118 118),(R (R Z7212 u74 74) u82 82),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4741,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5775,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u48 Z2465 48),(R (R Z6783 u13 13) u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3434,(R (R (R Z7405 u13 13) u77 77) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z4998,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u101 Z2004 101),(R Z6048 u82 82),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2750,(R (R Z6943 u13 13) u77 77),Z2750,Z2750⟩,⟨Z3656,Z7734,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z299,Z3883,Z299,Z299⟩,⟨(R u96 Z1446 96),Z5389,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2203,(R (R Z6328 u13 13) u77 77),Z2203,Z2203⟩,⟨Z3054,Z7130,Z3054,Z3054⟩⟩,⟨⟨Z548,Z4387,Z548,Z548⟩,⟨(R u96 Z1647 96),Z5548,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u101 Z2335 101),Z6664,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7273 u74 74) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z980,Z4799,Z980,Z980⟩,⟨Z1846,Z5837,Z1846,Z1846⟩,⟨(R u112 Z2487 112),Z6842,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3488,(R (R Z7450 u13 13) u77 77),Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1216 32),Z5065,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),Z6106,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 Z2846 55),(R Z6996 u118 118),(R u55 Z2846 55),(R u55 Z2846 55)⟩,⟨Z3712,(R Z7762 u118 118),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z7780,(R u65 Z21 65)⟩,⟨(R u96 Z1232 96),Z5078,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),Z6120,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7003,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z310,Z3991,Z310,Z310⟩,⟨(R u96 Z1457 96),Z5416,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2208,(R (R Z6342 u13 13) u77 77),Z2208,Z2208⟩,⟨Z3078,Z7139,Z3078,Z3078⟩⟩,⟨⟨(R Z562 u67 67),Z4407,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1652 96),Z5563,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2350 48),(R Z6684 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7284 u74 74) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z989,Z4806,Z989,Z989⟩,⟨Z1852,Z5857,Z1852,Z1852⟩,⟨(R u113 Z2511 113),(R Z6851 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,(R (R (R Z7456 u13 13) u77 77) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z178,Z3793,Z7830,Z178⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5189,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2121,Z6168,Z2121,Z2121⟩,⟨Z2965,Z7034,Z2965,Z2965⟩⟩,⟨⟨Z353,Z4091,Z353,Z353⟩,⟨(R u32 Z1532 32),Z5438,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2231,(R Z6396 u82 82),Z2231,Z2231⟩,⟨(R (R Z3130 u53 53) u57 57),Z7171,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z694 u13 13),Z4579,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1750,Z5624,Z1750,Z1750⟩,⟨(R u112 Z2390 112),Z6730,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,Z7353,Z3337,Z3337⟩⟩,⟨⟨(R Z1038 u82 82),Z4861,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1901 101),(R Z5963 u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2645,Z6895,Z2645,Z2645⟩,⟨Z3569,(R Z7494 u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3831,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,Z5267,Z1380,Z1380⟩,⟨Z2154,(R Z6224 u74 74),Z2154,Z2154⟩,⟨Z2997,Z7062,Z2997,Z2997⟩⟩,⟨⟨Z401,Z4223,Z401,Z401⟩,⟨(R u32 Z1575 32),Z5473,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2254 48),Z6534,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,(R (R (R Z7195 u13 13) u74 74) u77 77),Z3158,Z3158⟩⟩,⟨⟨(R Z771 u77 77),Z4695,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1787 u3 3),Z5706,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2432 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3397,Z7385,Z3397,Z3397⟩⟩,⟨⟨Z1121,Z4952,Z1121,Z1121⟩,⟨(R u101 Z1954 101),Z6018,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2673,Z6926,Z2673,Z2673⟩,⟨Z3639,Z7588,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,⟨(R u32 Z1414 32),Z5333,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2188 u74 74),(R (R Z6298 u13 13) u77 77),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3041,(R Z7086 u82 82),Z3041,Z3041⟩⟩,⟨⟨Z518,Z4339,Z518,Z518⟩,⟨(R u32 Z1628 32),Z5505,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2295,Z6590,Z2295,Z2295⟩,⟨(R u55 Z3222 55),(R (R Z7222 u74 74) u118 118),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4758,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z5788,Z1822,Z1822⟩,⟨(R u112 Z2475 112),(R (R Z6790 u13 13) u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3452,(R (R Z7413 u13 13) u77 77),Z3452,Z3452⟩⟩,⟨⟨(R Z1195 u85 85),Z5019,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2018 101),Z6064,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6952 u82 82),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3679,Z7740,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3759,Z7786,(R u65 Z65 65)⟩,⟨(R u96 Z1241 96),Z5097,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),Z6144,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),Z7008,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z329,Z4023,Z329,Z329⟩,⟨(R u21 Z1481 21),Z5423,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2212,(R Z6350 u82 82),Z2212,Z2212⟩,⟨Z3087,Z7152,Z3087,Z3087⟩⟩,⟨⟨Z568,Z4435,Z568,Z568⟩,⟨(R u96 Z1656 96),Z5573,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2361 48),Z6712,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,(R (R Z7297 u13 13) u77 77),Z3320,Z3320⟩⟩,⟨⟨Z993,Z4810,Z993,Z993⟩,⟨Z1857,Z5864,Z1857,Z1857⟩,⟨(R u113 Z2550 113),Z6866,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3503,(R (R Z7468 u13 13) u77 77),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z182,Z3810,(R Z7836 u118 118),Z182⟩,⟨Z1307,Z5209,Z1307,Z1307⟩,⟨(R Z2131 u97 97),(R (R (R Z6175 u13 13) u74 74) u77 77),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7039 u74 74) u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z359,Z4123,Z359,Z359⟩,⟨(R u96 Z1546 96),Z5442,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2236,Z6416,Z2236,Z2236⟩,⟨Z3134,(R Z7178 u74 74),Z3134,Z3134⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4615,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1754,Z5669,Z1754,Z1754⟩,⟨(R u48 Z2404 48),Z6739,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3352,Z7359,Z3352,Z3352⟩⟩,⟨⟨(R u21 Z1044 21),Z4875,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1912 101),Z5978,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6902 u13 13) u74 74) u77 77),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3596,(R Z7525 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3849,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u89 Z1390 89),Z5299,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2162,Z6244,Z2162,Z2162⟩,⟨Z3006,Z7067,Z3006,Z3006⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4255,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1582 32),Z5484,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2261 48),Z6548,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,(R (R (R Z7200 u13 13) u74 74) u77 77),Z3182,Z3182⟩⟩,⟨⟨Z775,Z4715,Z775,Z775⟩,⟨Z1796,Z5731,Z1796,Z1796⟩,⟨(R u112 Z2436 112),Z6772,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3418,(R Z7390 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4965,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1963,(R Z6036 u74 74),Z1963,Z1963⟩,⟨Z2677,(R (R (R Z6932 u13 13) u77 77) u82 82),Z2677,Z2677⟩,⟨Z3645,Z7596,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z291,Z3874,Z291,Z291⟩,⟨(R u32 Z1426 32),Z5339,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2193,(R (R Z6313 u13 13) u77 77),Z2193,Z2193⟩,⟨Z3046,(R Z7094 u82 82),Z3046,Z3046⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4355,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1638 32),Z5529,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2318 u13 13),Z6632,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R Z3259 u119 119),(R Z7258 u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4774,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1834,Z5815,Z1834,Z1834⟩,⟨(R u112 Z2479 112),(R Z6799 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3458,(R (R (R Z7418 u13 13) u77 77) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R Z1199 u119 119),Z5043,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2032 48),Z6074,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 Z2807 55),(R Z6958 u82 82),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3697,Z7752,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3763,Z7794,Z158⟩,⟨(R u96 Z1247 96),Z5105,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,(R Z6150 u118 118),Z2083,Z2083⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7020,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z340,Z4039,Z340,Z340⟩,⟨(R (R Z1516 u77 77) u85 85),Z5430,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2223,(R Z6366 u82 82),Z2223,Z2223⟩,⟨Z3101,Z7157,Z3101,Z3101⟩⟩,⟨⟨Z600,Z4499,Z600,Z600⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5579,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2375 112),(R (R Z6716 u13 13) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3324,(R (R (R Z7302 u13 13) u77 77) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z1014,Z4816,Z1014,Z1014⟩,⟨Z1863,Z5871,Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R Z6876 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3517,(R (R Z7473 u13 13) u77 77),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z186,Z3818,Z186,Z186⟩,⟨Z1327,Z5229,Z1327,Z1327⟩,⟨Z2136,(R Z6196 u74 74),Z2136,Z2136⟩,⟨Z2989,(R Z7047 u74 74),Z2989,Z2989⟩⟩,⟨⟨Z378,Z4155,Z378,Z378⟩,⟨(R u96 Z1556 96),Z5460,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2240,Z6428,Z2240,Z2240⟩,⟨Z3146,(R (R Z7183 u74 74) u118 118),Z3146,Z3146⟩⟩,⟨⟨Z743,Z4639,Z743,Z743⟩,⟨Z1758,Z5686,Z1758,Z1758⟩,⟨(R u48 Z2408 48),Z6745,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3378,(R Z7365 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4923,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u101 (R Z1922 u97 97) 101),Z5991,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨Z2661,(R Z6911 u74 74),Z2661,Z2661⟩,⟨Z3616,(R Z7532 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z262,Z3858,Z262,Z262⟩,⟨(R u89 Z1398 89),Z5306,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2168,Z6265,Z2168,Z2168⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7073 u13 13) u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4299,Z472,Z472⟩,⟨(R u96 Z1602 96),Z5492,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2275 112),Z6568,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3194,(R (R Z7206 u74 74) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4731,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1812 u97 97),Z5760,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2459 48),Z6778,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3428,(R (R (R Z7401 u13 13) u77 77) u82 82),Z3428,Z3428⟩⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z4981,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u55 Z1994 55),(R (R Z6043 u13 13) u77 77),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R (R Z6939 u13 13) u77 77),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3652,(R Z7613 u118 118),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z296,Z3880,Z296,Z296⟩,⟨(R u96 Z1440 96),Z5362,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2200,(R (R Z6322 u13 13) u77 77),Z2200,Z2200⟩,⟨Z3050,(R Z7102 u118 118),Z3050,Z3050⟩⟩,⟨⟨Z542,Z4371,Z542,Z542⟩,⟨(R u96 Z1644 96),Z5541,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u101 Z2329 101),Z6648,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3264,(R Z7263 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z967,Z4784,Z967,Z967⟩,⟨Z1843,Z5827,Z1843,Z1843⟩,⟨(R u112 Z2483 112),Z6815,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3464,(R (R Z7446 u13 13) u77 77),Z3464,Z3464⟩⟩,⟨⟨(R u32 Z1209 32),Z5058,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),Z6100,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6992,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3706,Z7758,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3769,Z7822,(R (R Z162 u2 2) u3 3)⟩,⟨(R u89 Z1286 89),Z5114,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6160,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2946,Z7025,Z2946,Z2946⟩⟩,⟨⟨(R Z348 u67 67),Z4063,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1522 32),Z5434,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2227,(R Z6378 u82 82),Z2227,Z2227⟩,⟨Z3108,(R Z7164 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z616,Z4547,Z616,Z616⟩,⟨(R (R Z1735 u2 2) u50 50),Z5583,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2385 112),Z6725,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3328,(R Z7313 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z1024,Z4825,Z1024,Z1024⟩,⟨Z1869,(R Z5934 u118 118),Z1869,Z1869⟩,⟨(R u113 Z2616 113),(R Z6887 u82 82),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3524,(R (R (R Z7481 u13 13) u77 77) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3825,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5257,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2143,(R Z6208 u74 74),Z2143,Z2143⟩,⟨Z2993,(R Z7052 u74 74),Z2993,Z2993⟩⟩,⟨⟨Z383,Z4187,Z383,Z383⟩,⟨(R u96 Z1560 96),Z5468,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2247 48),(R Z6432 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3154,(R (R (R (R Z7188 u13 13) u74 74) u77 77) u82 82),Z3154,Z3154⟩⟩,⟨⟨(R Z748 u13 13),Z4671,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R Z1762 u97 97),Z5695,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2428 112),(R Z6751 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3392,Z7377,Z3392,Z3392⟩⟩,⟨⟨(R u21 Z1102 21),Z4935,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1946 u37 37),Z6002,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2668,(R Z6918 u82 82),Z2668,Z2668⟩,⟨Z3620,(R Z7546 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z277,Z3862,Z277,Z277⟩,⟨(R u89 Z1402 89),Z5312,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2183,(R Z6276 u118 118),Z2183,Z2183⟩,⟨Z3031,(R (R Z7079 u13 13) u77 77),Z3031,Z3031⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4319,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1606 96),Z5499,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2285 112),Z6576,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,(R (R Z7214 u74 74) u82 82),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4743,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5776,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u48 Z2471 48),(R (R Z6784 u13 13) u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3436,(R (R (R (R Z7406 u13 13) u77 77) u82 82) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4999,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u101 Z2007 101),Z6050,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2754,(R (R Z6944 u13 13) u77 77),Z2754,Z2754⟩,⟨Z3658,Z7735,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R u96 Z1450 96),Z5404,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2204,(R (R (R Z6330 u13 13) u77 77) u118 118),Z2204,Z2204⟩,⟨Z3073,(R Z7132 u118 118),Z3073,Z3073⟩⟩,⟨⟨Z551,Z4391,Z551,Z551⟩,⟨(R u96 Z1648 96),Z5550,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u101 Z2338 101),Z6666,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7275 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4800,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1847,Z5840,Z1847,Z1847⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6843 u118 118),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3489,(R (R Z7451 u13 13) u77 77),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1218 32),Z5068,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),(R (R Z6110 u13 13) u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2866,Z6998,Z2866,Z2866⟩,⟨Z3716,Z7768,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34596 ok34596)
