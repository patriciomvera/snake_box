import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s15895 : Store4 := (node (node (node (node (node (lf 1106053) (lf 8389107741) (lf 9298276040562678857908) (lf 17248239636)) (node (lf 30238650343447) (lf 1646665) (lf 3449251) (lf 945833996200853512)) (node (lf 3624206375) (lf 48934106488855) (lf 1117024659587399710) (lf 90169483231252)) (node (lf 11879686313) (lf 1827037) (lf 1135039061183922252) (lf 91269800181782))) (node (node (lf 1122313) (lf 12819325087) (lf 9372063017957968232630) (lf 141303753916438)) (node (lf 120407194837147) (lf 14027432077) (lf 3440961) (lf 1125984578365767688)) (node (lf 3825541157) (lf 1108007568621101254) (lf 1135039058768003112) (lf 91269801033766)) (node (lf 1098981675520925860) (lf 1990885) (lf 1135039061855010902) (lf 1125991174495322134))) (node (node (lf 112711552868493) (lf 2105533) (lf 139105067032763) (lf 891802890870751265)) (node (lf 103914386186381) (lf 14027448465) (lf 7379517363785671557136) (lf 108861181755462)) (node (lf 12483674284) (lf 138003676356819) (lf 1117024661063794740) (lf 1125991175838187558)) (node (lf 135802505322663) (lf 1015884) (lf 1157559253780561928) (lf 945864783734390854))) (node (node (lf 10035389090458612408328) (lf 116561924391044) (lf 1153060609204125884) (lf 1157560358258262098)) (node (lf 1319057) (lf 1089988771796639890) (lf 1135039057694261272) (lf 91269801017382)) (node (lf 4228243495) (lf 14832803997) (lf 9298276005921082507318) (lf 135250265948180)) (node (lf 16711622837) (lf 1126035163149394130) (lf 10805690390) (lf 9002956954059747770404)))) (node (node (node (lf 9463472261) (lf 16980091067) (lf 66528440148023) (lf 141303753916436)) (node (lf 29688827412503) (lf 14564270279) (lf 3408145) (lf 945830694041583624)) (node (lf 100617059360903) (lf 52232641372183) (lf 1080958479843557416) (lf 134149948997652)) (node (lf 442420) (lf 1826977) (lf 9298122896727891165262) (lf 135250265948182))) (node (node (lf 39584029343753) (lf 17114325167) (lf 8121147509) (lf 141298251284516)) (node (lf 102815008776339) (lf 647239) (lf 3490145) (lf 9076536749378697986056)) (node (lf 101716168335525) (lf 14564384981) (lf 1144046258291195948) (lf 135250266144886)) (node (lf 1098981675520925860) (lf 16443547813) (lf 1144046261378203738) (lf 1108000964973576214))) (node (node (lf 918828891648401540) (lf 1450145) (lf 1144052860663513274) (lf 1157560355171254308)) (node (lf 990895282853224588) (lf 1728595) (lf 7379409281792660979736) (lf 90169349013524)) (node (lf 1417261) (lf 999920078253867162) (lf 7896107283534492270646) (lf 10334945300)) (node (lf 135252279746726) (lf 1032270) (lf 17248124948) (lf 1108000967389790290))) (node (node (lf 7674638256168252850316) (lf 1630279) (lf 8523833407) (lf 1157562559697469558)) (node (lf 3490021413) (lf 48933972369429) (lf 1080962877084827676) (lf 891802895568650276)) (node (lf 11745419407) (lf 6376087583) (lf 9371873833230728282170) (lf 945846087204503572)) (node (lf 1414197357364871227) (lf 66528305913909) (lf 17248239758) (lf 7748524314949199642662)))) (node (node (node (lf 1155205) (lf 12684992669) (lf 69277219209270) (lf 90170758299670)) (node (lf 84628054252200188107210760) (lf 972891882211819656) (lf 3375389) (lf 738665108095549448)) (node (lf 1035927981128999046) (lf 135804250415303) (lf 1080963977401778216) (lf 90169483231254)) (node (lf 4094074901) (lf 1810593) (lf 1117024662808625230) (lf 945846087204503574))) (node (node (lf 110512261111943) (lf 1564861) (lf 2056315) (lf 108862456938566)) (node (lf 837756402579759250) (lf 122059751022734) (lf 3449251) (lf 9224119709167897591816)) (node (lf 101716168319113) (lf 16711885013) (lf 1135039059170656302) (lf 945846091231412260)) (node (lf 4228309031) (lf 15503777959) (lf 141296640524296) (lf 1098968479367594020))) (node (node (lf 113810124972175) (lf 14295867593) (lf 2072701) (lf 1157560355305472038)) (node (lf 999903581619609754) (lf 6040502355) (lf 6715425574329711493144) (lf 90169349013526)) (node (lf 12684992677) (lf 6241820701) (lf 9150512902146787754038) (lf 115454224023572)) (node (lf 8120639529) (lf 17181843632) (lf 141298251169828) (lf 7748380198661611896868))) (node (node (lf 14094123155) (lf 118211393167559) (lf 2105473) (lf 84671791693832)) (node (lf 1026919682631073957) (lf 134704738771155) (lf 1135039057962696732) (lf 891803995080278054)) (node (lf 3288719405) (lf 14967070927) (lf 1144046259230720058) (lf 1098969576328445972)) (node (lf 16845889723) (lf 68177573347380) (lf 141300532887622) (lf 9076743931454231822374)))) (node (node (node (lf 13355786375) (lf 4228243487) (lf 135805995245751) (lf 141300532297750)) (node (lf 118759605141657) (lf 745551) (lf 3391789) (lf 747682209665957896)) (node (lf 2751782949) (lf 135804653068487) (lf 1080977171541508136) (lf 134149948997654)) (node (lf 64324987297813) (lf 2105553) (lf 1080983771564163156) (lf 891803990382395414))) (node (node (lf 7379382255801213173892) (lf 2105535) (lf 69827243499579) (lf 135250266038390)) (node (lf 981886983952621714) (lf 5436416017) (lf 3416479) (lf 9530605590)) (node (lf 828755251310133384) (lf 1794139) (lf 1080963978207084596) (lf 891803995214495782)) (node (lf 7986405415) (lf 983080) (lf 738678858701897736) (lf 945847191548346406))) (node (node (lf 927837190414786694) (lf 14295834757) (lf 114852675792889672658288700) (lf 1157540566243360838)) (node (lf 270361) (lf 120410819158163) (lf 7896107267041817853976) (lf 134149814779926)) (node (lf 103915460010125) (lf 16980353243) (lf 1080983769550897206) (lf 91269800181780)) (node (lf 12416639129) (lf 16443662547) (lf 141303619879028) (lf 7748524313849688014884))) (node (node (lf 28589181566997) (lf 963883583378350214) (lf 2105597) (lf 78074452557832)) (node (lf 1368103) (lf 16443449557) (lf 6715425577628246376478) (lf 1125991175703969830)) (node (lf 3288670225) (lf 14967038111) (lf 1144046260170244168) (lf 1107994367903711252)) (node (lf 4094124077) (lf 9298276040563618513076) (lf 141303754113142) (lf 9076743949046417866822))))) (node (node (node (node (lf 1204357) (lf 12685107381) (lf 2023543) (lf 141298384551956)) (node (lf 47830836387863) (lf 44535120453641) (lf 3514795) (lf 1098956383531728904)) (node (lf 3624255527) (lf 65426781003847) (lf 1144046257351671838) (lf 91268994875412)) (node (lf 11879686289) (lf 1827033) (lf 8043744299713359953998) (lf 108861986488342))) (node (node (lf 22541666230281) (lf 12819292335) (lf 9372063017957162926262) (lf 137449758998550)) (node (lf 102814874558611) (lf 14832738445) (lf 3522881) (lf 6125057697579801018376)) (node (lf 2751766537) (lf 5973401673) (lf 1144046258022760488) (lf 108861987078214)) (node (lf 134153036562613) (lf 1990887) (lf 1144046261109768278) (lf 945864778902454294))) (node (node (lf 95118293049477) (lf 1515697) (lf 140204578660539) (lf 891802894830452772)) (node (lf 121506572230797) (lf 14027432137) (lf 1144046256412147728) (lf 134149949194356)) (node (lf 1425580) (lf 122610245066907) (lf 1144046258828066868) (lf 1108019658282156148)) (node (lf 104465954168998) (lf 1015852) (lf 1157560353292206088) (lf 1098987171065266246))) (node (node (lf 79724190736521) (lf 125358017413252) (lf 2089087) (lf 1157562557281550418)) (node (lf 1351717) (lf 1089990970819895442) (lf 1144046256949018648) (lf 134150754500724)) (node (lf 11879702695) (lf 16980353229) (lf 1080973874214535226) (lf 137449289236500)) (node (lf 12416524441) (lf 2007157) (lf 17248141334) (lf 9076743930354720194596)))) (node (node (node (lf 11074084997) (lf 12685058221) (lf 69826975031351) (lf 141304022384660)) (node (lf 47282624069655) (lf 13490512009) (lf 3440913) (lf 1098953083653881864)) (node (lf 127005875364007) (lf 65426780905495) (lf 1080959579355201576) (lf 135249460641812)) (node (lf 475188) (lf 1810649) (lf 9371909873022863589454) (lf 137449289236502))) (node (node (lf 39585103151113) (lf 499761) (lf 113643749955258445950812216) (lf 91270270894118)) (node (lf 120407194820755) (lf 114912858267791) (lf 3514795) (lf 9224110701968642834440)) (node (lf 92919941079177) (lf 14564384969) (lf 1080973873409228846) (lf 137449289400442)) (node (lf 1499191) (lf 1876133) (lf 1135043461646352504) (lf 747687708432056356))) (node (node (lf 918828892453707908) (lf 2105521) (lf 1144052860663316666) (lf 1157562554194542628)) (node (lf 10551960982613844549654) (lf 49483795300435) (lf 6641584554839210524696) (lf 91268860657684)) (node (lf 4094009381) (lf 1126021967399051418) (lf 1080973873946099766) (lf 90162369576980)) (node (lf 1107989974287311014) (lf 1032238) (lf 10805674006) (lf 1126015365899305042))) (node (node (lf 7674638256168252850312) (lf 5235081287) (lf 140204578889919) (lf 78074721927176)) (node (lf 99517413531813) (lf 51132995624981) (lf 7896026204447548293148) (lf 945846091097194532)) (node (lf 12819226767) (lf 6376054815) (lf 1080983769819332666) (lf 1107975676205760532)) (node (lf 12685107355) (lf 68727329169461) (lf 90170759168036) (lf 9002902911963730853926)))) (node (node (node (lf 1351813) (lf 16980091053) (lf 140204444672231) (lf 141298250317846)) (node (lf 84628054252200188107194376) (lf 6107553869) (lf 3391773) (lf 945830694041600008)) (node (lf 1035927981531652230) (lf 122609976631495) (lf 1080966176425066536) (lf 91268994875414)) (node (lf 3557072917) (lf 1777873) (lf 1135039061318139982) (lf 1098968476816801814))) (node (node (lf 92918464454789) (lf 1564857) (lf 69827377979483) (lf 108861986971718)) (node (lf 981871590655615122) (lf 999913480378695822) (lf 3506553) (lf 9076689871766028861448)) (node (lf 6789194545579406164104) (lf 14564368537) (lf 1144046258425413678) (lf 1098968478562287652)) (node (lf 4228309015) (lf 135255433986214) (lf 141296774742024) (lf 1107975678622351396))) (node (node (lf 96217938911367) (lf 15369609417) (lf 8389615733) (lf 1125991174495322145)) (node (lf 999903581619609742) (lf 120410953392339) (lf 7896017195049270280216) (lf 91268860657686)) (node (lf 11611185293) (lf 8389369885) (lf 9150539923744552026166) (lf 134148203397140)) (node (lf 8120639513) (lf 140753663295664) (lf 91270270779430) (lf 9002758795676143108132))) (node (node (lf 29139004497941) (lf 127008023060679) (lf 1056893) (lf 738667313829806088)) (node (lf 1026915284316102788) (lf 14832804051) (lf 1144046257217454108) (lf 945847190608822310)) (node (lf 3288719377) (lf 17114587355) (lf 1080977173688991816) (lf 1107976775717404692)) (node (lf 16845856923) (lf 139104933028021) (lf 115459526606930) (lf 9224317884044176670758)))) (node (node (node (lf 11208351879) (lf 8523341855) (lf 140204310323415) (lf 115459526115350)) (node (lf 972878685320454280) (lf 6040436812) (lf 3359035) (lf 891797397742075912)) (node (lf 26940786663433) (lf 9076798002144061571270) (lf 1080980470076440616) (lf 135249460641814)) (node (lf 134702591025317) (lf 1712289) (lf 1144046260975550548) (lf 945847186716147734))) (node (node (lf 7379454313395251101828) (lf 1548473) (lf 69277555056730) (lf 141303754211446)) (node (lf 10478164998020239958036) (lf 364834455871356944) (lf 3506557) (lf 10335928460)) (node (lf 828759099802173576) (lf 6241869907) (lf 9150404814656219037748) (lf 945847190743040038)) (node (lf 7986405399) (lf 589864) (lf 747686057956655112) (lf 1098969578879221798))) (node (node (lf 927837191354318991) (lf 15369576581) (lf 139105067245789) (lf 1157560357452955718)) (node (lf 1319071) (lf 120410953375891) (lf 9298077831044803428376) (lf 135249326424086)) (node (lf 846773498580074636) (lf 14832853149) (lf 9298140897932261146678) (lf 108861986488340)) (node (lf 16711622839) (lf 16846348531) (lf 141303754096758) (lf 9002902910864219226148))) (node (node (lf 46181367611413) (lf 1035941177416278150) (lf 2105593) (lf 84671925911560)) (node (lf 30239724216359) (lf 16443482325) (lf 7896017198347805163550) (lf 1108000966450266194)) (node (lf 11879702701) (lf 17114587343) (lf 1080980472492359756) (lf 1098993765584617492)) (node (lf 4094124061) (lf 9298276040563618382004) (lf 141304022548602) (lf 9224480031222948347974))))) (node (node (node (node (lf 1204359) (lf 12685107373) (lf 69827109511255) (lf 141301337702420)) (node (lf 47832447000599) (lf 4899528713) (lf 3547567) (lf 84671522308104)) (node (lf 100617059377319) (lf 47834326425623) (lf 7379472340983537303592) (lf 108861181181972)) (node (lf 11879653521) (lf 1827025) (lf 1080981572138221646) (lf 115459056353302))) (node (node (lf 40133852274697) (lf 12819292319) (lf 9372058511608756486326) (lf 141304022384662)) (node (lf 120407060603027) (lf 120960239378572) (lf 3547567) (lf 7305649318299359805448)) (node (lf 3288670217) (lf 8120901717) (lf 1080962878158569516) (lf 115459056844882)) (node (lf 134152768102564) (lf 16242229476) (lf 1117024663613931610) (lf 1098987168514752534))) (node (node (lf 774704907479523460) (lf 1515681) (lf 138005018534075) (lf 945846090358997028)) (node (lf 121508719730843) (lf 14027432081) (lf 6198817661073102192664) (lf 9395421204)) (node (lf 1523884) (lf 138003407855771) (lf 8043618185729653817398) (lf 1126034056791670900)) (node (lf 1107989974287311014) (lf 622636) (lf 1157562552315494408) (lf 1107994370320023622))) (node (node (lf 114908697059469) (lf 125358554284164) (lf 8523833463) (lf 1157560360539963508)) (node (lf 2953117733) (lf 1089990970954113170) (lf 1080958479038251036) (lf 135250266128502)) (node (lf 11879702671) (lf 14832738461) (lf 8043708259921224646714) (lf 747687700647411732)) (node (lf 1531963) (lf 68727597867093) (lf 10805788814) (lf 9076897052742051069988)))) (node (node (node (lf 1122437) (lf 12685058205) (lf 69277286588470) (lf 10805788694)) (node (lf 13745439023113) (lf 14027399305) (lf 3408153) (lf 1107960283042840584)) (node (lf 819750800968704134) (lf 119311441748167) (lf 7379517376979811090472) (lf 137448483930132)) (node (lf 475190) (lf 1810641) (lf 9298140911126400680014) (lf 747687700647411734))) (node (node (lf 92918464454791) (lf 1056817) (lf 1153058410315055288) (lf 141298385502246)) (node (lf 120409073901723) (lf 122609439662223) (lf 3539297) (lf 7748380183268449107976)) (node (lf 101716168335497) (lf 16711885015) (lf 1080983769014026286) (lf 747687707626749988)) (node (lf 3825655831) (lf 16577781959) (lf 1144050660901109880) (lf 891802896508174372))) (node (node (lf 87420906365063) (lf 2105505) (lf 1135045111048782010) (lf 1157533967026012198)) (node (lf 1288081174635479071) (lf 5772050515) (lf 6715371531134182948888) (lf 134149814779924)) (node (lf 1351112876781576228) (lf 8389369947) (lf 7896134305132256542774) (lf 91262015422484)) (node (lf 135252682399910) (lf 639022) (lf 17248124950) (lf 1126035157108605046))) (node (node (lf 7674638256168252833928) (lf 5771952199) (lf 1153061709118423230) (lf 76974940913672)) (node (lf 95119098552453) (lf 64327135158293) (lf 1080983767806066716) (lf 1098968478428069924)) (node (lf 105015105872015) (lf 8523603999) (lf 1117024661466447930) (lf 891803990382395412)) (node (lf 16845873339) (lf 68177774944308) (lf 141298251186212) (lf 9076689888258703278118)))) (node (node (node (lf 9597689991) (lf 4228341815) (lf 136905775440087) (lf 91270269943830)) (node (lf 101165808427144) (lf 647245) (lf 3490077) (lf 1125974681820774408)) (node (lf 1384489) (lf 135804653068499) (lf 1080973873006575656) (lf 108861181181974)) (node (lf 7852171301) (lf 2105561) (lf 1144046260572897358) (lf 1107975676205760534))) (node (node (lf 110512261177481) (lf 1564849) (lf 69827377979451) (lf 141301338292306)) (node (lf 981886983952629915) (lf 1712209) (lf 3539321) (lf 9076743914961557405704)) (node (lf 828759099802173604) (lf 16711885001) (lf 7822239241346715402292) (lf 1107975677817045028)) (node (lf 7986470967) (lf 8120770601) (lf 141296371154952) (lf 1125990077131866148))) (node (node (lf 783713206245908614) (lf 13758963845) (lf 8389615709) (lf 1125991174965772326)) (node (lf 270367) (lf 118211795902611) (lf 1080962876816392216) (lf 108861046964246)) (node (lf 12684992653) (lf 14832853205) (lf 1080981570527608886) (lf 135247849242644)) (node (lf 12416639157) (lf 16577896691) (lf 115459526590546) (lf 9076545771971115532324))) (node (node (lf 46731190542357) (lf 118210990497927) (lf 1056889) (lf 747674513084563464)) (node (lf 1026919682362613892) (lf 134705007206611) (lf 6715371534432717832222) (lf 1098969577939697702)) (node (lf 3288703017) (lf 14967070879) (lf 1117024662405972040) (lf 1125991174495322132)) (node (lf 1126004373065261210) (lf 139104664330421) (lf 141301338194002) (lf 9224471006431507546150)))) (node (node (node (lf 13355835527) (lf 12819325111) (lf 9372063017957968363734) (lf 141301337702422)) (node (lf 87421711769747) (lf 1679437) (lf 3375425) (lf 1098962980601495560)) (node (lf 2751782921) (lf 999917878962176198) (lf 1080983768611373096) (lf 137448483930134)) (node (lf 134702859460773) (lf 9445732885817342951584) (lf 1080983771698380886) (lf 1098969576328445974))) (node (node (lf 7379454317793297612932) (lf 1548465) (lf 68177976049722) (lf 141304022646906)) (node (lf 1279072875734892573) (lf 14027448525) (lf 3383707) (lf 90169484083236)) (node (lf 828759099802157192) (lf 8255135827) (lf 1080976072835170356) (lf 1098969578073915430)) (node (lf 65424633159703) (lf 8053653544) (lf 747672313591545864) (lf 1107976778133979174))) (node (node (lf 927837191354310790) (lf 14295867525) (lf 1153060609606975676) (lf 1157562556476244038)) (node (lf 1319069) (lf 1089990970954121427) (lf 9298140881439586730008) (lf 137448349712406)) (node (lf 1433647) (lf 14832804045) (lf 1117024661198012470) (lf 115459056353300)) (node (lf 12416622761) (lf 16577880275) (lf 141304022532218) (lf 9076689887159191650340))) (node (node (lf 46182978224149) (lf 1035945575462789254) (lf 2105585) (lf 738668413341433864)) (node (lf 29689901285415) (lf 1098999269854716114) (lf 7379517371482252951582) (lf 9529638932)) (node (lf 11879702697) (lf 14966972575) (lf 1080983771027292236) (lf 1108000964973576212)) (node (lf 8389107765) (lf 9150688575524852891828) (lf 17247158292) (lf 8389107765))))) (node (node (node (node (lf 9798992004) (lf 12685107357) (lf 69827109511223) (lf 141303619682324)) (node (lf 47832447049751) (lf 14027399367) (lf 3383707) (lf 747672307484491784)) (node (lf 96218610196615) (lf 65426781003799) (lf 7822194198753371848744) (lf 115458251046932)) (node (lf 3959873589) (lf 2105567) (lf 9150548944137946316878) (lf 134150754304022))) (node (node (lf 40134926082057) (lf 12819226783) (lf 2039929) (lf 90170759266340)) (node (lf 120409073885339) (lf 1695823) (lf 3408225) (lf 7748371176069194350600)) (node (lf 97318121824421) (lf 8120901657) (lf 1117024660526923820) (lf 134150754517108)) (node (lf 134153036538020) (lf 2007269) (lf 1135039062123446362) (lf 1126008766681628694))) (node (node (lf 918820095555379332) (lf 2105529) (lf 1144052860663513306) (lf 1157559255659610148)) (node (lf 990895282853224602) (lf 14027399313) (lf 6641539518842936737816) (lf 10335911956)) (node (lf 1523886) (lf 1126021967399051474) (lf 9297996782744185028662) (lf 1126035156303298678)) (node (lf 135252682408119) (lf 8523472943) (lf 10805690508) (lf 1126008768829538374))) (node (node (lf 114908697059465) (lf 125358554316932) (lf 8523833439) (lf 1157562559563251828)) (node (lf 3489988645) (lf 1744981) (lf 7822230220953321111580) (lf 747687707492532260)) (node (lf 12819226791) (lf 6376087639) (lf 9298086856935755857978) (lf 891802890870751252)) (node (lf 8254906427) (lf 68727597867061) (lf 10335928449) (lf 9224471005331995918372)))) (node (node (node (lf 11074117765) (lf 16980091061) (lf 65978684325942) (lf 17248239638)) (node (lf 84628054252200188107210772) (lf 14564270217) (lf 3424537) (lf 84671522324488)) (node (lf 1035923583082487942) (lf 135804250415315) (lf 7896026211044618059816) (lf 10335928342)) (node (lf 1482805) (lf 2105565) (lf 9371927887421373104206) (lf 891802890870751254))) (node (node (lf 110510650499207) (lf 96718788214909369626001440) (lf 1153058410180837560) (lf 108861986488353)) (node (lf 120409073868947) (lf 122059751022790) (lf 3408249) (lf 9076545756577952743432)) (node (lf 97318121808009) (lf 14564368585) (lf 1117024660661141550) (lf 891802895702868004)) (node (lf 7986421815) (lf 16577781927) (lf 1144052859924365436) (lf 945846092036718628))) (node (node (lf 113809185431687) (lf 9445588753034933305504) (lf 1144052310303523002) (lf 1157559255793827878)) (node (lf 105014032031887) (lf 6040485971) (lf 7895963151853741735960) (lf 10335911958)) (node (lf 11879686309) (lf 6241869853) (lf 1080977172481032246) (lf 108856348950548)) (node (lf 3825639465) (lf 8456355886) (lf 10805788812) (lf 7305658340891777351716))) (node (node (lf 14161240211) (lf 5772001351) (lf 1153061708849987774) (lf 76974940930056)) (node (lf 810742502202318980) (lf 14564368595) (lf 1117024659453181980) (lf 1107975677682827300)) (node (lf 855780697969049742) (lf 14967070935) (lf 1135039059975962682) (lf 945847186716147732)) (node (lf 12819325083) (lf 65978550091828) (lf 141298385403942) (lf 9224263840848648126502)))) (node (node (node (lf 11208302727) (lf 4228341791) (lf 136905775308983) (lf 141298384551958)) (node (lf 118757994471560) (lf 745549) (lf 3359007) (lf 738675010411200520)) (node (lf 22542605918217) (lf 135804116164807) (lf 1080976072029863976) (lf 115458251046934)) (node (lf 7852171285) (lf 1777825) (lf 9372062995410194464846) (lf 1125990074983677974))) (node (node (lf 6198790635083801870468) (lf 1564833) (lf 68727731871803) (lf 141303619993716)) (node (lf 981886983818403986) (lf 5436465169) (lf 3375485) (lf 9530605588)) (node (lf 792726454291169416) (lf 14564270233) (lf 7896026217641687826484) (lf 1125990076326559780)) (node (lf 3691307031) (lf 983112) (lf 88521021915144) (lf 891803996019802150))) (node (node (lf 927828394321764486) (lf 15369674953) (lf 8389615677) (lf 1157562554328760358)) (node (lf 270365) (lf 133605361361107) (lf 7379517368183718068248) (lf 115458116829206)) (node (lf 97318390243469) (lf 14832853197) (lf 9298122883533751631926) (lf 90170288537620)) (node (lf 12416639145) (lf 16846332147) (lf 141301338177618) (lf 9224119724561060380708))) (node (node (lf 46732801155093) (lf 118211393151111) (lf 2105599) (lf 78074452541448)) (node (lf 1026919682631049348) (lf 16443416787) (lf 7895963155152276619294) (lf 1107976777194455078)) (node (lf 3288702993) (lf 14967038159) (lf 1135039060915486792) (lf 1098987168514752532)) (node (lf 4094124085) (lf 9298276040563618513108) (lf 141303619895412) (lf 9224480013630762303526)))) (node (node (node (lf 13356032135) (lf 12819325103) (lf 9372063017957968363702) (lf 141303619682326)) (node (lf 102815008792731) (lf 663629) (lf 3408193) (lf 1107970179856252936)) (node (lf 3288670245) (lf 1108007568621101266) (lf 1117024660258488360) (lf 90170289405988)) (node (lf 103366442524836) (lf 1892581) (lf 1117024663345496150) (lf 1107976775717404694))) (node (node (lf 95118293082253) (lf 1548449) (lf 69277487677498) (lf 747687708901818404)) (node (lf 10478164998020239958036) (lf 14027448521) (lf 6715371526736136437776) (lf 91268995711014)) (node (lf 12550791341) (lf 138003542139091) (lf 1080980470881746996) (lf 1107976777328672806)) (node (lf 135802102669479) (lf 8389238829) (lf 1157516372826439688) (lf 1125991176643493926))) (node (node (lf 1225005489071464456) (lf 125358554317000) (lf 1153060609606779068) (lf 1157559258746617938)) (node (lf 1319065) (lf 981902380739747986) (lf 1117024659184746520) (lf 90170289389604)) (node (lf 3288719399) (lf 16980353237) (lf 1144046258962284598) (lf 134150754304020)) (node (lf 12416622745) (lf 16846315731) (lf 10805690388) (lf 9224263839749136498724))) (node (node (lf 46182978256917) (lf 1035945575865442438) (lf 3416479) (lf 747675612596191240)) (node (lf 3087335463) (lf 1761367) (lf 7896107270340352737310) (lf 10335928340)) (node (lf 11879702673) (lf 106390194915959185433296928) (lf 1117024662674407500) (lf 90170288537622)) (node (lf 8389107757) (lf 9298262528114529304756) (lf 10805788692) (lf 8389107757))))))
set_option maxRecDepth 524288 in
private def p15895 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x138c0e9832708e2091c11c80830102168c2af81c70806106421584af08fe124c05f84f3029a001c0378061006102fe06c835300e602fa0a6c38f049a09040634105885218ea017c02f0022091c1208815033e0ea40a980f2805f11dc23e804f0a06212427182470482067c0d180e3075203ac29481050abe02040178133029a057e23d84771051053623b847b08fa16b41ca83870c420c7c435413388f611e417b83d907ed00be23b847d009e140c42484e30abe0204017847b0b5a11e41ca838707460ec41d783f705ee0c6c43385a2820b11e423b847d0b5e07fc0278503005e11ec2d6884909c6074c06c8471020a14cc10c81710951017e258848e809f091c11c804f038e00b4408847708fa08e41c3824d01a2100c23d85ad1092138c0e9832701b211e42d7847100be01bc279803106a608041f180bd109610aa027c02f08ee11f442484e308f6013c1d7841f07aa0f74018c47908ee11f42d7847b0b5a0e541c782470482068c17e8030809f157c016804f1021023e279835300e602fc246808e80ef1284117404f88ee11ec23e85ad072a0e1c1268239009e10242d1831f00de0342027c47708fa21242718395070e01dc0378621063e013a03bc387049a08e4068405f871e0934120809d018d00be008802d08ee11f442484e3048e0904017800700ee04cc0d1847d08f611e423b8395070e091c11c83a900be070c1fb855f010a168c16a831d10e60c7a099c47d08f611e423b854302660ea402f83f8826711e423b847d0b5e11ec2d683e710c101de23b847d08f216bc23d85ad10c6150c1f38861109200bc23b847d09c6218c23d847900be01861d383f880bf11f423b8395070e091c11c83d507b2072c18f887a809f02142d1404d8c9e191c08b85c08063166c03b8542805f092c11c802f02de00b423b847b08fa16b442484e303a60c9c06c824b048e00c4010800900c602442618037091e120409a848b02a6017c0bb8528806316d430b847d08ee092c123813b009900be30b847708f611f42d6884909c6074c06c84790b5e11c4299816102be178c018802f01c6054c29481ff0951013608e8522806311dc23d847d0b5a212427181d3064e036401080630122130c24781730902122c02f402f8b6a185c23e84770496091c0998613022e148a016c47708fa00c4016801d009e165401782a90c3100be23b847d00622124271802d009a140c00d8247047221fa016c47708f611f42d68399049a092c035802f005a21c2018c47708fa130c4348825006215e415c80170042092c123813501c611dc23e884909c6036423c85af02a614a40ff8177029a018424c84b909112096434847708fa130c42484e3104a15e401285b3000a006c4294825904a21a623b847d09862124271852310fa21a40118399072a0a4400e85b290fb11dc23e84c30a4605e442484e3004611ec2d681d3064e03641c3824d048e08e400a8019002e034c281887d00c2122c240848f012221fe04081c30abd21f623b847d07320e1c15b82b30b2921ee2d180850abd21e606b8369094f129c05e48778036001a05fc201017d218632782470472187c0e1886090e311f423b887108fa11dc2bc44bd897a125a43ac47b08ee0f5420e82ff059921ce23d8477075a107a438c3b50a4521be1d480f490db0c7420e486b8812168a434c47d08f611dc2d68523076a15e2409c8130ca1219e204862090cb091c11c81c680ef0f9c03b4863848e09040cf4861836e157a412c399072a092c12380311049217e00f813a90bb11240f9853890b706e42af485983121024166448d892612e424644018012056a1fdc40107420fea42bc00f000d2156009800d0279214e1258247026a04ec00588008abf11f423b855e90a311ec23c824704820e9c20082670026067a427c3d9074921361f386078c0e191a425c81f095d21261ca824d048e0262423c38f049a090406446078326181a420c3df10812116154865c908711f423d85a4908311e423b8447068a14e241fc1b7020520f6037800690770664074483988ee0dec1ce48378146001a41ac0dd018d20ce106883181ba0294063482f87ae0e92416c32f05f90f4e23e83d290570d541ab8266893f127c117482987aa107a210c4210746108a413c1b70ee512b61ed841c890b121425644a786fe124c25c84a6895308bc0a6849f09721262241c48309520dfa412c13b003e0a42411c0df01360e54127482187b60e9204ac0df0129131606d80df0989026e06f809a893712f424d481f8972124a40ec1530089206e1258241002600440ad451388fa144a300c3dd0c01206600a80568c130034003455d88fa11ec1da855c8a7311e423b85390896111c1eb83db03ca205c30481b90cc918260dc880b0c11205e0f2818c902b091c12081a28a730e3c1c385390691153e1e3854e8a7303e423c847707be11240f285390c0206340dc881290230044003460188f611dc12382390386107a29cc53907be204431b81970c011ff60c780f5022a040203bc0770c0d14e61ef881101f20904123823903461ff40e1847d0a711ff60db87fc90230e7c23d84791021204e0db862090230bdc1fb480f83720632406c1950315202e0cb818a9013018c00a8058900f10242cb4805803a001a401c47b08ee0c5c20e4801802a001a3ffc03900c60a923fec3450c1d) (q (ReplayFast.packedGroup 6 0xe1c1578395063612dc1548865081617e2271c00d05211206257840a838b0e641c382af08f211dc1ca82470472194432b82a9038a102c18d83df088e0d14316440b881611ec23b848089330aa4255848b09320e641c382af09c612dc154850308ee162c23285f88a0717e418585e289c711ec23b865108ca0aa42cb84290176193a25bc061048e08e40e384b089330e541c3831b08620e3c1a384e307320e1c15782a9093112c60b4801b0225122e23c84770a060e8424584b110ba1972258c4b100c2140c23d83a108ee12da258c48b01f2091c11c81c50a8e2104258454f83e6051a25bc41f083a0bfc0d5854f04dd10fe232843e891703e4030848b096d153e1e381028a0703e4030850309171804211421783e611e423b8216890f121c21c847908ee122a281c0f90472091c2a38061074a07141ec884108f60e641c382af096e19a43338845037210a42a844b787320e1c15780f90a0603e411c8247038a12da2a3c0f90472091c0e28395070e0c6c23e84a909c61552295c1970c15108e030847b08ee0e541c382470472070c18e84228a470c2c13745138a56195a205c47b08ee102c403855e88171014205855089e7005c30444b98852103a249c47d08f61642200c4f308fa11ec20044818a26162a200c49308fa1462126c4330ccd01861d1847908ee100422481f30bd2018400d8169080211dc1d18479089207cc126838704721204068805c880308e403083af048e071c03084b902d2050c291801b000e09041258247021a03b4200813c897301841d784b88a47001403083b107320e1c120823902d2051c0fa80a9055e017225cc5fb0bf21236232802c80c30e8c23c847700c211240f9853903ca0e8c1cf847b08f2148a030c061075a0e8c24684b9003a214c00385470a9e0b8412c8239048e12860e284a08a9f0eb411c8247038a09cc250c4a90941151e1c78387068e151a2a6c33d0c691236030848d0a8b0e3c1c3834b00de0d1a246c3ad0472091c0e282410a8e01bc0fa84a90c7a123421c85448a8f0eb411c8247038a12a42af8387072a0c7c2a386690cc6189418385108a8f157c23e84650cc20cf42ac454588f2157c24684350ab514ce23e8479005a169c21a856a80c30e8c1cf847b08f211dc030844903ca07cc29c85238316063c1fc864f032e180a285c3e50a3510f6229843c89e711f42b9449988f211dc2c4858b0866160a249c3b50b210186299849900c211ec23b8395070e148a030c3a3073e11ec23c850b00de214c24980610a8a12842a384f303ca1254229864f07f2152e0c7818a898711f423d84c28a8f01bc2498853036e125422980bb0c3d151632b852b0941142e285862d036e183a279c853092613ca295c1b70c49142e120823903ea18b42948146893308e412381c507320e1c254855f055e140c23284988a0708e412381c5095214ac32844e389c6142c32d44e38a06138a299c399070e17bc15985328a5711f4295453380c214ca2a1c47d0b0914ce23e85e3036e14ae081854f0abd12e625c85fa8a530574081452380c20c7421045138a9a101c2c3451188fa11ec2cf84070aa9142e32c83070c31140e181830b0c3912a625486170376204a279c02d08fa11ec24a84350a2615b41da8562892b11f423d84790929138e33083050c41130e297850b076a14aa25cc239048e07142f785f9096f119442d44b18cd2197423e8395070e0c84312830b03761552257c1ab031912ae17f826e894311f4250855d0a9512a60dc8812894311f428843cf88ca0f3a24cc8450cba0e541c383210c4a0c2c0dd854c892f199405d8660892b16ac29083b50aed124e1cc83950522123e00a8608891b11e42af85450866151a21cc4390059122e243858f086a1632244c39f0022098a243c47908ee15942b484330acd12061cc838707620aba1e3c3c70059084610880c888ff060c034440985860d5c1ce4369858e01a2064c0dd01910d361c0838505490ae61958377057e0e72027c2430466013a10bc3db089107f6152826082ef05a40a34171875a05c20b9c28b027905c61ee880282c3095412c8850829b0f5420e41338012001a063c3d500e902fe006828b04c502ee1d38132814b12ac24a4093851600f2047c3d5074901d61d383a4809f0ec40b74031851600ea016c47d08ee0e3c1268241005a00c406484f2806300b423b847d0496091c1208239009e00c441184e30b6202342e4403181ae11e423b847d0b5e0d4c10080bd08f211dc23e85af06a60804010884909c611ec2d6832703a601d401883e300e620542a14031892611fc257847708fa0084018859b1092138c23c85af06a6080423d85ad064e074c03a8073005a11c421585d905ee21642eb407581ae023a018c47708f611f42d684790b5e08041a98395049a091c018832501ae074c03a808f8126123405d4061848e08e40e183af038d013e01685cc80630264271402f87560992016c47908ee11f42d7847b0b5a212427180d9064e074c01785430062023c018801108ee11f40278503005a212427180d9071e093412080c7106e01840038571096e029410b84870b52125c1b480ca80c311e423b847d0b5e11ec2d6802f0a860f9c0fe8011005a11c441b80070ae202942d4834d086e1162018c47908ee11f42d7847b0b5a00bc2a183e70022013c281802d1092) (ReplayFast.packedGroup 6 0x145e23e851705261474057c0af000d142e29883a7054e07141d5847d08f617b42fb840104ae0a2c28585b28a630f1c15381c500c211f423c8531109609fc13d825304b6160414985a7015e218216dc5d1024616c2057c3a108f211dc1c7838705b615141a480af0891142e091850b0a3d1006030827b109610022bdc01f022115b623e847b0afe0f942bd455b9062001a298c47d08f214c2297c15d028514ae18382d08a03005441e414d802e001a056c1c5015a053428085fb0bba18f400e8527802220f2284c01f04f91406056814d0cc60a0403085010356144c00f881506da09ea280c1890c4a063c23d84790a56199c1fd83f905ce0f5416683070cd1124e0a9800f01e505360a6828107320e1c297849305620074277c061079a0ee40ae81150a9e043c20cc5390c59103e03083a485af06ec207414d8832053419c802d05ae02b420c83b50cae144c0804497853a02fa16bc06108f211dc1d2844b07b607940f982d70a72194221ac849012510660e2828100c2007c13d827d06da044c20c83a4880f0f6c18f436d87320e1c0b482b0807b005c01e42d7880e063201ec00b025600f2169c00b10cd0536140814d10dd0b2e030824b048e0b2a0a6c3b50502053414e83bf0a1105360568281029a01842fd81c5003a156c14d414d85020a6c153814c859709ec00c885e829b018416982e7059e0db4065c06101770f7c1d240ad850210c40168871086a10cc22a845708a6149c056806105a6032c05d829b054e0b5c2fb40bb85ce018405d814d05fe0b2c14d82a706db17d416bc1c5003a09ea0a6c02d00c211f423d84770b3a10140a682cf092d0b4e1cc838f04ca097c10dc0110549032e1c78431070e0d1c164802d00c211ec23b82d705a610742328496815b00b423e847b07320e3c1c385a50ada15fc1a580a7015a0a9427785010022099410d836d017a0b4c24888490b3e12f426f80830195149e438828108fa11ec14e83bf10da149c40d826290db0a0414e8871077e0ed4284c47d04c6206c436850890e30a04437c49507820a744364869886211f423c8241047201bc2a281f50b4e10e42b7449380c221a4249452f80c20a9c434852e90db098c42ac24b048e2152018c019006115060ca854090d7046407f4869909609ea433c12b01e521960cc80e6842f07140b8838f070e0d1c10b834885a70e3c1c382d3068d218e33285590c912186425800690bb0064099485b800a000c42cc38f048220dc41a4853820a18da425c24b0472007400f816e8bb711942ed4845803209f2420c019000d20ce1fb82e710e9124e297849290530cf41684825836e063220cc41910c9198633084650cc5130e09584c28a5f0f1c23e847b0a5d130e00b810e8803130c1e384008b7f048c08c85be90470d541a5481d8026098a40ac01f0225204e1ef8345100f01bc171480388c60f2232ec42907710176067816d00b9196e18382cc8cb306ac088464f837204022a1c3ab029203dc0c7829d077e150c17383f08b5f0d1403785ae8c9b08f412181a28c8f06ec0c645d7841605ec1274461889e11241ac84608bab175c2ea824e8c7706e40c4463588520fb2310c33301311866181826c8c270d74152460f83ba04ea23fc2c508fd182614e82668c07109c1fb4461841e11820e6c2e305ba000c17f85768393073411981c88c03047408045f1874e0bdc13343418b6a0b8a19fc33f06820e722f4c3a704c50d7e1af844c8b9b0bdc2e0c2e10b6b000c13345af87be0b922d6c1bb0ab116a6006828b04c9074e0e9822e8b470a1c13d459b822e03922cbc29d05ce099a2cac28105ce09922c8c4630891163e20783b502011636142826c8b1710a41f7458983ae071a0cdc19b025221ba2c3c197031116161d585028b070b1403545798546099a077c18f01dd15de1328573850209b22b8c2e70ad7063c1fe456986060c1c3c74567854e09fa2b2c21308c1158e0c981888abf0bb4166455d8502156e153827a8ab306540c44555822a0574087455187ae01d22a3c2ed0eb1150e1d582668a230eac00982668a07004c07b44b78516006401c447388220b442318339089d11661a78878885714440164093801a024a018c00d006102f606b80bc842311d4215409181b2024206ac47308b1032e06a80ca819b035406640438086084223fc0e108fd0da60708368805f004c01744a3801e2072036c0e100d901ae070806a80d3038403440d381b6034a068c0db01a10f4623e83d0812f037c04b409981be0262230c47908c110be23d842e88df11dc237442d88f610b2236c47708d9117e23c845e88bb11e422e415f80c2057a242c35b10650dfe228844c845f08bc1bf84850945127624e822e894b08bc25284a28957018c02b4499860609ba245c15d028d121e0f28481829205120e2c1c50be2122c0e2864d00c20c6a159c169003601720e2c2b3038a0f74030847b08ee1074211c2ff08150ace0e2806108f611dc1ca838705660f6c43642b3872a0e1c18e82b288170aa413742b3838a102c23b847b08420e1c1cc82b3071e0d1c15484af03ca121c3318625060a150a205c0610636108c0e2431b896206ac0b48817028d071624c848b08f211dc1cc8395070e0abc0e2831b096e0aa420583df089207942fc83210901102e33484ab048e08e40e3840a8637122c24c81c50732))) (q (q (ReplayFast.packedGroup 6 0xe541c78247048208e404d883d0c3a17f41d280cb0a9e0f6c1eb827f06da071c30f82fd034612a417681970a69026e01681c5015e018412382390a72032c30b827f01aa071c054402d81360414016847d08f6032c2cf409b813a00b403981c5009a0e54123849701361714052847d08f6137a082c09d005a01cc0e2804d08fa11ec1ca8247020a125c04d85c50c16023426f4105838a02bc03082ff04fe0a9c01684ee81ab018423d84770959032e0268061072a0e1c01f840707490276016847d08f60e641c7809d054a15fa04ec04d015a0274249811507750296046860a813b029401681c5015e0134030847b08f20e541c38247048208e404e803f074a0f6c1eb81c7063e068413f827d0152094425485530ac214ec1f58606813b071403980af0196045421a809c819701340e280ad005a11f423d824b048e147c0b98574814b00b4050c47d08f615fa04ec5c50246192a016c02d014a02740e280af009a018423d8479072a0e1c1238241002605840cf827d07f20f5418f409d809a0184050809d07490286016810501a90276052802d000602740578061048e08e40e383e10142215408884190162111405940a580e607140b8817907be0f6433484290ccd00b603980af005a20f431e803f809a032a016c04d00c200b4410802d015e001c01f809d00e6151433180a5016a182c0f2815f1016199a052c0730c7900b61238239038e0e1c1ca831f00e600b43318669060e10aa016c1c5015e01841c38395063e09fc05480a5005a013423c824704820e9425483d7083207cc0d1814502a6218c2028557109a14da052c04d00c20e641ca838f054a02941d283d707be0bf413340a9815e01841b68112814b01cc2ee40a380de0d14059403f807e02bc23c84770146216422540a3815e0e3c120855a807f0e3c120883500e602743058847014600fc03980af0bf6054c02a864b02d2144c2b140a3842e028c0a240a1871e090400880c8813b0e1c11c80d1015e027405480071036027a04ec09d00e60e5412380990c16029404685c5001a0714039860b070e08e4069809d072a091c04c80a5011a171414580af07320e3c3ff80a08157018c01c40a588fa11e427040a180e6182c1ca82470132071404e8387047203440268479017e085c2e280ab011a136c14b84dc813f07cc0a2409d80e611f404f81ff0402027410b80a11036139204fc073009a0184052809d042e027c41780d580e600442ee40a1815e0e3c12088110191027e1c3823901a211e423b80d50352027c050844a835301cc04e82170026213423e82470482004c0d484e881ab01cc33383e707ca0352108c1e503150356039807f0c1502761c3823901a2091c120809d00de02a4331821102be068c06a42118cc60e541c382470472071c18f866903760c1c27540d5872a0e3c17e866707ca0f9c27340a5814a0e1c11c80d1042201cc05785dd0152004c00340a988f211dc05580a9089502961088399071e0a941a98073049609040ad825301aa12ec05280bc84a711f4123824107c60f9c0d48525077e14f2108c35300e602f405284bb01aa0f8c1f283e7070e08e410880d0842f02bc003421188fa0e541c782470482084403781a305fa14fa108c0af102105e6026840e80e707140398171009a01840bc848d109e19920e8c11d01fd05e6229802d038a01cc0b880af10d220442ed415f809a018423d847907aa20ca039c217015e11f423c8395048e057c19e84390a9a00b430284330ade004441b809909e2062c03984e082bf0e3c2188387068e11f423c8179005a14cc2d3866103ca114c32f84af02bd05e602680ad042e0e3c2188387068e00440e280af00c211f423d847908e200b429985a50b4e1194233846908ae114c22a82cf064a001c1dd885b03a20b44276821105fe035c25984b504fe120c25282a7053e05e415d4217842e094c1cc838f054a0b3c12bc2e710a2176417685c884a7092c12382410472175210bc24b048e090411c833d0ba9072e004883c815f0714057801f003a17ba057c1c501f20e541c3824b048e08e400c801d0136034c09d821704ea02bc0e585e30b6617e408e81bd049b13d428780830999085e07c8217015e09dc1258247003204ec20042178496091c07c8019027608e42504105809a0f6c20740af88f611dc123823903861082026c3ab015e0134123824b027a0a2c0e240af875601341258247026a04f400b8241038a02bc0ad800d009a0e641ca8387048e0b2c1588063013200e2057c04d038a0b2c1b68142809b02bc02681c50742018423e847b08f211dc2c98105083a09c424a410588f211f4057804d0b2607141d5847908fa148423d85ab005a125414582710b42101432481230b8502be01683a7038a02bc082866708ee11e41d0844903e618da082c3a100c211ec23b84650866199420e817105fe0b4432f40af8756071402683a708fa0e641c38453015e192c1e681050032007c00e85bf05621462082c15d00c211f423d8395071e043c32b81190a3e19741f286690a3605c417e40af874e11dc23c83a1088e1124123824103e6085c0d0847d08f604142a08628809b14c41d383c7054e07141d580610a16007413f827b04a6096c12b828b0a2e02bc1d0847d08f211dc223824d0526210c2968169009a0f942cc424d805a11f42b6824d0af9) (ReplayFast.packedGroup 6 0x13b61ce84ed0a2514863b7806f0eb113b6268839d09c20e9c27640d981ae036403c451f80de1da228ec7490a3701bc3a8451983ca202a28bc21106a513963e884e50e61144e1d387528a1b0df4068450b87560e9c3c9450987561ec2283c15d079914163d584e50e3d13ee3b284e50e0113e639984e50fa513c60c986cc89df0bb412744ed8e1213943b844ad832a12b2275c19301cd13a60f2837f86720dfc1f844e7854e200a272c005034911de072847710d503be08a80ef0315138608c84dc89bf044c0eb810e89bb06dc08044db837e044a0d2c161073e05a42588139034a05da269c10f0226075c09e44d1832a0e52263c11910c912ee0b48142888b0a7425d40ab80c6001400180ab088a00ea1bac381071a0aba04cc099006d0d96031836506ea015a1b2c00506c913061428123005512ee140826086cb018c4048057044e034219bc30504d9026604a8099066e00ea024c04500920d9441a404b808a160c02544b583c210ba24bc0dd01c20112105c20d0416125c11e820d041601ac02244b38416094a256c1b7031112a61538256894b0e2c190449780960b14022421d843a125a248c3a1073e1242250c42905ad125e10f8238892b081c41a4491861a0ac4170412d802e04b4088448d8a6e13e404184d0890f0aa439141cb802e072a236c46d09f60204269446d810e02142634229845211b2241c19508fb039c08a8659031111ee18182cc88f3045c2cd80ff08ef0524297447186aa026a237c119032a039a234c1b7031a119e01f810283a703640e944578026150a01ec12b007902761d5809c886b0af421a443387b210ca0d0c167034107fe0ff823882e7058c0b940ab801202aa207c3a70b9904e600d840e826f04e412181368127006404942578762095a22ac3b10a1102be1b180ae86c30eac40e404386c2010a15cc111022604a409382b8889700e4222c1e3013110e60ca81930e1110d61c68393057e098c13083a705f910ce17b82e100060992215c2ed059d1066185826c88230ebc1d2432787ba0c5c17241d3864e074a0adc0db01ba02d4070815b0c4e128c2e7438783d2126c248415b81c60e1c0ad8144870f0e441cd80dd054a004407080450292036c05a84a30c4e0e1c074415b81c2037411f82490732056a207c169021d060e0c1806c88130be417d809a880f09f415f827e880b082c0cf4401801a09821f3c35705490f96008804482d70a2c422416582d6059403943e1802215e21e3c3f703c20ffa1cec193072b03a4243818a86930a2413240b18012200202dc3390722036c070838900b60b241a48347073a02c40af854f02ba0e52058c0dd01b603840088047053a07cc058800506db0db402b43bf8006011a1cec3910712016c1648349068e027c2e380e101ba128c0a485df0bd6064c074403f82ba00fa1c7c0e101b620621c3c1930bfd016e02d80db01ba17942f9806f016207942e380e101ba128c2f585df0326062a02dc3870712038406d80dd07360e74157805b00ae0acc0008005008e036c06e85cf071e02c21cec38701c2036c00e805502c205741ca80e101ba0e660088046870f0e1c07080db00ae0a9c14e833905350e1e14e8339003a0e1c31882a905350e3e07080dd02ba04fc0228394870f0e1c1c743958b9620fc2e9438f87360e441524387800a037406d80b100020384022829d067204fc02d836d854e0a6a011c0e101be143426b802309810da60ee81d502210ac6197832904f905661c0838d0561055e0ab815900e50276138809d103a0d74017424f860a0b320ecc3ab01e900f600b800b007a077c0ec824f01e90d4e0a98144807b00dc1b4803c867f0d6422f433588be0ffa198c145028e05440a782b982ce01ca056c1530159023e1d4808e815b050c0a280ad05710cb619a8331005d0c961118178848308a412042bb80260eac15d409d813a0ddc0178329013502861b780a0863f02b40b742b9801e054c2498275057203da16dc45307e10b2e19e82ce857705140a180f301ee09dc10182ba8573080c15c42bb843e0ae60be8072853f0d94064429786c2032213bc0f703ba03ca098c00b026203ca13ac153001e124c0ee80f681ab007c06a4259801604ac12c425b86ba026a12cc0f3041603d212bc01f04fd094e1018144849f0e7c088424b857a0ac2123c41f084a0cb4217424186f611ba11cc3b110290896142802b811a00aa10dc4650821028619580a0842f07cc225844f028a0f5c2b240a7840e029c41a41ff8762007c0ff41a5828608740eb81a483ff043c0eb8147043a069e0d38146838b08940d4c37901a505560aa8144834f050c0d2c181040a01ca0d0c10d02f308740a34173829e050a0afc01b02bd05c607080df002e002c095803682c3038406d815f82d20152082c30504dd03561d8827a81970cb421640af8426117a056c143043e0512054c04b008e060c035402d805a175a052c02d067d02860168408813b00b415c409b805a0e72039c02d049d01860d3823b0349013610681a2807f07940a3402d80e600b4312809b00c200fc026406187320e3c10d404d8136004404d881b013602740508061009a0e941eb814503e60f6c429409d838a013423e84790496091c12082390baa02fc40d801310aa095c16d80ad013a0efc290409d8a0a0964283409b805a0714057804d00c2)) (q (ReplayFast.packedGroup 6 0x9c617982df073209c41ba439984c2097c00183a105c50b7e16e82df074216d21cbc26709c6097a0f8c1f100b50e461618072808b0b14022438f8406087c02d42238026007c1d8810f0af6076417a802d844600b21c4c2ef00e50db60b9805b03de02ca0fec2f703f90cc60dd8826865306dc0dc875485b31e643cf83030f350aee14a826a85731ec40cb875684b7064c3af424d8762095c203837100e5092627283a4848b0ddc13182bd046d08fe1ec82f700470b840118592805b008c01642378046096a0fec0230b410596011832882b7008c2df4157804614ca09fc02302c90386011853481bf008c20440dd80460ae206dc02302ad02ce01183308143008c050409d80460272052c0230575026e01180a48103008c41c40738046026a02dc02300e5015e011839f04fe0dc420382e1092211c2022c0410305008e06d80dd0046016c0598057077e011400285490b8d015e0ad804501b60374011805b016600142a440458046036c06e805b0166001400180b501c20e6c1c8823700ae01540b485cd027e011415280df01c2103c011806f00060e5c122823f07360e44124813b05ea067c04082710b6607f211bc0db01ba008c02d80b302b60efc2e3415b82b6070e14e81490789056e02d802301b60374059800301c201142e34087875a1072040c245049204ec04081d9010d008e1c4823f072208dc01181c2810b0f7c16e4081810a02040ad40878b9216e408c85ba810b056c06d80df049902060408087010a1312040c15b01b6037c267808109ed008e01185e484bb000c12e41d180060b6413341c38696130a0adc15b053a038406e83990b95057e1ec807482b7178407080db0046188c0ad815f003a0db20afc54900b6001426b860c82b70ce419e860d0c3601bc26b40a3850200ba041c2810775008e07080db0046005402a815d071e0a9c1e6402587562082011c0e101b6057c011805b02b607cc315402381c2036c0af84ff0146007402a805703a217241228249027605741e9824501c2036c11b80df036e070c26684f5097e020c012850f04e2008a1e9c86b0c21074607080dd0946174c0ae81d0814713fc07080db02be09141cd82490b6e1714051861502760a1408e83d30a29028e27f85b7050a171427f80e101b6057c12282370146070c26440a3872e0e2412280db01ba08dc18e80a3038613640db862a8b9b038406d815f048a08dc0e145c5872e0e6c14845b780b6056c0f986308a930e2407080db0736171227fc05b02b607cc2db44fd853a0d8226cc397048a0e6c12482910276008a26bc0db01ba02ca12ec25d05c5132606d80df09fa135c264808709b113f627f8549010613f227fc085010213fa1dfc0e101ba0efa2e4c123023a18fa2e2c2af00ad170e196842c8b7f1174089822700e51176088817d0225086622e833f0432117a036c18500d916ce2f482fc8b631f042c7c33d0f8d0bd61d580f2841b054c0a0412f829e04bc07940c9841a032210cc2f50b3d033610c80cc891b0c0c0dc858f0c3111b6236848c8b571ed419e87ae8b4f15a418287dc83b3004c0ec45a586ae0d2a286c4530f6107de23287b282df05bc0bd814480b301542868058839f07dc0e7410d803604320e7c1cf093916861ec800505c200041d385928b3f0f64171459d87b20bdc170411f823e039a194c35506520dbc04d459384ca099c05082e284b70994131832904b5164623183ca811f0eb40474171802e05c2299c00f0b25030e00b80c28a130e9c284403d848600f226dc3af0b2112de00e853288670e9c219440f801a12da0d3c3d9081d03f608b818d03ca051c0ae80fc82c30ebc00d816902c2136c0d340ad801e02b20d2c01b0349166e1ce87728b1307940a041ff803e07fa01fc103007e191a2c1c00b01e9069e09c81690b22069a12cc1e502ed03960d5858301c905c612c817102560b4c0a785888abb15741db4599893607a22c9c0f501ee04a40ab4591838205b40894589834201ca2c1c115021910461ea8410864b12c409c83250b11126615484988b03119421d41bd860e06f410d457f823215b440744678372119c407457d83760c1c10d4579811a022a105c20b034515762ae83c08aa706ec2a94575836e06ec3f8456f8efa01bc3b0456d83ca1204072456b884e15aa261c1f502b5030e0b884c28153030c054456582a603da0b2c07302ca15860f7814089870964261812b05a6044407a817b04460da40394497832e0b6a016c369005902b60568153092d1576228860283ff05840b481fe8ab706dc2abc7fd0311032e1ff83f703c2032a2a9c789036e1ef22a6c3ad104115163c1806f0f45150e0cb87da8a83052404f453f8332162a29ec203034514a60a985288a7715741dd4539811a01f229bc12309d514d615682ab013514ce18c82ad04fd112e09183ba8077112c01d4477823211da298c4510b2114a629481428a5b10a418382d68a4b0bfc289c1bb04351416188827c83b7076c2174299860a0a62272c4ed07561394285874b101607940a384fb82ba144a27cc79100de1dfa272c4e500de0eac27684690a0913961d584f909da11a42724299820a0a6416844f989f213a61d584ed0a161d2c21584e9067a1e5a274c19705da0e8421584e9101513e61d383ab060a13b423482cd09f20bb427d44ed89a213b2289c2a90799) (ReplayFast.packedGroup 6 0x106620c87808993158c29044bf8312064c3ad84b9837e147224bc70f0d9e02c434744818f62161c3ab444585fe12e2214c4e10f11027604e836087d70c0c1f5442585da125a18cc00d075a0a2c00c8318883b0eb40018005063309f41a28319046d075e0dc8600814711ec0518618834f07f423f81a7012a075c13f4313862e0c4c18683a705ee117422280728803038413c435986b20d2a1e9c3a901590c3e187855f0ead0c3e182877e85c7015c00e871e84db09b41e980150e3d09b600682ff084a0f741878315083a021c171826d0502100425f82a10455109617f85770f660bfc28481b909710f4e00682ff07be0f4c3d981b9084a12e42844425885e07321e9c30f062a0f4c20ec4290dbd0f4e00683d2865f047426e877e80730ccc197803883b3076437b40b9878a02e41dd41db883a076c212445b8032113215fc6ad02321a9a09dc17d0275020615f8080855f01541be82ae85fb0e041c182fc885b000c043826287fb0eac05642bd8756124a128c3dd075a0af419382dd010e094422d438986ba0e2219ac09b010907861d183fd085a08ec0f0833487fb0e8c1fe848107ed12de0068500894f006413c420f815e117c10785848903083c22f447f85ee0f6416e42778b0a09dc29e445d874e0f64065836306b20b7a22ac07305221152214c01108b210a4132439180220e9c17b85f108b20e44132445580220bcc22a445985e60f82226c087000d1116143826504be000415e85a286230c64188442f84ce02841324429851a01ca207c003010e09921f4c2df081e09720ecc1d907d10fae16685950c310fa637386f50b5a1b4a0ecc6f507d21b2c0ec8197022a162c05180d487d31bd4030818f0c6a162c228845305ce1be4017851105860f9c36582ed0de60f7c28c844c833b049c094805a82af049c09483a902ae067402d424f866e165412743d188ca0f2a1dbc0870016053202bc08700ad0dfe00e883c80af0c5c02b4375808211fa18ec32b06390dc611a84c885e30ea44274247885210320dfc2a90a4504b6178830f05b9021e04384ed07560dc43c884ed010e0eac0968005073e091c2858587101606fc0f2878d0372051c3ca815d062e159c1e64371810e13a2123c08709da0eac272878e825b021c1d584ed0e9501ee22c807a812b0a24186827c810f021c1d584e509da0dc43e7876706fe0e9c030839f000a04b4352808d012a06ac0c440958222117404a83d109a904b627284ed0756021c1b887cf06fe0e9c1d0839f000a06240d581bb022604b43ee815d0b22091a1b8c4ed09ca021c1d58767074e1f6c1adc1b70b0d0a4e0db81bb0fa9021e1d383ab09da0a4c04387e100de1ec2149c375037e021c27683ab0a3e1d5a0dfc197094d021e1ba835b010e000c253837107d20fac17383b7088a0f02043c005073e130c1d383a1092a06ac0df8293085e0b4417f827f09ce021a149c4ed074e0eac1d0818d03ca0a4c3f3843709020f0a149c339089a113c228846307820a4c1e4435b89da0dd41d383ab07420e7c00284b709b21f940dd821b031a0d6c3f344d9800a0e7c1d58375096e136c26c44b785fe09fc0b582a70a0e12da26dc375073e00140d58111022a129c1b883e90771136627683ab0abe1dac32d82d707d206221bac4ed074e0eac23487d30f5601bc3b287d1032e202c17682cb03ca0dd43eb44d782d60bfc2af44c9830a0162261c2890a0912de08984df09a608d40e344a7873e00140c481ab092b044c088815d022a14ec1e64455854609821cdc77b00de1d7a1bfc3a707561394261437587420dfc1674371873e001416682ff04fa09fc14082a708aa0eea035c495071a01aa1adc1e508e5088611080548383070406e421f843e0512116c195067d08ae1ab834d0695029e1ad80a681af035c116822b094d07be00f83b1001a05ac145834503de09ea1a2c4350b450cfe09180e6863f154c2644043868a010a126c01f04990b7e17b82de82170034085412f801604ba061c00b01850826104833e84730f741cd41d786ae0dd2045c3ad096d009e136808b004e04020bfc17f063d04f609e813703ae08e21a3c35706e20d1c03785a486230c4403944cf836e1b6a16cc2d9099e1fb418287f0899f0c1c18587e8899b06e43d444c98f0206e43c444c58b321272261c4c3032606543bb44c38a861d9a25fc35706de01ca0e0c1c1037e016a220c441032e0654364445b800a000c0f7827c847f0f7417241e3850a09aa036c04500da0b1c131409583c60252113c0130756156a0d4c45b054902e614084fc80a70e9c11f4043808607cc2a780070172014c11381a8894706541f6444189e21bb219fc441067d12461c28393063911c617b859e88ab15541e640578742015a207c2c305490ff61cf83a307f91026143807284bb0e9c17b83d904be097413243d389ca001a1dfc01b09b50ef61b7834a8737000c0008399875a0c5c17282e1056309fc203837106aa0ac4039437586e20af403941ef86ee08da085c3ab0185042600983ab0a0603cc0c781150a7200ac051c2e70145035621483bc805b0424085802c816f0ec42bd409d81aa115415e809c8087204c1a2809f03e6010c05b4163828a050c0f781eb02c50d06154826a8663114c31a416382c6016a02bc05705c9087e0fa821f02850ca619483310e990b7e1d383d90681)))) (q (q (ReplayFast.packedGroup 6 0x47c0108199075a0ec43de839d0e9a154c01ac3070c8e079401a41998f720ec43e0411f812a019c001802100660e7c3d787ab07620ebc3d683eb0f65025623b8067012a1eb406ac2a9079a0d040ae82810286070c216409580421ebc01983a3073e0eb43d981d70d2e16a414582e7101e0b3c16681e506720bfc0a3844f0482129a033c067012a08f413e839d04dd025603387ad00420cc43d740678066019c04a8075876201d204ac06700660eb406a406780660ec41d687ab0f66075c15d4035874611ca010c03300420ebc0fb80750f55008601a811f00421ef43b081930316096439440218066019c01a811f04a20b240108199097e06ac0dd85450a3a1e2c15484eb03c60f3c08a815d021900860198067006a047c128827b012a008413e82b0823f00d406ac57f085100d601987b301aa00d43d640678066019c0fb811f075e01d208fc03300ce07dc136825107660b2408f8121873a12e42b7411f84fa10c4137819301b213ac074811f0312062c09081e5042a07e40f481770936179c24e426f84de1a1213ec285068109be00688010dfd09b612884310c6618bc3e2875b032603a40c481b5035e047c0c581f9098909461d887590326135211ec39d0eb507de019847700cf03543d681f70f560ebc03341f78eae03543d682a905920d04140828504de1c7c34b82ff002a003421980070f620d6c27c40d5873e0eb41d887b30f5606e43ab81d70d2e07dc06a4235875e0eb43db4199863e132204ac3a3073e0664006802305ce025411a80b10d8e14fc37142358dfe14fc393419987460e7c34e869f0d0a19c40cc8011088a162a0fbc2f70b5103562c387b080eb0e743ac40678f6600d60df877e806701d406a803304da09fc0fb87230cf60a14225403380360efc09c816906e201642698033006a018c0338877085a184c2074137891a0eea06ac13700ea035411a832504a21ca211ac13701aa01d411a823d0e51071e0e3872281ab01d418d80d50e3e07de00b827c83c7121c291870e81ab01d418d81e3026e01d400f831303ee035404b876081ab0c4c00f80d5012e16b43a441f78f6a1ecc3d8877f037607dc12341c789321c920bcc4df02f2071a128c3030f0609443e041e38e4619ec24381e2847b1cac387857d0e4908d600f8139034a05a412284d3046a08f40c081f502810c0e154840b0a460c0c3c2413780ea0c3c0b0826d0aa204dc00b8727045a19ea187c26d0aa201d418d830f0e4d04de2a88136861f1ca42d6870e85c706ec0c440d5803e035213fc07504da07fc00f827d812e1bfa136c07506361c7a12dc01b102109462c7852a826f120c06ac25b08f9025e0c9847c812b1b94058872880eb0354040826d0f7e01d404b80950f7d025e19e83a707aa1b8400882cf05ce09941338281053a157204ac7bb067a106203ac08104da1efc3d587b900ea1eec04a87b708a61d640cc886507da0ed413582950781025604080d50f5609b43dc80750f021eec18b825102d6001429080610d3204dc04a81990246023404b84ca84db02043d580d51042154404387bb045a1a6400684e68103020413e827f08ee09b215cc4eb0ec509fe040827f04fa0ae4171848109c21e2a171c11909d61a1419f822d04b50ae6040827d04fe0b243d885ab077909fe040827d01aa09fc1368821010e138423c849684ff035413f811909d6135a13fc82102de09fa13ec0c701a909c616487ad0f6a16ac154825f85960a6c173825e84db1eb418787b08493103c17c80aa82df003422d40818492020406a807502de0b8c13887ad0f621ed413e87b107ba143413682e705720fc2136c26d05c10b8e138827e85631f0c116869a84ff0cbc34b416f81aa01d404084e302dd09f627c835b0ead05be0b78271823204040db847082df13643d6407581aa0f7403a412d87ba0e2c1c1834b0259020606a82e302be03541ee831704720c4c0b78251000a021c04a827d04fe076c04082f310560b72128c313062e0f7419382e105de0dcc411416f81aa0944002816e84a30c4c18b83dd012a09f4203827f03b6026c1288271010105be06a83dd06260c5c19382e105de0ac40ed801d08d6110c0b7814685c71ebc1ee82e307490dce1b981da89cb0e341a544e3810e208226cc341050a0aee38f86df01621a5a12fc29d04be0a0415d44d789c21d22198c2990efd09263d7815f823213ac3ae40d582be03543dc824906621efa20cc42b0eb10cc63de833109b21eda198c7ab09021a6419f81930eb109260af87bd01aa1ee42a887bb09c6057c06a87b90aa21eec124869909ae1d62124c15f0aa21eec11687aa81ab057c3d580d506621edc20c87bb0f7a09243df44198f7a0e9c20c43318f7a1efc18987bb04931d640cc833081ab1ef43d583df09ca1edc06a8699001a0924273c8010e410356091828501aa15443dd44e58f7a1eac18987bb0b5a1e02271c7b70a8e11ea26ac31f0311106612e82810831057e0af84290f65131e17382ce891b0a0426a44818516006426a44718f0e131c3a4415f8afe057a12ec2f704ba10cc12f836f0b491116173802282bf057c0dc81d70d2e12343d6824502d6111428443bd88561d5a0afc1b90902057c3d7427b85ee1674238845d07790916006801902d60a2c122827a86270c4c0d344db85ce0b2a26cc3031051135613e82ff1051) (q (ReplayFast.packedGroup 6 0xd740068019015a08c2018c031038a00341458019007e00ec003842d081e09b4033835d03b200e407c81c905ce0b3417f8279055a038402880df06660184220863b08da1b6a01dc0f9001a0a2c00c803f02de099405f82e7059a0bfc13c824b07060bf401d804100d100c6006828b0032071407c844d04ca02fc1ae80311002076403382a480630064006844d007e0c6402b8030807300e401d4031803200342268245017e06340f28147028a05ec0278375026a00c20e2c1c503de0eac145802f05ce00fc18c809d07fa08d2034c00d0516006417c803b058a01a20f7c033038a00341458019007e07bc0038087081e0c641738217046b1b4c32d86f6842f0a2c20782e7085a0d7400c806705960b3416782ff067209e4125837b042e1d020f7c00d003200fc22681ee84630a940ecc393058a00ea0e2c00d007e2104043831903de1dbc02b86f3015a158c3e84093873a1b2a02bc575099a1e6a01fc03f003a024c1d6805682f30474339416b90ae046604380ac8127024c0ec811901f200fc00e81c5002605ac1bf86e482d705ac007885702a6021c079817901ed04660ec809304621e5408c84eb0ea908c623481d9812600fc0ec81ff007e004c1bf87bc83b3024c01f81d9034d086e29b8772834f166c3ea4133801e1592049c467007e07640d38133012507de1ce874c81271e843a681f701261e720fbc453032e18d20f0c1bb031215ac16b41d987620c92099c1a7007e04cc04983ab03fe02b40ec4133834e06ec01f81ff03c2024e049806f026507860698188834f119c01f81ff0086069c3c041c5807e123c04381c4834f06ec0d341c5807e0074145848f0b520bcc17782d50801069e1ef8185831a07940a2814701fb05240ae83cb0a620f0a069c0d3032603f2049c3a7062604cc12e800304e611fc415809282f30964307415b8292042209dc01d046904ce1d3831305ee167412f830d03c1024e1d3831305ee10cc14481e080d301a412181850c42024a07ec1970fa5034e3b281950ee102ee06981c50462056a040c1b90aad00fe099803f017603e404083ad062e1ae4387806f02a621740d3813b0579020607e80bb02661c6c0dc8133007e08e4040871881fb05e407e803e82f302ec099871b0e3a05e438c413b8b0a1934307413388d202ea07ec01307560f642f882f70626083c1a480cb05ba20ac0f040818752004c2f882f7062600bc1a482c304e60cd201fc0bb007e010c0fb403f817600fc1d680fd007e02ec1d6808081fb04ec38840818232020427586fc807f00fc05d80fd073e04cc39a873708ca06e41ec821b05fe10342138189031e00cc1fc806f08a20b9419c8580826702ec08c84eb0c9e1c2a07ec313007d020605d80f9036e03f40c48081032601bc33b801902661ada01fc03f075a02ec12887350e661cdc0bcc1b902f1094605d811901ce06543278742807f00fc05d871908de1c4211cc5870df900fe01f80bb027706dc05d80f902020204037825100320464300867c822711040c4403f817606dc05d8113007e02ea089c743095a1cd205dc13b022602ec11c42478446027408a808281770ec41d580ba8473044c01ac0430069044e09d801f0762044c02bc3dd00ae0e92089c13b0762044c17882390e8a1d1c38e81bb0b0e1c3211cc2390e86114c1e08457078508e611c83b10e3209bc23281ab048d08e600f81bb02f21c9c29386c282f31194123411387620c4c00f83b102261cdc24187448227007c1d8827b003e0ec413b801f076208e40bc811284f71cd4241874284ef1c442418718847305741e782a70a4a095a0b5c00f107904ee09d8239075a05ac1d58313048a1afc0a982750416161209dc16b07561cfc38987210c8e1afc03781e5057a083413a885d027508f6021872082d708f41d683170e5a05ac189867f045a1cf2138c3ab04ed09be00f849483a711d40e9411781c6045a136c087083909761d3825c84bf0bdc22e425982fa0dc2107c363041d05c61db817084a30f741cc4241875a130a0e8c08703a108f6389872d0e7e06ec0c481930e0508d615585a283d300d427d854e80cf0014001806683c706dc300404380de010a0e3c435055d0486182833702420b32055c00900c60262033c067015504861408120833306e4267417f832615040744043808616ba0afc0870a990486173840e822f03e408b82be823f118c1dc8095884e108203ac2810ab9019e0318038808301040bf8142806700d4019839f023e019c1548075012a0cf412f40958f7e0ebc3e6827d0d4200340f1407588ee00cc0338269023e00d41cf827080cf00d4010803300ce025420180750f8e16c41d9843f03ca05dc0e340758066019c03a87ad07621eaa033c11f006a00cc0338121075a1f1c08c81990e4611e4247869a824303e41d981210f9a04640af819985960b9c041840e82bf1ca400e8479000e003434f412182320ae419e856d087d019e0108035006616ac03387b5087e079424583d10f69047e01a802100661ebc3e5811f055211dc3dc83af0f9211941e4411f80421ebc019815f0331025611a87c507621ef2033c7ad075a1eca01ac067000600840198095023e00d4090829903c60e743a683af0ea9078e1cf83ea82431ee41d78120806b047c04a8021006606640f187b7075e0e743e2874f037600d20f1c033012a) (ReplayFast.packedGroup 6 0x6403181990c0201f41d4808f0cdd018e031807e811f004c2ad4063811e01f200ac01500c6071c404408180a617c417b845900de0a8406d826480ff02ac053807f0102004c03e83a90aae06ac20582a905fe0f341e480fb023d0206009807d07520204051855b0db5020603e83a901021bea03fc01300fa0ea41ec85f105ee099416183e7039901f61fe807d00260eac03f40bd825e002c0a1814502620e3c07b407f8ab61b1203ec0ab01ae01f403f82270dad01fe17682cb032e10ac2c3880b067606c403f83f104020e1c05e407d87fa01f400983ab0ab61b3a055c153001e14a428b81870a5e02aa03ec013007e039c03e83ab0ab61b52073c3ab026609d404481a280fb01f406bc0130756156c36c407d832e004c1d585870362062c154840b04d60c8c140826304ca0a741a6838905ce0a6c15a83ef00fe01f41b381fb069e035c0e94085874202b202fc03f04ca099c1a682c307ce0a942528084808b011402f40a9801e02a205cc11501710396248831d046d0386131882d04cd033e19684b480ab033c02a40df852e0a7c13340db819a0a42068c2f70be2099416182a507160a42066c38306560d2c23f40bf8026014a05bc14f01e605f40a040b188261122055c0ef01fd02a606d80f2814f11a436a40778ab206ac229843d05a210ec0c382ff08c601da04dc0150155025e009827080a30e340284009802a002200ec0e3003900f601e804e812b01743e8408b81c6013a02ec05d009d02260f5815480f70ec41d787f880d309f435a404f809e009c044808b00d201ea045c08b073a1c1a045c095009d0226044807b011601bc2ce82ff0816013a045c08b009d025614c839d0df9022e13e8681053219e2044c04f09a209f4341408388720e5203dc39d0dfd013e01a804f073a1c12034c06f09e50196103804a80c30044029404380861c8a02fc087000600fc133842d05de0b1c148405d803600d40b48147028607940a480e5031900de06882b28013018c004803680af006c02e403b801a0f7c17b85f1081e0a34147809b066a0c5420d83910352111a01ac0350066027c0a4854f02ba0f1414a83cc806b009c01a803f0f5a009c01a803f00761cba023c00d00a500ee01a84b7004e00d401f87df00761f3c01f80270d4a1d9c32186410f1e06dc0468825020206240f3811b011215e408181cf06d612f4066403b806a00fc013872f004e00d401f87ad003600fc013806f10221ba201ac033006a006401a80270fbe009c3b3878f007611a43e7403b801a1f640a68087084a1f6c20887dd0b4e144a01ac04700be015c01a867d0e5a078c38840358076018401a80650d461a440de86a8806b004426d803480cb01940eb81e30f2901963c6857d0fa901863eb86ab00d2180202bc0110762007c1a28811010e01840ff80510076015c39a831109520242030c1ff0e6d017e02f86e702f21374368405f83fe1af2023c0270fb2009c35287df008e1f3c0f1878e808f011c39740578afa1c42023c1610fba1e3c2b48512806b2014043826506920f840458408804f018401a805f00c20084030802700de1af400887110e02014c399804703960d6c02b404784fa19f2013c061055201bc134848f00f60f74013801100a6102c13582ff050208fc170834305de115403282a10022122402381db014e08a40a340278dce1b4433981b7022601bc013859c80f701bc247825b04fa19ca02fc07b0552017a03dc06100420aa4030807b00c201bc12d86d10a461bba03dc06f055201ec14985230ed6161c3f281fd10221bba03dc7950e961e340dc840b0b0e0bfc2ce879280d31f5c0db879680cf0794257406180c207a404a82a9010601a432280330a3e102c135873106020a043758161081e10b403387d105ce0a7435381b70a720a6c0468283032201ec044402785fe009a04ac121010713e404380030f2e0aa4048406180c21cc414c808280c3020c030829902c211a43e84027836e009a041c711091e020a048c33d0536165c167408384fa1a4203bc09507d90186030829900d306fc3f140618f2212643ca405f8e22148c39a40578e5a02c4373404f803a00641d6801f00ae013c0918537003e00fc35b8811010609b202bc01f04820eb400c8057011604ec03980970cda06941f0848305f61a2a02bc0970ced014600882a30151013e0b481390962013c269401d88ee014400e821b003e017c00e81ff0e15014600e80190d5e007c1d880970d19007602b801d003e014429b870280af014429b806100ae014401d8775067a0b2c173812301ce04dc0c783a30b021144069839f07fd018602f8057007607fc386833d0a561bf202bc39d00ae0184194855880c3015c3b883d70652061202bc05700bf064c1d8847c80af014411683b103fe1544384405180ae00ec00c8051032613ac06c8189031603a408a81ab037606bc0da817503f202dc2de86b1093e01dc165881f00be0bac1748091017a01e2028c01900a1015e00c803302fe014634381ff0ced00ee01f803b00321a9c028811d020206dc3c84051807e00ec3e8803b076200fc00c8731027205a4258813d009f06ac0c08589031900ee01d8479007e006408b84eb0d1100ee00c803f009e00ec356404f803200fc0ff86810a6e1c1a01dc5370edd00e60c9876e806307ac0a0401980620eac145802f06c2))) (q (q (ReplayFast.packedGroup 6 0x6ec3e24033806600e4022807d0062025201cc03300721384004405181ee03d40a480b8808b01c4019876f00c6147a019c03300ba013402280090ff2191c02881e5025202ca028c05d0012021c002800301e603d40c7802d05c601ea019c05d01f200ca026c0050006021c0b9804d01ee094c0b983af0381011602e8071044604a40494033810e001400180310066011407b80f5024e01361d7808e808b0ebc002807106d2058c016c0eb022200b408740338062005400481bf00d100c61fe86f2804f0524052402180ba005604380550015002600480710062005400e802700121e04387803302d20834367401580c6002401080708013005428d800900be018c1ce84f8801300c40378015010e017413e86930e2e0024005401580620aa40378269010e000c13e83cd012205742a786dd0d2a005438e4031810e000c04b806300ea05cc02287830a8a01bc026854f00621e9c040809103360a9c38a805700b501360b48714808b025c0318075007b088c01f8071007a08740f5819c807b0064111803f00e2011403081290762021c0028003007a0e04028815904ae02ec05a80c501bd00f60308223025201ac1438289010e000c039806d016a00f40a8815301bd00f6043800301ee050402680c902ce00f2036c37d06f2095a030c06b050e0a24043800310560182022c12902e6021c002800302d200c40ce813f008a054c036403182a200c204bc05d00fe01d2049c0a502a20db2047c151038102063a787a70f4a10943d1405f8f0201bc3cd4009813a04ac004809a80ab04ac249403b80761f3a029c0ab07fa13443e7404f8a9603c2022c16d00a9010e070826706aa0d7a020c30b094100ce00d83ab005e079404b820502d200cc0c6818b0356063c086809d033a01141104033802621da017c03308620f641d382f7007e010c01784330b3a11fc2e0825500de0d5c00e80cd006a017c020402f809e010c017803308620f641d382f7003a00d410780ca809f010c17b803f0a22035a021c0f9008300bc1ec83a7007e0ecc1d2402f85ee0e9c017806f017e00d41ec8043078e0ffc0cf840504060102021c2f7006610c4017806f017e00d404982190412084c020c14102ba21ac00e402f85ee00cc218812d04ba0e9c1ec803f00820bfc18a839100860fdc20a8417009e0b0c14880530962008417b803f00c600bc3db4053807e00cc218825d025a010418a804f05860a441ec82f7074e0e4402183ff078e12cc053819e809f00cc21883a705ee00fc16f84e5072d010e019843104ba010c1ac82de808702841b183e8808300cc21883a705ee0f640fe803f0b3a11fc2e08003068e20ac069808106ca010c020845f04120552020c3c707fe121402080ad080a0f92019c04f006602fc02e4033809e00cc1ec82f7007e000c20785f100a6017402fc2c3074e066c148810b05a60ebc05785c307ed014e17b840f00de00cc1c580cc809f01fc019804f00221be2027c07f0066014c03787be8087013c169812b0336023a019c07f01a2010c17b83a7001a0994146828f066a07f401f80330642017c1bc8377095503460fe80d102d601da068c3a7007e034400980d780ba02a2069c06f0456074202fc00d074e0bdc02f402f896e00842b9802e81571bd41fe80aa818f205c0a240ab80761f4a054c01d0107009c3e7400983be07740044061849a0594217402580c2009400c867f0e060e9c29b8035015a1afa030c73900c21cec14c8712804b020c38180250156006439c402580c21cec1768025015102ae38180610e7613bc38940a98cfe09f439c4025803219fc1f1808301520eb404180610e760b2c1168741004a00d2054c0610e761cfc2968712814f02fc001806300c2066c0b84089861606ec2bc408381061b0c008806307561cf4249813304ea04ac1054083810600d2030c7210d7e018439e8089014e134401a40a7875609d40d1813280c31c8403780610d7d010e053803f0085029e053804f0756102c17f85af015a1aea053c07f04790276095858280d7027402e4049801e054c1a9804b00d6012201ec00f0752066c0ab80a8801704ac1db8171001603d401e81d502d20432051c03b006902660b980b303da07c2047c375013101f61ce807c81171fb43cc82d903760b5c296865b0312109c2b887ea80ef007401a407580ea0eac05686d280eb1e3400ec01d007605840454047875a031a01dc01d00460eb407180c7014500ce01d85508047007401183db01c600ca01dc03b008d00ce019809f03e603f42a74023803a023c01187e90fde0cf403a80770fd501d63f782cb05ce0f541d386f100220244132829500e9008e04787ef07ba038c05387eb032a114c2ac82db094600cc0d582e7084e01bc049833908761bc42318011083e0e7c01140a781c600cc03780610de1023e04787a1055204143f986530caa102c17f826b050210cc3fa8775101a1564432883b042a06b40ba814b0989023e04780e3006602ac15480a70e7609f413586f30d5a0a04124848e814f01bc05340ab81c6034c0c581e5055203a40a485070281024e1ee8806811f0aa419e82cb05360b9c14e826b050209840088092803b007404740a788461672047c0e300ba023c2cd40a381a60e52047c0e300ba023c0df81f6807300e41ca408f873a1db203fc47700fb00d4031c0ab00fe) (ReplayFast.packedGroup 5 0x8401282ed004e1b9c1d5801308f61bdc2128005013e07cc1ed81c30085009e055802505da007401a8153013e0b2c0024025803a1b2c0738764801301dc01280130011009601d802507a61bc2010c03f004200bc012c0530de1008601f80a9004202141ee840b0da60c2c37b40218552102c13582ff0502008419c84fd0535000e00188768047000c247402180060b92003c003000d006600e8094802b006c25d80ed02a2068402d400d82ee019c0864005800600140068801004900163ba8005007e1fbc35887a10df213041fe87d6800b1fcc01280050df10046059805c800b000c00888050fde1e8437c8011002a02ac1828004802b0e9c1274009804a000c40240058abe1dd2001c0050012000c0af802707fa005401480ab0042006417682cb002a00a437c4019802a00a436540038046005401481a7002a021c0018033031e062c0f280b70032183c07580bc803300540148023057a1bda004c023002a00a400c8027005600b435787f70ee60024019818f0212062c0a48038805b011c002402b802a008c0028029010e057c05686f6804f005401480a28047005401480210012021c0018307037614b405582d70056009c0c482cd084e07941eb818f05ce0fec0a280af04cd006600c8004802b017401e80058052035401082c90012021c00284030a5a0054011805d01560f5c0454027801200841838087059a0b9c0f040238012008c0024015800a005401480d500121fbc02e80238066063c1714005802a00a406a80050fde015c3fd4005800a00a406a805d0075001601480d50012021c0028033031e062c0f280230fda009c061802d0d6604243bc4027810e000c1d1804108c2112422883f50c120f02011c033031e062c0f281890356138c01180270083118c24583ca804f0f6c01082c9010e000c227842106de0392011c3db019e0fcc05840158046008402e804d002a035400480330afa063c359818b0ef2056c01c40238052008c0418033031e062c01380398042021c00183c507860a7421b84c704cd00ce043800300a1008e01480228057191c0044021804200a6234800880430154019801d0072011402e800900de021c001805f00c203d40c7802100820234142808901b218e40c481ad036600ac014853900f2062c2c6826b024a0adc1a881fb06120c04117406180ba04ac08a800900de0894020c69f008200bc34e405f808a015e026805c80ab0114019805d00de0154026876080ab00cc00e803900120104017839a808b00cc00e8045023200d2022c06f0dc100e6037803f0eb600e4037803f0f6d00e601a804d007e00bc03787c3032e01bc01f80090312)) (q (ReplayFast.packedGroup 3 0x1aec00a8002801b002c0008005046608ec13a81f502ee1aea005c001000a026411981290012124c00586bb003612ec0b4805903060e1416080368013001411d800102e606941db80490d7500060028173001212ec0068001002e004c02580c10032067417a401982ce1582009c00d000a002425d8017003e19ac13e86c0801b0014004800d073e058c0a2812903ca013a006c0050012003411d80dd0356031a006c00502c60026002800902d2000c076800c801300140a9800b0cd609f412386c0800b028c00283d300121afc011827d0ce900160108005003200140108030800b001400482990f01001600e80ab0012) (ReplayFast.packedGroup 1 0x1fc03b800502e600040058003034a0edc00480110d76054c0078065043d000e0028003001e124c099818f000e041c108820c80070014006800102e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15895 : (runProg 6 (evenMask 217) (s15895,get4 s15895 0) p15895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h52 h54 h55 h57 h69 h74 h75 h85 h89 h98 h116 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u56 := (R u55 (R u54 (R u52 Z2841 52) 54) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u168 := (R Z3691 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u5 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33) u129 129)
  have u6 := (R u37 (R u5 (R u1 Z201 1) 5) 37)
  have u7 := (R u37 (R u5 (R u1 Z207 1) 5) 37)
  have u13 := (R u37 (R u5 (R u1 Z212 1) 5) 37)
  have good : Claims4 f s15895 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1535 32),Z2998,(R (R Z6176 u13 13) u74 74)⟩,⟨Z518,Z1818,Z3333,(R Z6741 u7 7)⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z2198,(R Z5307 u56 56),(R (R Z7039 u7 7) u74 74)⟩,⟨(R u96 Z1238 96),(R u112 Z2472 112),(R Z5812 u56 56),(R (R Z7294 u13 13) u75 75)⟩⟩,⟨⟨Z141,(R u96 Z1601 96),Z3048,(R Z6288 u75 75)⟩,⟨Z648,(R u98 Z1963 98),Z3616,(R Z6792 u13 13)⟩,⟨(R u52 Z1004 52),(R Z2240 u75 75),(R Z5413 u56 56),(R (R Z7069 u7 7) u13 13)⟩,⟨(R Z1355 u89 89),(R u113 Z2508 113),(R Z5858 u56 56),(R Z7331 u75 75)⟩⟩,⟨⟨Z289,(R u96 Z1651 96),Z3141,Z6365⟩,⟨Z705,(R u112 Z2065 112),Z4839,(R (R Z6892 u6 6) u7 7)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z2333,(R Z5647 u56 56),(R Z7106 u7 7)⟩,⟨Z1404,(R (R (R u54 (R (R Z2755 u50 50) u53 53) 54) u56 56) u182 182),Z6020,(R Z7454 u13 13)⟩⟩,⟨⟨(R Z379 u6 6),(R u98 (R Z1760 u97 97) 98),(R Z3210 u118 118),Z6648⟩,⟨(R u112 (R u96 Z823 96) 112),(R Z2133 u97 97),(R Z5052 u56 56),(R (R Z6933 u6 6) u13 13)⟩,⟨(R u55 Z1166 55),(R u112 Z2387 112),Z5705,(R (R Z7200 u13 13) u74 74)⟩,⟨(R u96 Z1452 96),(R Z2942 u89 89),(R (R Z6106 u7 7) u75 75),Z7549⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1549 96),Z3009,(R Z6228 u74 74)⟩,⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R u98 Z1846 98),Z3393,(R Z6757 u74 74)⟩,⟨Z979,Z2207,(R Z5323 u56 56),(R (R Z7050 u7 7) u74 74)⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),(R u112 Z2476 112),Z5826,(R (R Z7305 u13 13) u75 75)⟩⟩,⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),(R u96 Z1607 96),(R u52 Z3054 52),(R Z6296 u13 13)⟩,⟨Z656,(R u55 (R u37 Z1989 37) 55),Z3762,Z6804⟩,⟨Z1017,(R u112 Z2269 112),(R Z5505 u56 56),(R (R Z7080 u7 7) u13 13)⟩,⟨(R Z1359 u74 74),(R u113 Z2557 113),(R Z5865 u56 56),(R Z7381 u75 75)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1655 96),(R Z3153 u117 117),Z6396⟩,⟨(R Z723 u74 74),Z2083,Z4927,(R (R Z6903 u6 6) u74 74)⟩,⟨Z1095,(R Z2343 u101 101),Z5666,(R (R (R Z7173 u13 13) u74 74) u75 75)⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R (R u55 (R (R Z2808 u51 51) u53 53) 55) u56 56) u183 183),(R (R Z6036 u6 6) u74 74),(R Z7472 u13 13)⟩⟩,⟨⟨Z403,Z1765,(R u55 Z3226 55),Z6712⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z2140,(R Z5123 u56 56),(R Z6950 u6 6)⟩,⟨(R u85 Z1186 85),(R u48 Z2405 48),Z5731,(R Z7208 u74 74)⟩,⟨(R (R Z1490 u13 13) u21 21),Z2962,(R (R Z6112 u7 7) u13 13),Z7598⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u96 Z1559 96),(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6238 u75 75)⟩,⟨Z590,(R Z1869 u116 116),Z3451,(R Z6765 u75 75)⟩,⟨(R Z986 u81 81),Z2223,(R Z5359 u56 56),(R (R Z7054 u7 7) u75 75)⟩,⟨(R u25 Z1313 25),(R u112 Z2480 112),(R Z5832 u56 56),(R Z7313 u75 75)⟩⟩,⟨⟨Z177,(R u96 Z1643 96),Z3105,(R Z6314 u13 13)⟩,⟨(R Z665 u69 69),(R (R Z2027 u101 101) u119 119),Z3861,Z6817⟩,⟨Z1029,(R u112 Z2280 112),(R Z5582 u56 56),(R Z7088 u7 7)⟩,⟨(R u25 Z1371 25),(R u113 Z2617 113),(R Z5956 u6 6),(R Z7408 u13 13)⟩⟩,⟨⟨Z335,(R u98 Z1749 98),Z3158,Z6444⟩,⟨(R Z773 u75 75),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z4979,(R (R Z6918 u6 6) u75 75)⟩,⟨(R u85 Z1126 85),(R u48 Z2361 48),Z5684,(R (R Z7181 u74 74) u75 75)⟩,⟨(R u32 Z1431 32),(R (R (R Z2888 u116 116) u118 118) u119 119),(R Z6048 u6 6),Z7494⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z1796,Z3264,(R (R Z6716 u6 6) u13 13)⟩,⟨(R Z931 u81 81),Z2165,(R Z5188 u56 56),(R Z6962 u6 6)⟩,⟨(R u32 Z1203 32),(R u112 Z2429 112),(R Z5749 u56 56),(R Z7224 u74 74)⟩,⟨(R u85 Z1507 85),(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z6136 u7 7),Z7616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1580 32),Z3041,(R Z6260 u75 75)⟩,⟨(R (R Z614 u74 74) u75 75),(R u37 (R u5 Z1886 5) 37),Z3528,(R Z6780 u13 13)⟩,⟨(R u52 Z993 52),Z2232,(R Z5393 u56 56),(R (R Z7065 u7 7) u75 75)⟩,⟨Z1327,(R u112 Z2484 112),(R Z5843 u56 56),(R Z7323 u75 75)⟩⟩,⟨⟨Z189,(R u96 Z1647 96),Z3121,(R Z6343 u13 13)⟩,⟨(R Z670 u69 69),(R u48 Z2048 48),Z3875,(R (R (R Z6885 u6 6) u7 7) u75 75)⟩,⟨(R Z1039 u116 116),Z2295,(R Z5594 u56 56),(R Z7098 u7 7)⟩,⟨(R u25 Z1375 25),(R (R (R u52 (R (R Z2650 u50 50) u51 51) 52) u56 56) u180 180),Z5974,(R Z7416 u13 13)⟩⟩,⟨⟨(R Z349 u69 69),(R u98 Z1753 98),Z3181,Z6576⟩,⟨(R u48 (R u32 Z796 32) 48),Z2116,Z5015,(R (R Z6929 u6 6) u75 75)⟩,⟨Z1138,(R u112 Z2377 112),(R Z5698 u56 56),(R (R Z7189 u13 13) u74 74)⟩,⟨(R u96 Z1445 96),(R u113 Z2927 113),(R Z6092 u6 6),Z7532⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R Z1813 u97 97),(R u112 (R u96 Z3306 96) 112),(R (R Z6732 u7 7) u75 75)⟩,⟨Z936,(R u98 Z2176 98),Z5235,(R Z6970 u6 6)⟩,⟨(R u32 Z1218 32),(R u112 Z2434 112),(R Z5785 u56 56),(R Z7263 u74 74)⟩,⟨(R u32 Z1521 32),Z2994,(R Z6164 u7 7),Z7780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1546 96),Z2999,(R Z6184 u74 74)⟩,⟨Z519,Z1825,Z3337,(R Z6745 u7 7)⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z2203,(R Z5309 u56 56),(R (R Z7040 u7 7) u74 74)⟩,⟨(R u96 Z1241 96),(R u112 Z2473 112),Z5823,(R (R Z7298 u13 13) u75 75)⟩⟩,⟨⟨Z158,(R u96 Z1603 96),Z3050,(R Z6290 u75 75)⟩,⟨Z650,(R u98 Z1968 98),Z3619,Z6793⟩,⟨(R u52 Z1005 52),(R u48 Z2247 48),(R Z5414 u56 56),(R (R Z7073 u7 7) u13 13)⟩,⟨(R (R Z1356 u74 74) u89 89),(R u113 Z2512 113),(R Z5859 u56 56),(R Z7363 u75 75)⟩⟩,⟨⟨Z290,(R u96 Z1652 96),Z3147,Z6367⟩,⟨Z706,(R u112 Z2067 112),(R Z4900 u56 56),(R (R Z6898 u6 6) u7 7)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z2334,(R Z5649 u56 56),(R Z7170 u7 7)⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R (R u54 (R (R Z2756 u50 50) u53 53) 54) u56 56) u182 182),Z6024,(R Z7458 u13 13)⟩⟩,⟨⟨Z380,(R u98 (R Z1761 u97 97) 98),Z3211,Z6652⟩,⟨Z883,(R Z2134 u97 97),(R Z5053 u56 56),(R (R Z6943 u6 6) u13 13)⟩,⟨(R u85 Z1175 85),(R u112 Z2388 112),(R Z5713 u56 56),(R (R Z7201 u13 13) u74 74)⟩,⟨(R u96 Z1456 96),Z2946,(R (R Z6108 u7 7) u75 75),Z7550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1556 96),Z3018,(R Z6232 u74 74)⟩,⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R u98 Z1848 98),Z3394,(R Z6761 u74 74)⟩,⟨Z980,Z2209,(R Z5336 u56 56),(R (R Z7051 u7 7) u74 74)⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),(R u112 Z2477 112),Z5827,(R (R Z7306 u13 13) u75 75)⟩⟩,⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R u32 Z1633 32),Z3075,(R Z6298 u13 13)⟩,⟨Z657,Z2010,Z3763,Z6805⟩,⟨Z1018,(R u112 Z2273 112),(R Z5547 u56 56),(R (R Z7081 u7 7) u13 13)⟩,⟨Z1360,(R u113 (R u98 Z2558 98) 113),(R Z5869 u56 56),(R Z7398 u13 13)⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1656 96),(R Z3155 u117 117),Z6400⟩,⟨(R Z747 u13 13),(R (R (R Z2105 u9 9) u33 33) u169 169),Z4939,(R (R Z6904 u6 6) u74 74)⟩,⟨(R u54 Z1113 54),(R Z2345 u101 101),(R Z5668 u56 56),(R (R Z7174 u74 74) u75 75)⟩,⟨(R Z1411 u75 75),(R (R (R u55 (R (R Z2809 u51 51) u53 53) 55) u56 56) u183 183),(R (R Z6038 u6 6) u75 75),(R Z7473 u13 13)⟩⟩,⟨⟨Z404,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z3250,(R (R Z6713 u6 6) u7 7)⟩,⟨Z920,Z2143,Z5132,(R Z6952 u6 6)⟩,⟨(R u85 Z1188 85),(R u48 Z2408 48),(R Z5743 u56 56),(R Z7213 u74 74)⟩,⟨(R u85 Z1500 85),Z2965,(R Z6114 u7 7),Z7602⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u96 Z1560 96),Z3030,(R Z6240 u75 75)⟩,⟨Z591,(R u37 Z1873 37),Z3452,(R Z6772 u75 75)⟩,⟨(R Z988 u81 81),Z2226,(R Z5369 u56 56),(R (R Z7055 u7 7) u75 75)⟩,⟨(R u25 Z1315 25),(R u112 Z2481 112),(R Z5833 u56 56),(R Z7317 u75 75)⟩⟩,⟨⟨Z179,(R u96 Z1644 96),Z3108,(R Z6315 u13 13)⟩,⟨(R Z666 u69 69),(R Z2028 u119 119),Z3863,Z6854⟩,⟨Z1036,(R u112 Z2281 112),(R Z5583 u56 56),(R Z7092 u7 7)⟩,⟨(R u25 Z1372 25),(R (R Z2626 u116 116) u119 119),(R Z5960 u7 7),(R Z7409 u13 13)⟩⟩,⟨⟨Z343,(R u98 Z1750 98),(R u54 Z3163 54),Z6445⟩,⟨(R Z775 u75 75),Z2110,Z4985,(R (R Z6919 u6 6) u75 75)⟩,⟨(R u85 Z1127 85),(R u48 Z2364 48),Z5690,(R (R Z7185 u74 74) u75 75)⟩,⟨(R u32 Z1432 32),(R (R Z2892 u116 116) u118 118),(R Z6050 u6 6),Z7498⟩⟩,⟨⟨Z471,Z1799,(R u48 (R u32 Z3280 32) 48),(R Z6717 u6 6)⟩,⟨(R Z932 u81 81),(R u98 Z2167 98),(R Z5189 u56 56),(R Z6964 u6 6)⟩,⟨(R u32 Z1209 32),(R u112 Z2430 112),(R Z5764 u56 56),(R Z7225 u74 74)⟩,⟨(R u85 Z1512 85),Z2985,(R Z6142 u7 7),Z7617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1582 32),Z3042,(R Z6266 u75 75)⟩,⟨(R Z616 u75 75),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),Z3589,(R Z6784 u13 13)⟩,⟨Z995,Z2236,(R Z5399 u56 56),(R (R Z7066 u7 7) u75 75)⟩,⟨Z1348,(R u112 Z2485 112),(R Z5849 u56 56),(R Z7325 u75 75)⟩⟩,⟨⟨Z190,(R u96 Z1648 96),(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z6344 u13 13)⟩,⟨(R Z694 u13 13),(R (R Z2053 u56 56) u168 168),Z3878,(R (R (R Z6886 u6 6) u7 7) u13 13)⟩,⟨(R Z1040 u116 116),(R u37 Z2300 37),Z5595,(R Z7100 u7 7)⟩,⟨(R u25 Z1376 25),(R (R (R u52 (R (R Z2651 u50 50) u51 51) 52) u56 56) u180 180),Z5978,(R Z7420 u13 13)⟩⟩,⟨⟨(R Z350 u69 69),(R u98 Z1754 98),Z3190,Z6596⟩,⟨(R u112 (R u96 Z813 96) 112),Z2122,Z5027,(R (R Z6930 u6 6) u75 75)⟩,⟨(R Z1147 u118 118),(R u112 Z2378 112),Z5700,(R (R Z7193 u13 13) u74 74)⟩,⟨(R u96 Z1446 96),(R u113 Z2930 113),(R Z6096 u6 6),Z7536⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),(R Z1814 u97 97),(R u112 (R u96 Z3309 96) 112),(R (R Z6733 u7 7) u13 13)⟩,⟨Z941,(R u98 Z2179 98),Z5241,(R Z7020 u6 6)⟩,⟨(R u96 Z1229 96),(R u112 Z2435 112),(R Z5798 u56 56),(R Z7275 u74 74)⟩,⟨(R u32 Z1522 32),Z2995,(R Z6168 u7 7),Z7796⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1547 96),Z3005,(R Z6208 u74 74)⟩,⟨Z522,(R u52 Z1828 52),Z3339,(R (R Z6749 u13 13) u74 74)⟩,⟨Z967,Z2204,Z5317,(R (R Z7044 u7 7) u74 74)⟩,⟨(R u96 Z1244 96),(R u112 Z2474 112),(R Z5824 u56 56),(R (R Z7300 u13 13) u75 75)⟩⟩,⟨⟨Z159,(R u96 Z1604 96),Z3051,(R Z6292 u75 75)⟩,⟨Z651,(R (R Z1974 u101 101) u118 118),Z3620,Z6797⟩,⟨(R u52 Z1008 52),(R u48 Z2254 48),(R Z5439 u56 56),(R (R Z7075 u7 7) u13 13)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z5863 u56 56),(R Z7367 u75 75)⟩⟩,⟨⟨(R Z294 u69 69),(R u96 Z1653 96),Z3150,Z6375⟩,⟨Z707,(R u112 Z2071 112),Z4921,(R (R (R Z6901 u6 6) u74 74) u75 75)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z2340,Z5658,(R Z7171 u7 7)⟩,⟨(R Z1408 u89 89),(R (R (R u54 (R (R Z2757 u50 50) u53 53) 54) u56 56) u182 182),Z6028,(R Z7459 u13 13)⟩⟩,⟨⟨Z383,(R u98 (R Z1762 u97 97) 98),(R u55 Z3222 55),Z6704⟩,⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z2135 u97 97),(R Z5098 u56 56),(R (R Z6944 u6 6) u13 13)⟩,⟨(R u85 Z1177 85),(R u112 Z2389 112),Z5727,(R Z7202 u74 74)⟩,⟨Z1466,Z2958,(R (R Z6110 u7 7) u13 13),Z7564⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u96 Z1557 96),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R Z6234 u13 13) u75 75)⟩,⟨Z567,(R u98 Z1857 98),Z3433,(R Z6762 u74 74)⟩,⟨(R Z983 u81 81),Z2217,Z5353,(R (R Z7052 u7 7) u74 74)⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),(R u112 Z2478 112),Z5830,(R Z7307 u75 75)⟩⟩,⟨⟨Z173,(R u32 Z1640 32),(R Z3103 u116 116),(R Z6300 u13 13)⟩,⟨Z660,Z2021,Z3764,Z6811⟩,⟨Z1023,(R u112 Z2274 112),(R Z5577 u56 56),(R Z7082 u7 7)⟩,⟨(R u25 Z1363 25),(R u113 Z2615 113),(R Z5870 u56 56),(R Z7402 u13 13)⟩⟩,⟨⟨Z331,(R u96 Z1657 96),(R Z3156 u117 117),Z6416⟩,⟨(R (R Z748 u7 7) u13 13),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z4940,(R (R Z6914 u6 6) u74 74)⟩,⟨(R (R Z1116 u6 6) u21 21),(R u48 Z2351 48),Z5681,(R (R Z7175 u74 74) u75 75)⟩,⟨(R (R Z1412 u75 75) u89 89),(R (R (R u55 (R (R Z2810 u51 51) u53 53) 55) u56 56) u183 183),(R (R Z6040 u6 6) u75 75),(R Z7488 u13 13)⟩⟩,⟨⟨Z405,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z3261 u119 119),(R (R Z6714 u6 6) u74 74)⟩,⟨Z921,Z2146,(R Z5183 u56 56),(R Z6956 u6 6)⟩,⟨Z1191,(R u48 Z2411 48),(R Z5747 u56 56),(R Z7218 u74 74)⟩,⟨(R u85 Z1501 85),(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z6116 u7 7),Z7603⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1573 32),Z3033,(R Z6242 u75 75)⟩,⟨(R (R Z612 u74 74) u75 75),(R u37 (R u5 Z1875 5) 37),Z3456,(R Z6778 u75 75)⟩,⟨Z989,Z2227,(R Z5378 u56 56),(R (R Z7059 u7 7) u75 75)⟩,⟨(R u25 Z1316 25),(R u112 Z2482 112),(R Z5834 u56 56),(R Z7318 u75 75)⟩⟩,⟨⟨Z186,(R u96 Z1645 96),Z3109,(R Z6324 u13 13)⟩,⟨(R Z668 u69 69),Z2030,Z3864,Z6867⟩,⟨(R Z1037 u116 116),(R u112 Z2285 112),Z5591,(R Z7093 u7 7)⟩,⟨(R u25 Z1373 25),(R u52 Z2648 52),(R Z5968 u75 75),(R Z7410 u13 13)⟩⟩,⟨⟨(R Z347 u69 69),(R u98 Z1751 98),(R u54 Z3166 54),Z6447⟩,⟨(R u48 (R u32 Z787 32) 48),Z2113,(R Z4987 u56 56),(R (R Z6923 u6 6) u75 75)⟩,⟨(R u85 Z1129 85),(R u112 Z2375 112),(R Z5694 u56 56),(R (R Z7186 u74 74) u75 75)⟩,⟨(R u96 Z1440 96),(R u113 Z2921 113),(R Z6074 u6 6),Z7499⟩⟩,⟨⟨Z472,Z1800,(R u48 (R u32 Z3283 32) 48),(R Z6718 u6 6)⟩,⟨(R Z933 u81 81),Z2168,Z5196,(R Z6968 u6 6)⟩,⟨(R u32 Z1212 32),(R u112 Z2431 112),(R Z5783 u56 56),(R Z7226 u74 74)⟩,⟨(R Z1515 u89 89),Z2991,(R Z6144 u7 7),Z7631⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1599 96),Z3046,(R Z6268 u75 75)⟩,⟨Z645,Z1924,Z3614,(R Z6790 u13 13)⟩,⟨(R u52 Z999 52),(R Z2237 u75 75),(R Z5408 u56 56),(R (R Z7067 u7 7) u75 75)⟩,⟨Z1351,(R u112 Z2487 112),(R Z5853 u56 56),(R Z7329 u75 75)⟩⟩,⟨⟨Z191,(R u96 Z1649 96),(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6348 u13 13)⟩,⟨(R (R Z695 u6 6) u13 13),(R u112 Z2058 112),Z3881,(R (R Z6887 u6 6) u7 7)⟩,⟨(R Z1041 u116 116),(R u37 Z2312 37),(R Z5621 u56 56),(R Z7104 u7 7)⟩,⟨Z1380,(R (R u52 (R (R Z2652 u50 50) u51 51) 52) u180 180),Z5979,(R Z7421 u13 13)⟩⟩,⟨⟨(R Z352 u69 69),(R u98 Z1756 98),(R Z3206 u118 118),Z6600⟩,⟨(R u112 (R u96 Z819 96) 112),(R Z2130 u97 97),Z5049,(R (R Z6931 u6 6) u75 75)⟩,⟨Z1148,(R u112 Z2385 112),(R Z5702 u56 56),(R (R Z7195 u13 13) u74 74)⟩,⟨(R u96 Z1450 96),(R u113 Z2933 113),(R Z6100 u6 6),Z7537⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z1815 u97 97),(R u112 (R u96 Z3310 96) 112),(R Z6734 u7 7)⟩,⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z2185 u74 74),Z5248,(R (R (R Z7037 u7 7) u74 74) u75 75)⟩,⟨(R u96 Z1232 96),(R u112 Z2436 112),(R Z5807 u56 56),(R Z7276 u74 74)⟩,⟨(R u32 Z1532 32),Z2996,(R (R Z6172 u74 74) u75 75),(R u32 Z1532 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u96 Z1548 96),Z3006,(R Z6224 u74 74)⟩,⟨Z531,(R u98 Z1845 98),Z3341,(R Z6751 u74 74)⟩,⟨Z968,Z2205,Z5320,(R (R Z7046 u7 7) u74 74)⟩,⟨(R u25 Z1255 25),(R u112 Z2475 112),Z5825,(R (R Z7304 u13 13) u75 75)⟩⟩,⟨⟨Z161,(R u96 Z1606 96),Z3052,(R Z6294 u13 13)⟩,⟨Z654,Z1977,Z3759,Z6799⟩,⟨Z1016,(R u48 Z2261 48),(R Z5503 u56 56),(R (R Z7079 u7 7) u13 13)⟩,⟨(R (R Z1358 u74 74) u89 89),(R u113 (R u98 Z2556 98) 113),(R Z5864 u56 56),(R Z7369 u75 75)⟩⟩,⟨⟨(R Z295 u69 69),(R u96 Z1654 96),(R Z3152 u117 117),Z6392⟩,⟨(R Z720 u74 74),(R u112 Z2074 112),Z4924,(R (R (R Z6902 u6 6) u13 13) u74 74)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z2342 u101 101),Z5661,(R Z7172 u7 7)⟩,⟨(R (R Z1409 u75 75) u89 89),(R u55 Z2807 55),(R (R Z6030 u6 6) u7 7),(R Z7460 u13 13)⟩⟩,⟨⟨Z386,(R u98 (R Z1763 u97 97) 98),(R u55 Z3225 55),Z6708⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z2136,Z5120,(R Z6946 u6 6)⟩,⟨(R u85 Z1185 85),(R u48 Z2402 48),Z5730,(R Z7206 u74 74)⟩,⟨(R u25 Z1479 25),Z2959,(R (R Z6111 u7 7) u13 13),Z7565⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1558 96),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z6236 u13 13) u75 75)⟩,⟨Z588,(R u98 Z1859 98),Z3434,(R (R Z6764 u13 13) u75 75)⟩,⟨(R Z985 u81 81),Z2218,Z5357,(R (R (R Z7053 u7 7) u13 13) u75 75)⟩,⟨Z1307,(R u112 Z2479 112),Z5831,(R Z7311 u75 75)⟩⟩,⟨⟨Z174,(R u32 Z1642 32),(R Z3104 u116 116),(R Z6313 u13 13)⟩,⟨Z663,(R (R Z2024 u101 101) u119 119),Z3859,Z6816⟩,⟨Z1027,(R u112 Z2279 112),(R Z5581 u56 56),(R Z7086 u7 7)⟩,⟨(R u25 Z1364 25),(R u113 Z2616 113),(R Z5871 u56 56),(R Z7404 u13 13)⟩⟩,⟨⟨Z333,(R u96 Z1658 96),(R Z3157 u117 117),Z6440⟩,⟨Z764,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z4946,(R (R (R Z6917 u6 6) u13 13) u75 75)⟩,⟨(R u85 Z1122 85),(R u48 Z2352 48),(R Z5683 u56 56),(R (R Z7179 u74 74) u75 75)⟩,⟨(R u32 Z1424 32),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R Z6042 u6 6) u13 13),Z7492⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z3262 u119 119),(R (R Z6715 u6 6) u75 75)⟩,⟨(R Z930 u81 81),(R u98 Z2164 98),(R Z5187 u56 56),(R Z6957 u6 6)⟩,⟨(R Z1199 u119 119),(R u112 Z2428 112),(R Z5748 u56 56),(R Z7220 u74 74)⟩,⟨(R u85 Z1506 85),(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6120 u7 7),Z7604⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1575 32),Z3035,(R Z6244 u75 75)⟩,⟨(R (R Z613 u74 74) u75 75),(R u37 (R u5 Z1880 5) 37),Z3460,(R Z6779 u13 13)⟩,⟨Z992,Z2229,(R Z5386 u56 56),(R (R Z7061 u7 7) u75 75)⟩,⟨(R u25 Z1317 25),(R u112 Z2483 112),Z5836,(R Z7319 u75 75)⟩⟩,⟨⟨Z188,(R u96 Z1646 96),Z3115,(R Z6340 u13 13)⟩,⟨(R Z669 u69 69),(R u48 Z2039 48),Z3873,(R (R (R Z6884 u6 6) u7 7) u74 74)⟩,⟨(R Z1038 u116 116),(R u112 Z2286 112),Z5592,(R Z7094 u7 7)⟩,⟨(R u25 Z1374 25),(R (R (R u52 (R (R Z2649 u50 50) u51 51) 52) u56 56) u180 180),(R Z5970 u13 13),(R Z7414 u13 13)⟩⟩,⟨⟨(R Z348 u69 69),(R u98 Z1752 98),(R u54 Z3167 54),Z6448⟩,⟨(R u48 (R u32 Z793 32) 48),Z2115,Z4992,(R (R Z6925 u6 6) u75 75)⟩,⟨Z1133,(R u112 Z2376 112),Z5696,(R (R Z7188 u13 13) u74 74)⟩,⟨(R u96 Z1444 96),(R u113 Z2924 113),(R Z6076 u6 6),Z7500⟩⟩,⟨⟨Z475,Z1809,(R u112 (R u96 Z3300 96) 112),(R (R Z6731 u7 7) u74 74)⟩,⟨(R Z934 u81 81),(R u98 Z2170 98),Z5202,(R Z6969 u6 6)⟩,⟨(R u32 Z1215 32),(R u112 Z2432 112),(R Z5784 u56 56),(R Z7262 u74 74)⟩,⟨(R u32 Z1520 32),Z2993,(R Z6160 u7 7),Z7632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1600 96),Z3047,(R Z6284 u75 75)⟩,⟨Z647,(R u54 (R u37 Z1927 37) 54),Z3615,(R Z6791 u13 13)⟩,⟨(R u52 Z1002 52),(R Z2238 u75 75),(R Z5412 u56 56),(R (R Z7068 u7 7) u13 13)⟩,⟨(R (R Z1354 u74 74) u89 89),(R u113 Z2506 113),(R Z5857 u56 56),(R Z7330 u75 75)⟩⟩,⟨⟨Z287,(R u96 Z1650 96),(R (R (R Z3131 u53 53) u57 57) u189 189),Z6350⟩,⟨(R Z697 u6 6),(R u112 Z2061 112),Z4787,(R (R Z6888 u6 6) u7 7)⟩,⟨(R u85 Z1070 85),Z2327,(R Z5634 u56 56),(R Z7105 u7 7)⟩,⟨Z1395,(R u54 Z2754 54),Z5980,(R Z7422 u13 13)⟩⟩,⟨⟨(R (R Z374 u6 6) u7 7),(R u98 (R Z1759 u97 97) 98),(R Z3208 u118 118),Z6644⟩,⟨(R u112 (R u96 Z822 96) 112),(R Z2131 u97 97),(R Z5051 u56 56),(R (R Z6932 u6 6) u13 13)⟩,⟨(R u55 Z1155 55),(R u112 Z2386 112),(R Z5704 u56 56),(R (R Z7199 u13 13) u74 74)⟩,⟨(R u96 Z1451 96),(R u113 Z2936 113),(R (R Z6102 u7 7) u74 74),Z7538⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z1817 u97 97),Z3331,(R Z6735 u7 7)⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z2189,Z5271,(R (R (R Z7038 u7 7) u13 13) u74 74)⟩,⟨(R u96 Z1235 96),(R u48 Z2471 48),(R Z5811 u56 56),(R (R Z7293 u13 13) u75 75)⟩,⟨(R u32 Z1534 32),Z2997,(R (R Z6174 u13 13) u74 74),(R u32 Z1534 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15895 ok15895)
