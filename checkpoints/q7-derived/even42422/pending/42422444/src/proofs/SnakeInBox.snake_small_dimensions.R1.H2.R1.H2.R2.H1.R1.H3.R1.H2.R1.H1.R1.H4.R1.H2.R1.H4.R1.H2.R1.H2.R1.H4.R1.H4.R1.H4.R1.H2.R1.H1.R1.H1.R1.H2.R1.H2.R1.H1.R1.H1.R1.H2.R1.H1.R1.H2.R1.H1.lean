import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s38788 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3342663) (lf 8560235114981610897478) (lf 548869)) (node (lf 61026049777679) (lf 7379409281792660979736) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 141302814277665) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 9224263826554996965388) (lf 1957999) (lf 1957999))) (node (node (lf 1215997190170869775) (lf 3375473) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 34638307680295) (lf 7527046288075924013086) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531287651155116117) (lf 747687706754334756) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 139654621749430) (lf 9076870019049658892302) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 84628054252200188107210760) (lf 1116976278525206552) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 9371729710346070769708) (lf 16980091037) (lf 16980091037)) (node (lf 8255168603) (lf 17249026170) (lf 8255168603) (lf 8255168603)) (node (lf 115457138711704186634616894) (lf 9002812838871671652388) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11678318759) (lf 117660227125315) (lf 11678318759) (lf 11678318759)) (node (lf 99135754527527676485877768) (lf 927851486883987528) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 761937) (lf 134149546344456) (lf 761937) (lf 761937)) (node (lf 3490073) (lf 134152364916786) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3490125) (lf 9003074068540780544074) (lf 40134926082057)) (node (lf 7583703087) (lf 981886983549435928) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 141296639590412) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788145326) (lf 801718802353143822) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 26939175854089) (lf 3424633) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974287311026) (lf 963872585442574366) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 65426781003799) (lf 1157522971909570598) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554777) (lf 891810587452260374) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 990895282853224588) (lf 918821190502998046) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325167) (lf 8855392013067104190508) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967399051466) (lf 1157560358258262098) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056881) (lf 8781541981979301953572) (lf 1056881) (lf 1056881))) (node (node (lf 97318121824393) (lf 1144026463994478659) (lf 97318121824393) (lf 97318121824393)) (node (lf 50033081294923) (lf 1117012566838542426) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105553) (lf 9076842994153359736840) (lf 2105553) (lf 2105553)) (node (lf 3227941) (lf 8707809056576439468082) (lf 3227941) (lf 3227941)))) (node (node (node (lf 15944059559941) (lf 3359063) (lf 15944059559941) (lf 15944059559941)) (node (lf 16174686353) (lf 837765198671888412) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 10805690382) (lf 7583965257) (lf 7583965257)) (node (lf 9445818463007429755056) (lf 9076536752677232869390) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7674638256168252850312) (lf 3506557) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 8043744273325080887326) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568621101266) (lf 1157540564901183538) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139654890217690) (lf 16509747222) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 999903581619609742) (lf 819749694678155308) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548473) (lf 9371846805035894243374) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 1157562559160598638) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 9224443983734231646244) (lf 3350935) (lf 3350935))) (node (node (lf 2441262) (lf 1135039055815114819) (lf 2441262) (lf 2441262)) (node (lf 59929625469003) (lf 9298086866831360507980) (lf 59929625469003) (lf 59929625469003)) (node (lf 1621361844068098120) (lf 6567779557548658819084) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3244331) (lf 127556905664586) (lf 3244331) (lf 3244331)))) (node (node (node (lf 112710479093899) (lf 3228003) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973740197) (lf 7896125283639350624284) (lf 101716973740197) (lf 101716973740197)) (node (lf 1522266157712302146) (lf 141299189956630) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16443416757) (lf 127552879132686) (lf 16443416757) (lf 16443416757))) (node (node (lf 116558702772370) (lf 900799095143686160) (lf 116558702772370) (lf 116558702772370)) (node (lf 1548349) (lf 9298059825442386935848) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 14093918290) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792886373586534460) (lf 1108015258624950294) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315079681179164676) (lf 1080959575597277230) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 12027664488512367419458) (lf 981886985428484148) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8523604047) (lf 91268592222216) (lf 8523604047) (lf 8523604047)) (node (lf 3293455) (lf 134151559610406) (lf 3293455) (lf 3293455))) (node (node (lf 130303739076749) (lf 837764098354937872) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 9372062995410194464846) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68727060930605) (lf 9224173754562449391628) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326259) (lf 137454523727976) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 872488965) (lf 3457353) (lf 9076743949046417866822) (lf 872488965)) (node (lf 131403519221903) (lf 7895918115857467949080) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 88519813021704) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 9224281840953506480140) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96216999387275) (lf 3482023) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633258007) (lf 7379481342685233922078) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832804051) (lf 17248321572) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 891802890870751254) (lf 2039929) (lf 2039929))) (node (node (lf 6107160605) (lf 783712101566103580) (lf 6107160605) (lf 6107160605)) (node (lf 8523341879) (lf 927843789363068972) (lf 8523341879) (lf 8523341879)) (node (lf 8255135819) (lf 1157540566511796298) (lf 8255135819) (lf 8255135819)) (node (lf 140204578889919) (lf 111061680865316) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 22542605918217) (lf 138550948364355) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 1144024268998164552) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827037) (lf 7748524298456525225992) (lf 1827037) (lf 1827037)) (node (lf 3277083) (lf 7748524321546269409330) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261177481) (lf 3440975) (lf 8781695129655400267858) (lf 110512261177481)) (node (lf 3288670225) (lf 9372080980121890029592) (lf 3288670225) (lf 3288670225)) (node (lf 8781587041621250719886) (lf 10805673996) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856946257) (lf 1044913185855029262) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 82209907429036952849072140) (lf 3539321) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515577) (lf 1135009371282964510) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 17248337958) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302006923448) (lf 1062947375842476054) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6375596055) (lf 981871586225709086) (lf 6375596055) (lf 6375596055)) (node (lf 1056831) (lf 9372080991117006307372) (lf 1056831) (lf 1056831)) (node (lf 6241869909) (lf 1157559260223012968) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 8781559996377811468324) (lf 2105585) (lf 2105585))) (node (node (lf 128104447402121) (lf 1117005965339246659) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486237360290619458) (lf 1144046259230720112) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 1941737) (lf 6567680478356856487948) (lf 1941737) (lf 1941737)) (node (lf 3211559) (lf 8781713126461723738162) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42333143965709) (lf 3359067) (lf 42333143965709) (lf 42333143965709)) (node (lf 20535738419) (lf 9371765730346996776988) (lf 20535738419) (lf 20535738419)) (node (lf 14027448521) (lf 1157552657113350158) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 8781397854696597929998) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 3408255) (lf 14161436819) (lf 14161436819)) (node (lf 16711622837) (lf 9372080983420424912926) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 1157559256599134258) (lf 1777753) (lf 1777753)) (node (lf 139654822838458) (lf 1107994367903711254) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 270361) (lf 981879282807103532) (lf 270361) (lf 270361)) (node (lf 1515697) (lf 9150512897748741242926) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 6567671468958578475016) (lf 14832803997) (lf 14832803997)) (node (lf 3490053) (lf 7453286337776762372134) (lf 3490053) (lf 3490053))) (node (node (lf 4094009381) (lf 1144052852273938499) (lf 4094009381) (lf 4094009381)) (node (lf 12249052440094493458444) (lf 8855419052257054507084) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16712081641) (lf 91268860657676) (lf 16712081641) (lf 16712081641)) (node (lf 3391789) (lf 135253487173706) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112711552868493) (lf 3178857) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058227) (lf 9372062967922403770396) (lf 12685058227) (lf 12685058227)) (node (lf 120410953375891) (lf 141300532297750) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827109511223) (lf 135249460641806) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30238650343447) (lf 963849490866397200) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 9371864816135868874792) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 15839010924) (lf 16711885013) (lf 16711885013)) (node (lf 139105067180221) (lf 91270471270436) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12148088997) (lf 819754092724666420) (lf 12148088997) (lf 12148088997)) (node (lf 118211393167559) (lf 9150548929844295155764) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070927) (lf 97865662087176) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 8560199068592405823526) (lf 3490065) (lf 3490065))) (node (node (lf 1062946280693858444) (lf 981886983012565008) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 9372081013107238862932) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868396) (lf 127552744914956) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3375425) (lf 137454792163436) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1122313) (lf 3244363) (lf 9224480031222948347974) (lf 1122313)) (node (lf 855780697969049742) (lf 9297870665461944008728) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439695047) (lf 10805641224) (lf 122609439695047) (lf 122609439695047)) (node (lf 1648386740299874350) (lf 9076743917160580661260) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 783713206245908618) (lf 3162487) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669491) (lf 7379508364282998194206) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 1157540563961659428) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440295481) (lf 1107975676205760534) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 18925436958) (lf 927827290380328988) (lf 18925436958) (lf 18925436958)) (node (lf 12819325111) (lf 1135009372222488620) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139083) (lf 1157555959674814538) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099734106302) (lf 130852890460196) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 57728185999369) (lf 1080973869248479299) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906121) (lf 1144026468021420108) (lf 128107668906121) (lf 128107668906121)) (node (lf 1826977) (lf 8560199052099731406856) (lf 1826977) (lf 1826977)) (node (lf 3440925) (lf 9002902918560800620594) (lf 3440925) (lf 3440925)))) (node (node (node (lf 109962438246537) (lf 3195219) (lf 9224480053213180903534) (lf 109962438246537)) (node (lf 11879702697) (lf 837756402578735132) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 1157555955514064908) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 6125057700878335901710) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 97316511015053) (lf 3277179) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639543) (lf 7896107270340352737310) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 1157555957258895398) (lf 119311441748167) (lf 119311441748167)) (node (lf 1702429936701104218) (lf 1125997771565187094) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 34636696838159) (lf 1144001175226966046) (lf 34636696838159) (lf 34636696838159)) (node (lf 466993) (lf 981886985025830958) (lf 466993) (lf 466993)) (node (lf 6241820749) (lf 1157555961956515948) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 8707809048879858073636) (lf 3219847) (lf 3219847))) (node (node (lf 128104984289417) (lf 1117009263874179139) (lf 128104984289417) (lf 128104984289417)) (node (lf 120410416439435) (lf 8855365006862502707272) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941669) (lf 8707502790911056789516) (lf 1941669) (lf 1941669)) (node (lf 3326247) (lf 115462009143366) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42334217674757) (lf 3408225) (lf 42334217674757) (lf 42334217674757)) (node (lf 100067639189650) (lf 954865386053599260) (lf 100067639189650) (lf 100067639189650)) (node (lf 16174948557) (lf 1098966829294845966) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 7453286324582622838798) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12147990675) (lf 3539327) (lf 12147990675) (lf 12147990675)) (node (lf 138001394393267) (lf 9150368779262130241576) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401625) (lf 13288611910) (lf 5973401625) (lf 5973401625)) (node (lf 68727732019293) (lf 1071967769371164694) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319065) (lf 819750794189783086) (lf 1319065) (lf 1319065)) (node (lf 2105521) (lf 8855419035764380090414) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 78074452492296) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 9002812839971183280166) (lf 3383707) (lf 3383707))) (node (node (lf 7315234829) (lf 7526974222785304559632) (lf 7315234829) (lf 7315234829)) (node (lf 114912724082829) (lf 9372026965513663807564) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638012073) (lf 9224119711366920847372) (lf 15638012073) (lf 15638012073)) (node (lf 3457327) (lf 130855977467986) (lf 3457327) (lf 3457327)))) (node (node (node (lf 918828891648401546) (lf 3178861) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416622757) (lf 6715371534432717832222) (lf 12416622757) (lf 12416622757)) (node (lf 119860996235410) (lf 141303082745878) (lf 119860996235410) (lf 119860996235410)) (node (lf 1684415537923153974) (lf 8560199055398266290190) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1252030385236410391) (lf 1134986279256612880) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107373) (lf 8855419032465845207080) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 16375881844) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513899808129212) (lf 9076545771971115532324) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 30239724216359) (lf 1080963973643788342) (lf 30239724216359) (lf 30239724216359)) (node (lf 14362984647) (lf 981886985562701878) (lf 14362984647) (lf 14362984647)) (node (lf 17114587351) (lf 9002812823478508863496) (lf 17114587351) (lf 17114587351)) (node (lf 3227927) (lf 8781695105466144456742) (lf 3227927) (lf 3227927))) (node (node (lf 1433647) (lf 5829873772398985314328) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 9150666044325327929434) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177933) (lf 135249326424076) (lf 16175177933) (lf 16175177933)) (node (lf 3506497) (lf 135256305746036) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 22541666164741) (lf 3375437) (lf 8707908148962381332554) (lf 22541666164741)) (node (lf 8781505959783715618958) (lf 837765198403452952) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 1157559253780561928) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773255855) (lf 9076870017950147264524) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 927837191354310794) (lf 3277175) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 135801968418983) (lf 900822190659272734) (lf 135801968418983) (lf 135801968418983)) (node (lf 65427317907539) (lf 1157559255659610148) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445950812216) (lf 909818389160312854) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164998020239958028) (lf 810734798842003486) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819292335) (lf 8855355984270085161004) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855819) (lf 1157552661676752978) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 7453376408669798318116) (lf 2105473) (lf 2105473))) (node (node (lf 97318121824421) (lf 981896874993221699) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044953874296258696) (lf 1144027567533047886) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1810593) (lf 8781596009781667708936) (lf 1810593) (lf 1810593)) (node (lf 3408159) (lf 8560199075189475590194) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13624254603) (lf 3342675) (lf 13624254603) (lf 13624254603)) (node (lf 11879686289) (lf 837761900136955932) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 141296773808142) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464107210014928) (lf 7453223274187839537166) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697043081) (lf 3391869) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639529) (lf 7896134291938117009438) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 11945787425) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140443) (lf 15570108438) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 104464343359630) (lf 1116985074618228776) (lf 104464343359630) (lf 104464343359630)) (node (lf 1564857) (lf 1144016571611463726) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 1157562559026380908) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 9224317882944665042980) (lf 3285391) (lf 3285391))) (node (node (lf 8560118009301034107016) (lf 1080983764853276739) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119860459298954) (lf 9298239987019668127816) (lf 119860459298954) (lf 119860459298954)) (node (lf 66528037642313) (lf 891789696731103244) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506473) (lf 134153707094086) (lf 3506473) (lf 3506473)))) (node (node (node (lf 86321394720907) (lf 3514795) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299827) (lf 1116994972639232028) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948497) (lf 1125988427059118094) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 9224173755661961019406) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295474329) (lf 783705504496336912) (lf 14295474329) (lf 14295474329)) (node (lf 1126004373065261234) (lf 981886984623177768) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901705) (lf 13557047370) (lf 8120901705) (lf 8120901705)) (node (lf 68727329235005) (lf 1044950569250865174) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 24741763391493) (lf 927837185984978990) (lf 24741763391493) (lf 24741763391493)) (node (lf 614467) (lf 9372026949020989390894) (lf 614467) (lf 614467)) (node (lf 6376087583) (lf 945830694041600008) (lf 6376087583) (lf 6376087583)) (node (lf 3293453) (lf 115459861659686) (lf 3293453) (lf 3293453))) (node (node (lf 90673421238059478307602444) (lf 837756401773428752) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 8855392031758801862734) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835670185) (lf 7748434228663000907788) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195187) (lf 129757942218856) (lf 3195187) (lf 3195187)))) (node (node (node (lf 25840603766799) (lf 3244399) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 7822176178857304195102) (lf 1499191) (lf 1499191)) (node (lf 64327672045651) (lf 141303619682326) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204444672183) (lf 8707809036785230168078) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1253401) (lf 783709902542848024) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 837765199745630252) (lf 12685058205) (lf 12685058205)) (node (lf 8255152219) (lf 17248993398) (lf 8255152219) (lf 8255152219)) (node (lf 69827243728991) (lf 7748434241857140441124) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 161631833538599) (lf 109963645616195) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259986953) (lf 8043744286519220420662) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114587295) (lf 115457848393736) (lf 17114587295) (lf 17114587295)) (node (lf 3375385) (lf 115460666966066) (lf 3375385) (lf 3375385))) (node (node (lf 7449468967) (lf 6420178589958019465240) (lf 7449468967) (lf 7449468967)) (node (lf 61028197523471) (lf 9298276037806919712880) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484301) (lf 8707754992490189996044) (lf 16980484301) (lf 16980484301)) (node (lf 3211591) (lf 8707773038774536716358) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 17314627588) (lf 3375433) (lf 8707809067571555745862) (lf 17314627588)) (node (lf 91277957943850287122137102) (lf 7526983234382605828120) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644899552838074382) (lf 141303082745889) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 7748542315054057996300) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1216014782356914191) (lf 3408241) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 34638307680279) (lf 9371720695450234617886) (lf 34638307680279) (lf 34638307680279)) (node (lf 134704738771155) (lf 1157516374705487908) (lf 134704738771155) (lf 134704738771155)) (node (lf 136356019486902) (lf 747687700647411734) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 10330573028833030774792) (lf 1143997876692082712) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564735) (lf 837768498280562732) (lf 1564735) (lf 1564735)) (node (lf 67626072694859) (lf 1157552660871446598) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186097745982) (lf 9076599815166644076580) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12215189671) (lf 119859250413635) (lf 12215189671) (lf 12215189671)) (node (lf 12101532535098593320968) (lf 981894682412531784) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 729169) (lf 135249057988616) (lf 729169) (lf 729169)) (node (lf 3522841) (lf 135251876560946) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205152083120300036) (lf 3539277) (lf 9076861044835752968266) (lf 9740205152083120300036)) (node (lf 3288703017) (lf 9371864807339775852568) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491791) (lf 738678858970333196) (lf 131406606491791) (lf 131406606491791)) (node (lf 139654017433774) (lf 9529638926) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 44531361898505) (lf 3449251) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107986675685277862) (lf 981886983952089118) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52232641372183) (lf 11140382753) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812360920) (lf 909824986230177814) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302559) (lf 927828389891956766) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 8043744281021662281772) (lf 17114325151) (lf 17114325151)) (node (lf 1126020867820241098) (lf 1157562557281550418) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105599) (lf 9076689887159191650340) (lf 2105599) (lf 2105599))) (node (node (lf 128104984289447) (lf 963883575726948419) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175256455500821782594) (lf 1135026965348057178) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1712289) (lf 9224416946743304585224) (lf 1712289) (lf 1712289)) (node (lf 3309861) (lf 9002956961756329164850) (lf 3309861) (lf 3309861)))) (node (node (node (lf 24740152582149) (lf 3424599) (lf 24740152582149) (lf 24740152582149)) (node (lf 8855234388183685070992) (lf 7527055294175667142684) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436416017) (lf 17248141326) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 6567788565847425204238) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 8855419026968287068190) (lf 16711622839) (lf 16711622839)) (node (lf 1108004270019068102) (lf 1157552659529269298) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139654890217658) (lf 16778215446) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1318945) (lf 102266124656684) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 8855355985369596788782) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 1157560360539963508) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 9224480012531250675748) (lf 3416479) (lf 3416479))) (node (node (lf 1417261) (lf 1144046255204073539) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 8855392030659290234956) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361844068098088) (lf 90169349013516) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260715) (lf 129755928952906) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112711552835723) (lf 3260771) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416622771) (lf 8855355975473992138780) (lf 12416622771) (lf 12416622771)) (node (lf 1522266157846519874) (lf 270358) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1135043461982617780) (lf 129751902421006) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 116560313385106) (lf 918813493921603600) (lf 116560313385106) (lf 116560313385106)) (node (lf 4094074925) (lf 9371846801737359360040) (lf 4094074925) (lf 4094074925)) (node (lf 16711885015) (lf 17248698450) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245805) (lf 1108016358136594454) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1315079681447600132) (lf 1116988373153112110) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1468216364308684866) (lf 8855355988668131672116) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 6375989279) (lf 7748380183268449107976) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 135251071254566) (lf 3408145) (lf 3408145))) (node (node (lf 130304812884109) (lf 9371720687753653223440) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 9372081009808703979598) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 108861046964236) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391797) (lf 130857722298476) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 2483101701) (lf 3490121) (lf 9224317901636362715206) (lf 2483101701)) (node (lf 105015105872015) (lf 8043492068447412797464) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 141296371154952) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648386740367253582) (lf 8560235083095773691916) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 96217938927759) (lf 3506545) (lf 96217938927759) (lf 96217938927759)) (node (lf 65425170161687) (lf 7600842271570151194654) (lf 65425170161687) (lf 65425170161687)) (node (lf 16443416787) (lf 1157533966891794468) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393833) (lf 909817289648668694) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 18924945436) (lf 102265050914844) (lf 18924945436) (lf 18924945436)) (node (lf 4228243487) (lf 981886984891613228) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357961290) (lf 1044946175029739594) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204578824415) (lf 115459727441956) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 57727112241189) (lf 139650460008515) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 981896881435787340) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827033) (lf 8560181037701221892104) (lf 1827033) (lf 1827033)) (node (lf 3293467) (lf 8560181060790966075442) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110512261243017) (lf 3457359) (lf 9076843034835289964626) (lf 110512261243017)) (node (lf 7583703081) (lf 6198817663272125448220) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 17248124940) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991998988336) (lf 1071934784021905422) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072136) (lf 3187075) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655861) (lf 1144016570537721886) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 1157536166049300518) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445854496202495295672) (lf 1071954575231434774) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4228112399) (lf 1080950779504255006) (lf 4228112399) (lf 4228112399)) (node (lf 499769) (lf 837769597926424622) (lf 499769) (lf 499769)) (node (lf 6241869901) (lf 1157560359734657128) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 9076707901557701165092) (lf 3162371) (lf 3162371))) (node (node (lf 97318121808009) (lf 1135020364117164099) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416455883) (lf 1144052856300486780) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007273) (lf 78074720927756) (lf 2007273) (lf 2007273)) (node (lf 3227943) (lf 9224434984231558283314) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217707533) (lf 3490139) (lf 42334217707533) (lf 42334217707533)) (node (lf 20535754803) (lf 900822190525055004) (lf 20535754803) (lf 20535754803)) (node (lf 16174948559) (lf 1062938032275816462) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 9076545759876487626766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537345171) (lf 3441023) (lf 10537345171) (lf 10537345171)) (node (lf 12416524441) (lf 7379481348182792060968) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 1157560356110778418) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1126008766681628694) (lf 2072701) (lf 2072701))) (node (node (lf 270353) (lf 1080958476085649452) (lf 270353) (lf 270353)) (node (lf 1515681) (lf 9298086850338686091310) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 76974940848136) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 8560090982201348735014) (lf 3514795) (lf 3514795))) (node (node (lf 3020201997) (lf 5829873768000938803216) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947084) (lf 9298140910026889052236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145161) (lf 7305658327697637818380) (lf 16175145161) (lf 16175145161)) (node (lf 3440941) (lf 137452510462026) (lf 3440941) (lf 3440941)))) (node (node (node (lf 112711552966797) (lf 3211625) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859460787) (lf 9372080982320913285148) (lf 134702859460787) (lf 134702859460787)) (node (lf 119861130461395) (lf 127554154201110) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528440148023) (lf 137448483930126) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47830836387863) (lf 981863889644314640) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107757) (lf 7896134297435675148328) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 17248911468) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345131228) (lf 7305658340891777351716) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12148121765) (lf 102266795745334) (lf 12148121765) (lf 12148121765)) (node (lf 117661570236615) (lf 9298239976024551850036) (lf 117661570236615) (lf 117661570236615)) (node (lf 17114587355) (lf 7305712368694143107080) (lf 17114587355) (lf 17114587355)) (node (lf 3522833) (lf 8781559997477323096102) (lf 3522833) (lf 3522833))) (node (node (lf 1062952877965025420) (lf 9371864802941729341456) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535523139655) (lf 9298239994716249522262) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639371844329504812) (lf 129751768203276) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3408193) (lf 134156391448686) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 13745036271621) (lf 3260747) (lf 8781596046065551425610) (lf 13745036271621)) (node (lf 1071961176731410598) (lf 9371657641756916432920) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405532717255) (lf 17248092168) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735759) (lf 9224317869750525509644) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394321764490) (lf 3211639) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802102669479) (lf 837769596852682782) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254355) (lf 1157552658589745188) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528306077785) (lf 1125990074983677974) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 1080949679992627228) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 1144016571477245996) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 1157559258209747018) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099733975230) (lf 134151425392676) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 89462576903014139050622984) (lf 1117002666804314179) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1044953874766045382) (lf 981897980947415118) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1810649) (lf 9002920909869565952008) (lf 1810649) (lf 1810649)) (node (lf 3473693) (lf 9076689894855773044786) (lf 3473693) (lf 3473693)))) (node (node (node (lf 109962438312073) (lf 3227987) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879702673) (lf 7379409283991684235292) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 1098966829160628236) (lf 5436465229) (lf 5436465229)) (node (lf 132507192107217) (lf 6567779558648170446862) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697059469) (lf 3309947) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639449) (lf 9150485867354883948574) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 1157559255793827878) (lf 135804250415315) (lf 135804250415315)) (node (lf 207816154382459) (lf 13288128534) (lf 207816154382459) (lf 207816154382459))) (node (node (lf 52228882882575) (lf 102265856221224) (lf 52228882882575) (lf 52228882882575)) (node (lf 1056825) (lf 1080966176828162094) (lf 1056825) (lf 1056825)) (node (lf 8389369941) (lf 1157559260491448428) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 8781596025174830497828) (lf 3227907) (lf 3227907))) (node (node (lf 6789194545579406164104) (lf 1144030862041055299) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119860593524939) (lf 9150512912042392404040) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007205) (lf 8781289767206029213708) (lf 2007205) (lf 2007205)) (node (lf 3408169) (lf 127556637229126) (lf 3408169) (lf 3408169)))) (node (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (node (lf 102266662445202) (lf 963872585308356636) (lf 102266662445202) (lf 102266662445202)) (node (lf 14027432081) (lf 1157559254183215118) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 8707664921597154050062) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295474323) (lf 684626312694005776) (lf 14295474323) (lf 14295474323)) (node (lf 138001528610995) (lf 7379508369780556333096) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 17248600134) (lf 5973385289) (lf 5973385289)) (node (lf 68727732019261) (lf 1098989367538040854) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319057) (lf 102266258874414) (lf 1319057) (lf 1319057)) (node (lf 2105505) (lf 9371927869829187059758) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 801715503818260488) (lf 6376087639) (lf 6376087639)) (node (lf 3178761) (lf 9224173768856100552742) (lf 3178761) (lf 3178761))) (node (node (lf 59927477723173) (lf 9371648630159615164432) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629963) (lf 9298276018015710412876) (lf 130306960629963) (lf 130306960629963)) (node (lf 136905372803273) (lf 97865930522636) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506479) (lf 134154512400466) (lf 3506479) (lf 3506479)))) (node (node (node (lf 918828892453707914) (lf 3244397) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685058213) (lf 837761900271173662) (lf 12685058213) (lf 12685058213)) (node (lf 119861130453138) (lf 130852689133590) (lf 119861130453138) (lf 119861130453138)) (node (lf 1684412239320891446) (lf 9002920913168100835342) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1252047977422454807) (lf 1143993478645571600) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107357) (lf 9298239969427482083368) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 17248977012) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 97867541135396) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1324087980348211239) (lf 1116992771199623222) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646665) (lf 9371846809433940754486) (lf 1646665) (lf 1646665)) (node (lf 14967038111) (lf 9224173752363426136072) (lf 14967038111) (lf 14967038111)) (node (lf 3277079) (lf 9076870032243798425638) (lf 3277079) (lf 3277079))) (node (node (lf 3288719399) (lf 837755302798655512) (lf 3288719399) (lf 3288719399)) (node (lf 43435743043599) (lf 9298239996915272777818) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091597) (lf 137448349712396) (lf 139104396091597) (lf 139104396091597)) (node (lf 3522881) (lf 137455329034356) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 22541666230281) (lf 3391821) (lf 8781695125257353756746) (lf 22541666230281)) (node (lf 1071961176664227982) (lf 7600842268271616311320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532717199) (lf 1157560353292206088) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654084813006) (lf 9224479999337111142412) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 1187857) (lf 3309943) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 918836589168787486) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 1157560355171254308) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955258445145505848) (lf 1071947978161569814) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12684861581) (lf 819741998096760862) (lf 12684861581) (lf 12684861581)) (node (lf 12819292319) (lf 9371864818334892130348) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675210) (lf 1157554860700041298) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056895) (lf 7748524313849688014884) (lf 1056895) (lf 1056895))) (node (node (lf 101716168335525) (lf 1080976068271767619) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 981901279482298452) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1777873) (lf 9002956938666584981512) (lf 1777873) (lf 1777873)) (node (lf 3490079) (lf 8781560004074392862770) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624270987) (lf 3391829) (lf 13624270987) (lf 13624270987)) (node (lf 16174686381) (lf 9371702679952213475356) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 1157515273717448718) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107210014896) (lf 7748371179367729233934) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6493974569610265067656) (lf 3416479) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639513) (lf 9150512888952648220702) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 11946696754) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140411) (lf 15838576662) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 122056529404046) (lf 1144006672785104936) (lf 122056529404046) (lf 122056529404046)) (node (lf 1564849) (lf 7600959373956556062766) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 1157559260625666158) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 8781695104366632828964) (lf 3293443) (lf 3293443))) (node (node (lf 19998818348) (lf 1117012562409111619) (lf 19998818348) (lf 19998818348)) (node (lf 119860593516682) (lf 9372026963314640552008) (lf 119860593516682) (lf 119860593516682)) (node (lf 66528037642281) (lf 1071933684510277644) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522857) (lf 135253218738246) (lf 3522857) (lf 3522857)))) (node (node (node (lf 95117487743115) (lf 3539297) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987412517) (lf 1135009371148746780) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1157562552718147598) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 108861181181966) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295670937) (lf 810727102260609040) (lf 14295670937) (lf 14295670937)) (node (lf 137451705696443) (lf 7600959370658021179432) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 17248632906) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419772) (lf 1071972167417741334) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29140078338053) (lf 954858784151855150) (lf 29140078338053) (lf 29140078338053)) (node (lf 680003) (lf 9372062977818008420398) (lf 680003) (lf 680003)) (node (lf 6376054863) (lf 1044909887320145928) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 127554489745446) (lf 3211535) (lf 3211535))) (node (node (lf 97318390243469) (lf 7526983229984559317008) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 8855419053356566134862) (lf 130306960629901) (lf 130306960629901)) (node (lf 1117024664621220008) (lf 8707664920497642422284) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3227955) (lf 130857453863016) (lf 3227955) (lf 3227955)))) (node (node (node (lf 43432789811215) (lf 3285391) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772796967) (lf 9150341752166807830558) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711230546) (lf 141303753916438) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775308983) (lf 9224317870850037137422) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 48929945346057) (lf 102264782479384) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091061) (lf 7600842279266732589100) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 16778215457) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827243663455) (lf 8560090981101837107236) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 100617059377319) (lf 112162668904515) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532535098593321030) (lf 9372026953419035902006) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 778329) (lf 127552476479496) (lf 778329) (lf 778329)) (node (lf 3408153) (lf 127555295051826) (lf 3408153) (lf 3408153))) (node (node (lf 4228243471) (lf 6641539518842936737816) (lf 4228243471) (lf 4228243471)) (node (lf 100949364644900102929465414) (lf 9372063014101892137072) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 8781541968785162420236) (lf 15906480301) (lf 15906480301)) (node (lf 3227975) (lf 8781560015069509140550) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 1204363) (lf 3408201) (lf 8781596043866528170054) (lf 1204363)) (node (lf 97318524477583) (lf 7600770210677578252312) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 141303619682337) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574767) (lf 8707773006888699510796) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1216014783430656015) (lf 3441009) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 30239992635415) (lf 6715398556030482104350) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368595) (lf 1157522971775352868) (lf 14564368595) (lf 14564368595)) (node (lf 1144050661371592886) (lf 801730896981164054) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14563877001) (lf 711654507528044572) (lf 14563877001) (lf 14563877001)) (node (lf 4228309039) (lf 9371765739143089799212) (lf 4228309039) (lf 4228309039)) (node (lf 6107586635) (lf 1062958374515998790) (lf 6107586635) (lf 6107586635)) (node (lf 115457138711701987074490430) (lf 9224173767756588924964) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12215238823) (lf 131953878499395) (lf 12215238823) (lf 12215238823)) (node (lf 128107132035271) (lf 1080973874214862920) (lf 128107132035271) (lf 128107132035271)) (node (lf 1056857) (lf 137448081276936) (lf 1056857) (lf 1056857)) (node (lf 3195163) (lf 137450899849266) (lf 3195163) (lf 3195163)))) (node (node (node (lf 92919001391241) (lf 3359055) (lf 9003083075740035301450) (lf 92919001391241)) (node (lf 3288702993) (lf 8043744270026546003992) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 1157515273583230988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 891790796242731022) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398537) (lf 3473785) (lf 44533509398537) (lf 44533509398537)) (node (lf 1107989974287311014) (lf 1080966175754420254) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65427317907479) (lf 11141390374) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812360888) (lf 945853783786012694) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2080563215) (lf 954849988058832926) (lf 2080563215) (lf 2080563215)) (node (lf 516153) (lf 9371927868729675431980) (lf 516153) (lf 516153)) (node (lf 1126021967331868874) (lf 1157554862176436328) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105597) (lf 9224263839749136498724) (lf 2105597) (lf 2105597))) (node (node (lf 101716168335497) (lf 981897974504865859) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486230763086635074) (lf 1144034164602814554) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 9445732885817342951584) (lf 6051171644292049518604) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326245) (lf 8781695112063214223410) (lf 3326245) (lf 3326245)))) (node (node (node (lf 42332338626565) (lf 3473751) (lf 42332338626565) (lf 42332338626565)) (node (lf 1466419) (lf 837768497206820892) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 1157533965415399438) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 91268994875406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1466515) (lf 3359103) (lf 1466515) (lf 1466515)) (node (lf 12416622761) (lf 9298140884738121613342) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101254) (lf 1157554858552557618) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144052860663316666) (lf 909835981346619414) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270367) (lf 918828887084392492) (lf 270367) (lf 270367)) (node (lf 1548449) (lf 9298077843139431333934) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 1157562559697469558) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 97867675353126) (lf 3449251) (lf 3449251))) (node (node (lf 3288703013) (lf 1135043453861691459) (lf 3288703013) (lf 3288703013)) (node (lf 59929625468941) (lf 9371900864724097204300) (lf 59929625468941) (lf 59929625468941)) (node (lf 1621357445551554600) (lf 7305649320498383061004) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309867) (lf 130855440597066) (lf 3309867) (lf 3309867)))) (node (node (node (lf 95118293082253) (lf 3309923) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025331) (lf 9371864809538799108124) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410953392339) (lf 1318934) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 130851414065166) (lf 2023543) (lf 2023543))) (node (node (lf 116560313417874) (lf 927820693310562320) (lf 116560313417874) (lf 116560313417874)) (node (lf 4094074909) (lf 8855355982071061905448) (lf 4094074909) (lf 4094074909)) (node (lf 14564384921) (lf 15570575464) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245757) (lf 1126035154961088534) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 99517413531813) (lf 1135002771931029550) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762355195970) (lf 9371864822732938641460) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8523603999) (lf 8560036922513145774088) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 137450094542886) (lf 3440913) (lf 3440913))) (node (node (lf 846773498580074636) (lf 9371765723749927010320) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1062970472097464460) (lf 9298239993616737894484) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792233005) (lf 111060070252556) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424565) (lf 134156257230956) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 2483134469) (lf 3539273) (lf 8707908146763358076998) (lf 2483134469)) (node (lf 131404458746023) (lf 8855148807692109463576) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858267791) (lf 1157515273314795528) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740367253550) (lf 8707809035685718540300) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 113811198713999) (lf 3539313) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633159703) (lf 9371729702649489375262) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716114) (lf 909817293339967524) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440393817) (lf 945846087204503574) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 155037179559964) (lf 900805692213452828) (lf 155037179559964) (lf 155037179559964)) (node (lf 8523341871) (lf 1080966176693944364) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439179) (lf 1157552661139882058) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578824383) (lf 127554355527716) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112241161) (lf 927851479636181059) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 1080976073238118476) (lf 128106595147913) (lf 128106595147913)) (node (lf 1827025) (lf 9076689871766028861448) (lf 1827025) (lf 1827025)) (node (lf 3326235) (lf 8707755013380910923826) (lf 3326235) (lf 3326235)))) (node (node (node (lf 92369178460297) (lf 3490127) (lf 9076870068527682142312) (lf 92369178460297)) (node (lf 7583703057) (lf 6346391615862070296604) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125265038) (lf 1062938032141598732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991730552880) (lf 1098956382188781582) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655849) (lf 7527172388865490616350) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151126) (lf 1157552658723962918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 1098976173398310934) (lf 2056315) (lf 2056315))) (node (node (lf 6375596047) (lf 1116979577060089886) (lf 6375596047) (lf 6375596047)) (node (lf 499761) (lf 927843789497286702) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 1126027460996972648) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 9224281854147646013476) (lf 3187075) (lf 3187075))) (node (node (lf 101716168319113) (lf 1144027563506122819) (lf 101716168319113) (lf 101716168319113)) (node (lf 113813212455051) (lf 8855355999663247949896) (lf 113813212455051) (lf 113813212455051)) (node (lf 1908901) (lf 7305550241306580729868) (lf 1908901) (lf 1908901)) (node (lf 3260711) (lf 9224480020227832070194) (lf 3260711) (lf 3260711)))) (node (node (node (lf 24740957888517) (lf 3318163) (lf 24740957888517) (lf 24740957888517)) (node (lf 102816619602099) (lf 918836589034569756) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448465) (lf 1157554856136638478) (lf 14027448465) (lf 14027448465)) (node (lf 1675407239156768852) (lf 97866064740366) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 12147957907) (lf 3473791) (lf 12147957907) (lf 12147957907)) (node (lf 16711622825) (lf 7527055300772736909352) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 13288128545) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084845) (lf 945866977925742614) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319071) (lf 1135001672419401772) (lf 1319071) (lf 1319071)) (node (lf 2105529) (lf 9371873826633658515502) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 7748263089678137262088) (lf 14832738461) (lf 14832738461)) (node (lf 3522821) (lf 8707664934791293583398) (lf 3522821) (lf 3522821))) (node (node (lf 7315234853) (lf 6715317483540607893520) (lf 7315234853) (lf 7315234853)) (node (lf 12249124504285802504204) (lf 9150666036628746534988) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16175145129) (lf 8781397853597086302220) (lf 16175145129) (lf 16175145129)) (node (lf 3457325) (lf 127557442535506) (lf 3457325) (lf 3457325)))) (node (node (node (lf 774704907479523466) (lf 3228009) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12148170917) (lf 6346436652957855711262) (lf 12148170917) (lf 12148170917)) (node (lf 981902380739747986) (lf 141302814277654) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69826975031351) (lf 7748524301755060109326) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447000599) (lf 1080943082922860560) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 8855364989270316662824) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 15973228654) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345131196) (lf 7453232293481722200100) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 98967590600869) (lf 927841584031490102) (lf 98967590600869) (lf 98967590600869)) (node (lf 13826064583) (lf 9372026952319524274228) (lf 13826064583) (lf 13826064583)) (node (lf 14967070879) (lf 7453286321284087955464) (lf 14967070879) (lf 14967070879)) (node (lf 3162391) (lf 9002920926362240368678) (lf 3162391) (lf 3162391))) (node (node (lf 1062952877763625100) (lf 9372026932528314974224) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806735) (lf 9372026971011221946454) (lf 61028331806735) (lf 61028331806735)) (node (lf 1639378441399271468) (lf 130851279847436) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3440961) (lf 135255903092846) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 22541129293829) (lf 3293515) (lf 9076743951245441122378) (lf 22541129293829)) (node (lf 1071953480082833550) (lf 837761899868520472) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 113813078204559) (lf 1157552656710696968) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 9076842996352382992396) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837190414786698) (lf 3228023) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 105015642841255) (lf 7527091324072197799966) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106587159) (lf 1157554857613033508) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528306077753) (lf 801731996492808214) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 4093878285) (lf 774706001822973982) (lf 4093878285) (lf 4093878285)) (node (lf 12819325087) (lf 7600977387255553949740) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356819) (lf 1157560357721391178) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099197104318) (lf 135250937036836) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 89464347826477860678582280) (lf 1135017065582231619) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 972891882211819656) (lf 1080977172749746254) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1810641) (lf 9076707886164538376200) (lf 1810641) (lf 1810641)) (node (lf 3490077) (lf 9224263847445717893170) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900812294652559497) (lf 3277139) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686383) (lf 7526983236581629083676) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 1125988426924900364) (lf 5436465225) (lf 5436465225)) (node (lf 132507192107185) (lf 90169483231246) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316511015049) (lf 3342715) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639541) (lf 9298059819944828796958) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 1157560355305472038) (lf 135804250415303) (lf 135804250415303)) (node (lf 207816020156506) (lf 13556596758) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 52231030431767) (lf 900812289283219496) (lf 52231030431767) (lf 52231030431767)) (node (lf 96718788214909369626001440) (lf 1116994973847191598) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 1157560360003092588) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 9002956954059747770404) (lf 3252619) (lf 3252619))) (node (node (lf 8560118009301034123428) (lf 1080981565829988419) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 981897982156300426) (lf 9371873840927309676616) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 134156258181284) (lf 801717702841516044) (lf 134156258181284) (lf 134156258181284)) (node (lf 3424553) (lf 129755660517446) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9887797112474236461060) (lf 3473761) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 102266796662930) (lf 981886983817871388) (lf 102266796662930) (lf 102266796662930)) (node (lf 16174948553) (lf 1107974028549603342) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 8781451897892126474254) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295670931) (lf 702640711203520528) (lf 14295670931) (lf 14295670931)) (node (lf 104466222637234) (lf 9371765736944066543656) (lf 104466222637234) (lf 104466222637234)) (node (lf 8120901717) (lf 13556596769) (lf 8120901717) (lf 8120901717)) (node (lf 68727731888189) (lf 1107996566926999574) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1351717) (lf 900815587818102830) (lf 1351717) (lf 1351717)) (node (lf 9445588753034933305504) (lf 9150666020136072118318) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 9126985736) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 108862791794726) (lf 3293449) (lf 3293449))) (node (node (lf 59926403915789) (lf 6346391609265000529936) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 9372062994310682837068) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803241) (lf 7305712370893166362636) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522863) (lf 135254024044626) (lf 3522863) (lf 3522863)))) (node (node (node (lf 918828892453732493) (lf 3342701) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443154597) (lf 7379454321087469649950) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 141303216979990) (lf 1744981) (lf 1744981)) (node (lf 1684415537855774774) (lf 9076707889463073259534) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1252047979033067543) (lf 711652308504789016) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091067) (lf 9372026945722454507560) (lf 16980091067) (lf 16980091067)) (node (lf 51133398278219) (lf 16509747233) (lf 51133398278219) (lf 51133398278219)) (node (lf 2089087) (lf 7305712384087305895972) (lf 2089087) (lf 2089087))) (node (node (lf 161631296618535) (lf 1135007169977540662) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729796874311) (lf 9371864823832450269238) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587343) (lf 108860778528776) (lf 17114587343) (lf 17114587343)) (node (lf 3293463) (lf 108863597101106) (lf 3293463) (lf 3293463))) (node (node (lf 3288719375) (lf 6198817661073102192664) (lf 3288719375) (lf 3288719375)) (node (lf 61029271330891) (lf 9372026973210245202010) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104396091565) (lf 7453376395475658784780) (lf 139104396091565) (lf 139104396091565)) (node (lf 3547567) (lf 137455463252086) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 40133852274697) (lf 3440973) (lf 9003056054142271029322) (lf 40133852274697)) (node (lf 3288719405) (lf 9371765728147973521432) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491847) (lf 1125988426656464904) (lf 131406606491847) (lf 131406606491847)) (node (lf 139654084812974) (lf 738668406630432782) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 9346855575561) (lf 3342711) (lf 9346855575561) (lf 9346855575561)) (node (lf 855785096552530086) (lf 927843788423544862) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 65426781003847) (lf 1125990077601628196) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 1107976775717404694) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14832345229) (lf 102265185132574) (lf 14832345229) (lf 14832345229)) (node (lf 17114325175) (lf 8855364991469339918380) (lf 17114325175) (lf 17114325175)) (node (lf 999920078253867210) (lf 1157555960211685458) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1056893) (lf 8560181053094384680996) (lf 1056893) (lf 1056893))) (node (node (lf 92919941079177) (lf 1117004865827602499) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874766045320) (lf 981902378993926230) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 2105561) (lf 9076743914961557405704) (lf 2105561) (lf 2105561)) (node (lf 3178789) (lf 9076707909254282559538) (lf 3178789) (lf 3178789)))) (node (node (node (lf 111060205011083) (lf 3424597) (lf 111060205011083) (lf 111060205011083)) (node (lf 11879653521) (lf 837764099160244252) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 1157516373229092878) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107209818288) (lf 8707601871202370748430) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7674566190327676371080) (lf 3441021) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 9371873817837565493278) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 11946434610) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067032763) (lf 15972810774) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122058542678175) (lf 783720897659125804) (lf 122058542678175) (lf 122058542678175)) (node (lf 1564833) (lf 8855337970971087274030) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 1157560360137310318) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 9003083054849314373668) (lf 3318163) (lf 3318163))) (node (node (lf 19998818348) (lf 1144034160575987779) (lf 19998818348) (lf 19998818348)) (node (lf 1679437) (lf 9372081006510169096264) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 1107962482066112524) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162411) (lf 137452242026566) (lf 3162411) (lf 3162411)))) (node (node (node (lf 112709673787531) (lf 3162467) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524299813) (lf 1144016570403504156) (lf 64325524299813) (lf 64325524299813)) (node (lf 50033618231379) (lf 141298250317846) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549813) (lf 111060204470286) (lf 16980549813) (lf 16980549813))) (node (node (lf 14295670941) (lf 819734301515366416) (lf 14295670941) (lf 14295670941)) (node (lf 137451571470514) (lf 8855337967672552390696) (lf 137451571470514) (lf 137451571470514)) (node (lf 8120901657) (lf 14093533217) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 1098993765584617494) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1315079681447624741) (lf 963865983540813870) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630279) (lf 9372080992216517935150) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 90169080578056) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 129753513033766) (lf 3244303) (lf 3244303))) (node (node (lf 130304007577741) (lf 8043492064049366286352) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472298815690) (lf 9150666037728258162766) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1941613) (lf 8781451896792614846476) (lf 1941613) (lf 1941613)) (node (lf 3277107) (lf 134155988795496) (lf 3277107) (lf 3277107)))) (node (node (node (lf 43433863553039) (lf 3309935) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796951) (lf 837764099294461982) (lf 31339772796951) (lf 31339772796951)) (node (lf 1531274456747122770) (lf 137449758998550) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 140204310192311) (lf 8781695092272004923406) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330428900450345598984) (lf 927825091357073432) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12684992669) (lf 8855220876281263800364) (lf 12684992669) (lf 12684992669)) (node (lf 6376087635) (lf 16778535034) (lf 6376087635) (lf 6376087635)) (node (lf 69826975227999) (lf 8707664933691781955620) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 100067236446375) (lf 113262180548675) (lf 100067236446375) (lf 100067236446375)) (node (lf 12101460473106039095304) (lf 9372062982216054931510) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 778321) (lf 129751499767816) (lf 778321) (lf 778321)) (node (lf 3424537) (lf 129754318340146) (lf 3424537) (lf 3424537))) (node (node (lf 7449600047) (lf 6715326495137909162008) (lf 7449600047) (lf 7449600047)) (node (lf 100948774286038799349235726) (lf 9372081028500401651824) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 9002902897670079692812) (lf 139104127393965) (lf 139104127393965)) (node (lf 3260743) (lf 9076707920249398837318) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 1196170) (lf 3424585) (lf 9002956972751445442630) (lf 1196170)) (node (lf 131403519221927) (lf 7822131139562495524888) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967755) (lf 134151224172660) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 9076707888363561631756) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1216014783430770703) (lf 3457393) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 65424633258023) (lf 837765198806106142) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 11007172644) (lf 134705007206611) (lf 134705007206611)) (node (lf 139654554370230) (lf 11006148630) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 972878685320454280) (lf 774704902311346204) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 918836590108311596) (lf 4228309023) (lf 4228309023)) (node (lf 8255135827) (lf 945866983227408458) (lf 8255135827) (lf 8255135827)) (node (lf 140204578889967) (lf 108862657576996) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1384489) (lf 136351925076035) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 1135017069743407176) (lf 114912455614601) (lf 114912455614601)) (node (lf 106390194915959185433296928) (lf 7453376393276635529224) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244315) (lf 7453376416366379712562) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110511187435657) (lf 3408207) (lf 9224471026222716846154) (lf 110511187435657)) (node (lf 7583703085) (lf 9372026936926361485336) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 9395511308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 909805195020648462) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82209907356971112272592904) (lf 3506553) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107989974220161190) (lf 1116994972773449758) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 65426780905495) (lf 11141128230) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812229816) (lf 1044932977064558614) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228112407) (lf 963857187447791646) (lf 4228112407) (lf 4228112407)) (node (lf 516145) (lf 9372026947921477763116) (lf 516145) (lf 516145)) (node (lf 1810525) (lf 1157555961688080488) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 7748542328248197529636) (lf 2105593) (lf 2105593))) (node (node (lf 128105521160359) (lf 1080977167783411779) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486237360156401730) (lf 1135039059975962736) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2900034) (lf 6124958620587021942796) (lf 2900034) (lf 2900034)) (node (lf 3162407) (lf 9076843017243103920178) (lf 3162407) (lf 3162407)))) (node (node (node (lf 24740957921293) (lf 3539287) (lf 24740957921293) (lf 24740957921293)) (node (lf 168228903354419) (lf 837769596718465052) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448525) (lf 1157536164438687758) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 7453232281387094294542) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1728659) (lf 3383707) (lf 1728659) (lf 1728659)) (node (lf 12416622745) (lf 9372026940224896368670) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951430) (lf 1157555958064201778) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 138555311210682) (lf 1062958370958917654) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 270365) (lf 927836086473351212) (lf 270365) (lf 270365)) (node (lf 2105533) (lf 8855364992568851546158) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 6124949611188743929864) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 7305712385186817523750) (lf 3482023) (lf 3482023))) (node (node (lf 7315267629) (lf 1144050653250650179) (lf 7315267629) (lf 7315267629)) (node (lf 12249124504285802504266) (lf 8855401037858544992332) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1621361843598065704) (lf 7748371178268217606156) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326251) (lf 134153975529546) (lf 3326251) (lf 3326251)))) (node (node (node (lf 112710479126669) (lf 3342691) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915996995749) (lf 9372026939125384740892) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211795902611) (lf 1056790) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827109511255) (lf 134149948997646) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 116560313417880) (lf 954842291477438480) (lf 116560313417880) (lf 116560313417880)) (node (lf 8389107765) (lf 9298077839840896450600) (lf 8389107765) (lf 8389107765)) (node (lf 14564368585) (lf 17248878696) (lf 14564368585) (lf 14564368585)) (node (lf 139105067180253) (lf 6567788577942053109796) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11611218085) (lf 1144009971319988270) (lf 11611218085) (lf 11611218085)) (node (lf 1468220762757849154) (lf 8855364995867386429492) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14967070935) (lf 8707610875103090622472) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 8781541983078813581350) (lf 3457297) (lf 3457297))) (node (node (lf 1062952877965025444) (lf 918836588229263376) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472298815628) (lf 9372026969911710318676) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1639378441600868428) (lf 115458116829196) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3350935) (lf 135255768875116) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1170955695131000837) (lf 3195211) (lf 8781695123058330501190) (lf 1170955695131000837)) (node (lf 131403384938639) (lf 9150296712871999160344) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 1157516372826439688) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648379043718479918) (lf 8781596011980690964492) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 113811198697611) (lf 3178869) (lf 113811198697611) (lf 113811198697611)) (node (lf 101717107957927) (lf 837768497341038622) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 1157536165915082788) (lf 1761367) (lf 1761367)) (node (lf 66528440393785) (lf 1071946878649925654) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 18925436956) (lf 918820090991370268) (lf 18925436956) (lf 18925436956)) (node (lf 8523341855) (lf 1116994973712973868) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139091) (lf 1157554860163170378) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099734106334) (lf 129753378816036) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57727112224777) (lf 963880277192015939) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 1135019268766662732) (lf 128107132035209) (lf 128107132035209)) (node (lf 2105567) (lf 7748542312855034740744) (lf 2105567) (lf 2105567)) (node (lf 3391773) (lf 8781541989675883348018) (lf 3391773) (lf 3391773)))) (node (node (node (lf 109961364504713) (lf 3539279) (lf 9076870070726705397868) (lf 109961364504713)) (node (lf 11879702701) (lf 6715326497336932417564) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092016033906830) (lf 1157554856002420748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279994892218925104) (lf 1107963581577740302) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 79724190736521) (lf 3244411) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655833) (lf 7822320294045380313118) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 1157554857747251238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979483) (lf 1107983372787269654) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6375858207) (lf 1134993975838007326) (lf 6375858207) (lf 6375858207)) (node (lf 1056829) (lf 963872586516316206) (lf 1056829) (lf 1056829)) (node (lf 6241869853) (lf 1157562558757945448) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 8560235096289913225252) (lf 3195139) (lf 3195139))) (node (node (lf 128104447385737) (lf 1080980466318344259) (lf 128104447385737) (lf 128104447385737)) (node (lf 120410282221707) (lf 9371864833728054919240) (lf 120410282221707) (lf 120410282221707)) (node (lf 2007277) (lf 7748272099076415275020) (lf 2007277) (lf 2007277)) (node (lf 3309863) (lf 111063962566726) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42333143932933) (lf 3375457) (lf 42333143932933) (lf 42333143932933)) (node (lf 102816619585683) (lf 927843788289327132) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027432137) (lf 1157555955648282638) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768820) (lf 7305712371992677990414) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14295441555) (lf 3506559) (lf 14295441555) (lf 14295441555)) (node (lf 16711622809) (lf 8855220874082240544808) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 13288874054) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084797) (lf 1044946171204288534) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319069) (lf 1144008871808360492) (lf 1319069) (lf 1319069)) (node (lf 1450145) (lf 8043744282121173909550) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 9076428662987640897544) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 8781451911086266007590) (lf 3547567) (lf 3547567))) (node (node (lf 7315365933) (lf 837755302261784592) (lf 7315365933) (lf 7315365933)) (node (lf 130306155323595) (lf 9298239989218691383372) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712016041) (lf 9076545758776975998988) (lf 16712016041) (lf 16712016041)) (node (lf 3506477) (lf 129756465823826) (lf 3506477) (lf 3506477)))) (node (node (node (lf 918820095555379338) (lf 3342697) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16443154611) (lf 6641584558137745408030) (lf 16443154611) (lf 16443154611)) (node (lf 117661972979858) (lf 129753177489430) (lf 117661972979858) (lf 117661972979858)) (node (lf 1684415537923154006) (lf 8781541969884674048014) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 47832447049751) (lf 1116971880478695440) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107381) (lf 9150512894450206359592) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 17248927854) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345000124) (lf 8781397866791225835556) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 954863182198366262) (lf 1368103) (lf 1368103)) (node (lf 14362935495) (lf 9372080995515052818484) (lf 14362935495) (lf 14362935495)) (node (lf 14967038159) (lf 8560090965708674318344) (lf 14967038159) (lf 14967038159)) (node (lf 3211543) (lf 9224281855247157641254) (lf 3211543) (lf 3211543))) (node (node (lf 8707709976289488437388) (lf 9372080975723843518480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104534087) (lf 9372081014206750490710) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980517101) (lf 134149814779916) (lf 16980517101) (lf 16980517101)) (node (lf 3473729) (lf 137454926381166) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 40133315338245) (lf 3342667) (lf 9224317903835385970762) (lf 40133315338245)) (node (lf 1071961176731410574) (lf 837764098891808792) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491851) (lf 1098966828892192776) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 9076861010750892507148) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 927837191354318991) (lf 3252619) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802505322675) (lf 9371765731446508404766) (lf 135802505322675) (lf 135802505322675)) (node (lf 48934106488855) (lf 1157555957124677668) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950943320) (lf 11140382742) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6241361933) (lf 783713201077731358) (lf 6241361933) (lf 6241361933)) (node (lf 17114325179) (lf 8043699245025388494892) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356811) (lf 1157562556744679498) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881518900173848766) (lf 137449960325156) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 89464347826477860678565896) (lf 1144024264971190339) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044949476249747592) (lf 1135020368278290510) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2105565) (lf 8560235080896750436360) (lf 2105565) (lf 2105565)) (node (lf 3359007) (lf 7748542335944778924082) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597722763) (lf 3293523) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 8043492070646436053020) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 1157562552583929868) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074417) (lf 7305649321597894688782) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 114910844559503) (lf 3375485) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825541145) (lf 9371864810638310735902) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 1125991177113255974) (lf 122609976631495) (lf 122609976631495)) (node (lf 207816154374234) (lf 14093533206) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 86441664369572614550765582) (lf 1080956277062393896) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 1135009372356706350) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1126029660020228204) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 9076743930354720194596) (lf 3260675) (lf 3260675))) (node (node (lf 8560118009301034123400) (lf 1144031961552699459) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 113263389532298) (lf 8855419050058031251528) (lf 113263389532298) (lf 113263389532298)) (node (lf 1908841) (lf 9395421196) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 130855172161606) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9887797121270329483268) (lf 3490145) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1482805) (lf 1080966175620202524) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 1157560353694859278) (lf 14027399313) (lf 14027399313)) (node (lf 16712114357) (lf 9076599803072016171022) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147990681) (lf 711647910458277904) (lf 12147990681) (lf 12147990681)) (node (lf 1126004373065261234) (lf 900822191330361384) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973385241) (lf 13557309514) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366077) (lf 1126010965704917014) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29140078370853) (lf 918829986596020270) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 9298239972726016966702) (lf 581699) (lf 581699)) (node (lf 8523604059) (lf 891787497707847688) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 111061815083046) (lf 3244301) (lf 3244301))) (node (node (lf 59927477723149) (lf 6715326490739862650896) (lf 59927477723149) (lf 59927477723149)) (node (lf 130305886871693) (lf 9372081008709192351820) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789159081) (lf 7453286323483111211020) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162419) (lf 137453047332946) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1171471) (lf 3211631) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 7527028273677414498334) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610195) (lf 134151224066070) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204444672215) (lf 8560235084195285319694) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252047979033116695) (lf 774702703288090648) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058221) (lf 9372080988917983051816) (lf 12685058221) (lf 12685058221)) (node (lf 6241869907) (lf 16510099574) (lf 6241869907) (lf 6241869907)) (node (lf 69827243729007) (lf 7453286336677250744356) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 161631833489447) (lf 1144014369366499382) (lf 161631833489447) (lf 161631833489447)) (node (lf 57730333745223) (lf 9371900852629469298742) (lf 57730333745223) (lf 57730333745223)) (node (lf 14966972575) (lf 111059801817096) (lf 14966972575) (lf 14966972575)) (node (lf 3326231) (lf 111062620389426) (lf 3326231) (lf 3326231))) (node (node (lf 3154436111) (lf 6346391613663047041048) (lf 3154436111) (lf 3154436111)) (node (lf 61028197556239) (lf 9372081016405773746266) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057627309) (lf 7748524300655548481548) (lf 132507057627309) (lf 132507057627309)) (node (lf 3162439) (lf 7748542346939895201862) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 40134926016521) (lf 3457357) (lf 9224416983027188301898) (lf 40134926016521)) (node (lf 3288719377) (lf 927843788020891672) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 725157614727577612) (lf 122609439662223) (lf 122609439662223)) (node (lf 131957436039342) (lf 747675606019391502) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 44531361898509) (lf 3408249) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 954865386187816990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 1157562554194542628) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554793) (lf 11945787414) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14832607389) (lf 900806791725080606) (lf 14832607389) (lf 14832607389)) (node (lf 12819226783) (lf 9371873825534146887724) (lf 12819226783) (lf 12819226783)) (node (lf 1126021967399051474) (lf 1157559258746617938) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056889) (lf 8707755005684329529380) (lf 1056889) (lf 1056889))) (node (node (lf 128104447402149) (lf 1135019264605519939) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 1080983769819512922) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 8781695088973470040072) (lf 1777825) (lf 1777825)) (node (lf 3195173) (lf 9224281861844227407922) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155085) (lf 3473749) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 9371720694350722990108) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 1157522970298957838) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464106941382832) (lf 8781388847497343172622) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 8855392005370522796062) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176198) (lf 17248436274) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204578660539) (lf 16375513110) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 999903581619609742) (lf 810742495423397932) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105535) (lf 9150485876150976970798) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 1126030759531855982) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 9076870031144286797860) (lf 3326211) (lf 3326211))) (node (node (lf 2441260) (lf 1117024657037197379) (lf 2441260) (lf 2441260)) (node (lf 59928820162635) (lf 8855365009061525962828) (lf 59928820162635) (lf 59928820162635)) (node (lf 66527500509225) (lf 6125057699778824273932) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195179) (lf 115462277578826) (lf 3195179) (lf 3195179)))) (node (node (node (lf 95118293049483) (lf 3195235) (lf 95118293049483) (lf 95118293049483)) (node (lf 11363716799950966136868) (lf 9371846795140289593372) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1522263958689046594) (lf 141298384551958) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104664330421) (lf 115458251046926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 98966516727954) (lf 102264245608464) (lf 98966516727954) (lf 98966516727954)) (node (lf 137451705688242) (lf 9150485872852442087464) (lf 137451705688242) (lf 137451705688242)) (node (lf 14564384981) (lf 14094180434) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672121417788) (lf 1071984262045827094) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1315075283132653572) (lf 981880382318731310) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 47834058006599) (lf 9371765743541136310324) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054815) (lf 6567788562548890320904) (lf 6376054815) (lf 6376054815)) (node (lf 3260687) (lf 130853024677926) (lf 3260687) (lf 3260687))) (node (node (lf 103915460010125) (lf 7379454313390888255504) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769868) (lf 9298239990318203011150) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930637) (lf 9076599801972504543244) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309875) (lf 135255500439656) (lf 3309875) (lf 3309875)))) (node (node (node (lf 43433863667727) (lf 3342703) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508519) (lf 7379472335485979164702) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262711230546) (lf 747687700647411745) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139654621749462) (lf 9003083042754686468110) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 10330573028833030774806) (lf 1080947480969371672) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091053) (lf 9297942734051098345516) (lf 16980091053) (lf 16980091053)) (node (lf 6376087627) (lf 16778272890) (lf 6376087627) (lf 6376087627)) (node (lf 69826975227967) (lf 8781451909986754379812) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 100067236446375) (lf 116560715481155) (lf 100067236446375) (lf 100067236446375)) (node (lf 12101532530700077023240) (lf 9372080996614564446262) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 761945) (lf 130851011411976) (lf 761945) (lf 761945)) (node (lf 3473689) (lf 130853829984306) (lf 3473689) (lf 3473689))) (node (node (lf 7449468943) (lf 837756402310299672) (lf 7449468943) (lf 7449468943)) (node (lf 100949364581849158054887438) (lf 9372081032898448162936) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1135039063399170220) (lf 9076689873965052117004) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3293511) (lf 9224281872839343685702) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p38788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113c1ee91358b520e72899cad70226448427584ef01ca447c1778a98a26301dc89883370676079c89a913301bd44d689084eb01ca44ce2d78276a2632b5c89580df13ea0bdc11b81b9225f16a40f3512b82a244842ce84eb09de039453a8a1f85ee08dc1aa4a1595ae447c178912a84e305f40898125002e004c00a809b00ee004450a807500da00e450f85b104e144b62d883dc943f044c50f4ad7829a04e250fc75b04e6049403b911f14322b5c0b4875a94330cf403b813b062a0c7c2c585772242287c03e8a18a23f0b5488f8139225727fc8928a98a25329cc16589fea23f05340a889fe942b077c0be8113024a005c009801500ee004450a427186720d2c138813901be0394165854514ea113c1ee50e38a961bca776c19b030528567768a1506720d2c138813901be0b2c5394eed85aa446c19c875b02ca2b5e53a912513e92a2618882d4942b1d6c0b28a15224a2b5a3adc0df0eb603924fcca89224a27e20bec0c502f91ce63c483a790f61f0a0bec17d0226049477683a700fa43da1d3c09b000204443c487390f86204c8778075077a0e9a776d0e7024a004c0058001223e001c01c8eed225207c48718184a25305f4893c125224d438e13c80f121c61dba893c1110f121ce43e181c0a23f05f40928013220e09e4078876f0e621e14088511984da094a0bec0c502f91d6e275912082fb05f4282875b03e213cc8738113024a004c03b800b002244646438ee91e1611c42428185051e0a54890813901be09344ff5119824a044c3ad807d02fa004c04d8001220e09e4078876f0e621efc40781bf074a070c1de8074a21709b406f417da1ce044c005801102fa00e4784910719ae3d5c136910a82fb1d6c8738113024a004c04d800b00da01bc0e1911f223207c412a82f11e123ba41eb817d03cd447e089809b00da070c0928013220e446613c80f10ede1cc43df81be991b0a541aa475b818a0494009911f191a141400384f302260494009809b00ee002c12a825122361d6c03a83bd220e070488c87bf07d20fcc398876f01e6123c23983711e351d6e00b8013002a00440e18063224e0e84043875b0e621efc0dd512794ee280c55682c5224b05442778106a24305440834c8d824a4484646512386260b6a890c013223f09e4078911d8ede1cc43df81c0a1df070c0dd4c8d800e00e429781250026028c0a5800b04a209b464681c10f7e1cc43ad876f010e03cc1f48555091e43bc1b88f1882fb08dc0be511b829a0c5409c51198002021c1d291178eb622b4407510b81ca037c147910aa22b2044419511382221ad43c59111909a22ca887c0870e0a1fea886c2ed21f9442e2758106a213021c3d58705912e1d7224dc71b0aba1c1224ac49b092a161a883c26d04a144163838686a207031c003510187420f2287fc71b0e0943f638e853b066a04643f590fb91761e3a87cc335110e22243f745e98e3a1c842f450f7800204443c4873910260ea287ac8bb110543ce41990f1912e22ba877c49f092e142c2c38849118e213a876c8c7108120964638824a1d717a4874c7bd10e322ac438507da0fa41fa873c01503ee0004872c7a902e9438e398885f90be169a870c7ad0ee721ec3b94b458e521c943918be30c0a2f7a57fc72515fe2d123e0c507217d023e0b787290e4a1c8c2cb858f06a20cfc3e090af0d82186c30e8211011e106c28e90df8192001a86ec84d0ffd421e84383a88e671ccc00150db83ee070286cc0af0125435e84987a6a1ab031400350d383821d063a087c6a1a31f14867c0030e771cf439d50cd875241f40e047b18e821ec2865c7b106ce1d0440050c986b642f2863c8ad0eb543161ab83f316a5428e8518178a13f0a1c84f9098a1871ffc42687aea17f0d6c85f50c18e521c8c30d50bf893a42f61b3846320eb1fe445688309023225c40847c18e4a1c8c3e086c08e571cac00147c1a0ea42f467747358f82057c39a87a08f4b1d043d250bd99c60d6c82850bb86b61182831c00320c6058a85ac24b216a1f7241bc84d106d42e643d8834a16f07e40de50b58e72218e431835b0b4d1ea62d387a9115a217a859c461216320d439c9096a15f1c943918347067e0b5436150ad86b6118c12590ab906e21343ef50a9840205e283ac51920e9429e0c58176a14b0a1c845c5a72116092a851c7a90e6242863ec824aa13f05e484ed0410fb1426e1428c7aa1330a1c125509790c6169a84ac7d7212722ac3ce5091a11e422c2d3508f84b6092283cc35920f142362d382492117218c844c87b0fb9421e0018811210b225c3995083a09e06fa840c037012941fe1ac83a696a741c41d44aff8e521c945a98afea0eb41d4677507d8f8a41ee4268814a0f341c41d350778f7e1cc43d48174a0eb336c839c35920a141c682b8810a0df4174407506d8e4e1c8c25d867ea0d700dc0578094a0d3032412a4b538e521c942f185e516ad2bfe57f85df15f92d461ac87290e462d445a986030751419e0b090658006418e3ce88ab0e55418601b8006a0bf217c82ec8ad0ff1416e2d3904d0381416644b87c0a0af1cd482ac8610b4d414e25f867ea0a340f4827c5a7209b1f04825c89710c141260fc9047a07a41160bc90438f7e410645687a8a07f07e463a503d83f2070281dc1f91a4d40e61a8834d206f05ec0da50358b421674819c3690725) (ReplayFast.packedGroup 6 0x5400b817d04e2208450386bb13e201ac501853105570f241554ab5899611742c3847d15672144462c8bb10750aae18189ff02160c4418b878513fa284c39882ab0e361dbc19a80f30fe2132c2ae88578e96215c2c34751862627fa1e4c5310d760c0c09c8011001600240a580a3014200540098017024a05f4138832f13fe042c188831706261e144fe8a1313f21cc403e876f01e6132c2ae866d0b0e213c42887510e86231440d87010792282628490f690431aec19b812500260044005814b0146028400a801702fa09c409c89f1029e1524069812100be001a3e6cf23093e3cda3e5c2eb10411aee09280130022002c004814b0146028400a801702fa09c409c89f10f9a0be40a78a0113ea01dc06880dd140e28244fb87cb06aa08fc50686bb1562280c557c54d155e0482558c5310bc61f3a557c061000d29d62c584268d7700440098017002a27d44f882f9029e0d5411889f9047e28340058a0101ba28244fb8a0701a20bac4ff810b14221e142a787310ede03cc247911f04de09b4377846f0d7a1aec5058a1308ba181430e8f328f971c9439387291422283c506853305d6191426a85e10902076441e88a30f95282611b88bf82ca17440dc47cd824a004c008800b0012052c05180a1002a005c0be8271027227ec50089f513e21f3417082fd060227dc50888211406113c89c84c909c213b42738a09141e281c15a86490a661182410c5370bca1f3e0ec83cd0f9e216441047cd82960284009812502fa004400580090146005400b8271027227ec53a89f1029e28044fa809b06aa08dc11f823113ee28344fc82e30e4201f450280f114fe048429385490a9a153c5038a031422192c2f281d90dc21f3444488be94ff053c08e8a7e81e31c8417185510aea15bc5098a09061a181407882ab0cda0cd487f8aad8fd22a4646388c494ff11244fd85a50992138427684e71412283c0718a07056a0014063864908c201c42948a0b0756147253ac00b0e321c8c39287271426284450782e70c8e0ad412f87e30e861fac19a830901e3042c0788a338f0a1296456876e827300440098138892b3ce42828f2c84e301dc0a891210992162c2c9859d09d613bc27884e5027629d45588aaf156628cc38f80d71522192415a827108c214c42998aad156a0c041aa8121060601ac53f82e304be0cd43f188bb0fd5118638f848110761d0c428889f0b0e129434c4271846e08c453f89f905c6097c3f187430fd607ec19a417d824a004c00a807702fa1ab4138833906822b5c16d912884e305f48738125002e004c00a80a3029601dc004800b002204e41388495001211846e489ff193f0c44189818488c30024005801108c244c464f911e88c3280408980090016004400080df01ce031c23a91411b8e141c2308787822220cc34bc8970f0d125600880130272049400b800b0012026c0a580a3002a05f41388a0113ea125419d83370d2e44ec0dc85d9066e44ec50789ff06220c5c4fe8a130d0219a478a513b8d5a09b416e89fe8d2f044c06f8005227601ba24ac011002604e4089849522621ab434b4a199912321c1aa44958026005c500801513ea026c0058011092a037c002806d046e3224643835505e227fa24ac6ad092a077c34bc2db13fd125603a806d089e00e42d6912d0b260e72138c6ad0226448450c84c90b26167427584ef09e2139424a80e514ea2ac45578ab3066e0cec29a871f04e206e42db91430c86120441d874310a2227c2c384a50d2d450e3778f130c8a2ad2138c6ad04da0b7454c417da1ce0494009801500ee0024005817d04e20ce456b914313ea37240cd8dc2a2870d241a082c705960b048a1816d030636fa8a1c1e5225716c40f5427182fa044c092801700260054051814b0012002c008813922560cdc19d8271143227d4500914713ee450c17480c501aa281c29a81190f221d1441e8169037209dc2ec8643141e1354240514782ce370a138c011001600240a580a3002a004c00b817d0272049413889f50226037c0b48dc2a28b044c06f513785a60a5412a42718226448426484eb09de13c427280e514ea2ac45578ab30a6a1c7c89b8a7f05d209c289bc1651b8544ae089812500ee44ac50c8a01018a44dc8a1cdc3228316b42d980c701ce139c1ce8595091944fe2ec86aaa257044c24a80df225644de88f913185de27fa895c0df193f09b46e14a15846e0bdc0b281e4892b044c890912b099213ac27784f109ca29fc5588aaf15660ba429a871f04e304643c787910e861d14428883d092a11f20bec125002e004c00a80770012002c008817d04e244c404d8113000a01bc036814b00ee04e450a8a1913ea280419d8113226d28668908a19019a13bc1728a90993b327464f8354a27b0544890859d06a944de89d8165226e44ca89dc44f01ce139c89cc5d10739286689080cd019e13bc2788a91155e2acc15a85350c921f9608c825f0f22228c3f2413980ee053450c8138a267059417b827684e305f40928013002a01dc138913186720d0456b82d5225109c6138817d0226049400b8013002a026c03b800b002244c403a806d007244cc19b913901c2037c13b848b1e123c2c2828a1913fe43dc189807d13f144e619e833b066e044c890858b09d613bc09d80e514ea09dc89bc5ab037144ce0898ad722660384500854509ce)) (q (ReplayFast.packedGroup 6 0x1c9c5be8b770c8a1ca45bd883b16e616e409c85a10b2e0d345378b7507ba0f9c01c803f152e16ac69985e1160a01a403589e51492447c15c82b515aa2d7c86a9132952f165c2d081390e461c945bf872916f620ec5b98a6f16ea0f9c01f83dd00721c9c5be85b91a4a1784582806900d62794524911f05760ad450e8b5f019a001a537c5df19d520ee09c87230e4e2df43948b7b0e4a2dfc2d0859d14de004441d8b750bbe2a5c5bb86451a6616ac1ce4a978e4620ec5ba8a6f002216841a98351152e030c86b89e4952f3ccc391872916f61c945bf883b16ea177c09c8353006e28046268a97024a31c2799ca6f002216742d0839d0b6e1c8c3948b7b0e4a2dfc41d8b750bbe1c9c5be8007225203543238b5e907729bc00881390b4216742cb883b07ba0f9c1ce80390b56440c246483b8e461ca45bd872716fa3ccc56a85bb05721c945bf871916ee191426a85330d3a227c3a1883b090144c62d58d329e6729bc00885a10b3a3ccc2db839c9e673ccc09c85d11a4944a6391872716fa1c945bf87192252001c06a80d316be292415a8ab09e6729bc00881390e461c9c5be872916f61c945bf85a10b3a165c2f08f33160a29fc4f283dd07ce0e7401c803f00d616dc524911f16ee44a4873864716be035400351298e461c9c5be84dd143a033c00350e78e4a1c8c5bf853b0e522dec222822d02961c9c5be871906a6439a88fc7250e462dfc29d872916f61114116814b0e4e2df438c83530c8a1354873c69d11421d143b288530152161c096807714022a5a86bc7230e522dec3928b7f0bbe04e41a88347185e012c0f58b04a09b02b479cc7650e8a1df408141358e4a1c8c5bf87190b1e0d4c19f853b05da161c19a8135027a2a5a537c1390e461ca45bd872516fe16842cb8f390bc2177c5828b7507ce00fc034806b13ca29240a5822d0a760bb453787630e861e3c08c4f338e461c9c5be859d069a0aec7999121143929be01f806913ca052c5374f39827233aa799c2b905762b540158a1c94df111405641398e461c9c5be872516fe1c641a68347067e177409c85b10b5216bc3408c011a5634a434786450c8e1a345bb8b5f01aa037413b80db1492095450e853b05da29bc081877b0e8622e436f8d098d5a0b6a537c7230e4a2dfc3938b7d0b5204e42d78d290c8a2ddc3238b5f0b3a036c50e85b10b420d441a6801114dd32562848d08956b08b4222862e95670b9c3704ab185da14ec34e86e1155f227c556c8bb117129fe2d0835306a201a40614a7b8c8a1354299869d14f311fc462889e94ef435c0bb41398e461ca45bd872716fa16e45b985bb15aa16dc2ee87190b4216741a8834d067e16c41ce81b5002200a4015818513ca28740a5822d088a0aec26e81030efa1d143b28885015618ac03b81388f071d3c3c14a7182ca06d2537c39d03722dcc0108ad494db30bc0e58c949457165c1a983470241284e69881f9195d20d62318003106a21ec39b475391561d4a508c1251545283e14290a2941b150c0904a078baa1aaa502ca3d05d6296a501c44f07290286050811884e3163c391827094030cfc2c7813e93fb161c559848093f700e400349f98b0e1c04548884e93ef1d0c4fac7e304bd208618c882093e31c8c394861c904308c43e7c17b04211e160a782f306220d523b7c0c504a11d4611781ea8e63031416a46418e52115432046bb985230ac1aa44cf8a8a0f7a230c7290c810f263f58334865f169c82681bc85c712dc1b842ab8c4e183a154caad06690a2e29e80e08277053409d42718c3a10b20bec74f10b504e6300821681e31d1445040a18b0e1e3c45d8850802f052c05180a1002a004c092817d002e01dc19c8ad7027227d41668a0f00160b144fd82bf13fa042c3c287310ede03cc267912913e20d04154827101e2192450380d304a20b52138c14b0146028400a8013024a05f400b807706722b5c09c89f5059a283c16289fb13e20d2c1a082a905c60b9c4fb8a1102160aac2a7878514060484398805f0ede03cc2678271140e1924298846084e3034c003413986820aa400582c705960b041678a2b14e229bc53d80d914f2192426a80f105c629b408582ab0f0a29dc39885310ede118407940f18e3e097c3f187430fd6227c19a828b0d31005e07886bb067e0cec19b81250026004400580090296028c0508015002e05f4138813913e2053c50089f501ba281c1e489f70ea2280c3e782eb065e28442a781208f9f14c45588a0d08aa175c32085dd0f9d0cbe04d87510022002c00980170296028c0508015024a05f4138813913e227d435d833b01e20f240388039023a03745038a030a6227dc19782eb13fe042c508831706261e1450989f90e6201f43b78a0501e6157455a8a0b0ad21af42904751824a004c008800b0296028c0508015002e05f4138813913e21aec19b80f101a2053c55743c9824a22fc50042ab829e1534035812081e3004400580090296028c05080150026005c092817d04e204e450086bb13f61d444fc807d140a112419f833b066e27c40a789f501360aac4fb82e3079228340788a7f024215242a68a071562280a1e4c5d7037216c432042ab8d760cdc09280130022002c0a580a30142005400b817d04e204e44f8814f1042281c1e481210a4e15341558a028793049400981390022002c0a580a30142) (q (ReplayFast.packedGroup 6 0x31c4662834d067e0a8469a828902692c1639387230d011dae2d981d90b5e1dac0f08cea8ed716bc4fa41e18e521c9439181e10ed62ff2574c50321592b5628390ac956f16fc57a4a498b762b8a511c7270e4a036406b866293ef007c60a48a18e4a1c8c3938bff0e522ff42d0859d073a2ef42dc801d18291f9639387250e462ffc3358bee8ed7178c59446d98e4a1c8c3948bfd0b420d4c1a88347018607bc4f78b290096178c61741e18e521c8c0f040218e521c9c2ed872317f6289c57a8bbb0b7e008460a425f9996426c65a41e18bbe179459340d18e4e1c9406980d10cc50766391872517ae07640f0872917a2097c2f089f51635097e0ec81e10e4e1c8c5ea872517ae0d341a386d904be09dc5ba8d3284bf16ac12f46d983c21f9401f825f0ed61f9436c8885806e435236cc25f0b6e1ca43918bd10b420d441a980c113d608b438c84450c5e221c3a388550fde22143a288a103c23134601872717aa1c945eb858f069a0d1c19f8c71227a05045118ab709ba0aec09981310d3a161c36c83348ed7004456a91308e9f1d3c3b547e586a2076439181e10e4a2f5c3948bd1068e07bc58d85e114d91b6e0928c4884bf076412f81e113e9097e0ec81e10e461c9c5ea872517ae1ca45e88351069a2c6c2f08d250b7216ec5d78ae9037200440148a6d0e521c8c5e889eb088a07843928bd71636178460182eb044e1c6401f8ad5015a1d8c524874311721b6a0ecc1e10e461c9c5ea872517ae1ca45e881d915d216ec12f8b1b0bc216b4692436186c21f2682f85a684bf05ac393872317aa1ca45e881d915d216ec3928bd716ca191c2d985ad1a5107665af803f02aa1c8c3938bd50e4a2f5c3948bd10e32097c5d784d9088216e40ec8b1b02ca2d9432382e7056a1a744fb889e83b3089c2f082eb03b218bc87a87c884bf2d7c01f81550e461c945eb872917a2097c008802913d6052c1168445015a1d8c3a187c90fca2d940b28b1b0bc20bac0ec47e58e46097c0158a23005227ac3938bd50e4a2f5c3238b7c84bf2d7c391872717aa1c945eb825f0c8e19145b28bc502ca03743f1c5a106a60d4403a8073006e030212fcb5f007e0554393872317aa1c945eb85a106a60d4412f89eb018200dc3f18a6500e614ec176816516ca0ad40a387e48fc72d7c0f087230e4a2f5c3948bd100ca2dca12fc1e10e461c945eb872917a2097c0b28b1b0bc209d4699425f8e521c8c5e88445045a052c5af803f02aa1c9c5ea872517ae1c645b282e7056a097c3f187430ec61fac054833500ee1c8c1a98a0116092df6393872317aa137415a872517ae0b9c3948bd1088a08b40a58b5f007e055438c858f06a60cfc12f87e30e861d8c3bd87eb015203fc19a80770262050455b4b5f83c20d441a381eb16bd2dee26e810296bf2d7c391872917a207843928bd716e72c6c2f085b31a652d7e391872717aa1ca45e88b730b722ebc2dd8ae916f627ac0f0872517ae191c3228b65178a059458d883b16bd2dee2d0835306a200a40614b738b5a2dca5bbc28702692dd63238b6496e70d1c0f083510e461ca45e8872517ae34942f081eb1635217642e85a683c30784537c5b10e4a1ca450eca1d0bfd078639487230e4e2f545e8803f14de004456a85a903c22d9415a85af1a5230142dc85bb175e2ba4014802b13d6288c116844509ba41320f0c5af03c12d7e06e8a6483c300fc39287290bfe0784537801115aa16a4391872717aa2f5c5e88353069a0d1c6948c0504ee16e42dd80c5175e2ba4014802b000e27ac511803700be08b415d8a0118a629948868b0582562ada56ac7270e462f543928bd70c8e19145b28bc501ba036c5328a23028e14ec176811909ba0aec0818a978f1e22ec3bd4a6f8e4e1c8c5ea872517ae2a5c3238a6f16c92a5e39287290bfe0784393872317aa2f441a8834d0b5206e457485bb0b5e34a253fc747110d29be39287290bfe00fc391872717aa2f5c3228bc501aa037406d8a651446051c29d82ed0232137415d878f0e861dec0818a6f15d2006c4f5805b000d29be392834d0e5217fc0f083510b5206e2524c6ad0e460d1c19f82db172128761a8834703c927d61a889e5868e079a41dc113038617840238075185d04e64448808826b1c8c3948b7b10762dcc220872716fa16e43928b7f13ca2c142f08719044e18bc443874710aa1fbc44287450efa2b5409c8d330c8e2d7c4fa8a1d0576052453784d901ba03fc09a8a4893cb1c8c3938b7d02721c945bf8351068e27943238b5f02d6079a4f2c7230e4e2df44fa8a1d05762b543948b7b10762dcc2dc84d9088204e43928b7f0e3234cc34e85df114a2dd43a3880907061c8c4fa8a1d10762dcc008801d14fe27924faca6f0e461ca45bd872716fa20ec5b985b909b204e43928b7f0e320d441a38f33152e036c06c8b5f14920b9c15a869d16ee227c0f7874302aa27d254bca6f0e461c9c5be8725152e2dfa799cad514de1c8c3948b7b0e4e2df409c872516fe2c142f08d33152f191c54b4ad58b562b525bbc03f0e461ca45bd872716fa20ec5b985b909b21c945bf87191562439c2ef89e500d22dd256ac64314de1c8c3948b7b0e4e2df441d8b730b72136409c872516fe16842cb8d250bc2177c5828b7507ce00fc034806b13ca292487382bb056a287454bc0db16bd29be392872316fe) (ReplayFast.packedGroup 6 0x2fec38c864509aa1b7445e8745107a1202066c5af07cd029e39287230e522ff429d80cd0e86029c38c872717f622e43c785dd15662db417686e10c861ffc4f68021032527b605380210e521c8c1a8834703b227b40f78b2703c2014c61749ed814e1c9439480211439029e39487230e4a2ff43938bfb05da03343a188b90a761c643c785dd0dbe1ab45598b6d068e0cfc13680a68f1f00842d0859707ce1c8c394872517fa03343a181d90f1e14ec0a3802106a20d1c5ea805303d62c9a39ec1e103b109d617682238a7603760a38118819b1c8c39481470e4e2fec3bd80cd144e137415d80fe819b1c8c39480dd16da227c3938bfb06a20d341a3833f227a03343f580db18f22f9c13a876b09aa088c15c8af500562eec2d590f5000d088e1a687eb18f21dac0108c2106a20cfc1a3913d0e461c9c3948bfb0e321a7411189ed008e2c9c2fd81ee844700940138a4881bb1c8c393872917f61dec06e8a270e4a1c8c3948bfd0e4e2fec3238257004231e4331876b019e064e873800681bb0ad40a384dd01fd008639287230e522ff43938bfb007e064c513814909ba0aec0108a9700421c94391872917fa1c9c5fd80dd16da191c111800701a231e2010c7250e461ca45fe872717f603745b686470e7a2b1c0c98a270576137401f8719069a0cfc074813500420a843328699113e1d0c3c78c5d14f6299a62ec1490a762f5253dc7230e4e1ca45fd8193144e0aec26e87190e4a2ff406e8b6d0c8e1cf456380e9026a0d3419f80210542199434c889f0e8622e417383470446001c0698be70a661b7435680a684471c94391872917fa1c9c5fd80dd16da191c02f8061164e17fc0ec876b0445008639487230326289c39e8ac701d62fb43928bfd0e4e2fec06e8b6d0c8e00842ce858f0fc61304064800700724514533805f00c22c9c2ff8a23044607623f1c7270e460a6434040dd81ba317439187270e522fec0c98a27057613740a4803f0e4a2ff4062826d18d2001c01b87e302061dec3be87430e8a1e3c3b28bd514ce017c02c8061164e27b40ec8225087e02b23f1c7290e4616841a98351069a00440dc80c115ea006c4f640dd8e461c9c3948bfb0326289c15d84dd007e1c945fe85a10b2e16dc2d6903f0ffe31a4003803914f62f9c06e8a670b520bb44fa83dd16ea00443f14a7b8e4a1c8c3948bfd0e4e2fec38c85970b1e191453d8d1308b6141428e8bf4a07f09bc62e47b78efe22243db4b7582922dd2634c7250e461ca45fe853b0a66299c06e8be698bb1c8c3948347067e0b545d44b5991461df254bca670a762f5454b80fe8fdb1fb419a476786a61d9a39ec58f06a60cfc09e40a785b22ea2010c7230e52064c5138021014e1cf400387290e46163c1a9834d067e031409e829d158e03a409a47ff869a0d1c06282768e7b1c8c3948347067e00dc61e808f05b62ea2053c0210e461ca42c78353067e01dc0a08125158d00860108c5f0e521c8c0538c390e7a2d6481f84210c411cf662f80a718721c8c3948351067e084c210861a814f1ca43918351067e01dc053402198be1ca43918351067e008461c80a78422447a010cc5f18d2064c89481f1004201dc39187270e522fec0c98a27057613740a4803f13860044057810113da00b4017877d030e0dcc3a281750eca1ebc053873d08721ffc1b14021804216b462e512998be1c8c3948b590c3a40fa62ecc0b18be1ca43918351069a06cc62e818915e9447e0fb8b58a09b1ca439185a104e21882699c149209930163be88a30ec900862d0859d06a20d340db839b0041288e2d085970ed616bc1ee47eb8e4a1c8c3948bfd0e4e2fec322864717ce036c5b647b383fe32c20c9c351069a0d1c19f913d007e064c00383530e4a1c8c3948bfd0e4e2fec38c85970b1e0cfc06380cf019a032c09e8be716da198c5338ac70a6619141738c0517aa1e54084874b17ea230428f86ad0db9064e1a987250e461ca45fe872717f6163c19f803702822b1c0c98a6701b2288c030805f17ce07642ff8b270c8a088e2f28d328327051401b8011007e1c94391872917fa1c9c5fd871906a20d1c19f853b05da2f543c787430f661fac8948b27223e2bd415c8223066a0c2c1838b59026a2ea41088a8902de09340c9815716d9447e3918729005600945dd89ed044a447a894c7250e461ca45fe853b028a00fc5ea878f0e861d8c17680110e4e2fec38c805b00c627b40ec843f015a029c1148af500562eec26c812d0141447e39487230886051c3b1859d069a02b4008801d2242289a87ac7250e461ca45fe87190b42165c2c7835306a20d34873803f00c6018401b805d00722c9c5338a0113da0f741758225028e14ec56384430bba04245fa85210d5a1b7c45c85b10e8606e43b180110159439e39487230b42165c1a9834707be0ebc01d8bf5024228045338109158d435e08188a7213721643c0503b99f212746714f33a07632b2665ccef03f232a265ac03b000d27de2de89f697ab0bb408c4bd1818e11ba559c64715652ade6098cd306f2339a524c7290e4629242dc8ab694931ca43918a4917752f163cb884e975f161c5c8c77d1146214a3b3c03714011d1e3a387668f2f231c3cb4b7d8b3a163c06384be8e5b1cb43ce4b7582062a5c08c4b738cea2d963ec8893915a224a396c72d10b91cde39b800296bf)))) (q (q (ReplayFast.packedGroup 6 0xd441a98059018227bc2ce839500ca2ef42d68ab680cb168439287230b2e1d2c2d483e70db22f5a02ec7250e460d4c2c7833f0d0a01742d0835300b2018c39287230b3a165c1a680650072001c1ca80c7177a041c2468ab701ce16b43ff40658e4a1c8c2d0835106a6016406089ef0e52163c2138be300f6311c62283f10c36313a02fc03900dd0176392872300be0194564805d000d01961a98a0080bf1c9439183530b1e0cfc3428b7d018e03143b5866a80bb1c8c39285a106a20d4c02c80c113de0084394858f0072017c0308427165217fc5eb8be30bc6064a02cc7230e4a00843938bff00b216e45de85a10b3a16dc1c940598e4a1c8c3938bff035e03440d78a3b1492160c391872500b227bc0a5801100ba21643b480ab015a1ee444687f50f761e043938bff00ca2bdc0158b7b14511ee601087190c5a289c6694065807e1c9439185a10b2e0d441a3819702aa16a41f381ef17ae012c594405d8e461c9402c89ef035e29242c18a3b00221c9c5ff80210e321ee4445862d0c02284c0b781a915ee0ae40ca4059835e28ec00880630e4a1c8c3938bff06a616841a880bf0052009c01f8af714520ae40a484dd00ba01645f48a5d1652019402d8a6b000e297c08182e50f022dbc42c87ff0f7205540cb4a5d8e461c945eb80210e52070c2f185ff19d50166391872500ba2f5c3938bff09ba00fc031859d0b2e1234063800700b2016c5358b290a72297202ec7250e461c9c5ff84dd007e018c2ce859700ba01a40338007165229ac1748a5f17d2031c2464a5f8a6a2dd22c1c0110e4a1c8c3938bff00420d4c2d083510b061604222843d13de2f5c05f8029004e01a4033803f15ee28a45948a6b057229761748b74949306bc51fc5a10b3a0e4a51dc0210e4a1c8c115822d15ee00a44f74a278e4a1c8c2d0858f0c020fe42168be2942716842c78351067e289a342c13f159106be3928723177a00441a9858f067e050456481af14521a1451d8c6c8d0b06bc39487270bb606a4342802f1426001a342c7250e46163c19f835302821a145644a138b420d441a980bf0e521c94391858f067e017402d803917ae16a4213821103c22d743108a12835f1c94391858f067e0d4c0a08ac9028a00845de844100221ca43938719147e176c0d481af004a27bc1168a4901561da442c888b14ba177455a4a5d98761c9439189f5165207346264a498e4a1c8c1a8833f00f208445ae46858e4e1c8c1a6833f018e03145be829d0d0a19aa51fc7250e46163c19f835302822b24624812518d928ee0a287250e461c9c5ff84d9004216e438c859d0b1e0aec0758bef098a199486b869a944f10b410c89f6944708645ae49f78e4a1c8c5f1802116ba181c392872317c61ca45ae862100fa313a44fc88b0f2b21643b4478f845a1114054476b8e4e1c8c33f47678a56440236dc7250e461d9c01b86db1591034615c82bb15ee00ac514406380c60342035cb7f0d0a1f92031c78f0ed60d441a3806307ae16cc0f340638e461c943b5806b14d6018c392872306a6165c2c7833f000e031c28e813d17ee0424564474b80421c9439185a10b3a0d441a681b907362bdc4fb8bbc81a30334068803914450bae0e68c9281a3190c066803f0e4a1c8c38c85970b1e0d4c19f800701a2031c062806d027a16bc1758b29147e0bb40a3853b02321e543a588c10dba1ab428f889e85d70cfc2c78353027a033401f80210e4a1c8c17585e114d62b24513866b8e4a1c8c3938bff0b3a163c1a6833f09820a845f781350cd603bc63d4a278b661c94391833f0b1e0d4c09e80210bc22b2439386810cfe09e42478a3b144e07346484a3b839a3212175c33f0b1e0d4c09e87270e4a1c8c5af8cc51a361a0433f8279091e0bac5358ac9144f042485642eb85d6190c38c8c030b6627b42d587270e4629a40108351069a34942dd85b91476297c01481b893db14ec5ea8a270dc111fe394872508fe07623f2c7250e461f944f68bee944f230450ec8590f2927b60768c7a819b1dac2d085970199278e52e8aab02122e924e9c415077522e639287230b2e163c3618520913f1c8c541810916491d0e394872503b217fc0f087428fd743e4317478f86a20d1c2d781ea8e8b1c8c59c47438e460d441a38c2f03d6029e05389d300a6278a053c049009628fa010c7290e46165c1a983470042029c0908a6688ff17fc0f08c2e814f1c8c394847f17ce029c39487230b1e0d4c19f813d158e04245fa8743144e1fac5118cf288ff029c39287230e522ff4176853b0e4e2fec38c85970b1e0d4c19f864509aa04f4563810917ea148428e86ad08b61b7445e80d58e8a03520c9c07b1899029e39487230b1e0d4c19f813d158e029c0848bf481ab20f423f40a78e461ca419f83471752029c5f38d090325029e3918729067e163c0538353027a2b1c3a18a27024a1fac06a803b075e1dac62940d581aa001a3a1c7230e520cfc2c780a706a604f4563872517fa1c9c5fd87190b3a165c26e82bb01d62fb423284c10a3e199435687430c8612323a1c2ed0a761b74557869881ab1c8c394833f0b1e029c1a9813d158e2ea43928bfd05da14ec3938bfb0e3216741a380c505b21ab428c819317ce03540678b6d144e191c15a84dd01d61b745f688b909821d0c332889f0d31064e39287230e522ff4176853b0e4e) (q (ReplayFast.packedGroup 6 0x169c001873b10c929ae5f08b490c0a2f72534c49f0ff1288e1f481f10c41097e5118c5f04be0a2465048418e521c9c392884094cf1adc879846294bf16ec2de8b3e94bb2d5456785bf16790a7e19f834d053e313c61e8c57187e1bdc5bb47c187d21f02524c77d0e521c8c5ca8605173128ee13c908a8f8f1f1c35b87e711691fe61ab836700061fe4456872e94571ca43938723165a2ce459a8b33165619a43018d3c94530d5c24e8a27a162118a511c25f050e0a346304a1386b21c943918b4d16961abc8664a0195da2bbc2dc8ada93ef0a1484549ef8dee1842450c7290e4e2d245a385b91675221e86881c090ef22b443b4867a19605e2420cbf915e616fc5dc483b8e4a1c8c5c98b990d5e2e5a404cafd0c062bea3f2cb07147a01244f0435386a201dc19f8217073e165c2c7834705b614841a98b2d172607fc3b54353873e165c2c7852106a601dc50083f70ed62a8c03f8b308f771abc58847b7878607443db43e3873e165c1a38353024216841f187290e4a163c19f82db0a421f943dd880913ce29345c6883b171d202628487b88f771ca439287ba8fcb0e7c2cb858f0a421f943dc850916151f961cf85970b420f8c58347cf98620f0c69847bb973e29545d1883b13d11ee661b83c31a711ede83e81be8f031de43bec6090c0e00823bcc7290e8a180c599476b8a1235023b4c35920e11d2e13680e48e872f2c5e485e1162d1c662d3905f06c51b6e0ec87290e4a1b665df8603162a17845e0469596762ed43028bb08d2704940438003210a1d72342c359219919ae0a382b70205197e00e8225008e34ca316c721045616f43174583847202fa23fc56b0e2d0e6622c824101810e5e1cb859b07310e0618086f0856b113c29f85a485631c84316425d88ae02fa113c2210c55078632f85470ddd075e064847283a70bb436f41af8b0e2f1409b419389a60df208cc14b009214e408c4141828e0ba402381188263031c2458470820f0aec26e8587172203fa067c039076901ae05a81ab006101660358059006e033a035c5970b4201ac1ef80590076033e3928723068e0cfc00380c505aa2eaa035c7250e460d4c2cb8351068e2f5c53781eb165211fc029812114d501962d881e480c716842cb8351068e07ac1f1874280c3052c15d84dd1e7202aa02cc059188501760f283df0bfd0166030805906a601741c6834d0b3a041c392872314521c8c39285a106a20d4c02c806100ba0e3406089ef0b1e0d3419f8141159201e403d8b5d17c60da45f7876b01d61f946058b7f00360a940bd8af680bb018402e80590e4a1c8c3938bff00420d4c2c78351069a0cfc67385bb15ee06e4014802b13de28a40a08ac900f201ec5ae8be320720da4035406180b20d7439287230e4e2ffc0108bbd088216e426c806507022024444877f00c230040318a290576040a031c7230e4a018c5b780210e4e2ffc5de85b900ca0184600844109b201641ae8381100e228c429871906a6163c19f80db01ae05046368be914d62b2409985350b0d018e03280210e4a1c8c3938bff177a16e4030805d1802018c6948c930882136402c835d07022024444877f101621643f8871906a616842c78351067e0ad4324825d02062fa451480cf000e050463686db159204c405f8335045a27ba030c7270e5201642d487250e460db41b785db00422ef42208bff09b20d742dc8381101222243bf880b10b2222c3f888a700c60d4c2ce858f069a0cfc0a08ac9028a064c06384bb00c230640838c1b14521a3c08140618e4a1c8c2c7833f06a60504564814500ba1c9c5ff80210e320d340d4800713ea0a945948b7f044e0ac4183862f066a07840eb82e903a62f5c53580611849064e02e87250e461c9c5ff80210e3216842ce858f069a0cfc2608c130cca2c140d4869b053a0cc4062862f0c5a001c4fa81e10c022f5c1d6842a80cb1c943918bbd06a616842ce8351069a004406089ef003a041c514405d80ca1c8c39285a106a20d4c02e80c113de052c02c835d0b3a163c1a6833f020e05045148ac9003a006c5de8af703260da45f189f700f630e407487cf16fd064e39287230e4e2ffc26e82bb00c62fbc075855f18f203fc3bc88c7108212bc34585ad18d9019602e87250e460d4c2ce834d020e019451440e78f5205da068c8670b4d019639187250b420d441a9805d018227bc03285b71141019602e85ad182901760aa87250e461c9c5ff80210022017451d80650052009c57b8a290b760ae4073814909ba1edc081406580ba160c51d801100c61c94391872717fe008438c8351067e27bc0a580650b762bdc015819d145206bc65982bb09ba040c6998c530f02064c42c888b01a218aa0d7c7230e4a01743938bff004201942dd8af7005628a40ce89ef0296160c51d80110e320d4419f86950d26040c69987810efa2164451888b0eca02ac0c9862b0c0208640ff8b5c832700fc39287230b42165c2ee8a2b07ce29ac0248bd680cb1c8c39289ef029601742c18a3b002205543938bff00421c6403286010c5a221c44688890fea1dfc3dd80e715ee00ac51482bb16f5039e15c819680cb016402e838d06a20cfc032819d042e0602032cd2718921c943918351067e019465640d18c0201961008a2280bb16b43928723177a008439287230e4e2ffc2dc8ce680b3017439187250b42) (ReplayFast.packedGroup 6 0x7dc82bc28d02f1414e25280f6a0970d6482d5045a0b20702503c359140d1e6e3cd8334a07f13cc1d44f39884238d269ed06f07512fa682e889317d20d9a698c3e917cd349e83d8c469a4b07dc0bc4d13a08a06f2684c82b109d331627186a6996713cc2314bf786b241545fb8ee89943002c6b04c9584b6091a648c18921c9321633985bf02ed31ee0e881be98f307dc0de4c69815e00c261bc37906c922b64568c3698bb061c0c148ad893a12844568eb2988f141483f4c45833a05b2328c68b0ca12ac655885a69877127461b4c39915a2e6261bc35b14cd30c61688252985f0afc1504c2187d2306e1b8848f1651306627880e298171c2c30d4c03840e06640c04c01848e194442987d697ff095c0b64bfd839a2f2a5fdc35b1157169c41b907b11562ca25fbd05917e307340df4b15962a19ba5f7c49d09423a225f6c185030209e433a86f50c4618745f1c44b17c52fa61f4867517cf1bd43114be186b6169c41b8be116512f8e11f846097c32f8424e88ad1e0d2f861ad8bd7839a420a5eac671162b170c37a8b149797063c5e4c00b02bd2f1613c818482bb061c0ae4bc196520ea45dec48f15652eee282836d06de0fa42478bb7875244545944bb59652445483f4bb38e662eae82c81be9753083c0c047f3837a0e942f581f10fe52e5e0c2818303e2061c5cb4b998a0a2ca441990ad20b209e40e081f103092e5e39a81bc8f4f216c0de85eb0eaf07c43d34057813a0024399875700ad2e3e86787a30f8a2e3a5cac25b048e2e4684a8162971f057c5c6c1bd16ff061c0f8818096fb00340af4b7b8d162dde42f8b6f912619ca5b6c0c5220d2d7e42b88ce96bb1f443a44b4d8cde170437a86250c352ace1f48370956320dc22f4a67a1622ca250fc72f20ba0d92503c5a713db41ec45148c787860e9245dc5050752092c3f088169157123c45548ad891e0d6c2d3907b11570dc41f488a38a0a0ea244bd07b0751223e1f98366911329fc427487b86b6299a050c1470141197e221865e820f05240834873828e27b2435c71d156121a60a390fc90cb051c886466b89ae19aa113c721044d064e21d819283a71c740e948598e3e2aca426c727140d20b61628a1e8feb1c9c89f469d8e3e1a7234dc71f0d351c0e38d87028d331c7c34c436586ae0d92056c14b015902a60a580a88c5f1c8431741038292040a07fc14901fd03f60a480fc8203052408046dd8e3a1b72370c71d0dc11b7e38e86de874b0d641d243a386b20e8a1d4c359075118ae390862a801f1fd400747d58fea1f5239fc8590e7d202e42c882c8fcf2164405479b90b21e6a001c7e700051f863f387e08f1b1f9c3c647778fce1dda3c5c84d0f151dd642687748eb321343ac4755909a1d52415c8891055207e444881e8fa322243e848439146210a41ec8a31079201e4518806903722ec40d4849918e21223c4c87b0f11216e44b88728eaf225c3ab4855915a21aa429c8ab111d214645588688b4f21942d3458790b6161a427c8550b0d1fc642985868fdf21442c3474d909e161a19ac7f106691d263f78334801f1d34007473f8e92003a001c73f00051cbe39780028e031c742ab86af0a5a1c0222fc35b08bd118e1ad84628157052c055436786ae0d9a09bc145026d18b6220862c88ff1c8c23f41e18e4a07821c0c7250701160e0a9858284bb054c12e4b4985e21d423c7c14b0f1d2ad63908ab49407139c5014a0d829e2832267c44f099d2d1e39290e2968b1df45a240c382a6030a05ec153017902ee0a980ba8183054c06040bf82a602fa090c14f024104f60a6813c8c7f1ca431f463d8e5218f231dc7290c7518e639486388de71c9437946ab8e4e1aaa38bc7230e2d1aa639386a88d4f1c9c35346a58e4e1a92351c7270d4504fe0a6813e8e2b1c8c38a47138e461c4a388c7230e211c3e391870e8de31c9437846ef8e4a1bba376c7250dd91bae39286ea8733054c1cc47b591461ed259fc24b074e06fa3f9c62507d2187a0bec3350b0e05f43f94b3b8b8a1e9e312861e8f3b1e743d34b3594ee057a594c50506b2118a3f4c7e906692c9e19a87f50fe51f7612581c1074f0e9c3ee4b25806e02bc0384b158c4a187243cc42106e110be1ab849d162910a62d3904b10f1086e217858d0851085610a833b04352c5e2478a26962b140c85e4afd8e4e1c8c51d868095f71c9c391859d0b1e414a40ac6b7222220523e4c3570f912bde37b88ae95eb1ca45ca4af18d9a34a2577c25b02b9219e39387230d0219fc13c848f10cd2bb6092910e8ec321343b04adb894e0d9a509cd15142635123aec897024a1d740434ad18d1619ca567c4ab105622244224a018e52280456785bf0b762ec2567c7290e4e2f742de8bb295931c9439185190d811ff63fe889990f6226252fc6b5116321ec4584a5d8e4e2972500c7290e4e280252eca5d14be2b442dc8aca8f6707dc3d9436386ae0d8a563c35719a52abe2838c94853f0a7c62d484b8e522e7a380c50b0e02212c42c88ce90c31b342d386b521e22182433c35710cd1a5639487230d292a5e44b88788f3b22ac3ce815e9507141485f47cf8dee1ada3b5c5df03b11cf668a8d0f0dee1cf23a1c5970b1e148439487251a6234443b587cf0e8522be35b9057115d29ee3948727176e2fc42df8af094bb1ca43938a5c8e77000c39d87ae94df))) (q (ReplayFast.packedGroup 6 0xd6442f889310aa4154408905903e217740fd8e670d1606fc8a7848f162a05c433940b397c20d6482a88110b66425c844885f1126177405982ad0d16103c37a91290ce1103e311861d07d2103c1d4846109e60cec1a182d50d910ab684c8f8083f71084311861f06da1c2c386813d0c82090404b40b3a132393200ccbe10166032400391930b660d6482a881120b2216c3f9885f112621540f8801903f6300c0c08bd5033644dc34586bb006e399a0fdcdc9006e391200cc0b301922f842d9835910be224c42a85a721ba07c40fa81fb227e00648d291491f7100665f0835920aa204482c885b0fe6217c44988550b4e1dd406881550bba454c6538f6119461a2c0df81cf229e123c58a86731d2e0ab4092833501e6000c00c873e81672f842d9835903e202ca8d3c19d030102ce84b908910be224c42a80b3030a2f5413c868b21163e028d2cf55111e45d62538e9681673d14059824a97db02c45f681f706b2415482c881110b61fcc84b90891bd2398401b8007213203247bd4bed81622f840f8835920aa204442f88930bba3d6c0c0818517da05a424791750192454423984f30d7e0ea41f48622a2eb09e41ac908b1ef5454e0c08bed033a45d4247915306dd45d630f917506d9468e09e8098a317129c8c551a185ee08bc1aa40b18162412a8cfc6c90d8615048af519da1a206f28cdcc47038617942f18fb31f721a2c2e1864f030e2ffa8ccc287048d465e2288460a32b16642d1814f02a60f74037519384ce30c2058cbe10b5a02c28c0c23b0c7942063398b3b91321eb2059cf4505123a5a058d18103e22f841ac88ad20aa169c82c881110b643747e887f31f622cec0fb91931cbe0fa42ee8de7210202cc05884610c3d464e1ac8adb1d6d2cee7e68f5906b2217c44988550b4e43742ee8bed0302061c0ce8b3b232335e41bc836296770fa41af8b3a9d4b0314752518f8dae14b40be518d838606fa8c5c28d0ce9461624e8364a30346148c051898c7a461e225836ca30b16b45f05183833e06028c0cbfb23023f42154c2a90e0546060f88665230605bc8c0910ca3070d645f085b310be224c42a8f591f9a45247e9518188420db41b8862309c21c2c260517fa0aa169c4088837178145f62478370a2eb08fc320458388a6160a8aec42106da190430f514786e6123c1b75095a12a205a5f4c48f06cd2f865f48359212e422482a8a97102241648ba8be1220e451c0de81d122ba45ee1d285e30c1d45761f883f722b9451e5f48359212e422482a885b102245d45f0910703fe451c1d2907d07e207448aece371b8a4184064915ca2eb412c8ba81f1030a09e45f4835920aa217c408889322f6451e5f4835903fe2f8488383c31b8638d401b80070192451a858c35910be215482a8a9706ba189c87185c306e613641b690b107d21bf4305517b874a45e61f4860906e245de2478674a2eb441c5f4835920aa41640e081f91dd145ce3a0887ea2e313cc239848f210945b68308de6a2cf41846fb4be997d2441c788515da2ba3a225f4cbe1018e2fa28aecef517ef0a241254be9a2ba2fdc5f0910706b2169c42f90dd22ce45b42798473091e3c1c89f8e35041e2fa28b6c3590b4e437482a881107520fa4783913f1c6a083c0c085cd0c3d459e2ee85b509160d6442f88930b4e43742ee846f091e2fb41078f07227e38d28aecbe1220e4574063915922ce45b28aecbe1018e45728a3ce87228e3bca8aec5dd17ee2f841ac885f112641544089059220e45c48ae8473091e07040f88beca2e30d6442f889320aa204438285a70bba11c423784f3091e0ea45f683e903e2083c8b68e8706da38d41c381250102357400b90cea2cf45642448485190e32248b3516fa1121cda8b6cc87191245ae238846f0962447a8b4d06502bd459e88f85a5096e11ca8b2c6c70d860c7423f51638d921b0417a86f2a2c305ec2ed515f85f61bca8aec4f308ca2acc1d4515b85861a9a8acc40b22af0e141b6515589162f428a9c3e908160da41d4839d09e6139c23551518192094a8a7c37106de0fa41b983a50bc617028a6d06f0f45452e08d80dea2931a2c5eac181030a061c13c8bd49e732eac3d04b8f86b22e3a153c1bf074e0922151c2a706720a8a5fbcbf71e72441c5f08f111e0e0d648a580c91d0e4524779514b86b2415482c881110b61fcc6e185a721ba44fc8308e34a2930a348454be1a20e2f823f9c1d107861fca8a3c28921153ce65fb91071e220d6442f889320823ce41b88e87091e0a340bc8675228b07c45f34f3986b2415482c90db1e712f865f08f0aa28711d488a5141818e12242384b4d8d162d323d3c3e90f4d44fe1f990c5227b0d9c89dc4f3091e11ca899c139109d44c62738392a2530a341438e9ea23f143c28a85a4a22b031c23851118d8e1bcc19b8716a21f21c442e510d9eb207dc72f510786b22f5a880c0c708e543f61f990f9a1ba0d9a5f4cbc517d143d61ac8a6e8ed31da41d250e786b2420a871c6270b89435e10390cd83460602865c505176d42f63b087c4a1630d6442f905510aa21dc82c8190a12b1d040de4bc9857605f2348c189179113ee0ff81bc87eb13ec1fa83a88323189c0df8691038e073c1e081908d2307f437f860c83230efc0be884f0d2204e42e085c303220df2842c3f106cd41f61d286070bd541be00590cea0bf) (q (ReplayFast.packedGroup 6 0x123209ac20102e9017602e8135011e32a202ec7230e4a04d436086c30b62017434a89f10b42165c2c78351069a0d1c0c281810b5206e428e8a8901920934003803708560db41b8802b08ca038a09ac1351a0120ee0fc81748ef3416440881c10efa0ea21a9c353189d04d64f8813519dd1d1637b86ad0b2e163c3a287790c0620ec509906d0a351de63948b328e8b1df43028af4826b04d435687290e4a0d1c19f82db11721d143578ba70c0a2cda3a2c84b0c0a2cc209ac6ad067e0d1c16d813484bf2ab43f74135826a097c834874484bf097c3a2c5970d5a163c28d8723155d097e09a825f030227c42d0858f019245443bc88b90e8a1df441d906108551de639487250b42165c1ef8a150bfd097e12f834d067e0a9212fc13505321d143be81f914d504d63568347067e0b5c34a85970b1e04d43bc906d0a36097a3bccd1516ae1de244bc8970f89097e5ad8cda826b199437b8b2d030a097c09a4b2d869a0cfc1504aaf955e2e923bcc77916592d6e34a8b050e461c9c33f848f04f241b44f887290e4a2d4468e8cc10fba2cfc125877d03861f7c2ff907b077a0e925a8c503215a331c231883310220ea43be8b5096af1df45964a6b965a32aa3ffc7ff0e521c9c3918a6a96ab140c2314b4186b2140c5134b3d8c062d5a596c35901a21d0439487250ed20ef48c685fe8ce319c4548c899212d22063bc8b2c8dab348437b8d22844f42ac85d42218442089c440888b111a2a4459388570daa1c0a58fc68b10be21542e34b1d8b1e0cfc09e80968d2b16a434a4b018e7605da571c1ff03f230f256fc7290e462b7a570c1f9065d2b4e00681cb171d297653f88cc91432d6408147ff8efa1ca4393872316aa180c5ad46958ffe336c5698cd307e2339c2ce85a1072627c42c787ff084a2b4c34a8ab714ba22846658ae10b3a16842c78ad30b2e07fc6214ae1833a41ac02e4ad393e233ba02ec7290e4a16842cb8351068e01723ffc9f10b521ffc2d88acb19de0d1c1a881e50e521c8c56989df03962b7e566880916012b4e1a8834d068e0cfc35d4acd8efa1ca43918b1d0c0a2c7a565c03907ae0eda52eca5d0efa280234ac7290e461a543be8b3d0c062d02433cac7065d1ffe2c785a113e210b4563859d07261ffc0c385b110ce0d441a68347067e277c35d81cb01a21e945be49df86a20d341a3833f1431219e01d83d723211ffe3ff89f10302277c6778acb15a6340c799886715992b4e2ce85a10726332c52e49df93e233bc2c785a113e210b42ce839313be06045658ad31a063ccc43349df93e21ca43928351068e17fc2d889df03c9219e1f487250e460eac36088671a5e34ac56ec9ef21a621fa569c59d0b420e4c5694acb830232a23ffc58f0b4227c4216803b0e521c942ce8351068e0ef42ff85b103ca0e4c3ff919113bf2b2c0c08add0062277a56ecc831926325c569c1f914b92b2e057818113be3034641818d1925277e4ef8c150316303a4efc189031e32b23ffc59d0b420e4c3948725077a17fc2ee87270e460d441a3839f0076106c2d885af03ca46444ef80af000e2adc3ff8acb15c62b7c5708add15a6181469dc6471a75277e01f859d0b420e4c03b89df00622ada8c8c351069a06e4057802f00de032c00349df8e521c9456e8ae113be10f429b878f0796206c3b1518b85861aa28bdc14b109e1fc43a38b5901560cc408142f982420be407151798a920bcc09051538a7a148288cc0c522310bf617e81eaa29f069c0c15149846a18f289fc215042e08c40c1513d863e04fa858c4e709be0daa839c627221e17aa823c3f703fe2f52621cc4118861692610c68b0b852f561ac905520b2204454b8bd48927094413c904687eb08cc061419197c216b41fa801903222f847e6904b06b2337467085a721ba07c42498fb107e2469c8c8449383e20d6442f889320aa20440c2818104f2061c8bc90b107490fd600c819120e63d620c8c49300320d6482a88111842311c1ac90551022228c1ac905510220fd442f88550b4e20dc54b905907e20e847d98ccd19a20642610d0e700320d642d3883720aa2a5c408913d184245ea89ec35910be224c0f8818504f245e4503507d86b2328e82a90590162070260dc58d098102c60f880b0892700645f0849320e60062249c35910ba214c42f88550b4e20dc82a881111460fa41f884930b66306c8cd45e9830e05b2249c35920aa20441fa885f10aa169c41b8a9710b641640de85e920fa0e846518f5b0323118c2498190a2530af41504c6d86320a82635cc6d18d60d52653c1f921c9323655683c897db128422f4bd5a2f606f25e2c27903052c560cf81829477067c8c187f383061c360f882790fb90ab61438176816328ec0c2401986b2415482c801901622f840e081bf03e207443868ced19de3dfc6f680c9055a001c7af803703ee399239fc28d02ed1c361ac905520b207040f89097211242648458bc51ebd103e1369150855b06040c2819b033203248c98c8c80332f842d6801883f71934247847508d5006682580b100322fb2059c3e906cd00665f085b3003207dc1ac90551022416442d87f310be224c2d390dd03e202cc064800703f60ab401b8de31bde1a2c20780c90dea19bc338848f04f211cc35f9068855b396c156840f8c460fa489e83a8855b1bd48c58e2283f72f842d9801903ee) (ReplayFast.packedGroup 6 0x9c457d903b0e522c141ad872310be417410c80b30c35086667781fd960a12640fe884b00ba0d6c10c862705d6415442d90f10bce0ef43cc85b314da00e443883b88f33212c175821906b6189c3cc8afd0b6e09c402e88630b6921c627986b490c71c94393872917f216742cb848d17ca33cc65f864904da2daa3ccc1fd1096086431380210d2b1bdc67c42eb83fa212c10c862700421bdc24c86cd05d6350c2d981cd193517b61f482aa85d7189c01086af10c508660fe849910960bac2d585ad04321b340e68c98843307f402c86f719f209c457d835b15fa32fc3f185ed04321a5402c87290e4a2cf45a542198932070c2f6884b0c020d4419f841504322bfc1d690d48bdb2d1420a8ae285d707f41ad884b04e21c9c39182eb0c861b343cc86f71a561a0413c8afd19861f8c57d8cad01a21ec48548179189210545a242eb8932212c69485b305d5126642585ed10e207f4138884b0bda008431380590d9a2c4c1ad8af103b2126402e85a10b2e16ac1f3803915fa43546644b139a3216ac68f45ed8bda2c161388ce28dab07c404c45ed893207f442586d510c61abc2f6885b1609218e39187270cfe123c5c247bba172218a36ac1fd077a1b54279835b0e461c9c24c8b170cfd1b56356805d0e4a0d441a3833f077200e416d81eb0f762c2a24cc1fd0d5a212c138805d06a20d1c19f8499077a2bc436a8b13077200e416d81eb0a0e2c2a589c6ad0b2e163c28f4af18042177c02c449989321bdc02c86cd10e216ac67948718042189c67344999a420d6c24c4799804201643138af08933217483988711a5617b42d586cd1a8507f6392872303fa1b0468041fd962613cc425827119c633e41ad905520b2425c85c878908c6070485d81bf0222043c250849903fe07f429a81cf03a204dc3cc90fb01b92c4e27982710e4e1c8c33f848f1626348c5c2c35b144d2c4e39387230d0209e433f848f09e609c42ce858f067e023c25f813d215e1f8c34a8c5f161230f420a8b0d80760262584c125022228ce51980f6909701744258c7096071ea48544ab78dee21ea425c05d04e2346c1ad87250e460d1c19f884b1a721b04361808f09e60b5465787e31a6a29262508a2690970d6c39185970b1e0d1c19f86ad0a0e147c16d8ba51096181482d427184e2180452485a10b1e2adc2168ac98076440a55bcac9067e0d1c16d82710c0229241a8906d082a085c55b81ff0382254c8274adf8ec2021a55bc05d189a316c62b86f70042016431386cd189216ac6294271949209c41d8910284e309c452483e915921c9c391859d0b1e0d1c19f83b9000a00ec23982db156e104c82684c503e21a5434087e304f22c4c5844ab78b1e0cfc09e8c75189e049455b427194920fa439487270e46168456f8b030d0209e4586807704e207c434a87e316252e0685e808696272c443ee8c6096230704587c7bf218e2aba586cb0315be33bc584c7270e461a0413c8a49083641340f886950fc61f7461f4b0395be163c52483ab0b3a13148804af995422a4c07689fe95bf163c19f813d14920eac56483471426105463a8c4f024a0b6c55bcd410e4a1c8c5518aa90d5e2aaa524cac9068e0cfc16d858f067e04f48608ac900ba1ca439387230b4216742cb83511492220410b803b01260eec1db83e7015e001c23480c90cfe0dc41ca8adf21822adc64b85ab0b5a2c0c0e68c2515f2326a56fcadf17092be602e87230dee008402c85e113ea2c4a524d0c119dd2206524888095bf2e043018b8893c329f456f8af913c201e46274b03868e0d4402e81e7067e0b6c39487270e4a1c8c1a6827716122c4c5868b0f16222c0c3018d3a993b1abc6804c9780ba33aa5b3c02d0ba200ba51fc1e700d9280650083f119a52806300839f0b42163c21286270b6e017432187290e4e1c945ef8bdd0c8e2d9c51f8a0102d216d2649c6d702f91c661f98718990701741a8834703e22b340f381eb234e41ac57143618cce0d825abc7250e46165c2c78b5696ef0a245bb4c2580ba0d441a68347067e34e40e68c9c94db29b40e681d1184930ae0ce803294470d6406885a70e8241ec0de83a914461df4677466f8dee19ba60ad10f0bd9288e3948723037a288c1d44c0f90a62172606c16503cd0cbe3928723065d2e9e0c58174865f1b042798684844f089c124405d80ba0cbc66d4b5b84f2095c1284b578a3a1b02596d09507492c161ad905480bb0d6402e4ac783e2070202ec05d0fff07c482d46958e521c8c1a8833f0426084420d861a865f1a54563805d03e21ca439287ff0bfe070c19747ff8b62322434a805d03e20f5c61581cb10cd1a562d88a1319de2c146808c890d2a2cb4671805d03e216a45ab86f70ffd2d5e673835b10be224c43b8a1319de18441f48371091e1ffc599c68b0cdd2cb65098cef160a340434a805d03e21c9c391906d19f21bdc2d48ce70d16271c42f8877112627bc5de866e960b2c145648ce2960b01740f88af586b6416a557c125010d29ae20a8aca94271ca439184130c3527c686e83628f8f1f1c0e049df91621f0a02ec05d0d2b16bc679405d8b521a544ef805d0fff339c67c906d160a338c13c835b01a21ec457e8cbf0fc6429c654405d8b52017434a89f10e4e16842ce85970b1e33bc673868b0ffe105462181ff12c6416a4efc5b113bd22e62ce859708ca))))) (q (q (q (ReplayFast.packedGroup 6 0x19f4389472785fe17f4378472588c21c8e2d586f28db713c435546d98a320ee400284708d7718c430f46958a7e151423845a58b26047424480e501c20b1c89045a180720f541db459da18e12940438bbd01ed0a4e1498182804300848d04597804245aa2c7c021223d0ad601082b48a370084416449980421e121aac0210b490b7e010835485bb0b7419b82de87c7073457740cd839a03321d1c10914b50d4e59b8b390d5e2cc21a8c3e906c50d360ce8182868f07440de433f8aca0c3c4fc432f849e2a2215cc0af005d0a7e3a3879284e307c43ee4219831a05d20b4c35922fd034e8789059037e179435a40cd80162e5a059c285048d023e3a081be80c71a2c31389be804302cc66d87230e52008430d83e90c3a07c41978d010e461ca4010861b07d218740f8805d8a121a1202cc50920f1008606680590b3a00842e885a1073a0674059805d011e32ac4318cb080bb02cc01083a300b203340b387230e4e16742d085d10726018c1b4867f073a00a40b4805d0e860f8c0694063819a01642ce80210ba216841ce819d06a20cfc1098029163a16742d0802100b21744066839306e205a41ce819d06a20cfc109802902ce0e8c059805d0e4a1c8c2cb8347024200f403180070ed61b0416d87430f021d1410c8d1682d3033402c859d004217442d0839d033a0d4419f8213005600a41c9816902ce16cc1d180b30e4a1c8c2cb858f069a0d1c5928071085600141b880e3091a22e483686c1054a0b6c128829f0f6628aa066c02100b217442d0859d072601740598059030e00841b985d119de03346878d0d191e438c0e68bab10d903361ac87230e4a033436084f30ef233ba066c34706a201740f3802100b20d342e881b9005206d405987270e46165c2c7833f05b61484066867f0d0241b43f1848f06d209e481c813d163a27844408c251a222d4468e40cd8b1e02cc19f834705b6016401085d100ba0d341a881b90b6a079c1d185a1019a2c94215821711020d4c68840cd868e0d4402e81e7019a1a543a1421980ba1ca439287b90db234e2069c05d0e7a345a010c0b319b600842d68c97069a0d1c1a8833f220e2862010c05d19d633bc673862700b20d441a680d30b661684059859700ba0f7413881b90e52163c1a3833f004208641e18a190d760734592842b042e320c404427186a201744f2421980b20d441a681b90166017439485a10b1e0cfc58c8a6d164a10ac10b86db0efa2d0a069cce719de01746758cf300b208640b485a10166165c89681670e521c9c392858f06a20d341a3833f0c4e28041b6842b04e20f0c24c86bb16d62fe401b8649000e01cc0698be484e31ca43938725179e2f343238b62843301742da41d98a0a42ea02ccc97043233bc0ec80590c0a09c45ea884a84330764138879906ba02cc02e87290e4e1c9439185a10b2e2fe45ef8af305720864332867f06d22ee442084d90d36229409c851b07ba2f3a28dc43b06f50866392872903b209c45ef872717f201643cc82190a3616ac67c866717d640d44208ce68a371c94393872917f2016402e85b519f2176c333836917d50e8e059805d0b42165c1ee41d984e21e6464b821919de02cc02e87290e4e16842cb83dd10960e8c2da85db03b2008428d8871179a2efc1b48bc70cce350c36688631a89146e39487270e4616742cb867f20da0da42468bdd17b2191467943a399de325c1d18271109607662f085df0b4202cc2cb805d07ba07643028b2c8747146c39187250d8213cc4258271192e0e8c438c5e521cd0e8e1ac83a28a370084138879919de146c34ac6951a01146e2d58ce70b2e02cc2c7906d0a361c8c393867f004232743948bdb06d229ea431c7230e4a1b0427983590ef31de482a43a3a0e20e8a3b5c0b30b2e163c234851c84e333bc059805d0e521c942d0859707ba09c40ec876b0c062f3a138c2710b4202cc2cb805d07ba33bc42583f707d21e6464b82190b3a163c1a8834d068e0cfc1e18c430d760db401b839d015e27d4038476b99de325c2d080b30b2e01741ee876b04320d441a68347067e28642d080b30b2e01741ee872906a20d1c0f381cd163109c62d080b30b2e01741ee884b0f32325c10c8cef0e521c9c2d585db071a218c3b583e906a20d341a3833f14321684059859700ba0f7413887250e4633cc3668d0106e222e4360427180ba1ca41a8834704e22f0c2f281e7164109c61ac827090cf03c43f8427199e6304c138864b0016179483148638e521c9402c860315e63224609800b031232a40e68b8e8ed7180c3b5484b8166336a3ccc0b319b6086464b8cef0f321df41f88c8b039a219a3ccc219068e0d4402e81e7016616842c78425192e33bc2cb8799159a2d142f283dd0db51e6664b8bd519dd10a621489ee8cdf2a4433742eba12e4224123421980ba086467540cb819601ba10cc0b319b616b46778ce70b6602cc39487270e4a165c2c78627043233cc500849917f21a2c67c906d05d6338c680851b0a062fca24cc5b319e61c9439185e50d9a340436084f314450bae059906d16ad086631385a10166165c89685ad0b661ca4393859d04322f3457285bf175a0e4c67987290e4e2f342ce85970d1609c4246906d19f109c63948727179a19145e142198e521c9c3928bcf15ce16ec5e941fd86b2169a059c1fd0166284c67740b399a6) (ReplayFast.packedGroup 6 0x2940804325826e0d4c3568591067a1c4c332871502a6053c3cd83250d9e175408489cf088a10e452b8613149d1b3e19484dd057616641a286ad0de20e8c38e850109f2054c0a1814f0b460d3c1b088570b6e229c23086990d9e05f434d8109139e08b452b469b82a605344ec822d15490c962cc83450d5a1bc41d183290b220cf438a86010e26199434d83248f3705340a78aa7021229621d1c14d029e0e8a34dc153029e1754084830b139e2904222861514ad17560a9814d13b2111421c8aa50c262a72194c14d029e05444f9810913fd0c9619383250652140427c814d0286053c2d1834f09ba0d8442b85b7114e222c23086990d9a18ac552810914ad0d4e3568591067a04dc38a86010e2619942cc83450de2054c0a681430b460d3c0a8835308c21a6c55189e9174628845d08b9f0e3a0bb415d84dd045a11142ea8783164e049c07f469b829e29522eac8a9111a1a64366862a86a71ab42c8833d026e1c4c33287150b320d1437885b706a50d8638f82bb09ba219c34d43538c02054c0a68143029e054455189e9174629545108ba10e3a14ec15d84dd0d3622944538a7f17f22e7c3098b930ac610e442b41378b320d1435686f102a605340a785a3069e05444f1871b19962a8c4f48ba314aa28842b2853b026e0d84112822d0452087c5858b9f15b20d4c8c084610baa175c30b8ba117062e4c26e801d088601ec8bd4361829e29542cc83450d5a1bc45d1853b05da05345518565061e0544510815313d21c6c0a185a3069e1e6c19a8b2711a222a487f866516be2e7c23085b706c22e842e98b830886136c0be4361829e29542cc83450d5a1bc45d1853b029a2a8c2b281511442054c4f489830e36050c33384dd173a215c34e844308721b345c1836117260da46824b5f82862c9c44681511442054c4f4859f069611145fc817d0b6e13743548ba08f3705345518565061e0544510815313d21c6c2cf834b02860adc15782bb05662b645b88ba116c21d245cf84450f361aa465886650cf62e6c87f8b9d09962d7a3cdc5b70bb20ac45c1888b09b6215a3a4c5a3069e175423041378b320d1435686f1029a053c4f18ccb14aa2e8c1768aa30aca0c3c0a989e90e36168c1a786010c7a2e7c302822d088a0d4c0a88a2102a627a40a68aa302860d3c19e8213042e01dc09b8b7102f62b6400d82b701561d1c3a4413781d20abc3cd8136999705340a786af07470e8c554476f85321dbc14c87070d020b240c1865705321c1c340910509c6173c3554cc983f2427a663c0050a321f8c235854519872f6c1aa4a3f869e0d140a78153147d33060e5815e970b32bc5c24cbf8292051424f80f299630b2432c86aa847308e40614caf86de11241b84b8197020702656c697022132ae1dc8447077532a61ac83f7210d32762bc87129937094c15e82549083111c34a8473108211c264cc4bb06e1325e169829720d1323e85d90f30d69322e82a8a97055532261ad90b296fb07545be4ab789422ada641c153029e01ba63ac7070c3531c60a98151005d318624f82852159317e2d185990b520f9a62dc153029a024a62bc153029a10540494c5382a605340a7806f0756024a627c28502f130563668c14989b03fc5ac87ec98930bb436e4c43a2de092a61fc2d10d852d462268b50987b0b1415e81829857141c2314c2584160b520f6c38d06d907a60f4834303d9304e1f987f8980b0d241a082bd225605b25fcc22d088a0ac2263c2bb09ba040460280aa8987131c2c584c297e701e4185813697d710fc29887f097cb0afc118817b036d2f8e15d869897bf0d647d7413f819204fc88d8254827f032418d8a7b027e15b42394bdd8a0e42ea5edc4e709be0dba5ecc5230a4215a41714bd38b1216542154bcf83b6077c16f4bcd863a15c433e8716978f1d0c1b841e185f607825e1c03b082a0eda5dfcb01230e18fa320c641230e11825dec36d06e213841ce4bb9846a2784580836c976f106c1db445f893e117a5d6c45122912e96225863895bf2b7c43e4b8997122e3e1608182971300b412e8c2a970b0e741b74b6b864615e409f4b638a821bc25abcc45057a0d325a9d17901bd2d46119808d017d2d2e2b586bf0e252d162ba8b43863a1c4a59ec61b166f188c596c23508c12c861b68371056b159c15a4b1d88a6030a58cc6e70d812c5e12f86dc9627137c2624b058f1a205a580c4550c7d2bfe107818495fb00e403847f78fee2144871427384e6452a1f2c44708550f861f2859507c12bee340868709c61aaa579c5750e292bc62818bb695cf15a42b7847295cb14642394ae383520602566c7050ee10ad627082b495230b0c2d786aa94f70c6c536c573027d28ae1fb83a9222e021a511c5770af2188a50cc23705e20b7a509c369084d28060a98151033a00b24fcc14f02a2031488549f5893e43224f2c14f02a2031407049e18896185c11a863e917316342ca90690a39220622a863890e315cc09d486381ee0d9c425c7771001210626f882d8ade0d52404c7070cfd1fd630e862317c606023f1c51907711ee618a856d02791ece28483a88f330d645a94785850a2c023c0c03b07711df616185a90d551de633d915a8ed7138c354474589be119426042f785ee0bc41a083370542454426042cd859a1fd2394c5710e511d0e04b873d8ae60c6c09e4729863a)) (q (ReplayFast.packedGroup 6 0x3c4518852f02a6276419481430b460d3c42b87ef0b0e230487d88c50f0604dc55284610e92174c5398a99056e219a09bc197029a053c0788a310a5e02942cf834b068a166409b86430de61aac1d1817383a6178453e814d029e28c41768173007e088a0b9c345069e16b40f74137829a053c51883450b32312455486f30ca6120454f40f18b320d1407886f102e61b22078c1af02a6053c0cb8109139e03c452b8445045a05340b989e30e3604dc2ac8329014a050c1d186c50a5a34dc69f86271a5a0c943cd82bb09ba05f442b86d7114e1a72192c153029e273c2568c1d003a006c52585d9147106be0a9814f032e04244e780f114ae1114116814d02e6278c38d81370ab20ca4052859f0696050c1a285990c021c0c46688cf14fe0ac42db86c90de20e8c296885709ba1e6c355864311922ab44678143029e14b436e885705ce135c522865914a103c60a6814f02e6278c38d813702a6065c08489cf0ab20ca405285a3069e054431e84610c0216dc369870307461b1446588cf11a214b469b80f1035e1e6c3a485d3064a28e20d7c153029e273c0a182bb09ba1a7442b86d708722c9c527821f0c2e29020b9c13702a6053c0cb8109139e1564052859f069605340a185a3069e05cc52b863d08c227cc30986d31482293c04b83270746087c03c84391896316438e87070b5631543538c510f361a343478c9282e704dc0a7819702120ca4052859f069605cc0d7833f0f3619e452380e918fa1c1c669433f8c02054c0a78109139e290403c8445045a1c8448585590652050c26e832710ae1d342c387d311161e5c3a7820305622fcc05585bb01d205dc009873a835f065c08481370b220cf40d74173826e065c0848591067a05cc0d7c7170cca06bc3cd8327032e0ca426e82bb02a6053c08489cf088a08b439081370ab2050c1a28599069e0d840be88570b76229c51c86990c861bcc1d18a0505ce303452241af8b220cf438b8153029e04244e78445045a1c842ac83290696050c1a28599069e19e466d8a4714a603a41578c6f09a231cc3138c6b0d3e1bcc63b918f074505ce0a9814f0212273c22287210ab20ca40a186010c32293c03d832702e61e6c33c8cdb148e294c07484d1035d05ce26e8172864f053c1a285990a5a14a452d8a510cb61bca0b9c153029e273c222822d0e42167c0a185a310ae1d342c3888b104a1d3c1588401015616dc2dc835d00220e6c525413782a6053c0cb8109139e242c19480a5029a0c9c187812b024e0c2c18389e31482291c4f9867914ae1e6c22284c70036004c8678a390f5e1c8c0bd817315f232dc3838136832f05340a78aa3067e2e7c0cb830f0616278c4f98b30832f053c52a814d1546168c1a7833f173e18f423086d317460bb429d860102a228840cb8ba109ba0aec1e4815313d202940a1866b13c6159438188cf11a2215c5938439043e2e4c30b8b308cd7168c1a7863d02a627a40a68aa3028627cc3098b311726087c2b1843902f90cfe0a88a21032e2e8426e82bb0792053c52a815313d205345518143068a16641a7822d088a041c5d186f3067e04bc17282e9022a2d845858d330036303456c433f82a228840a989e9029a2a8c095812706160c1c2638b3116e216ac008801b17ca2b62097c12f088a08b40be8335022e1e5484d878f024a03fa097c22d025d041e11684dd05760bb4083812f825e04a4626410785da14ec222822d09ba0aec0be8127020d065e1e481511442053c52a815313d2053455180a50b3e0d2c0a183450b322d7c0cb82b7055e0acc56c8b7116c21d2433c8b9f13c611142b2866b0de61a9c1668ba30cca2e0c29d84db067d19ae0a88a21029e29540a186430cb219545cd8ba30a6a135c58b43c9868a168c2cc834f0e421c745cf87251745065e6778b5f19c60544510814f14aa054c4f480a50b3e0d2c0a183450b320d3c19a83c90fda1e5484d8ceb155a1ed45c186cf15b2006c3358b9b19ce1bcc3558ba30b6e174c29d81d3032e2e7c0aa84450bc202b4585803f03dd1b3e6778b5f19c6054c4f480a50e921b3c2228b9e99df0534551814f061e0c1c4f1867916e12d7e0a78a55068a166417282ed16c22d7c5d146cf82a228840a78a5502a627a40a68aa30b3e050c19a83c921362ab46758b83059a339c5cd853509ae1b3c0be4ceba136136c4334ce78c86194c5d1853b0db9338e0a989e9045208b456c8749173d336e2cf834b0cee334e35485ab0d4d31c633c89e296bf195437946798b3e0d2c33c86a90b56456a09bc591067a04da57cc34f067a084a391c17b06960d142cc834f0de616ac39149f38b460d3c30a863c914b168c1a785d708c1219e00e81029087127c23147e980220e6a391c5b303691b4e2cc83450e451b3e09480fe895b054c0a88c710bb200b2192c0350036307209bc6c70e2502962c8833d0d5a04dc38983250cf219dc052814d02a216641a286ad0de2054c0a1814f0b460d3c55189e9174629545108b9d16e21c7429d82ed01de13442af82af060e31bc3668c770d3e11845cf822d088a05f2052c6ad0b220cf438986650e2a16641a286f1029a050c0a884f90a0e140419483a30e3a029408485d515f22a8426883538fe2210c25640a58e3a05340a98143029e28c44e78a4714a603a4157830709a212b4637884721da1b4c3c187e90e9a) (q (ReplayFast.packedGroup 6 0x11142218aa50ba62a6201ac0ff014a17742cf834b02a6053c3cd829f0d560c1c19489cf006a03f4222844314ae174c52540fd82a6053c4e78a39003608a419680aa806b054c0a789cf1472006c15b814d14620d2c2cf86ab0b6e1774092803514ae2ad4445909b01f900d60a981510ba600d4604432d82a6053c4e78a39003608a415b834b0b3e1aac2db87650f2a2d64445862f14ae174c525832b89b6040a183c0ff0f360d2c2cf829f0d5616dc05285dd060e0b340a9814f0652273c52b8a4b088a2ad426d801d11161f9c1c143078b3e0d2c0a78a59053e213207fc14f01fe2952172c125025a2ebc08042b3869e0cf430c8216825f278c3098714825705ec10941198d921bba07fc0a50b5e054451082b31742137438f811905ca054c4f4814d1546050c07f8b9f045a1114097812b024e0c2c18384c716621764008801b003a2b645c185d117c903fe0a68aa3014a053c2d1834f01fe0c3c18589e31662097e30a81078b5218fa07fc15114420acc5d084dd0e3e046407f82e502a627a405285dd0286053c2d1834f065a16dc31f825f164e041c4618b0b008e30cc03a85f3174614ec370425f82a228841598ba109ba1c7c07f82e502a627a40a68aa3014a17740a1814f044a087c5858b31065617dc30a8ba31716278c29d86e1087e159412f432d8e3e1774435869d174622a42fa8b27044a2c2a159c11901fe0b940a989e902a2288405285dd0b3e0d2c0a18cef053e301c35585b70d1a2e7c42685d315b200d400d8c16823303fc172815313d20544510814d154602942ee8143029e0ccc15782bb056617645d08b610cf2278c2b281190caa19645d18b9b0a76135c37088731182011c024885716162e2c22285f7173d04660a88a2105762e8415785d9014a167c3be40ff82a22884052859f0c8603fc15782bb0bb21df45d040ff82a627a408c8b0b044a0b940a88a21028603fc2c2857f09ba05045d08a1d19de0cd207fc15313d204645858047044a0544510859f0b46197c5c180ff0b0234cc008801b22722b6207fc15313d2054451081191616197c5c18047044a190c172814d1546167c0a1814116ea1e4450e801b16b22b6407f82cd024e2e8438f83348233190c172815313d20544510814d154602942cf834b06562e8c38e853b020e0cc4114822d15b22e7c42685f717422e2c26e843f00920374050879102522d6407f410786562e8c29d815313d2053455180a50bba16442d18107173e17dc5c5843f009204643a3881f01520f2c03b807900f60e7c5988b930c2e10aa08cc15313d202941958ba3020e2e7c2fb8b8b05ca1e4c08c41078a761c74172815313d20544510814d154602942ee859f0696050c0a78107088a2e843558cef0b6e2ad4445888d14fe1e545938653055e2b642ec82cd0cf22e0c4f184db0aca213a195c2e502a627a405285f50bfa2e7c5c580490a720cac3c980dc8657054c4f48445045a02942ee85910b461d1c40f8a7f0f1e0f2c315807707ee0e7c300842b17250b96052832b065a0ba408a82e505da2c2c5b08ba30bea2e7c347815313d211140a88a21014a17742cf80ad1a661e5426b84dd11162e6c5d0862f0b6e32c2347cb0b16c2054c4f4815114420d2c1a780110036007456c88bf17051a3611684450fd519ae22288891569194e00d82b7015a045459345d9829a053c5b88a930212291a268c039077112b61c9802e879307c404b43618c62187219fc4bb08e50c9e20d83ba864b031412a42b1845a18aa154c4dd17910a7e2d780a484471bdc33a41af80720f5c1dc4197853e02b20b3c153029e059a0cac8770c19059e01c806c826f00dc62d40f191421fc2052c197014a054c0a68143029e0d142d18599069e0ca40788a3113b206bc09b879b0576059c2be844508722a9454e863d032a185c392860113c62a1c1d1830d043e0bb41544167829a054c07889d9032e0ca40a78a31026e1e6c15d84dd035e14bc0a1816713c6155c111858682cf06bc0cb8329026e1e6c26e814d029e03c4518852f0286059c2c382bb02a62764111c91d02e6004e0098a6e82e71e0c0814167832e04dc3cd814d029e03c4518852f065202941a28599069e154c27f84fd0aaa2a8454e8195154a05cc11182e705621bc469b8d2d074617842dd8a7d14e6059c0f342b18e0e0ac2173c14d06d2104c54c85b91a150ac62cf85910989088e26e814d0b220d142cc833d0e2e1c5433286c70de6190c32d8be314f22a7a0f7c5910b46109425d8d0682e703c40a681970aaa2a740ca8591068a166419e81730e2a16ac37986c682e716dc078814d154a065c0a78a310a5e054c4ec80a50c021b4c5fc83a31116220c50e8aad02e506562d1834f0c2618f209bc1af029a03c40cb814f03de065409b85530aae2a8466d89e2835f053407883450b4616641a787210e3a2a943928aa8832b0534078814f1462065c194859f0696135c26884db153e2a8454c8cdb13c606bc34d8223032a1aa43558cb10cf6194c5478a9307460b9c159830910d106560d7869b029a2a940f7815313b20d3c19e85b70bb229cc00d82b7015a1d943ca87b511160654158816f0c0218141098a86844705340a989d9029e28c42d18599007e01241f38a9a835f168c1a781ae83df05340a989d90b460d3c2228443154a2a640d7c5d308c104de0cb814d029e) (ReplayFast.packedGroup 6 0x2dda392c6bd05ea1bba391c3bb195620b2370c20d030a0c7431146dd8e0e1b0236dc61b0bde1b0236bc56d02751b4e31a82070c3d04760638489023a039234fc151029e037a347c3690d1e1a7a367c23301811a7e1b485db0896185c31e469d888e0db21c4c4b107120dba34dc1f102fd1a6619087148d1f08d42ed41e38a821baa0eec1e303ba0b7a329c0c90ca5197e3d287e10cbd1a3638386808cf31e8c3ef865f8cbe0582335c6830d0213942b884be8cbf061c5e282468cb331740b04655818a194e14c82508c7f07e482b462f870e0db2315c1f9174d184e06482508aff12142bf45fd86220b6a2fac49d0661176624f83308bab14f42a283b88b03062c2c045d3800620e4594458588de14f46614581851a05dc59d8ad08aff12c4237457d88260dc22acc3890b960d542b5861a8aaf104c1dd8b21076d14ee01c840707a20eda297c8370a4914ae84b85a721724374292c3670a470fa465983ba89ff031c57244dd8a321f8c42083ba89af0e341b740b384b602ca175c28505d5131e13c848f2209124e8b7908e887f186c2e4868087ab0f541aa44018a3e004a1e5c2b507750e8e858848c873700e486a4381a2424494199c4e506d50aa60fc849282930524154433186b62ac201ac4d700690cb60ce8b888297052c5f540a9845a02a2195c00d19810ca61ab8002860f0afc60242e7800a314a172c4330ecd0b361ab8ada8563111415842b38ace1d12021c31700850a7e01d8c5684bf0c8c64e422986ae2f7a10fc2cf0db507be271877883a703242374173862e2d2a0b2c54b0e4d050e2a78380825f113405f41198a8e1bc2054c4450152227c15840ff8a4a162429140fd85e20cec0f240f1894e0d92052c5410ddd0186117821080871afc2b58714802702942d78012806b040c24088c50ef5004e01a80ff06520aec26e871f014a054c0a1814f01e2156408489cf01fa295c1168445008628f400981730a5a14ac1d185fd1499004e0a780ff01e204240a989cf1216004c194404382a6053c07f80f10212273c19480430036046451c404381fe03c4084814f02a6273c07e8a57088a08b4485803506520aec26e8061024a04043bf8747015a010c5374119829e054c4e7801d02321744525406182a6053c4e78445045a018208cc153029e273c2cf85a3002200741ce8a4a81fb054c0a780ff01e204244e78559006a0ca415d84dd0e3e02942ee8591029a050c19e81ef025e28e407e8587109e215c3c1881f1182059451e822503a629342f981190746281435686af02fa278c18587150c2a29020b2c1ef02a6053c4e78329057613742ee834b069e17d41d18859148a05940818011003a06e42eb8a4a83a7054c0a789cf00960f3208cc1ef0bba053c2fb85f3140a1b7c1d140fd81fe03c4084814f025e28e40a989cf006a0ca415d871f014a053421f8439088629345278a4b0bee175c51e80fd044a278c18782b3023104be05280ff021207bc0a9814f139e156401a83290576137438f8591029a050c19e81d3087e10e45268a4f0be60e8c10f86ad0d5e04ba10fc109029e054c4e78143065215640f781d3087e29342f983a30bee281400d82290bba046436f8127117a2d6408041ef829e14b429583a30be629320e9c01b045205ce17285870e9e02aa08cc153029e273c2ee81430b0210fc52685f70be628141d18b2711861b7a078c03501fe0ca415d84dd014a054c0a6814f13b228c429780f114e6006c0b98119087e111454d8aa50bee29f4174804716e905ce0a680f114e6054c4ec803501fe02942c8833d02e610fc22285d515362a9438a85f30d8d05ce194814d02a6276400d814f146214bc15d84dd0e3e17740a18173111a161c2aa8a9d03a62a942d480fc83a716ec55a40f1829a054c4ec80a50b460d3c078869b044a087c53e8a870bee2a6c21f825f023103c607f814d029e28c4297815313b200d419482bb09ba1c7c05285dd028607bc4f1855701e22a6414f82b3023210fc222843915362a9454e85f70be6278453e83a3150e0ba436f830d1919046607f814d029e278c1598557146214bc01a832909ba1c7c05285dd02860d142cc88571182074c08c83a285670d142cc86ad0dde332a14fc14d02a627640a185b70bae0aca078c01d088603c20f7c0ff029a053c518852f006a0ca415d84dd0e3e02940f785a9053d0ace3358aa4853f05340a989d90b3e050c2d1834f053e2a9431f80fd0c02175430a8a9d0e9a161c54388250f0605cc03e840110ce00441ae839b15310a7e1a58143069e11142c38173002216c40dc41ef829a03fc1948035014a17742c8834b069e0cf42be84ff09fa15542a98a9d154216a407e8aa5053e1c5c38a81ef0cfa1b1c2d885f9036a1e041598184853f05340a989d9057613742cf85a30c020b9c158888b111a33ac0b987e9153103f62d1834f0c2618fa01ac0ff014a17742cf834b02a605340a1814f02a200d4084852f13b227fc5538307053e0b34355884d153216dc07e8aa509b61c8455a888b19d6215c157855718e21762183c0ff006a04240a680a514e616bc07f803502a2053408489ff02a6276400d8229154e02942ee859f06961aac07e8307015a00fc0248c5f15350c1e0a6815313b20d2c2cf86ab01fa16dc0a889ff003608a415b87650f2a2d64445862f154a174c1958a9881fb)))) (q (q (ReplayFast.packedGroup 6 0xdc227ec0c51d3d128e511813c801f128c062800f1d3d128e25180c5001e13f2251c17d001e148c251464f85861aaa2f3c315027908ee11d863a8b0f062c8b44529818e3a9227ec0c71ef113d61f98d3d111d128e0628f7688bf123c447400f801e0ae4063800f06ae03448458741050a294a058c3bd1649003e058800f0946148c058800f02fa0faa198cab510d1003e007833106ae169c41b8b29092214143cc83ef20f20f0c1e0843301a21d043c5845f037e43ec08781cf01b90cc62918eb4801f0d5c420849f0162148c1ab8f0919b233542d685b31f823f1c2d380d10662437441b874108f211dc416846306ea0de427e8003037e161c0e8800e89473a1c2d88eba890322f42d68a7887d73f0c2d88f08816302c41f589ff0901125e40f884e89033aec2d78ebe87d70e0c05882b90a463ad428283570b4e1e6483c8c89106e0fac1f783c11652124424088c508bf319c63187ee8573031c75b40cb9eba16bc7b040b18162032c1ab82b8874f296c175c0c71eb10ae684880c715590a0e0638fcc816302c40bec357108102c629185290a460e9c12d80b105d63d5a058c3a702fa1f741ab80b082fb09e4141827d0306061c12d849f211e1f643ef87d720ba129441b909310a632fc22f846315de11e423b84fd039207144338365086a0ae40be43a78a46032c5858cd909e9032e1c180ca8743127c5944383839a07d2175c35705d50ae638e871f0c9d07d60df83a7211d032e0638b5d07060e841ab8889039a35e459b81bf001a1efc3e28de720ba431c820907b11963d6406583e907e60fc472f88591fa1032e6f38ce119ba35e400283a506ce0d8c1de83c1077e128c24b83730b0e1d3c0658125010e020c0fa80ac8197397c05780cb05710e861ab849f09ea425c82a885f0e421c7485c885b20ba179c23183a110cd2d761c1852319b213d4294c0c71f7d13d624f835701a2425c42f83310eee42e482e8cbf08c620b443385550a520ddc1ba89fc8707148c0638a9b1696127c1ab909710be169c19890b920ba118c416886709ea134c1f5906f09020e0c41fc139107d2d2e7e385ab1f812cde1ab8bb2962f031c7464b0b961616a42d59020961740642d7901c821b01cc089810c86a30d448354ab588a231d2547cdc30b6237aa291c0c70a45168678785af1e25148e2d085231bce0d5c55a85b1151e3f3a55ac523156a3c2a526c12514992be67e985b31e152b6e00681cb20c52ad60638ab495b316bc6f54ab58a461684558c3571bce00345374aad9f9e16bc7e94aa58aee04f2550c3e917d12a766f485ab1bdd2a6e7e98a998b563f32291c0c50a4529de00688be93e71c1c36445238a4627cc74f479d83161e745d3452386ae29dc2d8852313e62a3c75d45238b420d5c29185a694ef29dc4f98e86951f0744841412f847a04ba12cc25916b92a26283886094ff08ec2304a79917a16c47ec4a778b420d5c45f800d14ee29e43ef85238a4636da53cd08f1bdd29de2d78bd71bd529ce1ab85a694cf1c1482a4a5b816642744654a59818e29622d0c0c70b41295e2f481768b43168452b8a59818a3de252bc0c70b420d5c06887410382422c0588f59050a3ada52ac1110f161f7a529c1c101623d62528c35701a1293e0fb8a0e949b129c07b4a4b90a2171a523c3f9148b07fc58846a18d4219fa520ca7702c122260058888947b120c2354a398f8a31e2439c3e910e528761ab90ce914322847f285a91fb922862d585af1fb122360f890568b430d5c2d089f31d7a031474f80d10e82070481e8a388b4328742d985b1114216dc22d80050a7628f44f98ebf1c46106c1dd888d167a16842b58d550dea147c1bc88691d82127459987fd06c928f61ab89f3018a3a7c06887410382436c51cc0b11d2d28c61fc835703fe322a50ec357018a27cc74f8e87143a16bc8488ebe943b0d5c5eb8eba9197062c4654a05830a0afc0c04523893e001486e88370a46219a450c357000a28142d688a0940b0d5c0628a051439289e1ab849f144d28760028a1d0b5614ac75f4a21847a230250ec52b1d7128164f98e9f21223a1a4ffc357212114be3ec852f0fbd14ae24f852a93e7127c002852a93d3414c3ec452b86ae14aa450c8a11d71278e0ce8ba8919b1f24433470d83061c340c048cb850a05da157c27901f203d2081c0f301ee0abc08148a7893e229c41648c3893e42b2460c181030a0afc0dc47f78fee0d8a45fc35714dd22f678685a91e1d22a61448b72914f41d423148a1893e14aa2e9c49f06ae174a44fc49f0a0a4322446c005111901be2a1806e911b02bc42b856d012522268328bfc910708cc16f4857800a215a439c1f120d521ae2d785ab10d31c1c59b8c7490cf127c1b34859841e41aa42bc0af20d6024c426c31f0279210624f8a66905b127c1b247ed851e0612297d05d0a5d1fae2c48593097d0f6e1ed83548fd31e3c07047d38ad2454a347c1ed035206040c181ef0d1d02a605485c48f6b00e41ea8355080a0eda3cdc23b048201c23cbc41107a91e561c680328f230b24355478f858e1dfe272912080db053c0a9806c8efb044c087477b839a2e5a3bcc6cd0d691d9e14d820d03090e3e0d480b9071e00c23b2c67d0d921b0417a8a888e930c4416f43d587a20f52171c41105c51d1e0c28c2f03011d160d481828e770e1c01747278d16) (q (ReplayFast.packedGroup 6 0x1f7c459908f0ef2308c2d88c2c809b32ec1a28a17067a0b5c00984f319e233f4026877919d207d4869c5b1190d07d60e581f485b3031c16c4a17a0de285c02fc153029e017c6144c1f89e631940a9814d0f16315c60f803b012129f6632801309e61f143c58c57196a307a50bc345067a0b5c50b8cba809b22cc45a878b0e82043c0df8053009a25ec8674a17807e0d141a785af03d631940a6815119d2074459f8a7d01d2285a868c8170749418e0069062a19331045b08c6496cf054c0a88b66a1830d5c66750bd87ee228a85dc2791a4942ce82287aaa15f1d0486d4d259a4a436a641c0391905287e1ab8a1ea157057403a42d98b220b62854c35919ad428e0fb90e4885307fc214509b98f234968218d24a0db13cc4fc905282bb057484d800520d942761448b3ea0ff16442cc907ea13705741a2834f0b6246540f5507f8a3a414a44bc89703791e760fb879ca0cb0fcc1b1415da0ca0d3c1a281e50386054c0a88c87190600140df87bd212641fc005869f1822095c0ae802ca0ff41fc0b1506f8b221664290906ea12b0fe41b3507f84ae1a7a83ac1f702e941c64fc82d4a0df004c1a2833d05b541b60b5869ea0cb0d141a785fb03cd414e1a2833d05aa004a826c31705b534462b784c0983313a460c431581920c54688503b84da184a81cc4f3026140d62b581d6a067075c68f84df0ade1312810c29920311bb637686f30a1e151c68f46a98d521dac80ec4e908dd20f641e847ca033060c1188184a017068410281809fff081c0c08ff7847e187a799c61d083a1c4a23fc71708fe15c40eb4edb89ca13ac2374ea5870e00c2746c4e30f21351627090329a8708f40614d4189be151c1aa4d3f85f61bba69dc24d225131ce69d8c731fed34ee28285092015041e083863c9a73003c0034a5d8cfa0a92381ca5d0e0534de119862091070c644414d0f86220a92468c1810549019e03388d088b311646874d35890e11c23bfc2c10efd34ce16091208e930af43a44d2f86b6433a642c8932082417424e8287190a4612696c29104c609425d7cbaf037934ae06f80e30a920482694c53d0ad60d52600c2851801348e69185050a0e3f2a691cfd70a123efa24ac4950a12141c79347cd8f9a3a42661ccc30859348614a817e9a3f03242384d098baa342268ec44b0c2e4522130c2610522184a2fbc5f72301346e14c86869a3321dc4f74d178986130468ac4e106d9344618d8254954b0244552809491a3153409047d58faa2342687c241017d343618c823505bd342e27686a2981710746054d0989be1c8a683c53d09be159c1aa4d0586b24242544c35b1511340e1ac80d097372e6c5724b5d80722d72680c359000500d629a8034906b0d6c41a43cb80760f2a196c3490659169606385a484431c74110433389de0cca66dc0f519b6091a44fc3f3113d33e6057803710f21084049906b0ae62132679c0390aad33be2508ceb851227a25c9cb930d851d0e11f864087b70f6c3a14ce785e20b52371c6e30d81128e01d820f0836128c04c4cd399a603ca671c3e90765336e12b80f901c5334e07c80e0999716ac2d4868e8d2341943484cc7a242164c0904cc183962cfa65fc11304ae0392638c1ed071a06a46384cb7882a0dc2291c03b0a4532ce1438d2493d327a45fb4b6596ca19ca658c1f902ea16f4307429b8536082c0c24c9d8ae21a62649c23f0c791e4e10786ba81bb1e4c06e4c8d893e140c1f890c898fb141c2828ffe98ef12741f890ca98e7141c7ff46b18dee1ac2638c18116a200c2637c23d018131ae2b8870e98cf1bdc3e34ab3956627ba631c7430c62301262fc12504022a1262ec28713fd1676092859c98b320dc5aa4c57824a044262ac2cb2241314e0ff81c0895f06240734401a1da12ba16cc33d0b320d1416c840098a31c5c3604c4d8ae21c52617c125185e1cda625c1cd167d2d860928b610e6d216642c867e989310845d48743180a175c1b6463f90be410431f4c2f8ee603da60ed0971132088a1e5c29f082a0f2c5e14c178a1241fa606c42103d9302620a81ec804330f40104c07862e1c5a602c421041e187a5fcc2c90ed52fce09287d097d70a148244be9a1a240f2579c3210c322bca5f1d0d121b52f7e0638eda9793123c07b4bc58d1e16d25e0c1ff170121a659e88690ae213025d7d0e90bd52a8e2848aa287b716b42d88c03041e45721ecc3d907b52e8e0e681bc8163070c0584b95839a2e525d0c41f081a0d525cfc4bd083e0dc25cdc371195e10446634b978ae6024a5c9c5410a392c1683f8b050221295652a824a8dab1b540e04b8b8f5234925c4c3f70f3120e62828839102e2f025c1c4bd16ef10741b846e78e0e1b6c360841d08161b9c1aa4a39a19e28e25bac65d0d852dce17f86c296e300142914adf88b606423dacb5d0a2e14443da4a2183fe46723e8cadf05551a3e34784d68f271f443c9474390f210841078aff17522dc4510874296e321e4210820f15fe2ea43a1802906d92d863c4811096bf0e345dd4b5d87761e5c1dc4b0b896a0e2c1b74aef8632084255ac68b09422dda3c3c7872175299e53380868a470a7c2914a7987d22e02529c00510f2083c57f84210e7a0262511c285215127fe0fb90a2917b34241fd4721800a1c8242cc683063a2bca420c3ab16411c862ea8cc28a472f0c20a836d0796) (ReplayFast.packedGroup 6 0x59a116c1cb001a4672055c22d0155016e02d802c8e6b415c399c12522111cc62b6857303ad1cae0bc8723a1c203da0cac627032a217a390c1a1034a0572373c46f0fa611ca34fc735037d17ee1c680308b47140c3cc459f9a461e622ccc17521860d9a2cbc44908aa31d2010c25504a2327c177815c8027004c01045918026220a2c7c0131a8116160098d0c8ab3004c684455780261c8a28dc0131a5113760098d06897f004c3a444ad8026330a1ecc01307b10f5600988408793004c5d0435580261c821a7c0130dcd0d2e00987b4868b004c5cd433d80262d72193c01309b90b9e00983d485bf004c3cb42d98026156216ac01319e50ad6009855683bb004c0ee429f80262c8214ec013179d093e00982b48473004c50c42278026165a109c0130b1d06d6009851a82cf004c1aa415d80260b7a0a9c01306e215a4657858482a309e40a7c48f15a105362818bb4826f00ec19340ad80d208e2036cae50a3200141dd4045893e0fc43fc404187e21eca01ac01d0105004e022834b02a6168c2cc834f02a200d427980130082000405683df02ba01b4002905313f21a7c643824d05b200b45b381b50ffe0612056c041006a13cc0098345067a02b46148c3305a902b6022803907ae059c51f404f83ee2c42020c041015a0fa402285a30b321ccc82c804f07be335c1ee813718820fdc67685f1158e187a027c041015a0fa401a84f300260d1419e82d50776001401c8c2913f227946438c350396013a056c3e9006a13cc0228c6502a605340a785a30b3242a4860829f188204941dd890511ae00e461483e7008e17ec48a4041806a13cc009804518ca05341a285a30b320cf402083df015a0d6c8608cdf053e310416a81250192248c1d68006815b02b40b3d06d006902b62cc85a3008a01041ef8003100200d4279801318ca0d1419e80ad053e333c3fc8867091e337c0eb82d4815b310464380410e661c143959093185200d4279801318ca0d1419e81510e6e0494041804702c6095c3988d2a809f30a41a28151018e30b469540418082335c027804507ae33a401c8c65029a168c1a790c1053e31040928923082633b431e892b0c4e33942d68a3e809f010466b873320b246340b34041808a0ef468090d0806b0104614804f188200dc01a80ac809f01141de8c65024a00d45828cd6806b00d466f80c7008227ec6144041806a337c0228c650696054c0a6814f0b46166419e803f07be013c0068c330012321c65d8c11018e32d45008c41194a0a740928285145e01044eb404f8b32168c022803f07be31940278ccf053e310409290c9006a337c0a68345067a24a428c82db1239013e109803519be16642d18045007e0f7c1ab90cf0f8a089c064851915ca123c864803b009e0eea109c5990b46011401f83df06ae433c3e2822704264322113c04502a605341a2833d05aa004c86483ab0792070201ac5990b46011401a803f07be089c14f8ccf049e2edc632424f8b32168c022803f07be0a7c2cf815302a200340048c87182216b425642278b32168c0228035007e0f9c113800d21a5089e1ad90c8815b05740364035806a116c05680c520fd02b622d859f029e16640a8869f01c2095c23a848d044e09bc65d4035985200e40038c29097e3044173804507ae31940a9814d029e0d142cc8151005e00b4452824f1416277451b8ac3088a08b4056876321f609d456286f30c8600d40628cba806b29543c3827d0069093e1278c41024a319225fc24f05ce0d6c6208c6502a605348648125002e2772127c2e70026116c632859f0b2205340a8829f199e12fc24f8a25158203a45bc90ad1976093c83042e7809a1e0462082e720c11e0601c806d038601141eb8c6502a605341a2833d147e1e04608801713f20b5409289d88f03054c0a88a01005a32940c3805f83ee41dc63c404d86b629ba022c9cd00be272c1a2834f067a00fc02284f3002641c40f2404598ca01344e68781188204940a6804506b624a428c8cde808b31943c08c41024a0d2c0a6833d13b632ec4fa800d0012321c6088a01194a0a741428045152927d63c090c893b71e0461990c88f032734026878118c9272e02689cd18ca272c0928c410f0300ec14f8a2d0f021f8c66783e909e627d466f49cd93b6054c0a7815d00ea30a461990a9219e1f140df81cb1399272e0a9814f00ea272c61449db82ba308a39bcc650e6e1e244ed4c2398b630a40a9814f068a0cf461182d50fc9316e0a9814f215530d62cf83450b320544246826f1a5527560c3832a9397272c4ea49db824a042a4e5c153029a053c4e58a35008e276a4e5c153029a053c029804b139530b612b9062976f127c41a4a8180762eda516c03b18b501360a9814f009a30a403a8c8302b90136026906e93ab054c0a6814f150228b402489d4809b0134632814d068a0cf41098c41185a0b6c092891c985b01346168c33801a2732616c73320b206fc611c1cb03a2321c2d88ce88427319414f8ccf007616440a9814d069e0cf4049809107d2106c0f88715042607043df905d059a0d9c67b848f1a35307e0e58f39065529f61f481f10d09285e0ff8886939b27e464342d98016304216bc1250dee24c2027c3e90ff101160a9814f009e01144e6404d99760b6450b8345067a0b5c837804d190630cc61a801309e629f40e081f1183e))) (q (ReplayFast.packedGroup 6 0x16ac2d48b8309263f3c7e983e31af2002c5ca43e38b563f4c64a87d721261f6425285a91f9e003c7d884d7091e03d407c8795030e0f8a249cb830506124c86885ab0b52001486981ed0d1e0fa46258f5d17d622ec7f182b51f85434e6c083831af943462d4800f172543262828fae9727312c7da44939706002c1ad8c4b092622825c1c2830b5a3c2c5c18af595ea3c225c1c5ad06b6003c4558f0694f309e42ce46d597061c1c5c989f285070a0c0078fb306b61b544558fc08dab1b547ed800f1f662dc473081ff1d72003c7d98b711cc2049453c90ba8dab003c7d98005056a3f0475c850510721e343a08c570222398409184210da9430e7bf8e4d17e73dec5f98f7ca1833f347e88e5f17e63f3a58bcebb1d72322c75e4af5801e001478382b516e242ec7888e3507d207fc57a8f111c6a07fc58b8b111c6942ee1b6800506e20eec12783b6972f00141b88b9710994076855901d1c8942ae0fb81ff1ebd1fa63f480e4a15314340b35087994a0952746c4e70a35284e2b78a129b5f36bc0e58e3a8e070d7c266837c828f051c29a874c85631c0c15841b3846205ec0d94c8381ea43840bc46578cae3a320cbc541032d1f5618687d491bb01dc46e4ab586b62ad2276c357190510b6276842c976b0afc5da47498e9235a24e6c55b139941fe1ab909694e308dc5384a878ab62a1a5d0c339174141de0628b789a770c4469d4d2d818a34b26a2c4491a8908e615f8238a0e710841b64cbb818a32ea35ec2f50d7924a627389288e4b150439242218c0a088216cc38505b141c61ac908698df115c0148c6ea0df03443a084fa98a31b246284db185123d8a694cd29039607346d8506d8ade15c431150638ade15c430d50538896188a810c70715f540760fc8e649ee3138422b81669e730a1c1448e9a8297134c0a54e7f9cfa38fc7248e7f1c5616047404f1f896a059a776c6770e2d371e0e68dc69763156c5d84e3d83ee07fc7b84df9842611ca5d8c4cd06be10d4200c4010e99110e221844508722ec2603c571180d371629f856702cd29261ad8a489af733b46bd818b1ac1333e2b48511080a059a214c35707f210a25f8c4bb06d52e4612d81d5211e00345c84817902e1d045f846538ca60a646674d3d87e234f48424da58e0e41326a0c567098a164c2904ca98a0a32a23f4c7e908dd0996132826b02b91cd610087349a6f14641d948eb92be23ac22989f49a5336940e88e3c9a3737f46ea8df9070637123c3c4bb08221e1c1b745f788a217da68cc03b0569344662981ff1a321efa686c359078641ca684c0db005d341e0ae829d035605b2680c2e7076d33f601b80af154904ae1188319025533de41d8a6da08642da426c093109a0252155c1ff09f645cc155431f863e29b2679c53119e50c263368308817f0f5c05f4a8786be10d41fd430f861e0c345434cf388760f1a678c20d0c4533b66ae8f0d031a3ba2674c3571e0d1f263e480f0893710ec29889d686130c2424d46bd8d7a2d8a672cccf04a12a4640485af1522441266fc0c1011a08f40c04cdb8402322a26ec3b309ba0dc266bc613199f3294834477f8efe037a548c5a903de40745484cc38d061a0418b8c4c994b0bbc64f9019194932ee1348c30864f00ec1934c0f8946106c3704225981e19420a0c225028130563668c14994b30f40ae4c878a3204c2641c5a707f243e2632c409076d1cde1b78d1106d9107620e873698b715140b3408d889a0232620c549091930d625280f295df31d4311823515dd30ce85d8250985b0494614cad101ee308e3bb889c9413046c3ad46558002328a24cc655173609b412982510eb60c4417984990b622ed40b6818103b61d42335c1251411087e10f866a8cab09b432a4c15824a2aa238cc0010e31304610687f5063a06125e7c28d0e552ed6152819902b92e8619d8295036d2e6e1478eec94eb166c53a456d8ada44f24e9c03b13a52de669686550532408412a888303092dde25d8152869700e41a544bf85de12fa5bac74d16cf43b42554b5d89da1a9a590c7732112336a582c039064d2c065f08d7c958b0cdc1a18210958711c4237850d0966059a046c08d0d9d2b061269164817708f405d4a958a9a03823e9c23d017d024604887d3013127c630f89dd0c3507f61f889f103f928fe78d825b200d0be617c80e0946f1564238415382a611ca517c51908e128b61268b74944b075c2ac8d1e94330d641e18c149397188c1b886f522ed0c8e19189ca941708fc15f815c832f029469f830101c905060a08047032d2806383861c8fab43fc3ea82028d930b4c364831d04a910b62cd84e306de10b24fcc3370686085a4a8c751045e0cdc10b48dd80fe01ec4a888dd13eb08cc05f49e58ad210aa4eec3210e25276e19d871284730c4411c49d9847e175c58049d789a627f2120c2411a6d27361af83fc859f10541da4193859e13c4890414b8296201c0c949cb8af204f20b9c1730d7e0a6416e49298a8a113c0b340ad88a602b2482c677198902ae22280aa915322a478f81d11b8922a60e681cb1bf1229625c847291070bbc189815c90b7140c83c48418c4e438c2f5885b10d9004e18c80128fff45641c48167096e2dda342c3f103f21a123e9c44d1a851ed64548bf68f2f1adc8a281c08f0f13b422481668f0335a43b1cf7b0e930de47ba47378816) (q (ReplayFast.packedGroup 6 0x3f447d88f59056a3efc1ac90b514b1021e57a8277021a0e9c00a82eb11560ae40438fd1024a30e47e2840508220d5409d814119de3fb20a0c01505d622ac092835b048a2c4438681f1030a09e459f8a55049613cc28384f70fb21f7c7f790c7094a1e2c8678765010603dc085836f002e050422e89d9088a2afa043c10d04ee104c043907d1f7d021e13b810d08260ae41d3834f08260bac4558087049609e40c281f11621021e17588ab024a1f643ef90c70f16021c62b81f109e6348c0c286d50dba0bd4197434f85d622ac61c8fc9024a33ba15cc277021a005415c8c391d7a104c75a42778b9e09dc0f883a705d62c44455427795ea003c7d88eb3030a09e450280151f6e0e9c2db8277069e3c1c6d885b30b623ee43fa86f50e0e3ef412586cd0fb643c4359434f85d622ac0c28279001e00547db8005024a22ec6258a551f5e3ed4279850707723ef42f88a0084ef09147598fb10b6e0a847dd84c3066e304425085dd0b6216bc6d88fb90d4a09dc12d868b16d10436007834f03e21eec7d8800f002a3edc31186e1030a09e450282eb11563acc349810d053204942e846938dea003c00a8fb704f2001412282a10e0e3ef412587db21e21adc27985030d251eee1a781f1030a00541b890bb0fa21eec7e847d18c4641b433e8d16874f0fa41a781f105d622ac03f83a715e9174600a800f0ba23edc7dd862309421bd407b8c230ce90e9e0c28279140a00540078245074e3ec47db86e10c460a843838fbd0a0e29521d3c3a7030a09e41b8848f01ee129485043a7848a061413c8a05002a173c1b890bb091e3ad475e8eb715d21b843118ec30e0e0a821a7c015001e0e9c1a78fb721761eee7e2800f002a3edc61c8af4869f16dc1d387d10f760d3a349c3bb1f5d0d3e37082eb1156003c002834f091e12841b88fbb0d260eec434c4f3224d1a4e17588ab001e3ebc3498fbd0a06031456b80ff05ba2842349d1050ede09e43ee810c869f003c002846309e60eec69190c906da0dc427086931a2e165c1a788688fa3003c3e88a671d651f4632f83a68d2716342b885670db621a232fc00f16e10e9e00a800f000a3f447d882b520963efa00ac2eb115600541d3865f0fa2043429480c90d262a6a3e8c65f074e005417588ab0572031c1f1869383fe2ab40928fe50fa1197e00a800f1a190e9e06383a7002a180417588ab001e3ec478581ff0b6216b415c8fe521810e9e00a8bbb074e0f8c52c43a7802a296432f8bbb002a0e9a32fc6431776005452c80c5018e096c32a82eb1156049400a800f1f6207fc0aa86010cbe340c7df90bb08220fa409d86931232245c61e89f904ed3f961f483f721763efa5ddc01505712c5e7438ebf07063aea55acb171e11005600a835b19462bd2533d0bb1d69005657a8ab506b6180417588ab002a3a5c0928a531eae42ec1f48a6705d642ac4554015956a0d6c17588ab04022eec82a90e501a21c1440881870f62288c53790bd1d6a42ec1f48c8b010a0a0c04d80150bf635525ddc2eb115608041ad90e501a21ec45118ebb0b5216c4141818b1d0d2ad6062810d06b6003c5dd8eb294a714145c4468f8b561a3a3cacf110b623f8a175c0c50f2a294c83e8ab505d62ad4529800f17f63d521ecc3d90bfd16862d085b30b623f9255ad09f156a294c1ac90b593ee0ae284fcab514b136c678385b11f692ad6529800f156a2dc65fd8eb2956b294c1ac80c513ee1e52529caf5156a2dc40638fbf06b6294c6518f5694a72ad45b88a531f8a2fac75a4b178b663f1a529cab516e22bd45298f5708422c5c7e48c991d6a3efc14290b4962f4264143909f0fb207c444989ca956b003c7d78b171e0e2bd40078ab51a1b031c7d84ab5801e3acc1ad85b31f7216b47d985b11f6a2ad47dd8bbb1f6e106c540833115123ef25ddcbeb17752c5e57a8b1706b6003c75983e31d662f5c7da85af1f72296c5ddcca31ea92e560058d54962f031c00782b91f620f8c5b88fbf06b2328c7ac87a9119522ae062810d115639740078e5b000a0ad473280c71c46397c5f5835b19463912455cb1711552e0e0068daa962f340c3a08359194640f472248ab9cca003c72d8005056a39741ac88ab1946422c722828505712bd6062810c91430734155461987ee0aaa086c61902aa043427e46198c323bca3cac79514b121fe0e88d0c8c3329641ad800f1eea1e54726861910fe2fec75a487f8b5a16c400290bb056a0fa475e81ff162d1e560078f7516e22fec7bb410d9de629640868f7706b2003c4558f74821b003c7ba800521760ad45b883e91efe39340ff8125010e1d7c86387890f7e2e8c27d8f7d0386072c6e981af07ae13cc0864619801e3dd400285b10b5a18647bb90bb056a2dc41f48f7f1c9a07fc8614619801e3dd41ac88ab14b117460078f7501923ec22e7c00f1d650f8e06383e289270a146d843e38b9e0a0c2d683e304f20a14774800f1e0e060c2e8849317762bd22e7c3e3050a09e414185cf0e8a16ac7b085a907063d722e7c49306b60f8c1428279050616a42e788a11afa3d7412d800b0306061c8a681608b9f0f8c1428279050616ac1c18d81019a3d82249c3e305120a1413c82830b5616a42d6800f1f623f4c7858f591faa096c3478183030a35e42e785d103e2002c340836d0cbe1bd430c83e910fe18447e843e38506) (ReplayFast.packedGroup 6 0x2ab25f6cbed082642c41a5857d06da1b8c69b83b309ba145c2cb8d168d23002c3484f3383a207346e146e386da42c4227829f1252151425b857107ce1b8c2464c41882616a48ac84dd0a8a0f9a5f6c41301c60394199834b024228342a683b296bb06640cd815c83df07bc1618b5d06dd2f2e58f914716f51f5630487d487b3166c2c683d895cf158c1fd4ad982360392547c231206d056e0ad908c8e5704940fb872a913b22748344a2d85a641a48a8831d113b28b48cf47c9893a223a39bc35b06b23efa396c01515cd1c462ea84e702cd179e39885e68d970054617913b16c11a762458ad88ba32a942e842b3976a05b2157c2af0302061c04485dd04ba02246e181cd0d3e1a740df42af83e20abc159469d8002413a159c021052a00541598253011217745a4817b03e2097414c869d20162ea436a87111b8637c46f68df3039a1bdc4a7905a8d3b02242ee825d1b86022401082b30bba00541298b49052a07346db8dab15ae049448a8bb2832b1bdc0ca449989d2074a159c02102f602242ee825d051e09bc134859100620dcc5e28021053236dc6f887c91bc5097600a91a704da31145a4825282a3005424c408981122a3a0a7d14102cd02260448c41192a053c6e9907702a2379c1ad82b31a5a0972159c35b20ee37240c5827901cd09766e485af0e5905460dd8bbb0113053c6e9825d192a05440c5818f030e0acc6a58015000e37c46e4868b004236dc13c84a10ce6226c3ba808882a30acc0a88c95037609746f8868b002a36dc25085811b92008413c8ad11136224441b885117da171c23a837306de1cdc2c9865189ca0be2159c1511bcd055e22a836c82a332547998df1091e055c0c3818f031606ec64a825d1b6e37246a5815111361dd400a8089000d055e64a8f3302ae37c400a8471091e0acc286865104f2008436542b39be20acc34e86cb9b920a346db469d85663ccc64a8df1091e0974568889d0f6205dc6e442b383763ccc25b84b102ce32546f8848f004209e415984050ca309745bd83591bc90ace0dd8021051e3ccc25b84b102ce055c00a836d070e449417c41579be206ec34e8f33056611d425b84b1091e310464a801504ba1a2c6db85811b9200840a888951122416442888530ca2193412b81570d96094c2e38c2122820dcc312816706da11342238031047217fa1efc44707bd1a76799848f0d3a37c412e8c950b0236da34ecdf11e6606ec1598475096e12c412e8c95188206ec3458dc902a22244849885110a619343658d4b031e2f2c8a08c210b8e070c0b3862506e61a742ff4f338376352600a8152988332542db815504ba190c2da49cb8316428a446c88d139529463748c3e8377325452881bb1882352414c8df09a93008462041bb9bc6340c528835704ba379c620849d0375343613c80209a07340c528825d188236dc6f585a91bc637a46f88357094e06ee010827916f5055e0c3818103e2055c0dd4d0394a2194c620c14f1ba529466e48de3192a310485387b114a133be5c786c09883310464acdeb0b5237a2620cdc904f236dc146825d0c86053c00a8dd31bc637c4128835704c61cb600a825104aa0bbc2db8afb031643946d281f91bd919e600a8c408cb30e7c01e42af8002416a0a7c14f151e097415787e1211d053e6f585a91bd20054547825d0cb232543ec87e1112629446f1867906b6379c5dd8153029e37c233cc25d151e19648b78c948cb32a3c12e8deb0b5237a432c8dc914b636da32cc27904ba2a3c33c8de306ae1cb412d86588cf32a3c12e825b0cf2433c1ad8de7177637c41448db696430a1459042af80020342044c18103060abc0444cab8e821f84123825721de3112620c0e301be2f6c6204bbb802a2dda56cc01508e216bc2d582530d7a19ea520c18b051a2902349c2650da9097656c8dee811300cc016808904660972168c0c9066e0d0c1688692971f032437682fb18612e2e4f986dd05a21bb25bac49d14e620dc6154b698e522da25b8c15d1ffe081c0c08a0b1e652da65a28370944708043998a2296a7005413680e316a6094a319ca910e0e31d425986db0c66084a58bc01513f51a460e58690961f00540034af5802a32d233dc0c908de184c33182c30cf61aa2574d08704a1054600a802102a2054a267c3bb099d160e1658025224101a60348582957f156c1af84cd16e92a9615f82c50c2506ce15f81b2836b0c4c6738239036a094205ec45301790f8e19d83e294cf0f5c5404a118e420602455c01505820b1c1284881891616d2338c68b0ce1008680c8015004230f412846578e0e441432b86808f7707fc629859d0f7d1b861fc82cc8dab30c4128828f02b91a961f882cc8d270954363825305f60af40ae465f99560ee41e981668ba306c40ae45cf8c9219ca2bbc4a1185913f60df89df0d6513de20b816687c708f455243a7961e2e8a1aac3e905550d3e005800d1a910cbe438813b0aee0dc2175c2cb171d0ae60c28a0511820cec150428387ee432a13bc881174a0db20a0c1cd054d00560638014821b43b42544015802a043414185ab0b5216b458b84fc821b0f8c57a4015802a2bd2043c1250e4500560a08087001e3d5400280151ebe0ad47ab8bfb02190506086814106b60a141758b8b115505060a08015001e00147598ebd056a3ad20a0c65f021b021c00a800f000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3547e2811598d61bdc02ac5b70d161a8c4e3402d8b5e09341ac87371d6a12ec7e4873d06d20dcc25b80d50bba123c7e387571aee07b41c38fc11a16059c3458c2915a2149c4d481291136224407c875910a2171c2e08187056e10dc115878f005a0d646f2809b00aa01dc03f89f512c501562b1835919aa33641ab800107fa209c405881b024e0f1c19a811500a91e3e1ac802d015e1dfe0928e5c8eaf0d6412687371d6a12ec7e4873d091e1d5c00dc3591f8e0dcc7e4838508ae3f04685868b15a204a447788910036292a3abc01101aa44d239ec73706b209e414682891eae335c7bb46b191e61bdc7e246518ca2011c02489448ca3243c02589068b8b12ec603424d849a15f61ab835b1f610b562b3856f076509361ab8229049a0f3c20982d51cb514ce4bd88df0092242a209c03b18c90b561ab8eb300ee08a41ab824d079e16342ca80d5024a21c4262891d05de0b5469b84f305ba315c32987891eaa1f0c86d42ef86ae0fa42038b8103fe3eda126c22901aa0d5c37181af05de0f4c2f98557097215c42b9800500763acc72d812512620cc41ab848f1f7604946758f75123a45e42458fb9049a09e43348251125a098c662424d824a24741ab848f19d63dd448d872b01ee30a41268f55223a3ecc3bf81f115c50cc668f8a2f062b0b7448e42ef8452035437183b30ade053a094c0f5184619ca06ac12906b6035425883591f7e12d47ea84e305de148c43842ef86b616bc7e9892d0d16051e2d48fcc82530d6c06a84b106b23efc75b8129082a049472f41299a2a035627284df09c61384264858b0b260d6c1ab848f04523ec42598eb31f76035416a84f30a32104c03b803b076e14cc30085a91f660c542be81290662264a094c35702520ef41148acb1bc633441ac800105de1a2c48089b1135203a420184350ce620a4412889b100e051c3ac837d003a0152177c35705dd15f61ab833112590c561ab8eb306b63ec4091873d027a2bfc18a8f551eea0a3452a453386ae3ef41ad8fb109663eec7598cd1199a139426f84e10992162c2478fb718d61bdc4d689b3132e240c21a853312621cf409e8977062a0a247ba453386b20d5c2b180e907fa088c41288950e9a43c429986b08827162c20940d586ae0d6c7d884b31f763acc11484df09c6138426485dd06b215f42e286510b52106c7d986d71cb604944928921125a247c2988cf30d16035440e465186ae08a41ad8fb109be1b647de84b31f76138426483591f6e31ac37b89a11366265c6798531107a20722e2c58b045215f41dc803b082515f61d584df06ae0d6c88a8fb088270d5c1ad8fb11d6612cc7dd84e31cb604ec09285a9125a3ecc198c68b05df16bc7dc42d5835e0eec1d980050be6137c32842b5978614fc4e9428b97c2022208fcd7b19da0cc40c78f5a80af0b54209828b07660db42be84e10e720a7c209811f051615f424785c507660db422783bd08b60d6c15a8d1907ce16242a585451a2e1d5c2eb8d17065e3fcc6f98e6b1fd204940e880571b0a07b459e87290cee0bbc16e8aa71552191454f4757891e0d6c2d985ab167a1bd433b866304ae1d0c6f98adb1e2d1d0e283887a8b8b175c761428b89e60a7c08f84131a3215f4247828b01f217142318e6b1d8620c40928c3485170a7c22d811f056a159c28f854305151a0674b8d55031a3ae2108c0e5042203822ebc5070b8b30ac43d88330dea416456386228b0b2cf44ed86408a9b175c3a142ef858e0db42708d170a9a1ca4177861a8a9b09541288da50f221a02177c2910b0a1f42163c25505de094210cc2190eae0b1a14fc29f0a9a104c2e2836d0b1a047c20984550c3e186c1b884bb13b917162e282b508e11b8e28990a88b8b104c289850d02ce12c41b8429f9d6e15f414f85c50dc61ce62f985f120c51b8e2098d148b8b0a7c2e2811f082634641d984f31cbe3f5c09281110f121e2c362c7c311661e5a2e2c11f08260db42be84e1097612dc2f983b30a1a17140b345f387a60f3c0b3454d88260db42be84b708ca24a41d9429f853e047c209854d076e0ecc01c85130a1a0db42be84e1097613742e2c45513e115362a6857c8b2f171459e454d88260db425b82b5049e24a4238429f856a104c68c8fcf0b2e0a7c1dd803906da15f4227848f1cbe0f9c6f381250a9a15140e881bf0f7e129466945c593ba1c4c30f833b232d0a7e209829f0b2f3f3c2098d19076e0ecc01c84f31cbe379c09281d102221ce40df411f856a047a28bc28d0a2e415a29ec28d0e7e145e59d867489bb059c1f3856707650e06449885516990ad600282b4823f104c08f836d0766144428b857d09c2059c69b859709810cce199800d00123572199cdc30016352a08fc9fb023d0cc60c48cec860339340fb8f44858f06342e24211858e0e0208fc211023e104c2be86e30f1e2a5417c4211823e104c0f682d506da15f414f84e1089e1b8c517821102ce0f4c19884c084231624605906d0ae20be41f386350be61b141638882823f104c5f683410422038c072833305e60c0408f84dd06da0a7c22786c50e16059a26ec41306660ecc28b836d02ce0e1c890421198620d041a1833708263464858834b06da15f4620848f0dc634dc1d984dd09e614f422a8387091a187c32185b3042206e40c1827918963de4779834f1069312e8568f0b1896) (ReplayFast.packedGroup 6 0x151c1d986d907d23f3c7e88e5f1bce07440ff84fb05561efc7e690c70b5a02140f4865081ab035415b857c81ab035402a802d22c615f41ac83570a323eba074c77d01c903561ad83571f6200541ac83571f5e035437a8055005a123c28c8a2f160a0c9c26f8b6b06ae03a40b181550b5a36c47dc8fbb1bc63ecc0e88b33175622520b1c35703d222a44a481098212250c8bc890681d30d5c07481e911522452074c3570b5a3ee47dd8fb30d46197a06ac05506b60d5c33b87070452005406a80e902aa16b46d88fb11f723edc7d98b05064e189c75983231bc6396c0fa81250c8e24b2074c67d0452005406a825704a20154016835701d22c14193832303d222a468d891502c63ed47dc8b9119d1058e75081251c9d03a61ad8357147e3e2206ac229002a1c1c37a835b06ae03540aa85ad1b623ec47db8fb3160a0c9c3138de31cb607440ff84fb22e6183206ac229002a1c1c016835b06ae000406a9003200a3c6c0e681630f42416427d8cb51cd9035611480150cfa00b41ab8a2f160a0c8c0f488a9128224fc48a80db11ee03a4759405581aa08a42d580d50c860d645a5805501aa08ac25d85710dea0d6424782d50e2e3f2475a823b07b61cf472e867511361dd409280f685ab015406a822b09761bd4247831d0642061411d427783f2145a11dc64306b22ad47e48eb51eae062c29e422b8e6e035664380d483ab0a7c2e240d58b560154321802d06b60d5c5568a9b1f620a7c2918fd1179a2dac31380d50696166c272863911fe3adc4b880e9125503561ad864315362ab41ab8fb1053e3f4431385231cbe01545b58af90b5600b46f381d51d6e0494495823b1229015602a8c8706b2190c55a85ab1696005402a822909763f2475a80d5005a123c39e822b049b418472e422b824a03dc3b8877320b21eb48538f571f8607345d184fb03e21fd47e240d586b2035402a822909763f2475a8643091e16ac7e0813108ca08ac3618ab5049a19ec3318f770d120a245b28bf6849b0d647e48eb50002095c69d8ca514823d5a115c055026211a423286e5141a197407241f583a243ac0df40d5990e01561ad835700aa1cdc02b8fb080ab15f439b8055096a138c270859b005a0d6c2d586391f9e3f447ea8fcd0c4e270c4c889bf0cd216fc4b8893706da0afc1ad85ab1f9a00b47e78627082a397c2d98a8f03fe258205ec84d01860fd419d91a2813f0a3439540558c8600b41ad873706963f3c7e88de70b563f3431385b304ee2be40ea81e9129500b601685af00a900b605e824d005a015c06a85710be6027c25d8d370a321b6460384050b1e1b1a04fc0d5049a00b42b885f317862dac05e8057179a0d6c7e88e5f03fe027c3848eb7227e04560928916813f0354126802d0ae217cc1ad80571fa22f0c72f81ff0e2e301c190895280ab0354126802d00ae0d6c02a85f3079e37142088573096e274c7e88e5f1d6e049449889230c0617c44954055849a00b45e182d5027600b41268bc301aa02f41a5805706b6045436c80551fa2379c72f83ed013e07fc04290c70f7e314a08ac02d05aa02f412681151a6e1464202858f0d81045606a824d005a02f408a82d50981051e0848908822b12ec246851116310156016824d1786035405e834b00ae0d6c36c8fd11bce3f4c72f81ff00aa16c475b8f0b024a07d448b8f7920ee085202ac35b0db2015c7e88bc31cbe07fc7e985dd1faa051c356805706b20d6c2db868b00aa1a8c4ce892d136215944b1853117720f1c4df88190c0621244d4850b199e26ea05ec0d5049a00b402b85dd017a045425b84bb0be631ac5e1887104560ecc27984650dc610c42d785b70d4617042db86a305ae1d5c75e81251cc91d5e26a8e691d8213660ff912689ab1bdc02a81331d7d0b5e1ac8357124224c44968923124a1c6c2b084d50a620f1c40c881b104a1fbc1fd86f719e908ae06a824d005a045425b822b000a17cc5e1887100ae12ec63580bd0b6e17741f4840506d20ec40b385271a6a1a8c2e082d71fda3af473284d91fd5197e345892c8b833fd47f98ec31cd61366345812512590b5e16b86f71cd2291476042d786b226844988997137a271c21d81450a021c7c26c8496845717cc32f82d7076d045611585af022908ae1ad824d005a015c7e880d5045617cc5e18eb71cbe07fc0929127170213cc671411586b63f4c7eb824d005a015c7e880bd01aa199408a43359fc2344473042d7880a1b8a05ec0bd049a0d6c16b84bb028d0b5e2d48fde845709341ad84bd096e3f5205ec0bd0b523ae2094cf850dee3dfa05ec129017904ce7f58ff305ae399a05ec24d005a015c3328c6b01aa0d6c7e88fd71f9a130437b84110ae60b544988523159607b44d680bd1cbe01ec4794129849a00b402b866518d6035425b85f3178621c42d48fdb1fc20b5c730412785ba254a016c359024e123c12683590e6e3ad425d8fc9005a16bc7e3868b0e7a04a2016c5af06b200b4093c5a91f8100b61ac8fc7049a1cdc25d80d50b6e1a8c19a812706b200b412690731cba1cdc25d8fc90d16264c26d822b0a4e3ad466a8cd90bba123c00a86950e7a2674614843b0266125e24b83c6866b08ac39b82b78a1e4502115c02d06b2093439b84bb1f923ad406a848f0b5e3f1c2d48fc106da0f2439e8c2d1cb9049e1ac8fcb1f8e093439b84bb1f92)) (q (ReplayFast.packedGroup 6 0x14f44d6897713863d5c303817b12cd006e00d83590e6e08a425d8fc9006a12dc25880551f9600b47e19073034e31ac7e2840d07921bdc2c78c930a8a270c4e485df1341006e1ac8737045212ec7e480551f9600b47e1802b006a0d6c1ab801b0a4e165407d907318d63f1464986f71206265c4d989c309b6189c314837b034b2014462847c81f7061c39b803500360d6411484bb1f923ad40168fc300020da40d28d7700522e5c8308de503a206fc3df869f208203ea0d2c2290022069200dc359045212ec7e48eb5096e12c402a848f0792059c0d383871aee1cf400d40bb85922492015c2cb09ca03e401a873700aa0d6424782291f9612ec75a91211f9200ac8398fc50e7a088c61180f4806b1cdc0c3802d06b2123c01a82291f86379425884bb1d6a3f2405d80f90596448439e80f50eda1dcc84987ad16fa03ee39f8f09033a3d5a05dc03501761f4c39b8229096e12c405d816706b212ec7e48eb5006a379401683e11cba01547e583c506d21cf41d186f901f600bc6bb40fb8a4e0d6466a8cd906b6027446988e311c203ec21d87ef0912231423e88e687470d6439b822909763f2475a80351bca39740168fc3030e0004247853d0cea3d5c44d88910eaa424c5be8f09033a067c0cd8d771f820e8c3b5809d11da23bc2dc8022878b02ec1ac8737045212ec7e480351bca397402a8fcb005a3f0c1e28c6b1f8a324c28886f7138602743138d7703da3f021e2c0bb034e123c01680550e6e08a425b84bb06b23ad410886f51f92397401a854d0e7a188489e8821123623744b6421184520d647e481870a7a3d5c1b6854d0e7a187c4ee817b12ed02ee1ac8737045212ec7e48eb5006a379401683e11cba01547e58fc319aa336421882111aee02ec04e88d311c603ec1e285110c02102c472854f0df2158c479825f11ad153e1ac8357117914461ac8fc900aa3f2c63586b0842308a41c381a7089a1cea0d3c36d0451069600a84710a86084201ac03506b20d5c39b84bb1f5d00d62888035034e061c016835904523f247e18e5d1e123ad42a78f57034a06a40d0873d0ed621c47e08641024a24ac496891b0c4e16e40bd8fc5123e351430f454f80020a340e68b348a2300d40d3818706b2123c0ce8fc91cba3d5c75a8087851a021c39f41a786b235da01ac3591cba1cdc1148eb51f92069c2588871024a247c008848f06da1cf41f4891b01ee34cc3b888f50e0a00d20d3c737034e08a425b84b1002201541ac848f1f923ad41ce873d0b2a006e00d852102610fd636683ed8d1627120d3c35906ae3ebc0088737096212dc0d383850b4a059a0d3c737034e00442d287fe834f0d6402a8fcb0e6e3ad47e484b7096200440c3848f18d63f1437b89970a7a3d5c1b681a7085644842268903003a23ca1e3c0010ef50e8e2308b2d047e060202ac13500aa1cda0b1c1cd00bd018e0e88cf680ab04d406a8055091e12c425b84bb00c60adc0b18166863b0c744df89930b7a24e218ec31d126a16e449b431d8b7e16ec4c8416388160d641b683871f923ad439e816285af073434f4063856e018a164c92d0c8a24ba15ec1251246235c03e891682c7006c6bb40b785923312031c0d5096212dc0b384bb026a0154016835905aa11940318bcd180e1c5c35c88b9067224147e38fc91d6a3ddc144831c80c700b402a80d5096e12ec16a846908ca13cc2588167026a123c03186c30f721b0c1ac8fc51f8e3f2475a82d7016e0d241a082bd02c61b54502873d184a2c2472e416386b23ad47e48f57051a058c15482a2857b0d6416482bd074502de1ac8eb51f923f1c36186a7016e34ec1d1cca51eae0a3418ec97312ea19144b742d786b20b4c64f8f7719923d5a05bc3591d6a0b5c3098c3f04f20a940ae8b091cba0f2410280b7012d0b5e1ac8eb51f923ddc150828902c725d44b7864b12d1018e016805501aa12ec09a835922be1bcc5c7833706860d0415080631f8e3f2475a8f770b5a0a24784825b12d1018e02a80d5097612c4353802d026a18ec1ac8fc11f8a3f1c7e480631f8504d606a8055005a0d6c14f8163026a12dc25d851905ab458c6039110845712f478f413582c603541ad829f00aa00b47e88fd3026a0b547ea852307463adc4388e5f024a08ac49689230cee24c430186091256245c11a85c90c750b5606a852305aa19941ad813502c603540168e5f1d6e21c4092892d09c60d2c60d84dc85ab0d6c09a80551fa6058c06a85230746397c75b822b805a049443889250c92191448c915f125d04d61ad80551fa6035414f8fd1005a058c24783e90ade101420a8369095a059c72f84e309ca12d475b8fd5045604d411d87351eb108ee00a835b053e16b45e2823b0bb645240c0423b86b635e472f8fd30346030411d809d13f6379a11dc8e70c92191446d915f11e104d62d6835b1cbe3f444c989010476176c0c381351eb22f140d18d79018200744774135826a0a34840423b86b63f442e691490302258c1008f5884570d6c7e88fcf174a018c7e6416381aa0ad4288835b053e058c36086c7179a0c5c0ea822b0a8a0ecc89f83e9030a07d61ad81f48457035428881630d820d6c14f86c70b120c5c77681d5179a0ad402a8fd306b6397c7e8913f03fe256c4b1864512c907d672f8eb7009e3d620b1c0d50b260d2c15a851106b60a7c016854f0a96) (q (ReplayFast.packedGroup 6 0x11941d58567049e07340e88f071bc60f441738ac309c616b42cb8fb30c720c72095c35706b63ec40168fb503a2378c01c8015146d04261ab81e911522524084891481f7272430189aa819b1abc30189a4817b180c16540878bbe252a037c06f1c1a072c798406f83a2371a027c0550c06181c4a78c9d127900061ad80011d6e0004027806300be006c1ad829f1d7a015425884b7097631ac76080fb0dee270c3138eb900de10541b681ed070a01c601d86e3076a0b9c05e406f9c4607fc4b3812b042a2c541e38e8680c700b475d405f80aa3b0a027c35700023aca014d0b302e9000600d818706ae00a402f80011eaa01bc015c35707d2106c0278e5a800300ac02f835706b600a47d884b30972015400d802d00023edc20d8407002a059c3718ac30d2a13442a486531bc604bc16e853280bf00ac1ab835b00523ec402a801b00be3d540318fb7181e396c4388125123a194c16e406386ae00a402f8f5500560d6c7d884b30972006c02a802d000318041ab8fb50002070c0e681d11e0e378c0cf819900720b9c7d9863b00e6189c0a1899b0bca2702000c3570c023ed40c38001037e1a7c3df8f0710aa067c0cc8fb30c76189c2e1898512961a2411c8cc280bf00ac1ab835b00523ec425984b9005a3ed400d818700e2378c02f80631f6d017e0c3801b00520d5c0168fb500aa3ef4015835b1f6212e425980711bc60d5c00081d100be06fc34f8e5b0f863c1c09b88b10b6613cc3bc8fb880e300e4680406f80923eda014c02b0036061c1ad84bb053e3f440148f59009320ec0fc90b28053006c01584b5097a021c173804902ce0d6c14f84bb1fa200b47e78071035206747e68f0b00520fa420a88a11cbd00a601c836d019e00a40374071805601241ad84bb005a3f3c0c3800100e22ef40cf82d71e1501c61ad802b0976006c14f8fd1082a397c038818504f20a640ff808d8fba3de2038c35b005612ec00d84151cbe0fa46bc84b5097a021c1738039053e3f440168fcf011a05ec0668f0b033e3f3403881c30555021e016801b06b6012401584bd096a059c25d8fcf030e021c7ac835b1bce0a7c7e88149056a397a0a4c1d1030e0d6c27d87bd21262df4785819d033e3f341aa8bbc810f0d6c6f3829f1fa2018c7e74049803610141ad829f005612ec7e8802d1f9e061c0438de703a20db41b9854d070a115c0248fcc810f015401584bd0b2a12ec00d84b505ce101428f80ce8057006c016835b06ae00ac7dd8fd5053e12dc7f680870b2a10140a481c7019e13cc16484d91cd1071e7f383571f76061c6f881d106da0dcc2a6838508ae3f7c024c627108223b44a58049046e0bf4489414986ae3eec2028133889e0db2043c01b06b60d5c0158fbb1faa12dc258802d1fce0d6c7ea86e306ae3eec14f8fed010e04cc6f882e7019e0fa420a8b111cd104ce1ab8fbb030e07441a38cf70f7e1ef47b1887721262df478a819d033e2ef42f68fde810f07c40fc81ff1ec639a409981848057006c0c38055005a0d6c1ab848f00563ef47f48fd7053e12c425b8c6b1fde021c11d81670dc6149c0a48f65038e07c40ff81851cd604ce01d841502662f1a0e3c055091e061c00d802d1fd20d5c7de835b1fae12c425b829f010e1b8c0b3852702923d947f781c71be60d1c3df87bd10ee424c5be8f17033a067c5de85ed1fc1071e1ab80551f7a0d6c7eb84b70962006c14f803905ce0ed420a8e6b10e2084408a414986b60d5c7de829f1fde33ec67f873f0a7a0a340fc87ab0f5a1bf437f8c8320b22a5c44c81bd068e19cc0e781c71be60aec0a48b2705ce18a4411899b0c1e0b944dc423b86ae3ef40c3840506da0d5c7de840506b60a7c7f78373089e0e1422b8fe10c4e438c4e189a710da182482c81bd068e070c57e8df2810f0d5c7de823f010d00ae00d802d005603ec11d84c50b1216342b3856f0aae00e426e423b805608fc016859b0b9a118207dc23f003600b41ad829f010f27648c4402b8036061c02a802d06b6123c0158c6b010e03ec7e78fd10dee14f44e18f590c4e3f3429183350982164c2cd84e109c6137c2d5823b138d0cd62c4858d0b16159c2b7833d09b90b2e3038966859300ec4268f7106d904ce1da836d047a00a417380c281f700ac04384b709620154635801b0a4603ec1f484050dc60cf400a812f0422006c37181671a6a0154635802d10e204cc16486f709aa24c44798967066a407403c819f1a5207a44a742c990e200b47f18e650d9a0494198858f125d08a61dc8a250a960b744c589890d5e260a07dc01b0a460154438821101f631bc1b64211846204ac10b8215193e41a44c5896b051204a207dc0fb04221bdc4e186071359084615e8e6481f7256446c8967122e1bdc03d8e64810f01540158c6b030e00b41ab848f1f6a3edc37b853d13863d543138fb3033e33a41ab8fb5006b000416b402b803601541ab848f00ae130c01586f50e5215c4389831720d21ed47ba402b86ae00b400d80571f6a061c02a848f0c3615bc20d84c51cb6164c27180871eaa18740bd83c71e0e16cc0cf86eb1f720fd47d9401b830e01540168359091e1cdc01a8229096e12ec75a8fc900360da42a6873d005630141088f570dea05dc31087ab03e24112015c22906b21cdc25d8fc91d6a006c39e802d0a9a0da402a8fcb030e123c6358fc50dee) (ReplayFast.packedGroup 6 0x110c0b2855b00f60fec48f82119052201c38141a5811e0d5c015804f06d63edc086806d1f7a3344666801106b210c42c6845108a614ec1e78de31f6a05940d2857b07f620bc3a78211099a264447080ab00ee01ec89e891e842326d44748211015506961ac8357034a263c1be8803104a0ffc108c077227a03320d2c35906ae156c2a783fb0da2045c4148807045226540a1890c82cb0d6c1ab89a3131a269c47284cd06fa200c40690ed0e9e02ac03b913d124604b409284aa811f0044027802b021a01b41ab860102ca0dac7de81a50862163422883cf0d323ed410889a3131a1334047421186b20d6c1ab822b049e1334381855b10062094876823a834b1804027802b021a01b41ab8ccd19a23ef41088fb5175a0aac37181d7034a0b74314897d130626044bc87030a0213e42669132855718041ac835b06ae162c2648699011e08ac21a837d10062094876824f0ab608ee4e684ab047601dc09286f7227a24c2127c9b70c0626d211dc35b06ae156c254422b932e180c4c84229886a1c0a047c35b06ae26b44d1898d134e1bec37b8629011d0846015810d02fe12145e8408f811e0df20bfc04f0056043403683571f7a334466685f30dc615440eb82dd12f225f44c18981099a10d41be84f92265059630081f1009e00ac086835706e205947da83d707a6073c0eb846b099e3dd4273803b0fba05fc10a82790e89073e086844f0a261b8c49484ef018e0be20b2c02b009e0434227837106ae17740e786e3072205943138fb2839f18045d6802b009e0434227837103e201b41ab81d708d6069416e8f750a8a24a427387dd12fa0f9c0bf82790c0600e43a2898b042a15e486c41658c022eb4227804f005604341ab8165034a1b8c2b6838b1256396c0e3c1251d65069603681d703330b744c24165889e053c2358cb72261053e29f851307ce215c8304133809e00ac1b8410d86b6013c015835706e23ec207dc60300f624c2066c8e9134601ec49340bb8f0e2162056c1250175023e086880280c723b447085b911dd017e5ed846a809f0eb4587402b86b60154015808f053e04cc027841107560eb420a855900c6017c7eb8e6b097612c45128ff502ce04a42a58289002a34d47f9813b024a02ec8ad891a80c702b4047835b053e04cc02784110756105407d802b00c600b437b80cd1faa12d4115819905be152c0a786af0d9a26e47e986271531053e4a689c10c0a25945a48988819b12ec2588e6902ce3b042a580151a6a03347f840fb80aa0d6c75e8fef1fa2399425881670a96005469a8feb019b04ec3668125125d013e099835b011e0a7c015806300aa013c75e8fd1096e12ec25881671fda37142a28d1f213a04a2027c13306b6023c14f802b0dea018c02a814f0c4a013c0d28fd70dee3f5425a81651b8a033407d41a58056053c301860512b2018c1ad808f053e1894027802d096e12c41738b4912f9053e1ad808f053e00ac031814f0c12251c2fb89a6829f018c05683bd175d04ce04784470265023e015871b0dea02b4031805506b60d5c6668fbd1f62023c7db86f70df63eec25c84b30332053c2188447089e013c0b281a50d9a1b440668fb908ca16ac7d986271322275c4d7404f9296013c4a340cd8d5e03344dc41a581f627020a7c35706b63ec46e2814e833311442fb8dc502ce25242a586af1299023e1ab80ad00c600041de808f0332189422885eb175e371443a81f1026e1d0472d8c79033f06047aa419980561bd40cc84070c3506661ab808f1b8a0d6c7d880551f7a00ac37a861b20c60eb4114816682ff113c1c9408f80020d5c27084e3011e1894097c31d0bb63eca015c12f033205fc1ab835b1f6201547de808f0c4a1ca4056806300023acc0c18f550056187c0f884fd0f8e1b3427981311f7105fe1ab835b1f6201542b8872900023edc6268699062e41a40bf8eb31eea2fac7aa41998ae201543948063000200b41ad829f0306313434c8c6b066e0cec25a84bb05ce3f447ac81eb03f224f2047c0ad00c60ef42f5808f10e904be056806300aa00b41ad8357129e05944e4812f1386114453f85f7053e3ef436681498b563ee2097c05500c6253c0b289c9015a0d6c1ab812f1f7a3ec43668fb9029204c20bdc03907cd052602a8063129e05944e480ad06ae04bc7de86d10d9a0d6c7d8800112760eac1278465135a265c4d984370b7a134c1bd883f08f504be1ea805500c6253c0b289c9000224ec016835b06ae274c4de80690a5a23cc222812f06d20eb44cb8559003e16f44d9837f09a60692097c9d306b60a7c1dd803912a2060480e8966815b00b402a8fe906b60d5c7da829f1fc63f3c25d8fe70dee31ac031894f0bee270c000893b096e12c417380ad002204bc4cb8369079626b44a880bc825f0d5c2de862d0882222c3f3837e815b018c1ad802d06ae3ed414f80551f9e12ec6358fe91fc63f9c37b894f000224ec25b84b105ce37ac6be80ad11e6027400f8e630796265a095c6cd125d018e1ad812b053e0154016812f13a605247f48fe31f9e018c73184bb03fe31ac7f386f712ce0c7c092893082930744095812f13a600b419a835b053e01540a484bb096231ac1738f331be637b46d58df103fe1bdc2d989671bde27e43668b47139105261ad8b171bcd04be1ea812b80020154016835b06ae3ed47d8812b08d2)))) (q (q (ReplayFast.packedGroup 6 0x3ec40458a811cb63acc092806d07660b7420b813b123901b61ab8e5b1d66049427986d700da29544938fbb04f203b4341819311e90256015808f012a0edc20383b906b60a7c1ab8fb10116074c5408e5b05ba07dc7aa8cdf11be01e436b891c812b0d5c1ad829f1f620014237408f80560d5c1ad829f1502396c0f8800103ee067a045c02b01aa02163f1800515c901f61db83b9080e1b8a03dc0150afd01b6092828914a9013e76a8ecf0d163b4a015c02b06b20d5c7d7804f00c70d6c6a48fbe809f018c223804e80c700ac1ac835b1f7e031c1ab8faf1d6a00b41f084b10976018c72e83dd1b8a152c2a2811d1a6a02dc7e3832f0159013e015804e80c700ac1ac835700c6111c0368faf00f600b4000836907c20f7463485a480f7018c1ac802b06ae3ebc20f806d00f624a45e8407b86b200ac1ab836f1f5d01b6015873680c700ac39b802b00c600b41f08067806e440a031c35900560d5c1b88fae809f113c0d3402b8056013c086808503ae074c0338063075e025422984850dc501a61ab812e80cf00ac0278357011e01ec042802b009e043409f81d70a26074c49480c906b60d5c03689a3124626342af8145061601e426688e508a601a437189471db613a410e88fd135203ac38f82bb0956211c59382e105d2019c488406d80f60214015804f021a04fc0eb851303a624a4064869500da0d5c03e807f08a6249c48f86e309d2120c496808b125611641b58acb1f7a3ee47da86eb0255022e21a84cd06b20d5c30385b9150e08ec1bd407b810a00ac027810d027e075c28981d312520324031806d06b60d5c4ac895d122e25542af84cd086a022c03d88d908a61b8c76d84e911f2258c07582bb0956211c4228783027204041bd80110b720e644b0408b86b60d5c72d8e6b053e2fc4732870f1cd21bdc4b3408580c6013c015810d00da022c04282dd013501f603f807d11ad026e1ab891d12a625f403f808f86e2396a042c08b0056013c0868b6b00c601b41ac835b0dae04ec56b911b010a16242c68303066e0cec18d896b1316260c4a9897d130219b4380807d1312237c05f86f0811700ec031804f013201dc031804f00560434036808586b20d5c19182dd12a6262c4be8981061a18242ad84031016233c87f83090cca199c4b5898706360b0c1504063809e00ac08683570266018c01d80850116437c7ba809d04e2260448e80ef1d650216031803b0266013c015810d00da021404781d709e607c40e087c50f1604440918092811f0d5c7ba827105ba260404788fa810b026c031803b00ee013c015810d00da0d5c0998fbd19a2333404281f106b2028c04e897d1302156c21c83fd104a024c09181c10f8a1e2c08884f309f211ac3a68a03099a25e2051c0c903a63b6c06d8d3304a1027603682dc8137237c0278063007600ac049810d00da179c16e4063805604341ab8133010a396c04d8063140611ac2b6809d038e235a04ec02b009e021404d813306ae396c0868063140611ac2b680cd03a63dd4227839509de028c1388357011f03b47594063810a026c1ab81331aea013c015810d00da018c2c5851303ae0b744bc88df003e00744998c5511f5018e042809b02660d5c72d8d750056013c89e80cd00c60b9c6f180ab013a1334470406380c6013c89e8085013604cc1ab8e5b1aea13c404780a3003a263403d891e814723d403d88fc8137114c3674063a27a04cc1ab8e5b010a018c367802b009e043409983571cb644f4031809b099202146ba806d019a02ac565808f0146045c48f801d11ea13ac0e98314822f0d6c1ab812d00f60494255898d1352211409c837b0b6e16e459689a6811f04cc1ab804f099202ac5658fb50056396c0668593021a01b47de8cd1199a0d641ad88e111ca235c21a855b024a12ac55f88450da220ac4788a87011e1bc2055c02b009e04cc1ab8e5b019a02146ba810d00da3ef46688ccd03e20d641ad8de3013a238447288d7086a156c09284ab157e211427c8117105623ac46a8a87141a023e30089f880c702141ab81331aea00ac027835b0862114422983d1019a378c04e88e111ca235c03184cd06f6156c0928b6710050216027802b06e20214227804f005604341ab808f0156164c2c584e709de074c2358f75039e2b2c138814f1cb644f4759812501da23d2055c04f0056043437183bb000a11ca047c085089e013c015810d00da02ac37181d7011d02ae027802b021a01b404284e703a6023e16e8980810b023c008802b009e04341ac835706d60694055809b099202144d1898f086a0df4401882507fe2b9c03b913d124d0216015804f021a0694008836b011e0d5c7db80ab0136021430a848503a63dd413882791d660a243438fba81371b8c0b3854508d50216008802b009e0dac0478357034a02ac086806d1f7a026c04240ab821a013c2c4858b0a2605fc0bd83ba81370d5c7db81f1026e13cc3e386f50c350216015804f021a0044047835706d602ac0b2809b034a01b47de81f11cb627d40348acb00720b9c7da83bb099213cc10889a7010a251c3af85e114bd08461ac82110ab60d641ad83571322247c21b8ae7024a2b3a0b2c08b227902ae1ac8357049e110c0b2855b07f620a441788070e9e08a44c880ab00ee44f4115424f86b223844728211886a0844543423b900e20a2115c35906ae) (q (ReplayFast.packedGroup 6 0x1ab41ad829f000a0ecc2028411095a149c2a38549003e27e402f8085045e0192042c0950bfd017e1ad8d1d011e3f3a00fc01b00560d641ad895712ca25744af89090aa6142c1768849116e1b7c2ee85e5011e460449e40058056022c002805f003e04d4042405f996e105401d84650769007e002835b01160a7c00f854700be27e432d86ee80bf00140f0809b22a2184c17a85fc803f007c04d801b003e022c1ad829f005600144b2805f080a1044043895d12ae14dc38e81d7027e14341d886e3122e02ec38884c909d213ac0a2855f0e1e25544b188f9013a259a04dc01b024d021e00d846510e2257c25689170a92051a02fc01b003e2594002802b01160d6c14f895900be028425d84b708ca21c43878087019e257c4b3896101361abc22c82bd1cd502861b8808a810f00ac00d89570bbe3f8c05e80a312a5017e045802d06e1007e00f802d1a92022a00fc01f1a3a017c043822f000a022c1ad829f042a27e4047821703ce0c645ed89fb0b5a060c233819d1709017e1f48e6300362e040928eba803f0014015808b06b60a7c10a8371000211940c180cf04f20c644a88217046a021c7f18ebb0f76398a002c02b000a1434045851300be13cc36c835b053e006c00f83b700720dc401680a10156023c5b189f905fe255c49e85e312c1023e00d802b010e254404740ab811600142868513003e0dc4258815702cd028600d8ebb224e398a04dcebd1d861bdc760401f80561b64002851306b6022c14f850d080a1b8c25880bb0e1e017c25881d30992006c015835b05ba25fc4a9897b1302262c298913d0aba1c6c48e8389085a0dbc0a289e1130e13bc0cc866711f610f40758352800b00ac36c808b00360d5c68f82dd12fe254c4bd8bc307660ee4268841115e600145a8913d131611b446f83310e3615940008369126625e400f814a8117028404d808b06ae02ac7de8fb5003607043e188b10f8a1e2c015835707660edc27980050072043c3bc8de302263ee40e880e504de095c1538f74817f2b0c2898470815702ac1f480a10116006c01583571f7a07043df90c710ee3acc5578e5b150210647db89ef1f76031c56140ab86ae102472d81c705dd028e18b871481430d5c04d8fb501163ef400d81c10f8622c405084f30ef2122c7dc40a180360d5c0e087bf10ee026c7da808b1f7a00ac05080a301561b347dc8487090602b47db80bf07d20ed4067803b223616cc08440bf803600ac30786110bbe1abc4cc40ad8766101c27b40ab81360d5c7da801b005625941d984d11a3a2d2404340a385ea0462050c9830036254c1ab8fbd00560ecc2688af316a2378c4c585330d5e050c4c4409d8cce03ac21d835281370d5c045802b005a006c04d80c7090a11cc37184f30826396c8938eb2813700b40e982dd0b5e0d5c00d81c10f8642240e98f75049225fc7dc864b1312031c0cb846c812b16a44f040878056021c04a85e10bca266a04ac02b133e178c4e0408f92ae25942ef8960810f00ac4a68087128901e600a9060806b07fc0fc8e468037006c30081f106ae00d403c8095011e07e47aa8181047e00ac2098106812b00d400d8601005602545e1901c812b01e400d860103e2060400089d906dd01e601a801b0c0207c403c86050c12269c04d8415012a407204dc01b00f2181401a835b06ae3ec404581f91f7a3d5437b8fbb0ca6066203cc01b0c0207c403c901d011e02560c080011a92006c1ad81ff1cbd023e00d835703fe396a03cc03500361804015835b06ae00ec0478bc308260edc1dc8cd11f621b8c20c84f3011613243878fbd1342270c21e86b7131622cc45a80790f161d040168111021e06fc4db855f0a720ba402980a0811f00d401d801b0c0200ac1ad835717860edc1dc8fb10ad2022c0fc8f5505361c5432982dd131501e601589a106ae1af47da85df139100d600d81f106b2018c000818103f23d5a00ec3571a923eba00dc1f106b20d6c1ab801d1f5e3efc7e280351cba07dc7ab818100363522031c35906ae018c7d740698192054a01ac35906ae3ebc1ad8fbf084221e464c802d00aa12dc21090730c3e188c22a825f0e26161404c8097067607b401b80c2803b0d6c1ab801d1f6e3f4401a85130a1a017c73290ab06ae00747db835b1fa200d4289850d00be01a420286e30962399428c84f303e206040c2836f04f231bc0368f7f05ba295403c88de80d300740f8901d030200041b8405f882a0b2465b403586ae00747db802b006a399401d82ce806b00740f890ab06b63f441ab8fb7030200040eb8f7f06de32bc0c28279030e092c3eb9093006a3c448d3918300be0e7201ac32b006a37b40d78fe2803b07c4015835b06ae2a0414f8e5b003a023c7ba806909e613446f181f71eaa469c0c28ce904f23302034c35b053e0d5c01581f1011e3dd45408e5b00d20d5c0c28279038e2952047c01d06b60a7c1ab802b1f622a0472d81f1027e03240fb8f5515c6060450281850ca61aa475980011f7604940eb8927123a24b40b98667126101b627384e103a500760f8808f012a0074036406983ee3d5200ec35706b60a7c7d881d70a2600ac540813f1aea396c759812500d20af446b840707621c44371891f09d6007447a406986b60a7c0158a810732187c30e84071d1a146c06084e9047a01a2036c08f06ae0d6c14f8f750056) (ReplayFast.packedGroup 6 0x27c04380ad0b522c5c03780c2815b02b40434133945e2b9428c8192810f027c0ea8fb10a46021c73b8133162e36ba043c1f9162e08b4705818b010e058c04441d5802a2c140ea42ad802a2b9425b8519067e28bc628865b171e163c2fc84051a6d07560fc822d011207340998de8813f027c7d880571fa1027e04f80ad8b5614642d4801515ca28bc056805703270cd419f82d50a8e1b1c0ea86c0815b00541938e5b002a2c144548de3001a079a04fc0ad0326015c7e8852300ae062c28c8015068a2c1419f848f013e3a047158db3051a00340e58b34813f021c70c809f1b75064e0568193002a0b247369167044b062c60f4193802a0c9c58281931cde021c6fd4193802a28bc58283270316089415682c91b5a393c00681931c490ab60c580e704f23eec32b8612844b062c0a381572082424c11280e7055a09e430982c91c9d089623a82570cc20584112800d1bf902b61db900f2002146400a8ae5145e137c05685dd110102b680691410e7202b21dcc2e118f10ede0b780570a4640a473e85191dbe00541a28125067e123c8168e3d179d063e00690708153072c0df4023829643740ab885121261d4c005818f06f22ff401181fd183e4194054439382620e4c8aa43b5828a1f121d7c3f102960eb63cc90dd22e10d4e1f8835282e7072c0b943ab83a60e4c68f43a387ee2b721cec4a718250e6627990c4825f127c0974393891e13cc69e4391851203321c5d0fd14e50dfe2508b5486fb1a2c0c785c686f709e4574436b801a041a1b0d0b901410d6e10290cc86b3128414c4357a0e630142a68ba882b70404083874102b606fa1aac3f3067a13b21a9c7f9227641c219ed13b0f310cee1779084866f0324134811b023a02ac3ad4331883a3ffa137c26f0d390cae86e82cc864707c404a431f96de051a18ec2ef0d490c6e40a83a8862b059c1c2806282d3140c0b4430987e2168a181c00b020d0bfe820905d0e0e05dc0ba827903e24414550862285fb07e41f88bd485df41740a342ed813a074a174c3f10fed0b96661825485c31d0408042df831600a2167c4bb00d10b2e0e68172800300045e5422580020892164c00113950656000819482b700040ad42c380021b2a160c00120cd0af600086708577000466d42b580023242155c0010f510a9e0008690853f0004393429980022dea138c00120dd099e0008860849f000458f423b800222ba11ac001160508b6000822c84670004443422b80022fa2114c00116c1088e00089f684330004841421780023072108c001194507d6000863e83cf000451c41cf80022f5a0e3c00117c5069e0008c2e834b000451041a38002161a0cfc00115b506660008888832f0004645419380021e120bfc0010cdd05ee0008af682e700045d9416580021cba0abc00110b9053e0009054829700042d341478002217a0a2c001219d000e00080028287000485241398002062c6534135802a1c1c5488135091e12cc1f48599027207c4500413b831607e41f8862b0b321ebc247907b207e075a09cc5ef0896084c3604135802a18ca099ca6d0c5503960008c4281a3000406887a50312002c0728b5b02c104be62c8a72825b1aec5a283608257135c093c48f16a9048e000905082330004848406380c60dba08bc37318d103ee0c580fa822b062c073410da26e1a4a084c4750d123002083c00114dd040600080d081f70a3407340ef831a039a076c3f904021662073c00101cd039600084ae81ab417461b40cfa3260572066c0012115018e031836c8067184c8a88311054a0afc16080328187000457040c1800212745bd40bd890602fa05dc50f1a6902ae0b3841d0c5d028e1f482188143000484b409d8e0e2024274802a813707fc04ac00120b5023e2238c5a811b05740d182a481170de46f14087839600343ce40658ade166c20684c480c712c41e440558aea1c3a016c1cd0396376a00fc46505f10076238855908e5006e0008a16800b0e1c0b34001800a0d6403281c306ae3ebc00f801b1eee00740168055000212ec7e18fcb1f92073478485b31f8e05b43668267016e16b437683ed1f81007600f8359000a007200dc359000a021c7ab801b0fba09e40c1800100c5021e00d800506b21f74042c2851d69019600d81bd0f8642241ac800500ca3ad41ac8005010a3f2400f8359000a0d5c5dd8fae810b0d6400283571f5e007c034873d04963dda032c01b037a1efc4499041094a0d6400283571f5e007c2478055000212ec7e58fc91d6a1cf482b822301ee3d5c7e28181041e1dfa015c67f0c9e1a1a00fc737000b00141ab835b1f6200ac5e1801e80bf06e419c913e803f00141ad801f053e017c000808500ca08541ad8eb71cbe006c438811480cb01940c140858002123c1ad8fd71cbe3f4400d8c6b1faa1bdc4b38215030609e453d83190446085c44a823504662a5c4e188f301f627ba02fc00506b6007c7eb8e5f053e3f441b883e900be02146888fd4810b01940c28af30d0d019600d835b04f20a64046405f800a0dc41f481f4803f04d41b8841107d2007c09a835b053e00147e8835b1cbe338466e801b00560d6409d8eb7024a2abc4908927124a431c3b0853109961efc43e81bd0c1e184421e85e30aba125a00fc35b053e00ac00f83b70baa101420884ac803f04d400f83b106e1007e01c802b026a))) (q (ReplayFast.packedGroup 6 0x7b41c68226816b021c04281b1020e0fec005800d087e02d46bb85ab1b0234146b483ad197616a46bf840d192e34b41fe815c816b0214083800d010e16dc8308de5016a374c6828a9c816b041c0068087010a06c41fd90611bca10fc1ae83ad197637b42d48d03145a07a45f085d11be234b405a815c887f0ffc8308de3071a0adc03143fb801a45b21d6c3f1075a0fea08bc187022d10365808d82844f103403184bb044e143c2a384038d82301c36341b182b606c21ffd06106650f868308e0483630134042800d03620f3a1e9c0371a710f3e8308dd2836301341e7800b001a021c04283d30a0a115c1f081b1144e35521fec2090c6e28020d8d0610361090e24e849f1d8106c665d85a903d237ac56f8df11a5a0c940ae81b1016b02d4104863704850f865138ebc87a700341cc43cf801a021c0428399075641845af8332875700348308de280930f8402443a7a0c237d21ccd0611bc90bb68308dd685bf00346f340f581ea0b663b980a0859307dc1e942ab8e0e2dcc22242a9851a34920e3c2ef0f9105260a4905e83770aac0bc4149a0860f3a09cc3f10f3103b61f888a2810b005404240eb97f63de2042c0ed010a114c07581391cc2388c726818b08a904e60438e5d04de39847118e670316047c09d8e69026a3992075c085010e39740758e4d0b56341473340eb810a114c71180871cba03b465d826f01d639942d48e63145a07345f08e691a5a1c1c5c5815d09e618dc500861b03e20fa444b40eb827e0d740b7860107e20eac1fd81f90552086c10a82c921ba036c84280eb1435047e253858081db0c0c0428d51010a114c0b780ed1cb60adc2338e61203a0b7a076c16f1cb6135c2d48e231cc612dc25884bb056e02ac73481cd203a0a3468940b39c5238bc14c8e2c810b114c04281c70166002c04381bb1aed02ce0e3808508a602cc0b7811f08d102ce15b8087001635dc6ba8d550b5235f40fb83cf074e1efc1f483f7208235fc82f8d83067e0b645f840ad89760bb2042c4530272021405980ad18ba0fcc0768125050a098c431848f08de45540a4809d1fb6296c7f541499fbe296c7f840ed87e60adc75c8ec10316052424784b9096603b42cc81671d7a07c412dc70720a628020a4c46f08e6455404e84f317123af2056c453027202140598c5d056e04240928263015a119c5bb8fec815b0a1412280ad1f664554465848f0e4504267598b771d8102ce05983f3021204941428863091e0e6423941098b56341475f40b3856e317405981ed09ae119c1f484bb1fda288c76040b381663acc7dd87d9024a0a1413185ab094a3edc7dc80f70e0e096c247867f021211ba059ceb301660522131c3f71445021609c8087010904e609c8453010e098c0e38f7707e60ff40fb844709e611cc2478f7b031616621fec16f06023a7c1d385a91ef9098e09c8453038e06ec1314135826a16d2164c21b042a4074545426388a6021c13181f71f823ad40c58ba7024a0ff43d58fc520b20f3c7e185af1f8e0b2409a8fc88593129c1468c2884c732ec75a81f707fa3f142d48a2d1f8607341d38c3321360fa4131828d02ba11047e441bb888e100c27990dd08be11ca09cc16f087e04e40dd82c91ef506ee2d481ed06023a7c1ff8f7c8273021c22982b708ce110c0b7901d02720b247ed8eb907ee06ec2014139856e119c7e081391f8911a60fb80288887001c01e85a9056e32ec233843b145a174221fcf7508a6021c221813f02de3acc0fb812508d216a47da83a717460fa43df904120be3eec3838aef087d11a67d7821b042a3edc1fb8a8a88cf15fc0a984b70155117644e915088b30fdc39a445387ea114c72f4455850a039a229c3f5010e11542294365a0f21e640a38c8908660fbc82e853109360d9424889fc88af0fc44f683fa88ab39742828a271c45114e1fa845317f6396a229c3f5010e39721e9c3d30051111e1f981f7088d114682c84fa810b02144ff4447912e0ea40ac880f208241d2222c70713e61b0c2a086f288870b247d944418c6e31d221ed07b14e510e60a28438887707b426b85fb0ade02e421544398f5e062c0bb8b5b058110de0e890b6834b072c0d2443583a20862043caf5010d06360c680288863317478a442d9c6e015c71f441f94e620dc86e849d0a4910660048106882f3c7402b8f3a810f021c1fa8e34882307441dc440b80ae3c1a201c7c521b50ffe1f483a687fb07dc1fd83f903771d8455740e988ea11740744087837600e469c8086864b0a5c169832487eb07dc04a43ed83f208b20ddc1bb07da0fd41f38dd31bce146409b8ded17d636da1fdc7c520790fd61f681bb0076021c1fa8dd31b6e0a1424f852f04950fd61f381ba87db29dc04343e7807643521e2c2df1bd106ee0dd836b1b5506ee043835d078a06ea15dc3f905750f2e2b8916283770f2c0dd43e182b2030a1eac28d1499058e81e8e80810f2c5c0b180870a46015c0068dab1bda01241e9c1590771021e026808687a300346f443cf83ee2e8a0b1caf507920f3c1e88e5b1f663ed40c5816287a32b2c72d8fb31d660fa40fb8733174d0f3e72d85a91f6a0f2e0e683b88793041c1e3c00d1bc5068e0e581a2878b00340e581e6876f07e415a433595ca04cc25b84b10be507562588a3c8327031c58240ad9f663dd47dc8a5b1d65027e0638326810f) (q (ReplayFast.packedGroup 6 0x35e1c380b91a1200ca018c515010232ec15b842b08ce03245bb839f02a612c41098387017200cc1b6802f0062035c1f28075046e44bc162442b819201a45749137096212dc1478a110e42059c2c88ea484c732bc2158b8481032eec040826282c7388472b8e5503ea390a0a0c1ff0eb904267c18f7f1e8a0a3462f40858cb2001a040c081010a0cb4151814108ce0424050908902c638bc84c8e9682c704043a080a121122fdc0b18e4a8213031c1c28467042a407422280c706ba042462e8e96888b124c0928a84870b21c436b8472810b0214131ce4d018e02040a08467056e054c24784b1096e059c1c3836d07d2113401780f91d3e3dfc09281ff01e62b345574085842202040a08467010a39140438e41199238fa042c263010a407474b8f5f05730fdc588426384c63a5c62e8e9084c70ae41318c5d1e7d0ae62458eee85433ba40068dc8810343d40408e4d0542195472242a1828639a2040c14101020a842d88f7d208e11ea150c081018e050415082b90b5a054c2d8848f09620e147608ebb208e00621c2c3851fce1c34823819b1fda4484608827316b90e16144812513d10ae615c84451d2d0ae606384931a4a124c7b1812505710a8606390f503de0a84144812502a6123c16cc2d901ed0ae65fb8a550fb213cc2528bc908e502060a082b7018e43d410684b50972117c0a984c9024a0e1415c81f103821efc863859d01020a2400b8d82870b12c425b81670b5216ac3ff838505aa0db427983e921ed13265ca8e8682832eec0a044c19e2e002c6c2405d87d2017225ecd610012372225ccc5d1e2a002c6c144b59de6002c6b4445f99423ba20a0c14108be388a196c05b0659117e0a0845e895f36ac0048d5088bf39a41c88e4c875741ec60b432f970638d2106ce35001635420a0c1411d3e0504222814104223a5a0f7cdb7001235520a0c141041a0cbc1d5805b03de07dc1548fac83ef14240fb912683df07bc7a943ab865e08340a0832d07563d12197c20d065e3e121d5c2a91f050cbe10683ab073e0cba1d5d0f5063335a40048dd2841b293c10642a19b0600246f8420d841a0eaa02dc19d234e2c3c0c1831905422d5c175805a875743d432a8f64841b0504106839108d643d4092850908be315c87b87890f160fa4362432d833a0cb48d38c6d030508361068d8321ea0e7c0048df1065f16941978bd905ba0494551420d851208320a0c1411d3e0eac222cc5d1d810eae0ad82111d0505060a084451efe3e0c1d58f84888b43d40a0815b088a3d04245c3f7148911160928509041a43dc14483f71e7d083609284ae828305047c281ef824a14242224141a1ea12d40f785af097209e41448183030a3c547f3820d001600340a08d831be2095c39080c709162b6225cc125207229520f7c1ef1e2a3fd47f8908f0fbe1e2c2848c5683df0a2416e832f024a2fdc54987d916d207bc2528aab154e199c07b44b58546124c16e832f024a2a4a257c50914a90ace13682b304a102b62d985b10b5a02b2233c01508cd10fe064826d081e094418882a506820b6a0d1c1a304023af217dc28f052a0fec0ae82fb15810bc60a8826d081e311417882da866309740a842f5821a02ec198426b8b5e03245bb8ae900d212c48c5828f052a2da4257834304d619048a882f50cc6121c21f44af96ee2dc2256c5b501922ba4147829500d212c465d82b702ba107436940cf9806033a255ce690532399a254c0c9000e0cdc01e449b82ba081c50840ad815a12ec0e980c9067e12140158043223216d2056c4bb03a603240568a910b66220224bc1ff1455117e22f8e4a89070c1c152447d86de0db4258841c88f700647c1446f87d21e5a236c2890dee0af2215c58b085511ae8d3819d0fe5027604e8bd088cf0adc233445f97123dca22bc06919ae123c13c81a688930514223c1cd0f461f140af8b7f174510fe20e861a866b015c19a42bf8e0e2bba046c2bf011910e62b087d487c708c41f143698b120da2156c057055909762d8825c87f744dc36a43d18bba0222162c2c514e10c362248a12810f05540434221861a08821d1c0c70fd107a625881e883473b0475e83a31d8504ee0648ce507122ddc03485ab0276068a1d5c3f71a210e66284817a8703176c4ea8c9485ef079434a83690bfd079617b81dd03ca08bc50843698a82163c68f41a383460da41c0861722c10e060c085cd0c39068e1b685cb0c3504ee353915b229d04d61c08146823f05741048635140102d6253829e810f056c00a8085010e111c1e84087834610fc1cc83d1001a0eac1378399010a021c01b90de810f062c05a80871bde379408f813b1be204d46f643ab810a02d41d543d1917e068a1d5d0611bd10e6604283d307322ac20d1c0850756111c1d58085079e068c1e843ab87a20fec21c83ab010a418400682b707fe119c0248dec87570eac04243fb87a20e6404283fb087110fe1cc8529087d11561b5916c88a741846ea4443818a3e0a1ccc01502b602141cc8443088f00341e74443a1ea110c1ccc43f073205f41e88439010a41840068bfb1bc50f4605a8085020e41841e84445995a053a221c0871eed0e661b58085010e0e62220d0611b7110fe0838085001a41846db440da0c20ff660f8dd4875b141409c4315818a3dfa113c0c51ee902d600a80b483d312dc18a41b1981a) (ReplayFast.packedGroup 6 0x1114084401b8026015c001845b002a16c40994013800616b40098035009e006c00180ad011e39d2056c2cf0035023e21f801b006a02e4059404f802600d4001804f0b5a39c2027c013006a000c00d80ad1cea389c0278e47051a03242d98e73011e0a62027c013006a000c00d80ad1cea16b40348cd71ce2123c13c829904de39ca00dc0350026006c01a80131c4e004c01a83911ca100d601a85ad000500d61fa80350026352425d8fc8806b000c332804f006a10fc0018cd7019f0a541784035802600d4001804f0b6203245168f5701872e6c067404f8026000c2d9801502a6123c7bb80f91d6900d63328003006a013c21f80b38026000c0348cd7091e09e42d980db042e0c7c80d868b2049013e01a80130186013c7b58e991ed23d247b6846d1edd013e332800300260cb4085848f01663b4476b804f02fd042e13183708167004c05940c38026030c74c83911e91030e00180130cca0cb4061848f0166026c76840b381663dda061c371170a32bc4f281d481670494332828901ee12943ec80b2806b004c33280c302163dac01a80948217000c0649193173601a466b91370b6205745e68bb5030208bc0b68d3b08b9030e05580131d6a004c6a4848f018503e67e0829f1f8d030e0928f771f823f1c1448c28815716cc001401b977639d2001c01b019202ac001810713f60cba001c3f50186006c05581010006015c064835d16ee27ec1998f151dd201a4574808118e2123c13c826f1e2e085c20b82991e790366202915681af31ac81a870e8187030c055801b0192036408340c3818602ac00d80c90ca6035c7608457001a03d64fd8df081af0324574827900d2123c02b80d71d7a085c76140d781922ba413c8069091e015c22b800d13f637b410b8df2818702ac156801a8157004c78480130156397205cc0c90026194c0348ae91cea123c13c8729027609ac73882991ce502ae009801b017202ac00980c30b523ad47ab81491f85030e05580131d6a3d5c07d8fc08157004c00d86531f92004c00d80ab0186032457480690e5204ec1358279091e035a06dd01f0532409a06bcfc105323f1a061c0871eae03245749137051e030c3ff90d70a1e0b440ae40c3895a01ec06482f48157004c784801b002602ac05cc0c916ee3f22055c0131cba02ac0098fc51d6a030c7ab40ab8036004c3298fc90026397400d80130156006c0098eb508ae01840058d77035210ea055c069091e032457482791f820a641378fc68037004c00d80571eee02ac00d801300ae3ad2055c0c70036004c5bb805707223f2200dc0d7003602ac72a83f51e9d02ae00d8e4d0036035c0558ee71d0a031c10080b901863c0a05cc869067d02ae00d80d701563d1422d8a59040227ec05c401b81ae02ac00d80db1dde3a3c1ae8a4f0859036e06d8e3117d63872079c2870469036e77480c716ee10c200dc0d70036031c06d8e4916ee050c74040db9ebe2ddc62e8fec8037031c06b80ab003627ec091836b1b4d006e06b80ab003603664fd82c90541035e055821101ae38cc04d8efe81af3dfc06389fb1c9a07fc05cc22d1ba502ae06380ab002602e47a48f9b1ca22ddc7ce8ea301870a3411a40b980263ad400980ab1eae2fac7e240b397ee3f22055c0130109023e2478152810b08447bb40818a32116c5dd8015068a28bc25b84030cb6163c19a8405076501866f2800d1e11017e80c805f030500c6198843e805f03248c9826d0b6228b412882b3060e2ed43a888d08027020406480850026020406480310b4a023c05c826f015609b4207843f0b5a09441698cbb04f20a9415988ab00c2038c06f84850226107431186bf03ae123c061802f0165030e12882791a4a3a5c0928a33021502e61678080815743d40098031011e0834055845f099207dc26040ab88be021c74382a91e29023e00980810b4a03241cf806915d211f425884b7052a0a3c18683371ffe0572018c0810062023c136811d059e020420780c904da094418885b10b6610fc152847f1976458c45582b309e6037c0e1811301561e2408740ab8f8606fa047c0310026020487a820d01922ddc22f808f0016021c0d18d8308b235fa047ce871e22116478a40318026020406490f500d22ba40a8848f04f20834264812505b100be7348e451cc20a3425540278a12099a009c08101922ddc0188013087e103c178831115d1004e04080c90026009c0a984b1096e02ac8a084890a8613cc07080f9005e3a5c019c3f51c4500be04080c902a6123c5bb802f1c8a39a414680f4805f03240a9848f005d009e009808101922ddc0a984b1096e009c68f914101ae059a013c0810192054c25b848f002600c41cf826f16ee13cc8a985210d2a150c5e980e103da0db407c802700ea070c019802f03463a5a019ce45018639fa017c12501e61dc434b8c5680270204064839f00d22ba425884b7052a0a3c00984a90935004e04080c915d20a3c14a8069096e12c4018826f16ee004c68f914102ce0e1c1c780b906da16d4017808f03ca036403a401381020324574829500d212dc1cf8bd922a61a542a1811d17a60384134836d004e28440098074806302040648b7719760adc21581d3096212dc0b38387006609b404080c916ee32ec15b842b03a612dc2588167070e00cc05c802f01b600c468f41d381922ddc0e984851bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x3e1c6eb800d176e3a8a13bc00d015234bc3e24201809e32d4830815b1f2a3e7c6f081f51d61013e02781e5996a0202027c201009e0a6c0f28aff094609e424a828904ee0a7c1f488bb2196127c742429f8bae127c1088e8485133c6477b88c31d1507960a98f06809f080465a8495009e2bfc13c81e504ee0a2478187cd17310a26541849d07d2175a13bc2171de907960f28f18809f054c77a804f1e4108067928cb5040109ae6468dec84cb054c78d426382a63c82027c60102a63c947918e8917de013a0d1c5090dee068c63383e90c0e07c41b68bf513b2060211acad31c2508be8308dfe845b3fec0bd8ffc842f092c3ef87db20f64164878821588de0ea2100cf051e5a3a4c24f8b9883ef0fc40d141f5801a174a0f4c1392061079677b8f2d1e56127456a41d5815237c20e9cbe11e6d06c65bc8cb51e5a3cac24a8ab71d15067e2848138831f12545244153802a001e7888007031e054c1aa8e3480a308447794007831e067c00380371b860fc43b480510431068e37b85090635067e0c7835302a5066668f8b1303ad063e0a98f09031e3a1a0cbc27919ad063e881803b148e38d20bfc10713f60cca0a9cf111e160eb40a941638a061a120a9cf09196a026c71a4149865629ca0a0c3f10676123c0eb84f3087a0ea2084c3f90211030668680c0801331ec00483b4815b129c05640a386f2028a09dc01507ea32d471a40bd807214ec00e80bd0dc504d63718133890a02fa094c29104a1028e0518362823b0bbc61b410b86f2287a084c86702821fea07dcad31be503e6122808080df073403790611cf103ae17081bc81b7072c1384081810201a47bb40b38b3a051a040c0690102088c75a408180d208447ab4069805e000c075402f97f60844017403182863f52017c0031eb2000c1118eb6803730e4779401384223de2002c14703e21672001cbbb000a000c00980c902a607a405980050006004c064815303d24504279801b005e418403481ed07d23c546f8818f1f91001601780691e2a00146c1800b00260324001906102e637c2002c0691e2a3f7c00980c9000641840028df1044a3d8a002c013000a0202017c00300260324830802f006103660e88a1880d3000c00980c900d241840188003002603240349061005d02e628487b680d301a400980c90006418403140b3891245042a183a280e30f8c0c0406980260324001806900e2303426b848f036202cc7888f17015a3a1a059c4d70192000c0d8848f181a41841b58db71be637b4056c6f704ed01c6038806900060dac74381f5015a3c42038c0690026032400190611b6e37a407d8dc280d3004c064800320c201a400d8c0d09ae07b41c6848f03620fa403885dd016602e400980c91dd23d7c7b2821716b6067a05cc5b71b7e37346e88157029e1bdc0bf9093152e182c3448625070102ce064800320c231c2038c1ed07d2032400190610d1e3d5c6e48f5d1dd2205c463406980e20014034836b1dd101a600180710026032483083d0800b004c064800300d2335c631900b177e001425884b7051e0a542ca82f681030324001806919ae402c00282950b2a0da42da8265090e19ea038c01304de16d2009c0711f0601c474f80d9016602040388013017203640948f851efe07e482b85170f56123c54b8ab281b301c40098f448173006c7a28087017216b477b40b9810e16a42d68be11df902ae52c906080ab31ac02a83708103004c040805700e202ac74a8ea31d5e0364758800300ae3a8c21080b881b318040438e850b62006475440ab80e2020402b80030842004c05580d91f3a02e47d640d980260204001842100ae01c405580ad1e923d4c05cc0a10202142445887410f2d02ae7c180ab0167000c056c421051a028408088990f622232055c00310f2123c839837308423d2c05581351ea102ae00a85b30b5e02ec00280aa80e3004c03882230142422484c8ec080e301c474b40ab9e96357c7a681991dcd02060408e9f01023dfc04080ab03ea3e0a055c0131e8a0206009808101563a6c0a18ee28157020400980ab02463a72055c01319923a5a040c013010202ac1118f7281573ce4066408180262fac038c3911ec5018e19981068027000c038801308421e4c1ab401380263dfc038801300c6000c22d870d1476061c7478c1f1b762f7c83040718006148c00183db00263dfc00183db002601c483e8ed080e3000c1ed806380260e447f6401b8712000c20a8cb701b207b425b8070800b054c25b84b10006001403140138102004c00d82111d463abc1cc8eb0811f142411d40818a46000a00dc01b00260e447c283991eed006e1088f828027000c06382b720c2054c03184b1096e059c1c381070caa0c62001c0130036032402b800301022ddc4fd803080372eec00d808f0026015c0b1801b0156004c02b8e648157006c04780ab1c5e050c70f40ab87222fac725408f803601ee1088e4c809f1bdc3da4035806a2b747ef81971fcd00d67f081971fd1006e00d801300ae007e80e80948037006c00980570422026c755401b9776007c00d8f63149e3e0a00dc01300ae006c00f901d0546085416e803504be21c459c8b2b0cda2cba00fc003065a004c17180151a9201ec027801313f6007c8a08167080a0db422783b2803f143400f404f85d6448200dc0ab003500d610a901d0cca) (q (ReplayFast.packedGroup 6 0x41dc00a82fb040a06040c382790b5216bc2918fc11f8e00047e4404d809a2fec011404d8046148c042402f805e3efa022c0150046148c0228b790101006e78480c5003501160228fcf008a013c01185231f7e06447ea402f805e3de2022c02317f6008c2918081018a008c291804d20c20184022404d9e1e013c01185231e122f8478a404585960dac7024023809e080402a8aff052a083c5d4804d021a1bd43b785af04f216a402280232002402415e90068047013c00a85a90ede2bfc13c8ba90b5e32d414a820f021a1bd403b87ed00de4054815802303423672037c04f002a16a43b78aff04f22ea42d78295041e043437a80770fda01c40c3806f093630c412b8161143a1e8a037c04f0b522bfc13c8ba90b5e0a54107810d0dea03ec460863500de187a07dced9057a3b7203bcf371e5e0af479a405584020314022826500aa0dac8b3405584022de402a804500ee3f547e8831d1f7d01de0228eb680ab0804062820100aa013a037c3e9029101565bc8054809b0134100804500dd01c600680fb1bcd01be0278ba9002a32d4038818700ee4184037869f001a002c1578d4c80e31dbc79381d31e61013610080c5008a099483081cf06d63832022c04d0402011410b807116f2057c0e481e506d608ba0f2c4a1029620dc231850506d60e9a0e4c36b0881057e5bc815f03920dac4fd8dfe839312840a5883708c613cc0d783c882bf0dac4fd8db880e301141008b79042e013c65a814b106e0dac038815f039e3fe20afc22d165101c67628ec917c23b1a02acae900e20bea022c045009b0314100404584022de402780451752061c57f8279196a083c3f69137042e013402a85a9021a1bd40af829f048644dc0ab81470296424c449883702c2095c618849b165207240f2415f95fe09e424e815e834332ec24d410d8c3a29445054055809e080410b8045053604345bc9061041e2ea415181a100a90a8e83088c106d60aba086c10d009d0a6e57f8279041e127408687f50dea057e33a8899014104365d48aff16f244dc65d808c809b2ea40c38aff04f2083c5bc9137021a16bc1ad823f0fea187c37a83e9009a0a7c14d815f039a29a4770404d893a19d487c889a808b08040278045196a2de4026814b20f620dc15183a11f910a8e76a80ed1dc501560a5836b21ba015470a8c371a9d01365bc82a30b5e028444c814b106e1274594837b01fd01161008b79042e32d40268045001a073c152404596f20b2c022404d893a052c41b804d001a073c59483e0854b418470b42a396f20d6c17d8ae8808b40bc81180451dc10a7e5bc800d0016360c67e8df085371e7c82e88671d8101c601d820500e1085e7838153009e080457f8295041e1dbc5d48e871e2a127c13c81531976282c30e861f0dea0fa433a87fd10cd080600a8201042e084477c8ba9030e418460f8dd88473002c6bc421784023de4100815b04c9080665a804f0422080410b80510b5e0a6c11c8ba9030e103214dcba915fe083c14d8a010e0e18c450586230dd2108c360851d0b261fac0154239a0c22ea40c382350a0a307c5148dde842f08447ba8211042e0eb47bf42178422085c65a8235829e41648308dd703962e3460f4201842232d40278201046a3bcc11c8ba9030e418460f8dda84732ea410782390e0e1fd40d484b5089108e656f8f82846b2ea40fac18703ea3bda100c211042e32d410082351f1a114c00683c31a4e111a11ad0610a0a0eb47d487b71bb9085e0a98ef484033bdc0fbc36b05d907d660f82ec81ff3f1c7e080ff1f9107966ca8d9301fe36420e4c00b1a5d06c60058d768347002c16b40ff893a2b4206ec1cf1ef9015624e849f1b79013e00a804f01ba41846248cb5036202045bc805501fe07240f28ad31c1e068c70841c9846a405a06ec04f196a06c40e480dd041e2bfc5d481870fda0a5407d81c5983e379a06ec1c5039241845bc81f5200a37dc63980dd201107d65bc81e506d6383c0fb8e1083cb0dac70141c5a0c207120e4c1c920c22ea40c38aff03ca09e460f8e031bb207a6284821683cb307c70941c9a0c207147d8836b1c06067c70741c586d6384a0d8c04f1e1503ee01b8cfd07c605741348a08809f013c5bc81c520c2312465a81b11a4603ec5fd8fc91f8a03746f240fb81f63f2a0d8c1c517f6013c0e28cb5189206c479441c5809e2de465a80ff038a07242618ba9030e2bfc1078b7902de41840fa81e904022ea40c3820f183e11040f2822d894208ba0f2c1e515e1080660f8df483d301dc0f4850704ee2dd46de849f15e21d0c5a78b9d087208e410e8b2283eb07d460f8e0083eb080461d8e1b03ea3b92100ca771c1107265bc90610392141c5bc8201045a0a7c1b58dfe853f09dc144c3991bf508065bc81e904ee2dd41848e1883d32dd41b58e068393072463e901114923b2a0e4c1c90a0a30ec0f441c986d638220e2ccb5009e2de424a81c50392083c7848f151e0e127421781e59a621d0a0e4cb7902a63c8479183991e3107167a18a291e49037605489df0f9d013e0f28201009e32d407f9061053e32d42838ba9030e2bfc13c820f0c020b7459880dd05120ff413b812f1b690376283807702de052c52a8b3f19821e2c41b830b039207140878bdd040614d406e429f809e32d4830820102b60a247ba82771bba32346da42898a0e) (ReplayFast.packedGroup 6 0x4220a2c197034d02ce12280b3091e129c0eb84f3045200340e440b38166052c86e8367028a0fa40068acb07a105160a590dd06ce0fa4565817307a102ce0ac80c9028a003400580b3039e35f209fccd704f20b6205bc3f3000613d443184f304f2347c0cc90330c26198438586db19dd0216028805f0ca601540b0805100be021405b80c9027d02de06480b682c3014402f808500aa058475e8ec308523b020b0c0c915ca123c2768ebc827f03ec76840b7875e3ad2042c05100be194c09f805500be0144042848f094e075c2798fed024a125c7e4408580aa04fc05b808502c106461f9866a82c33f147f7850909e9021602a80b71fda015409f80b700be3f141f9888f109602120a2c0c9034e09e43099069058e095c16d82c10626061c690413f80aa014402f813f094e3fb40ff848f10d2075a09fc0b701920dac4fd8dec816f0fe40ff8aed21290216001821b094e01440649137070a11fc0928a4d157a2ae413c86690c262aec5fc85ab016d015609f805500a2017c042814500063ef42848c570f121e2c40987c3116600ba02ac05100be000c7d7816101920034059800300a90586165822906d613cc0448039144905160648003025a068402a412d828a1f1416182790c26095c160812d0381056606480030a3228bc5828ae5033240cc26f85890b1a1c2c36d84dc810b017c04280031d6604940018fb707ee2f02042c085027f017c06bc0031d650216042805100be03240ac408580a2017c042866501ae000c09f812502c23edc0ff86f7151a2aac4fc912282c3000c7de415996f2000c7dd408580063ebc0648003160a378c1e381a51f6d017e028805f02c2021472f815903223efc1f982450402296411c81a10b3d080675b82011fa9056602f80851cbe05841ae8051043605640c8c24514b22de20acc1591fae3f542148fd082b33f54122822714b208e489b8cbb0e423adc7ea8fd11f7e0fcc1ae84a70322130c57587fb02b21142113ceb704030e747df408582c2017c0288085040241dc73442019cba014463b8e65117e083406281a104010216028907700be0584042822707e6227c69190bf1d81089e7e48b751f950216083800b00be0584028808502120fcc5418217802a06846c14109802a06840d8408582c2017c0428ec1038e3ad2042c05f02c20424042416180a209140b0810714b227ec16f4215820e01441cd832e84032dd4735416180a241dc02f8051048a041c0068161039107de3e085d682c305840fac3330072107a045c08b1bd1074e2538d588323129c370838b202501fe24e8d0d034d017e0288245020e017c02a83c71f62089c5bc89fb1f763ebc03f81a11f7a0d841bf8eb280ff396c5298fb680bf014483b805f00ae01fc72f816997f6397203fc10700be015c0c88051048a05a452c8fbf0342348c08087990f1a025403f811082d3041c02f8057032201440f281d31f9205a47fa41d380a2041c02f80570322074c0f2c015034344dc574828f0341064600581911af1017e083800b00a2017c66583331af203144fd819197f606c202fc05120ee041c028805f03220cbc72f8e231cd203144fd8a490a0a39720c8c2450322296416f8fd11d6e27ec0ff82b91f7d074e05090b91a462fec23184a11d69072622180f4834704942828496832300340b0814717f63f1475a81ff018a29e45744161802a02ce4fd82ae80bf002c1068d7f00be13240ff82790165052683b805080df12840d3405180de0142074c70701d211c209ac10f197e0922037c15b1c9a04d4037815b005a0524881803902be3dda0a4c15b1ef201bc0b0815b02923dda0b0c06f026a056c0168e9f007214aa0afc0c701f505261f98a068273127c6154135917e01ba096c1870d3503ee1f9833d071503a636e854722c5007609a801c81b70de41be40859f8a3f4444f8ebc80ef232435a90fb04e901c60748c2a80df084477982111eea01a4108806f00ae3dda037c2111c9a02041088f7f01b62c5c6e9405f80be061202ac00b1ae9013600080c700a201341089061005a43d2026c211009a2ea460781f4809b08440a98cb503ed01160068db6808300346f940238002031c0008003008a008c7ba402d801a374a011d061008a00b401180411752061c7798c1f0516377a020c023008a3e0c0a590dd1efe1a9474f402d8002031c01180450002000c0168ef51f2a3e4c2298c1f030e0e645d48f8e805b008c022802d00822ea40c39061009a013e0508101029622c43a0907b005d013660f8de08083008c022814b20f63dfc0208f84805b00b401180451e0a3c0c77d815315fe2ea413c81870a1241846e084351dfa16bc780879905320d7c127402d804601140008003005a3bd4026820f15fe2ea40968ae3030e3e340d18d6a809b000c7c98f9507323e3a016c023008a01341078aff175204b45718187009e0154284802d006e1e641f4809904be188a016c34f005a1a7a02acfab034635ca027c04500463bf4782906101723702026c023008a054c0268509020204e43a080a920c23772026cf85008b41f4011402f8a120852011c001018e008c10882351ded008e5648001809e008c6248045009a00bc83b85a9004209e400a82fb040a06040c380551faa00047e64055808a16bc0268fd2805f008c291802f009b008c5fd804d0046013c62480450042))) (q (ReplayFast.packedGroup 6 0x16c42d6802900d6031c1938b05000603d40d0802900d60adc0638a2f090a2b942d885190262458c2b88327160a000c00f8197098901ae014806b013b04043a08147208209b40c6861280d701ac01480031eea01ac2d98029000616b405085b1018e048c7db81431f760274074848f01ae1194590406b8b6200a4063806b01f603bc7be81771c9903be03585b10b5a00a40aa80ef033200a406380fb20c204043f087410b5a16c40a18e69038205c40c84199818e03ec0a381a505fa418473240ef8b6200a4063806b0b5a16cc1d780ef1bda065c0a18df081df00a403580c7075e16c407d81010fc216b42d9815501de065c0cc90990391066621a8e6281df04043a08c7b0f2901ae08087410052031c0aa83eb086a379486d824c805300a4062911904da094416985b10b5a01ac13c816f1f9e3f3421a80951bce03bc0f8910d19fa35e2014c06b00523de207fc319020d01ae07f8bfb00d503fe07f818f818a09b408087410f6209440c6c279037e070c52b40ff81fe16c40148f7d002a05de21a83ce81ff00a40358f751c9a0fcc4668e9e81f33ddc02b8f7e80d701ac01480f90b6203fc0628cb520c23f0c21a8de481ff148c7bb40f980d600a42d880f304da0314128827902de04043d880f900ae40740bc40f9a15e3972035c177005201ac00a85b30b5a03e4136825104f200540a38893196a03fa07cc01501f105de01485b10b5a16cc00a806b02de051c44980f304da446412882d304f2120c4fd80ff81fe3eba079c015031a03d2035c5b101e600540a5810121ba1ec407c8b6d04da32ec696832504f205740bb806b15ea0dcc7d7882d1d6905de3ad8177030e05b40ed8cc71a5503e665a8f7681e703cc00a81010e8203e40c6826d197634b41928d06831b27ec7bb40f981ea09b465d8d2d064a05740d5918d02d903d67be8e4d0822374a079c0f30b5a04043d880f516da09b4696832504f205dc14e85e881eb05bc1808d69031a3dea079c101020e42bc25740318772397a014c0f5006216b407c8af5069605bc02b901d01e605bc02b901d1616051c0149041189e1a0207cc0f50062148c0b78057203a16c40a3810120821d0462781c681eb03e401840f3941e3af476080f31c4500c62d8803081c7208481040318b6600c407181010fc242647dd40318b5a038c0cc80a1217203d40c7813709e600c41218462831f18040f5818f1fa907ae08087e1028e224c0e48287190a12748cc85f50b9e3f720e4cfe7086a01e46f840f5828e41040fa81eb002a07246428fe71cd2104407a41f59faa32cc72f41eb828e41040e48c851f9239a4121838a83933f7c6598e60833316b407181010e82051c0cc903d1fd9066614390491fb632147e840e381c606647da81a7886a01e46f140e3833216b40a3810120821f840d382ff001e05c40bc82790cae1a34882821f01c630643f5848c834f01e457a81a6838f3aec75e84371b6d069e0808741028e05540d28c7b1bda0bf46f241a590ee41041f58fd91fc607f41f88cb0833306640d1c1010e82068686d8e5a80571c1c12d862314ea109c2b7802a833316b41228147020241043f0801f0e0e0bfc0c3817102f209e432b8afb02da0ce467382aa803f05bc00f41978e0e051c080904105fe1f840c3817102f209e432b8afb02da0d241a081ea82e3061c0f881711402096c1238a7f17fd06460a3816f00520bfc80e418f9f7e00647e7417fa0da13120b0c2511a1e094a0acc2c9020d05260a790f11f463e5c2848778828b1dbc0ac413f80060662020c0411e2d04d60019032825b03143a5404d809a0012011c023000904262d6800480ab055402a400180020012028c0511c6903de28181010142168c3a088b108dd0356282801503b202de23a81348167121417c40858a3228bc074865b0db901fe092911280a3001408090af1dd1001602a8e3500aa0014785805100aa017e0018f0680a30524002805500a23c2c0a98e8701923c5403f8f0902b20404539877721ba017a03fce87024a3c54253815309ea142405b8f1680df09a40ae405f859a29341f4827904aa0b1c8268cf105b50016028907700aa38d402a8f1508b60154002805f038e3c2202fc45b00a2001402a8e8709420494783802104f203dc784877710710016002805f00de015424e81f71e2d01be002805700aa3c1a02fc0551d0e014402a8005002a068420581f500fd006e0a384a701a9001602a8153000a38dc71d821517f638e2002c05502a63c1c02a8f0b000a0154788400580360154028806f000a3cac0d18e90800b017c0c780c5226e32ec5748a1104f20012037c0551e2a006c0288055018a27ec6658ae904f23c341388e871e6615dc2d0401b80aa054c78380551e16015404280511e22006c78a837b00de132478484a1050501be0378ca91d15021602880c502fd017e5298e8a80ab014402f8055010a042409680b31cba39ac5398101029e41ec3a0802fa1e200ba096c05100be042402a80c9025a22fc0d0820c825b014402f8055010a0424059c0c90165042602f800300aa396a059ce5d075e3992042c21500ab014402f865300a2017c02a80c9010a02cc07d8eb48167032408389fb00890216028805f010a01540598109027e129c0a2812c827f049409f41459fea06447e441098212129c096800b042d04260928145016e) (q (ReplayFast.packedGroup 6 0x8947bd80291ad230240404029808200a4018c041000e00c40228049020e0b2406289fb02d101260038041008a013c8308cf9020e012418a404f910a041c00e82c9041901160188041000e013c0228087029620dc02e81cb07da08941dc8e651cc239ac02b812b1cb901760ac8daa809f001c020803106d601140438df3029620dc0278ded03f20f140f6812b082a3792027c14b106e015c43c81271bc901160228189009e307c1db8dec809f0114153805717f63792022c36b1a9500c600380410062000c0918fd0806301140188057010e000c0b78cf9009e3f5c7df8fcd221a01740f6404f806233e4001818b08d2397a022c00302de01146bc910d056901164428031808a000c02781cb0061013e0018de6808b000c0228c0d1bce08947e64045808a000c0c481c4808b000c6bc4041803a3bcc022801d008101160038045003a2fec7844045800e000c00e8f0a80830f9c028400b997634b4192811e801305647264007800e00240058040807f00e401f4041808201142d48e60808b007402882250432052c6d581c30f1606bc01c83d700e613cc3be4041803a01440e78e62801700740ac80508013001c00e805100163ebc0048e5c801700740288159003a01440438e6b0246013c7324009859222fa003c0090016001c1b580dd1ba6299c05c40078016002400380451ee9002e062800b00820dac1e740459eee021c7c28cbd19723de40a5883710b6140c1b58c8916aa14c4248808b06c90106005801d1de5002e0038009001641841e4400b996a11540058eb50146010406480b3036101061b58de4801711540558041008a095413c8089010e007400588be808b021c022849f013a02c47f78503029a2bc445383bd07d20dcc592906b036a31a204ec087003a002c5db85030139002e0058b95098232346bf4041803a021c0208106808b3af40b18ec280830104006826b008902ae22a80ab016e02b2064ca6910e608ca05bc087016603dc76140b3812a21cc46640ad810e007445f80f7098102ae043801d0156127c2e98b41008102ae1b58db68113051c073905d2082061c0bc8c6903e20dcc1a84009800e002400e8f0b1e123c1c0be8e86800f031c003801d011202dc7c18f751de6021c7c280b301563dfc0568e9e8157007477980870b5602ac7bd82251ba502ce7bb83cf003a3bcc0438f85044a3dec2d480b2816f09bc04440ab826e106c54085ab14ce14ec2898596814703446bb4089996a001c0449061015616a405140aba0c20224080874103aa028c2ee836b02ae21440a790f102021d040a5907b010e37bc6f28c271bc637cc6f48c170f660704284818b022a3084127843307de1ad411d827f06ee0882051c0f3001a0dac05b4089803a3c547848f071e2602245f08f0f0b523c340a3868b1126028c33984a71d0d028e00e828d1d0d022600e80d90155001e22d8a59196a001a014c2a71ba5002600e813a800f007404480871de63c1c00480c9000e325c8308d2d19760adc035815d0052082412d4009803a021c0648007192e002401b85a51a5a32ec0ae82091402096c31a83dd0f35002600e8d5d0666370c051800909010226044801d01720324055906102460dac6f640b982463dfa055c0071e0d0226044845b0155022605c85dd01120dac06cc01d1e12013c78b40b981b23ddc6e98f7d01723e1206cc26f003a03cc06c80ee81f71bac0f1914081e700746f58f330431036600e8041001a0362077c0ef1e2e0b2c7f440ef82e6036600e8f091e26036478740b7803a370c1658dea815f00e420a80af173e2132058c3f103f202dc3df880f037a02c41d240b7a08241741b1811702e9028e1948165100221bc82080a2816702e47be409d84563fba045c5030142216c2d188b108660fbc427881f0ef20f32017d059102200ba014c0c902ce084c39884230e161b24014815c80b3022c6a540298412090404b401f829e14240698058803b007c04e801f018e000c00e8029003e000c0aa8db1029e416463d8de2805341840d1401d803e031c2d885ad00523dec7be907f0ee602cc8308e4d01f60aec7bb8f7f007214ec74f801d07aa3e0a059c0290b6201d66e984351ef900a600f8075018e418401440758b6204043a082231b6e31ec75d406b820a031c2c980b2807f14ec00ec0c70039007e0c7801f007e0e7c57a85b101e500fe00f8af500530fd4012c0cd050a388a00fc5b3003e05bc01480150b5a00fc136825104a60c4416d83430682077c08d827302da04b427581b7091a00942a28074807f007c01485b100d602dc00a803f02021d04077813102923e82098c0a111621e240668095050209ec0f98509021e219435a40efa1b6418473d40b79f2e03341428ecc80d701ac00f8015005200fc0aa80a10202053c45887411022348c0df83a920f2070421981f30f961ad47c280a121121e2469180b7191101ae2d8801f1f863f1c5448fca8053007c2d88155005201ac7eb8af91bce03647e7406b803e01ac6f780891be6140c133406b8b5a16c400f806b0a06055442d85a307860fa404a8123047607c45f3879480d73fa47f081d1078621fc0a787691fde41643d3402982aa379421a83ea803f05bc01480c700d614645828ae501de007a07ad1630ae20b52077c131056e031c13686c916a616c48b186131156297200fc1010e82) (ReplayFast.packedGroup 6 0x3722008cb1700ae004402fc0031ea9015e008803300ae0a1403c80030195015e01982850022039400e8003078e017a008c033044600a43008057006600447b08f5702be0284844814f20b2056c0df81c1019a09246408c7f043a0c14101827d04b1004601480571eae0044019814f0142416484485ad1ac206fc066824917ee070c13c82571ec605b40d68afb20421bd40478f64805300a47ab4057817602d47ab401180ae004405d8061016b0e4c7af4061803a0c0c0a940118066015c008801d1ec2018400e85b10b5a3d747ad8027016a04740668f65098e3d8a030c01d005300a47af40118446004422f810680af00cc1118f56806700cc08b8eb4806700cc02b8e97003a132408340578066035c0308d551d86015c27f81931d72123c0f7810a80c3091406b804d0066000c3568d550b5a0e5c75c8379020e07bc2d885a50b663aec3758ebf0d9a0b745c3403380063acc019801d1d2e11ac019c245009a3a5c019811700f2040457a80610651045e0968117003a3a5a096c11701ae04b475c846b1aaa0de420c81070e3236dc03c8e22825b16b408bc15b1d0d034e001808b1ea902ee2d980bb000a034c004826f1e89034e0ad80508167000c05940cb9eaa349472d40bb800609bc06585af15fe083c026802304f202ec0698b931ee9034e0018ef51e3207a479240cb84de032c7798ee91e123a1c14281bb03e2034c0a18f1481a716bc78780bb1e2e092c28487df0fb6034c1d540bb8176096c383886b0e5a059c25986a08197190c0018041022e3d5459b81cd019504ae0458ee88253000c6a08134824f1cc409e409d813a393208fc0790139046e001809d1c9d010e0218317189a440208ccea31ada3e647ce801b1f0d030e0618678815b09b40568150803f007c729411780f20a82038c0791b9d005600a8070822b00540b040e9802a03a200cc015003100c600a8030810b005404240bd802a02f2084c01507fd041600a838481ef005417d40f5802a114a079c01505c902ee00a80ba81df00541fd40ed802a1b9a073c0151db5038e00a875a81c3005434a40df802a44da06ec01501c1036600a80de81a31bdc35940c381864482067c01d1ead032600a8c9a818f00548308108818b16cc137800081874494272836e817f0074043815281633d8c7ae86f70b663d8436680a111621aca04ac095048a2fec00540958b623ba403ecf450b5e04647b0400b9eaa3ba400580b7039e3d740d784f3144e3a5a017c1cf1eb9002e7a28f551eae002c722889f1d2d002e7ab8f5500163d7c07683f1101e41744338e96801700bc7b28ee9039e3d7461d800b1ec500be03e802f106604e474b407d86123d7a038c0710b6602fa038c0bf00fa3d647b080951eca09b4038409580fe3d8403e826d04a23d642d68f5b04f202547b183591d2d0256128825305a6464c14880b102ba05b4505823114020254830901c80e31b342838779191e22cc3c5883700e101f605f8f61018601f403fc4351b9101f688c8b6d062216b47ad826d04c2000c7aa80b102da061c03e8b0519763d5c6838a0b1ac22f941bc8a0105d23d7a03ece971eca418472286cd01363d7c03f84f30a12347c23988a51eae137c173803900f9030e05f8f611ec6000c7aa826d0c2616b413c8f5b22ea0a6205fc1cf1dd102960f080a51a3d02e625e88be816f3ba41b58dc8816700247a34093963a024a058c16b02520a72057c26d015b06745cd8183188a097414a829c815700140108295015602b45cd825d053a3112056c151000902ae136800480ef16c40024025852e077200fc0031cb6007c0e78050803f00747228211003e02747288b0f007210d46d4401f801e0274012801f1cb100960558509004a16cc1338e66804b02ac28480250c0200140288e4514ee050c0a780cd0f3208ec34b90f105020fbc87f8077021d02ae0078e6a804b02ac73385b3000a391404e80251c9902ae00180ab000a01447228383000d02ae732800f1cd6027472686cd0c86053c87881010fc21d0400e8e45019a0924359827904ae1bd437b85ad037e070c0b6819b15f639a2051ccc509321a9a04ec08b1c8a001481d808b1c8a003c06780048117091400440898b66001203dc5b100a1003e0838003001e022400280c700321954727400f80f6003c0148e6480f701ec72e4019a3262e6c89b826d02a2341c12e400f811200142d8807b0006003c2798e631cba18043db8dab0032013c734400f800a16b473085b31cce003c2d880e908e639a42478299023a09e41a68d5080f70224045814500f5022e0018e5b0a320224002808b018e28bc57284030a8e16cc2d880f48117146400285b10ca616cc0078ae50eca0adc0c2818322c627e41908b5c81133914039c01d010e0142034cc0f0009017672690651eed015e04f8108809f00142d685b30056081c02780050336038a027c5ad0ece16cc149870720420a740b684bf233d012600a80c2808b007478a804182b60022018c519000611cc51784df098a16241e5402d818e02fc099848902ce1b8c4524029818e0eba004c041006200240148041010e00c47c28007005a020403480af082a29ac07c8f8303da3df40fc81951ef500b600380310052010400e8d69096a062487a82d71eee29ac7be4029806201040168dd3039600a40f38e4c805300c400380411ba6)))) (q (q (ReplayFast.packedGroup 6 0xa541478653000e079403c82b7197602f404681211102037200ac5950b1a148409f400d802a00348348613194a006400f8021017e00a2010c015001a41a402180210d0e123c045801f00323d5c19d8f5e804300c47af80311eca007c0038f5d0162073c0a94019806201847af400d80620054006801f00223d1458a804c802b0044004801900223d14045800700323d7400a8019803e003405b80c5001a194c025915100fa0a541478019000a0d6c0778003014600840d481b3004a00cc3968425007600d2010c00d000a0d6c3298037004216542c6813f0a4201e40234037801a007c0a98a77006d012e14a828f001a0064002835b00dd00de06382ae803f00dc00f8cd70096007c0068b150045012e00f865300c900de00f8003006e194c0254037803e003401b85ad004500de006801f000e000c00c8037018e2b8c45481f101d500de00f80c5003e0a3c0518295001a0064002835b01ee00dc01085950b1a04fc03c81270a42011e01d84090126104a010c00d000e000c31e80210bb500de006801f003200141ad829501ee06cc0128003003e001409380330e5a04d421283b1006b01e40484033812e026401b8d42804b16542c6813f0a42049c2048b0c804301b41ca401f81a6004405940198b5a0036006800300323dd400f80ab110a007c00c800d000e000c012811b0066194c7d98fb51f6e3eec6f181d103fe065430c8fbd00423eba019c00d0032000c7ba4025803200340018f75001a000c7db800d000e000c0128fb31f6a3ef46f1809f10fe3eba012caf5003e194c00680031f760e647d7401f8032003406980b28033003400380031f6a003400c8003034d00660068003003239bc10883f51ecd006600680030136396a007c00702be007a006c00d00be0094007803300320fe40ff80070ca600445f98e9e8033003402f8025001e00cc023801902be13b424784a709fe3ad200cc05f0066001400c8f82804b00cc02f8005001a001c2d9806b029e00d48788e671cc639ac0128e6880d7004432980071c9a3df45188f7a806b07fc1fc803480bf00cc02f800700d608447be406b80be01e4006806b1ef6374c43f8ac91eed01ae108803280bf00cc056815300f2001c0e7836b1bd500ce00380331eba004402ac0151e8900ce091800d800e3f8c019805502a6001403c8ded001a0b2a02ac033008e02b47bf40478296195450e40339ebe00c60088008804b1b3406840218ca6001c04f80890061001e010826f000d008600380210ca6022c0198f5700aa06bc286805f008e02d456585a9005a00fc2cd844b0d560f6401280f28067001c02a80a50065015600380210ca601da010c0b9004201ec2d8800500aa001c023800300d6029c57f820f010e05fc31181d70ad62d0a053c07b0b6200cc0a9805502021d040548de5014e37b205cc07b000e01de0458dc906d616c4095402180f60154003808b0066011c05a80210b52021c05c80770b622ea41078ff70371021e003804700c704a407640218b5201ec02a8007011600cc02380870042103c031402180420d0c2d8832311810086003804705b60a54309826d01fa008205ec0e7224102d619c834105b60322043cf651eae067c7af407b80aa001c08f8007011600cc0af80d71ead0156003808b006601ec57a8087159601541f48f6314e643741668e96810f001c04580771b9101ee57a8087001a01ea053c0330282001a02ac5b100a902960af811e810f052c50e8033800e022c019405f800e011c69f872522a100ce2d8805f0066015603380048067001c02f8653008e000c02a839f0066454430985e7052a0b6c1a182f30b62001404385a91752083c460806b01b205fc2c180ed012d021e0018047010e3ef4001850906d63c8c0bd8262810f38041448dfe8067001c134805f000e03140198a150b62021a019c055073e16c4010c005008e001c0528021187a021c14a80331416057409385ff047a025c07083de810f00140c08c3d006501f639887b9027d015602a80031bea0dac2d88f1880ab015457a807a80ab2b2402a407380823d52003c00700cb000c0254007802201940018007016a16c4773406580820554026807c80a7000c0088118808f16c4001804700a63ba4008800680a70dac0298087008e37240c98f5700063d54032815f001d019603c8dc880a7014403c8dc2808f000c0238653009a012e0088f74808f001401180df008e11fc2d781e500e5011e01180050042011c102820f01ed011e01180210b5e037c002809f0d5a17740018181021a03dc1a183e3046e08fc11e8037017a0f4409e813f014e025c2878a0d084a0f7c03285ff0e4a011c3f280530096273a023c30f160e011c51a89d114c6290c530855f0c0a0ac2023c04713cd02f6398872d012d029e04f813d027e025c2878a0d07be029c58d8a65008e27aa039c0df1752083c57f810d0b6216a4385870700e6008c0348005027e437c5d4820f0a1e1ae401b88c10da608dc11f83df0bfd01ce0398f611ec6000c7748f55028e21547ad80db1ac101ce0398109020d02ee05e80ba81af01e403b40cd833a469c0c1830718d9032e6558100816f16b402640b58b620132019c20504160572008c2110066088c008405780a204dc0a940118022015c05b408f95ea0142030c09b15ea391202bc5b10022053c82c8f5d18f6) (q (ReplayFast.packedGroup 5 0x247aa800b8016003c57a8011002a00640a588371b1a355c2508b28803300544f180071f1e03d443f85b11f1900566c380071f0d0046005800f15ea004400a80071eed00566ca8d6d0b6603046c94011801e00446c18c3b001d00460038c3b1f05002e0078af50022002c00a89e3000e16b47d28f991f4e31dc7c540158012002c2d68f5a8017002400780030002002a008c003001200440008d608023003c0048af500223d5c6b280791a8e14143db85a91acd00460078af5002216b46b74011802216b46c54011802a00442d68d9f17522bfc5d080491ab604bc6d14015802a16b46d0401598ee00462d68d90801f000c0048af5001e358c6c48d8f000200442d68d968023000c6ce80150022366200ac0030002367457f85b304f2366c0e982988023000c53990dd0d4a3562007c0031ef2000c0038f58801b01147b14007800602bc0004005800600045cd80c504da030a001c0310032073c0078051003a000c00880148007000c002826d0432070c0b68aa50229000e00e8019001a007400285b31ec2003c001801f081e2db42d6831100423d5c00380231eca00ac53e82be8047007400285b3004e3d82003c01d000a00342d98f61003e103c2d68b6d062200847ab800709e603a42848f6480430034002800f000e02140168f6505b6101c1a18ac504ce187c27991970765007e008801d0029003e00f81cf0042003c00e80671b85008621a801f801e001c00e8f0f06d6019c0038dea803300140038f5c802b00147a2400f800a001c7ae800500ce01fa002c01900f2003c00680190176001c002803f0006041402782dd01f6005200cc011000a001c03a40158022001c74f809d1f0a3df460a8f80801f001401185ad000a008c2d9800f042204043a08003002a1e040038f7d1f023dec6e98f83068e2dfc1274015801e00140668022801f001400180111eea001400a819300f2004400c800f00a50066002805b004500560028023002a016c0664015800a008c2d980070022005400180191f2a3e4c7c88f8d1f161a2c366815710a6450c3264019800a008c2d98011002a3e0c008814b003e00646b8801b1d59007e86e801100063a9c6b7876301e10066003801102ae214c0a5868b0032354c7548eb1023a1b340fd4019a1ba0044001874901e1003e002800e802b007c00c8b0f002a00140068747041e00f200fc00d000e304200cc00d000a008c00a800700b61694290858d0ad215ac59e4015800a008c0088b17019a03fa002ccd7052a00343298007024e02b403480051752083c00c8063012e08f400a803315c6118431087290e2615ac8804019801a02b40028ba919ae) (ReplayFast.packedGroup 4 0x51c82e800b083202ac03c80591be246146f3400b86ba41dc122800b0155007e58b825c803b16cc10885ad1eee3df47c08e9f1ef6007407c8b171ba6074413885231c99007600180a12172051c252905d1ef232e465e800d093e23342ec882d108630dc23b847906ea15543f88af516b239340928102803316c400a4017915a3e0a008c0150b62005400880cf003a3d7458b807e8023005400e8f5d00aa0054001801d00223d6200ac00300023ba40018f0b00a2005c78485230012005c784800d00ae13cc00a4017873e022c040800d0012141400acc611d0d003e0078155020e2c5c150400f9eae000c0078f5d02aa02547ac400f8bba00ba006c00d1e0e000c006800100e500360018fb1001e00347d7400f801e3dd4008c0a1217242243c480d4801f003c83b80a121722ca47dd84a11d65003e00e8f54801b000c1cf800d1f6235d457a81471cb604040a590c70f1a34bc20c8de300723acc092801701060fa41dd84f302210036006800f003a0104047400f801a00740208f18801b3ebc0018f5500022c5c12e80030002469c1a681f104f23dd400180cb0001002e0018009001600040068eeb00f20dac6e5400d8006002c0008af50012003c0068ef104ee01c2006c003000230ec7ab400b801e002457a800b1eae004461d800c8023))) (q (ReplayFast.packedGroup 2 0x1d400b86651146311c59481d9001a0f041df855b09962ec420083d300b9003645183a116520fa48be800c800b000c009800320ee001c7ea8d790b5a3adc7e6801b0009002e2d6801d00163f0400190771f923efc0628eb51f8e34341ac400b803a007c0058005800a0032005c00306ba16b400e9077003e) (q (ReplayFast.packedGroup 1 0x1e0aa80058022005400c8005001a002c0a78697000e2e6c13680e302261414087400d84220014005839f197a32e47be814f028e0284408905d2172) (ReplayFast.packedGroup 0 0x40ad800480030024000800f0009000600380030001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38788 : (runProg 6 (evenMask 217) (s38788,get4 s38788 0) p38788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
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
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h29 h34 h50 h51 h53 h57 h66 h67 h74 h75 h77 h85 h98 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s38788 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z7776,(R u1 Z7 1)⟩,⟨Z1167,Z4927,Z1167,Z1167⟩,⟨Z2002,Z5930,Z2002,Z2002⟩,⟨Z2787,Z7008,Z2787,Z2787⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3826,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1371,Z5213,Z1371,Z1371⟩,⟨(R (R Z2162 u10 10) u34 34),Z6351,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z3047 u115 115) u121 121),Z7168,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z590,Z4111,Z590,Z590⟩,⟨(R u96 Z1561 96),Z5430,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u13 Z2311 13),(R (R Z6568 u34 34) u98 98),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3234,Z7519,Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z4531 u29 29),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1843,(R Z5709 u29 29),Z1843,Z1843⟩,⟨(R u48 Z2462 48),(R (R Z6845 u34 34) u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3437,(R (R Z7694 u34 34) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3677,Z7809,Z161⟩,⟨(R u32 Z1210 32),(R Z5007 u29 29),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2022,(R Z6040 u75 75),Z2022,Z2022⟩,⟨(R Z2838 u115 115),(R Z7057 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z359,Z3860,Z359,Z359⟩,⟨(R Z1409 u75 75),(R Z5262 u29 29),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2205,Z6408,Z2205,Z2205⟩,⟨Z3081,(R Z7344 u75 75),Z3081,Z3081⟩⟩,⟨⟨(R Z721 u77 77),Z4219,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1607 96),Z5490,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2345 u77 77),Z6648,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7535,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1021,Z4619,Z1021,Z1021⟩,⟨Z1873,(R Z5744 u29 29),Z1873,Z1873⟩,⟨(R u112 Z2484 112),Z6872,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3491,Z7713,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z258,Z3716,Z258,Z258⟩,⟨(R u96 Z1247 96),(R Z5104 u29 29),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R (R Z6130 u34 34) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2892,Z7093,Z2892,Z2892⟩⟩,⟨⟨Z404,Z3878,Z404,Z404⟩,⟨(R u96 Z1445 96),Z5298,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2238 u75 75),Z6508,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7360 u34 34) u75 75) u98 98),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R Z775 u75 75),Z4323,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1648 96),Z5550,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),Z6700,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,Z7563,Z3328,Z3328⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),Z4715,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨Z1932,Z5794,Z1932,Z1932⟩,⟨(R (R Z2649 u50 50) u51 51),Z6948,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3521,(R (R Z7742 u34 34) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z282,Z3769,Z282,Z282⟩,⟨Z1335,Z5159,Z1335,Z1335⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6252 u75 75),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u114 Z2992 114),(R (R Z7131 u34 34) u98 98),(R u114 Z2992 114),(R u114 Z2992 114)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4011,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1519,Z5380,Z1519,Z1519⟩,⟨(R u112 Z2273 112),(R (R Z6543 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3184,(R Z7390 u75 75),Z3184,Z3184⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4407,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1786 u51 51),(R Z5603 u29 29),(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2409 48),(R (R Z6808 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3388,(R (R Z7594 u34 34) u98 98),Z3388,Z3388⟩⟩,⟨⟨Z1140,(R Z4802 u29 29),Z1140,Z1140⟩,⟨(R Z1973 u98 98),Z5836,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2749,Z6991,Z2749,Z2749⟩,⟨Z3561,(R (R Z7758 u34 34) u98 98),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3656,Z7780,(R u1 Z36 1)⟩,⟨Z1184,Z4931,Z1184,Z1184⟩,⟨Z2007,(R Z5966 u75 75),Z2007,Z2007⟩,⟨Z2807,Z7015,Z2807,Z2807⟩⟩,⟨⟨Z329,Z3830,Z329,Z329⟩,⟨Z1376,Z5225,Z1376,Z1376⟩,⟨(R u74 Z2169 74),(R (R Z6364 u34 34) u98 98),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3052,(R Z7311 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R u13 Z622 13),Z4135,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1579 32),(R Z5456 u29 29),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u13 Z2315 13),Z6604,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3250,(R (R Z7523 u34 34) u98 98),Z3250,Z3250⟩⟩,⟨⟨Z992,(R Z4547 u29 29),Z992,Z992⟩,⟨Z1852,(R Z5716 u29 29),Z1852,Z1852⟩,⟨(R u112 Z2472 112),Z6849,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3446,Z7698,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z186,Z3683,Z7819,Z186⟩,⟨(R u32 Z1218 32),Z5056,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2026,(R (R Z6062 u34 34) u98 98),Z2026,Z2026⟩,⟨Z2843,(R Z7062 u75 75),Z2843,Z2843⟩⟩,⟨⟨Z377,Z3864,Z377,Z377⟩,⟨Z1413,(R Z5266 u29 29),Z1413,Z1413⟩,⟨Z2210,(R (R Z6412 u34 34) u98 98),Z2210,Z2210⟩,⟨Z3103,(R Z7348 u75 75),Z3103,Z3103⟩⟩,⟨⟨(R u13 Z737 13),Z4235,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u32 Z1631 32),Z5508,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2349 48),Z6664,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7542,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1025,Z4639,Z1025,Z1025⟩,⟨(R (R Z1897 u5 5) u53 53),(R Z5749 u29 29),(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨(R u114 (R u113 Z2549 113) 114),Z6890,(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,⟨Z3500,Z7723,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z262,Z3733,Z262,Z262⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z5137,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R u112 Z2061 112),Z6148,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2962,Z7103,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1452 96),Z5312,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7368 u75 75),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4351,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),Z5563,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),Z6720,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3336,Z7580,Z3336,Z3336⟩⟩,⟨⟨(R u21 Z1100 21),Z4731,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1946 u34 34),Z5807,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u114 Z2665 114),(R (R Z6961 u34 34) u98 98),(R u114 Z2665 114),(R u114 Z2665 114)⟩,⟨Z3528,(R (R Z7746 u34 34) u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z289,Z3793,Z289,Z289⟩,⟨(R u74 Z1339 74),Z5191,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2122,(R Z6260 u75 75),Z2122,Z2122⟩,⟨Z3006,(R (R Z7135 u34 34) u98 98),Z3006,Z3006⟩⟩,⟨⟨Z518,Z4027,Z518,Z518⟩,⟨(R u32 Z1533 32),Z5389,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),(R (R Z6550 u34 34) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3193,(R (R Z7491 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨(R u114 Z924 114),Z4423,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1796,Z5640,Z1796,Z1796⟩,⟨(R u112 Z2429 112),(R (R Z6829 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,Z7606,Z3397,Z3397⟩⟩,⟨⟨(R Z1144 u85 85),(R Z4854 u29 29),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1977,Z5852,Z1977,Z1977⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6995 u34 34) u98 98),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3614,(R (R Z7762 u34 34) u98 98),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3665,Z7796,Z141⟩,⟨(R Z1195 u85 85),Z4935,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2014,(R (R Z5990 u34 34) u98 98),Z2014,Z2014⟩,⟨(R (R Z2813 u51 51) u53 53),Z7020,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z347 u67 67),Z3850,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1390,Z5237,Z1390,Z1390⟩,⟨Z2191,Z6376,Z2191,Z2191⟩,⟨Z3061,(R Z7318 u75 75),Z3061,Z3061⟩⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),Z4159,(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29)⟩,⟨(R u96 Z1599 96),(R Z5462 u29 29),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2329,Z6616,Z2329,Z2329⟩,⟨Z3259,(R (R Z7527 u34 34) u98 98),Z3259,Z3259⟩⟩,⟨⟨Z1009,Z4575,Z1009,Z1009⟩,⟨Z1864,(R Z5724 u29 29),Z1864,Z1864⟩,⟨(R u112 Z2476 112),Z6857,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3454,Z7702,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3699,Z7851,(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),(R Z5062 u29 29),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,Z6088,Z2030,Z2030⟩,⟨Z2867,Z7082,Z2867,Z2867⟩⟩,⟨⟨Z382,Z3870,Z382,Z382⟩,⟨(R u32 Z1420 32),Z5271,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,Z6436,Z2217,Z2217⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7352 u75 75),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z741,Z4251,Z741,Z741⟩,⟨(R u32 Z1636 32),(R Z5537 u29 29),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2359 48),Z6676,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3320,Z7547,Z3320,Z3320⟩⟩,⟨⟨Z1034,Z4663,Z1034,Z1034⟩,⟨Z1912,Z5764,Z1912,Z1912⟩,⟨(R u114 (R u113 Z2555 113) 114),Z6896,(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3506,(R (R Z7734 u34 34) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z266,Z3759,Z266,Z266⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z5141 u29 29),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2070 112),Z6158,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7120,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z491 74),Z3886,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1499,Z5337,Z1499,Z1499⟩,⟨(R u48 Z2249 48),(R (R Z6535 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3166,(R Z7373 u75 75),Z3166,Z3166⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4375,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),Z5577,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,(R (R Z6738 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3341,Z7585,Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1105 21),Z4759,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1954,Z5813,Z1954,Z1954⟩,⟨(R u114 Z2670 114),Z6970,(R u114 Z2670 114),(R u114 Z2670 114)⟩,⟨Z3540,(R (R Z7750 u34 34) u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3810,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u74 Z1347 74),Z5196,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6276 u75 75),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7146,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4043,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5408,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),(R (R Z6558 u34 34) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3208,Z7499,Z3208,Z3208⟩⟩,⟨⟨Z941,Z4499,Z941,Z941⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z5658 u29 29),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2433 112),Z6836,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3425,Z7619,Z3425,Z3425⟩⟩,⟨⟨Z1148,Z4904,Z1148,Z1148⟩,⟨Z1989,Z5863,Z1989,Z1989⟩,⟨(R u114 Z2772 114),(R (R Z6999 u34 34) u98 98),(R u114 Z2772 114),(R u114 Z2772 114)⟩,⟨Z3618,(R (R Z7766 u34 34) u98 98),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3671,Z7803,Z155⟩,⟨Z1199,(R Z4968 u29 29),Z1199,Z1199⟩,⟨Z2018,Z6020,Z2018,Z2018⟩,⟨Z2833,Z7032,Z2833,Z2833⟩⟩,⟨⟨(R Z352 u67 67),Z3855,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1401,(R Z5258 u29 29),Z1401,Z1401⟩,⟨Z2201,Z6392,Z2201,Z2201⟩,⟨Z3075,(R Z7324 u75 75),Z3075,Z3075⟩⟩,⟨⟨(R Z697 u10 10),Z4203,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1603 96),Z5477,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2338,Z6632,Z2338,Z2338⟩,⟨Z3264,Z7531,Z3264,Z3264⟩⟩,⟨⟨Z1016,Z4603,Z1016,Z1016⟩,⟨(R Z1868 u98 98),(R Z5731 u29 29),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u112 Z2480 112),Z6865,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3462,Z7706,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3706,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1241 96),(R Z5077 u29 29),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R Z6108 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2887,Z7087,Z2887,Z2887⟩⟩,⟨⟨Z392,Z3874,Z392,Z392⟩,⟨(R u32 Z1431 32),Z5286,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,(R (R Z6493 u34 34) u98 98),Z2227,Z2227⟩,⟨Z3134,(R (R (R Z7356 u34 34) u75 75) u98 98),Z3134,Z3134⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4303,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1644 96),(R Z5541 u29 29),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),Z6688,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,Z7551,Z3324,Z3324⟩⟩,⟨⟨Z1041,Z4695,Z1041,Z1041⟩,⟨(R (R Z1922 u97 97) u117 117),Z5784,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2645,(R Z6923 u75 75),Z2645,Z2645⟩,⟨Z3514,(R (R Z7738 u34 34) u98 98),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z275,Z3763,Z275,Z275⟩,⟨Z1314,(R Z5145 u29 29),Z1314,Z1314⟩,⟨(R u112 Z2076 112),Z6166,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,Z7127,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z498 74),Z3995,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1515 u77 77),(R Z5368 u29 29),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2259 48),(R (R Z6539 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3177,(R Z7377 u75 75),Z3177,Z3177⟩⟩,⟨⟨Z895,Z4391,Z895,Z895⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5583,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2405 48),(R Z6772 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3378,(R (R Z7590 u34 34) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z1121,(R Z4773 u29 29),Z1121,Z1121⟩,⟨Z1966,Z5819,Z1966,Z1966⟩,⟨Z2674,Z6985,Z2674,Z2674⟩,⟨Z3555,(R (R Z7754 u34 34) u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z308,Z3821,Z308,Z308⟩,⟨Z1360,Z5201,Z1360,Z1360⟩,⟨Z2142,(R Z6284 u75 75),Z2142,Z2142⟩,⟨Z3032,Z7153,Z3032,Z3032⟩⟩,⟨⟨Z565,Z4067,Z565,Z565⟩,⟨(R u96 Z1557 96),(R Z5420 u29 29),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u13 Z2305 13),(R (R Z6564 u34 34) u98 98),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3223,Z7515,Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z4515 u29 29),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z5693,Z1828,Z1828⟩,⟨(R u112 Z2437 112),(R (R Z6841 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3432,(R (R Z7690 u34 34) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u21 Z1161 21),Z4923,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1996,Z5869,Z1996,Z1996⟩,⟨(R u114 Z2777 114),Z7004,(R u114 Z2777 114),(R u114 Z2777 114)⟩,⟨Z3644,Z7771,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z3652,Z7777,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1173,Z4928,Z1173,Z1173⟩,⟨Z2003,Z5934,Z2003,Z2003⟩,⟨Z2795,Z7009,Z2795,Z2795⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3827,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1372,Z5221,Z1372,Z1372⟩,⟨Z2165,Z6352,Z2165,Z2165⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7307 u75 75),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z591 u10 10),Z4119,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1572,(R Z5432 u29 29),Z1572,Z1572⟩,⟨Z2312,Z6580,Z2312,Z2312⟩,⟨Z3235,Z7520,Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z4535 u29 29),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1844 u34 34),(R Z5712 u29 29),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u48 Z2465 48),(R (R Z6846 u34 34) u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3439,(R (R Z7695 u34 34) u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3679,Z7810,(R Z164 u3 3)⟩,⟨(R u32 Z1212 32),Z5028,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2023,Z6046,Z2023,Z2023⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z7058 u34 34) u75 75) u98 98),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z360,Z3861,Z360,Z360⟩,⟨(R Z1410 u75 75),(R Z5263 u29 29),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2207,(R (R Z6409 u34 34) u98 98),Z2207,Z2207⟩,⟨Z3099,(R Z7345 u75 75),Z3099,Z3099⟩⟩,⟨⟨Z724,Z4223,Z724,Z724⟩,⟨(R u96 Z1608 96),Z5494,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2346 u77 77),Z6652,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7537,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1022,Z4627,Z1022,Z1022⟩,⟨(R Z1892 u53 53),(R Z5745 u29 29),(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R u112 Z2485 112),Z6873,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3495,Z7715,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z259,Z3719,Z259,Z259⟩,⟨Z1250,Z5106,Z1250,Z1250⟩,⟨(R u48 Z2048 48),(R (R Z6132 u34 34) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z7096,Z2946,Z2946⟩⟩,⟨⟨Z405,Z3879,Z405,Z405⟩,⟨(R u96 Z1446 96),Z5303,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2239 u75 75),Z6512,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z7361 u34 34) u75 75) u98 98),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z777,(R Z4327 u29 29),Z777,Z777⟩,⟨(R u96 Z1649 96),Z5555,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),Z6704,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,Z7566,Z3331,Z3331⟩⟩,⟨⟨Z1095,Z4719,Z1095,Z1095⟩,⟨Z1934,Z5798,Z1934,Z1934⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6949 u34 34) u98 98),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3522,(R (R Z7743 u34 34) u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z283,Z3771,Z283,Z283⟩,⟨(R u74 Z1336 74),Z5161,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R Z6253 u34 34) u75 75) u98 98),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2995 u121 121),(R (R Z7132 u34 34) u98 98),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4015,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1530 32),Z5381,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2274 112),(R (R Z6544 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3189,(R Z7393 u75 75),Z3189,Z3189⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4411,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5621,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2410 48),Z6811,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,(R (R Z7595 u34 34) u98 98),Z3393,Z3393⟩⟩,⟨⟨Z1141,Z4812,Z1141,Z1141⟩,⟨Z1974,Z5837,Z1974,Z1974⟩,⟨Z2750,(R (R Z6992 u34 34) u98 98),Z2750,Z2750⟩,⟨Z3564,(R (R Z7759 u34 34) u98 98),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3658,Z7781,(R u1 Z38 1)⟩,⟨Z1191,Z4932,Z1191,Z1191⟩,⟨Z2009,(R Z5968 u75 75),Z2009,Z2009⟩,⟨(R (R Z2808 u51 51) u53 53),Z7016,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z334,Z3831,Z334,Z334⟩,⟨Z1379,Z5227,Z1379,Z1379⟩,⟨(R u74 Z2172 74),Z6368,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3054,(R Z7312 u75 75),Z3054,Z3054⟩⟩,⟨⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),(R Z4147 u29 29),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29)⟩,⟨(R u32 Z1580 32),(R Z5459 u29 29),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2316,Z6606,Z2316,Z2316⟩,⟨Z3251,(R (R Z7524 u34 34) u98 98),Z3251,Z3251⟩⟩,⟨⟨Z993,(R Z4551 u29 29),Z993,Z993⟩,⟨Z1853,(R Z5720 u29 29),Z1853,Z1853⟩,⟨(R u112 Z2473 112),Z6850,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3447,Z7699,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z187,Z3684,Z7821,Z187⟩,⟨(R u32 Z1219 32),Z5057,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2027,(R (R Z6064 u34 34) u98 98),Z2027,Z2027⟩,⟨Z2864,(R Z7064 u75 75),Z2864,Z2864⟩⟩,⟨⟨Z378,Z3866,Z378,Z378⟩,⟨(R u32 Z1414 32),(R Z5267 u29 29),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2211,Z6420,Z2211,Z2211⟩,⟨Z3104,(R Z7349 u75 75),Z3104,Z3104⟩⟩,⟨⟨(R u13 Z738 13),Z4239,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u32 Z1632 32),(R Z5521 u29 29),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2350 48),Z6668,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,Z7544,Z3317,Z3317⟩⟩,⟨⟨Z1027,Z4643,Z1027,Z1027⟩,⟨Z1899,(R Z5752 u29 29),Z1899,Z1899⟩,⟨(R u114 (R u113 Z2550 113) 114),(R (R Z6891 u34 34) u98 98),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3501,Z7726,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z263,Z3739,Z263,Z263⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R Z5138 u29 29),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R u112 Z2064 112),Z6150,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,Z7105,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z486 74),Z3883,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1456 96),Z5330,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z6528,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R Z7369 u75 75),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4355,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),Z5564,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),(R (R Z6721 u34 34) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3337,Z7582,Z3337,Z3337⟩⟩,⟨⟨(R u21 Z1101 21),Z4751,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1948,Z5809,Z1948,Z1948⟩,⟨(R u114 Z2666 114),Z6962,(R u114 Z2666 114),(R u114 Z2666 114)⟩,⟨Z3530,(R (R Z7747 u34 34) u98 98),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z293,Z3794,Z293,Z293⟩,⟨Z1340,Z5192,Z1340,Z1340⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6270 u75 75),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3009,(R (R Z7136 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z519,Z4031,Z519,Z519⟩,⟨(R u32 Z1534 32),Z5391,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),(R (R Z6552 u34 34) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3205,Z7492,Z3205,Z3205⟩⟩,⟨⟨(R u114 Z927 114),(R Z4471 u29 29),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5648,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2430 112),Z6830,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3399,Z7608,Z3399,Z3399⟩⟩,⟨⟨(R Z1145 u85 85),Z4875,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1978,Z5858,Z1978,Z1978⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6996 u34 34) u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3615,(R (R Z7763 u34 34) u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3666,Z7799,Z152⟩,⟨(R Z1196 u85 85),Z4936,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2015,(R (R Z5992 u34 34) u98 98),Z2015,Z2015⟩,⟨Z2821,Z7021,Z2821,Z2821⟩⟩,⟨⟨(R Z348 u67 67),Z3852,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1395,(R Z5247 u29 29),Z1395,Z1395⟩,⟨Z2192,Z6380,Z2192,Z2192⟩,⟨Z3066,(R Z7319 u75 75),Z3066,Z3066⟩⟩,⟨⟨Z671,Z4175,Z671,Z671⟩,⟨(R u96 Z1600 96),(R Z5463 u29 29),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2332,Z6620,Z2332,Z2332⟩,⟨Z3260,(R (R Z7528 u34 34) u98 98),Z3260,Z3260⟩⟩,⟨⟨Z1010,Z4579,Z1010,Z1010⟩,⟨(R Z1865 u98 98),(R Z5727 u29 29),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2477 112),Z6860,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3455,Z7703,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3701,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z5063,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z6090,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2869,Z7084,Z2869,Z2869⟩⟩,⟨⟨Z383,Z3871,Z383,Z383⟩,⟨(R u32 Z1425 32),Z5274,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,Z6440,Z2218,Z2218⟩,⟨(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R (R Z7353 u34 34) u75 75) u98 98),(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R (R Z3127 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z742,(R Z4271 u29 29),Z742,Z742⟩,⟨(R u32 Z1638 32),(R Z5538 u29 29),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2360 48),Z6680,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,Z7548,Z3321,Z3321⟩⟩,⟨⟨Z1036,Z4671,Z1036,Z1036⟩,⟨(R (R Z1918 u97 97) u117 117),Z5765,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u114 (R u113 Z2557 113) 114),Z6897,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3509,(R (R Z7735 u34 34) u98 98),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z267,Z3760,Z267,Z267⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z5142 u29 29),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2071 112),Z6160,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,Z7123,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z492 74),Z3975,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1505,Z5342,Z1505,Z1505⟩,⟨(R u48 Z2253 48),(R (R Z6536 u34 34) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3167,(R Z7374 u75 75),Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4379 u29 29),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),Z5580,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),(R Z6768 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3351,Z7587,Z3351,Z3351⟩⟩,⟨⟨Z1113,Z4767,Z1113,Z1113⟩,⟨Z1958,Z5814,Z1958,Z1958⟩,⟨Z2671,(R (R Z6982 u34 34) u98 98),Z2671,Z2671⟩,⟨Z3542,(R (R Z7751 u34 34) u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3813,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u74 Z1350 74),(R Z5197 u29 29),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6278 u75 75),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7149,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4047,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5413,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2295,(R (R Z6560 u34 34) u98 98),Z2295,Z2295⟩,⟨Z3210,(R (R Z7512 u34 34) u98 98),Z3210,Z3210⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4503,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1818,Z5671,Z1818,Z1818⟩,⟨(R u112 Z2434 112),Z6838,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3427,Z7628,Z3427,Z3427⟩⟩,⟨⟨(R u21 Z1149 21),(R Z4910 u29 29),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1990,Z5864,Z1990,Z1990⟩,⟨Z2774,(R (R Z7000 u34 34) u98 98),Z2774,Z2774⟩,⟨Z3619,(R (R Z7767 u34 34) u98 98),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3672,Z7804,Z158⟩,⟨(R Z1200 u85 85),Z4971,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2019,Z6024,Z2019,Z2019⟩,⟨(R (R Z2834 u115 115) u117 117),Z7036,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z353,Z3856,Z353,Z353⟩,⟨Z1404,(R Z5259 u29 29),Z1404,Z1404⟩,⟨Z2202,Z6396,Z2202,Z2202⟩,⟨Z3077,(R Z7328 u75 75),Z3077,Z3077⟩⟩,⟨⟨(R u74 Z714 74),Z4207,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1604 96),Z5480,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2342,Z6636,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7532,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1017,Z4607,Z1017,Z1017⟩,⟨Z1869,(R Z5733 u29 29),Z1869,Z1869⟩,⟨(R u112 Z2481 112),Z6866,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3465,Z7708,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1242 96),Z5087,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z6116,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2888,Z7088,Z2888,Z2888⟩⟩,⟨⟨Z400,Z3875,Z400,Z400⟩,⟨(R u32 Z1432 32),Z5289,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,(R (R Z6494 u34 34) u98 98),Z2229,Z2229⟩,⟨Z3135,(R (R (R Z7357 u34 34) u75 75) u98 98),Z3135,Z3135⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4311,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1645 96),Z5543,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z6692,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,Z7553,Z3325,Z3325⟩⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),Z4699,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5785,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2646,(R Z6928 u75 75),Z2646,Z2646⟩,⟨Z3515,(R (R Z7739 u34 34) u98 98),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z276,Z3764,Z276,Z276⟩,⟨Z1316,(R Z5146 u29 29),Z1316,Z1316⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨(R u114 Z2989 114),(R (R Z7128 u34 34) u98 98),(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨(R u74 Z501 74),Z3999,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5374,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2260 48),(R (R Z6540 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3180,(R Z7379 u75 75),Z3180,Z3180⟩⟩,⟨⟨Z900,Z4395,Z900,Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5585,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2406 48),(R Z6773 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3384,(R (R Z7591 u34 34) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z1133,Z4775,Z1133,Z1133⟩,⟨Z1970,Z5828,Z1970,Z1970⟩,⟨(R Z2679 u115 115),Z6987,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3557,(R (R Z7755 u34 34) u98 98),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z309,Z3823,Z309,Z309⟩,⟨Z1362,Z5205,Z1362,Z1362⟩,⟨(R Z2157 u34 34),(R Z6288 u75 75),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3035,Z7157,Z3035,Z3035⟩⟩,⟨⟨Z574,(R Z4079 u29 29),Z574,Z574⟩,⟨(R u96 Z1558 96),Z5423,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2306,(R (R Z6565 u34 34) u98 98),Z2306,Z2306⟩,⟨Z3225,Z7516,Z3225,Z3225⟩⟩,⟨⟨Z967,(R Z4519 u29 29),Z967,Z967⟩,⟨(R Z1839 u34 34),Z5704,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u48 Z2457 48),(R (R Z6842 u34 34) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3433,(R (R Z7691 u34 34) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u21 Z1162 21),Z4924,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1998,Z5870,Z1998,Z1998⟩,⟨(R u114 Z2779 114),Z7005,(R u114 Z2779 114),(R u114 Z2779 114)⟩,⟨Z3645,Z7772,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3653,Z7778,(R u65 Z28 65)⟩,⟨Z1180,Z4929,Z1180,Z1180⟩,⟨Z2004,Z5942,Z2004,Z2004⟩,⟨Z2796,Z7011,Z2796,Z2796⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3828,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1374,Z5223,Z1374,Z1374⟩,⟨(R u74 Z2166 74),Z6360,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3050 u115 115),(R Z7309 u75 75),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u74 Z606 74),Z4123,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1577 32),Z5453,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u13 Z2313 13),Z6582,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3236,Z7521,Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z4539 u29 29),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1850,(R Z5713 u29 29),Z1850,Z1850⟩,⟨(R u48 Z2466 48),(R (R Z6847 u34 34) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3443,(R (R Z7696 u34 34) u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z184,Z3680,Z7812,Z184⟩,⟨(R u32 Z1215 32),Z5042,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2024,Z6048,Z2024,Z2024⟩,⟨Z2840,(R Z7059 u75 75),Z2840,Z2840⟩⟩,⟨⟨Z372,Z3862,Z372,Z372⟩,⟨(R Z1411 u75 75),(R Z5264 u29 29),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2208,(R (R Z6410 u34 34) u98 98),Z2208,Z2208⟩,⟨Z3100,(R Z7346 u75 75),Z3100,Z3100⟩⟩,⟨⟨(R u13 Z735 13),Z4227,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u32 Z1628 32),Z5502,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2347 u77 77),Z6656,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7538,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1023,Z4631,Z1023,Z1023⟩,⟨(R (R Z1894 u5 5) u53 53),(R Z5746 u29 29),(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨(R u112 Z2487 112),Z6887,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3496,Z7719,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z260,Z3721,Z260,Z260⟩,⟨Z1254,(R Z5116 u29 29),Z1254,Z1254⟩,⟨(R u48 Z2050 48),Z6136,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,(R (R Z7097 u34 34) u98 98),Z2958,Z2958⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3880,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u96 Z1450 96),Z5305,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2240 u75 75),Z6516,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3155 u117 117),(R Z7362 u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4335,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),Z5557,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),Z6712,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,(R (R Z7578 u34 34) u98 98),Z3333,Z3333⟩⟩,⟨⟨(R u21 Z1096 21),Z4723,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1944,Z5801,Z1944,Z1944⟩,⟨(R (R Z2651 u50 50) u51 51),Z6950,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3524,(R (R Z7744 u34 34) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z287,Z3773,Z287,Z287⟩,⟨Z1337,Z5164,Z1337,Z1337⟩,⟨Z2110,(R (R (R Z6254 u34 34) u75 75) u98 98),Z2110,Z2110⟩,⟨Z2999,(R (R Z7133 u34 34) u98 98),Z2999,Z2999⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4019,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1531 32),Z5386,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2275 112),(R (R Z6546 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3191,(R Z7397 u75 75),Z3191,Z3191⟩⟩,⟨⟨Z920,Z4415,Z920,Z920⟩,⟨(R (R Z1789 u3 3) u51 51),Z5624,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2411 48),Z6812,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,(R (R Z7596 u34 34) u98 98),Z3394,Z3394⟩⟩,⟨⟨(R Z1142 u85 85),Z4848,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1975 u98 98),Z5848,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2754,(R (R Z6993 u34 34) u98 98),Z2754,Z2754⟩,⟨Z3566,(R (R Z7760 u34 34) u98 98),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3660,Z7782,(R u1 Z41 1)⟩,⟨Z1192,Z4933,Z1192,Z1192⟩,⟨Z2010,Z5976,Z2010,Z2010⟩,⟨(R (R Z2809 u51 51) u53 53),Z7017,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z336,Z3832,Z336,Z336⟩,⟨Z1380,Z5234,Z1380,Z1380⟩,⟨(R Z2183 u98 98),Z6371,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3055,(R Z7313 u75 75),Z3055,Z3055⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4151,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u32 Z1581 32),(R Z5460 u29 29),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2326,Z6608,Z2326,Z2326⟩,⟨Z3252,(R (R Z7525 u34 34) u98 98),Z3252,Z3252⟩⟩,⟨⟨Z999,Z4559,Z999,Z999⟩,⟨Z1854,(R Z5721 u29 29),Z1854,Z1854⟩,⟨(R u112 Z2474 112),Z6854,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3449,Z7700,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3686,Z7838,(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z5058,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2028,Z6082,Z2028,Z2028⟩,⟨Z2865,(R Z7065 u75 75),Z2865,Z2865⟩⟩,⟨⟨Z379,Z3868,Z379,Z379⟩,⟨(R u32 Z1418 32),Z5268,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2212,Z6428,Z2212,Z2212⟩,⟨Z3105,(R Z7350 u75 75),Z3105,Z3105⟩⟩,⟨⟨(R u13 Z739 13),Z4243,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u32 Z1633 32),(R Z5534 u29 29),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2351 48),Z6670,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,Z7545,Z3318,Z3318⟩⟩,⟨⟨Z1029,Z4647,Z1029,Z1029⟩,⟨Z1901,Z5757,Z1901,Z1901⟩,⟨(R u114 (R u113 Z2552 113) 114),Z6892,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3503,Z7732,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z264,Z3756,Z264,Z264⟩,⟨Z1281,(R Z5139 u29 29),Z1281,Z1281⟩,⟨(R u112 Z2065 112),Z6152,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7118 u34 34) u98 98),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z488 74),Z3884,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1457 96),Z5331,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),(R (R Z6533 u34 34) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3163,(R Z7370 u75 75),Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4363,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z5565,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),Z6724,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3338,Z7583,Z3338,Z3338⟩⟩,⟨⟨(R u21 Z1102 21),Z4756,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1950 u34 34),Z5811,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u114 Z2667 114),Z6967,(R u114 Z2667 114),(R u114 Z2667 114)⟩,⟨Z3531,(R (R Z7748 u34 34) u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3795,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u74 Z1341 74),Z5193,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2131 u97 97),(R Z6272 u75 75),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3018,Z7138,Z3018,Z3018⟩⟩,⟨⟨Z522,Z4035,Z522,Z522⟩,⟨(R u32 Z1535 32),Z5393,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),(R (R Z6554 u34 34) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3206,Z7493,Z3206,Z3206⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4483,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5649,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2431 112),Z6831,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3422,Z7609,Z3422,Z3422⟩⟩,⟨⟨(R Z1146 u85 85),Z4900,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1987,Z5859,Z1987,Z1987⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6997 u34 34) u98 98),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3616,(R (R Z7764 u34 34) u98 98),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3668,Z7801,Z153⟩,⟨(R Z1197 u85 85),(R Z4941 u29 29),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2016,Z6008,Z2016,Z2016⟩,⟨Z2822,Z7025,Z2822,Z2822⟩⟩,⟨⟨(R Z349 u67 67),Z3853,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1397,Z5249,Z1397,Z1397⟩,⟨Z2193,Z6384,Z2193,Z2193⟩,⟨Z3067,(R Z7321 u75 75),Z3067,Z3067⟩⟩,⟨⟨(R u13 Z679 13),Z4195,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1601 96),Z5473,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2333,Z6624,Z2333,Z2333⟩,⟨Z3261,(R (R Z7529 u34 34) u98 98),Z3261,Z3261⟩⟩,⟨⟨Z1014,Z4583,Z1014,Z1014⟩,⟨(R Z1866 u98 98),(R Z5728 u29 29),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2478 112),Z6861,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3456,Z7704,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3703,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1236 96),Z5064,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z6098,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2870,(R (R Z7085 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨Z385,Z3872,Z385,Z385⟩,⟨(R u32 Z1426 32),Z5275,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,Z6444,Z2223,Z2223⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z7354 u34 34) u75 75) u98 98),(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z743,Z4275,Z743,Z743⟩,⟨(R u32 Z1642 32),(R Z5539 u29 29),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z6684,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,Z7549,Z3322,Z3322⟩⟩,⟨⟨Z1037,Z4679,Z1037,Z1037⟩,⟨(R Z1919 u97 97),Z5767,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u114 (R Z2574 u98 98) 114),(R Z6921 u75 75),(R u114 (R Z2574 u98 98) 114),(R u114 (R Z2574 u98 98) 114)⟩,⟨Z3510,(R (R Z7736 u34 34) u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3761,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z5143 u29 29),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2073 112),Z6162,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,Z7124,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z495 74),Z3979,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R (R Z1513 u77 77) u85 85),Z5362,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u48 Z2254 48),(R (R Z6537 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3168,(R Z7375 u75 75),Z3168,Z3168⟩⟩,⟨⟨Z883,Z4383,Z883,Z883⟩,⟨(R u96 Z1658 96),Z5581,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z6769 u34 34) u75 75) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3357,(R (R Z7588 u34 34) u98 98),Z3357,Z3357⟩⟩,⟨⟨Z1114,Z4769,Z1114,Z1114⟩,⟨Z1959,Z5815,Z1959,Z1959⟩,⟨Z2672,Z6983,Z2672,Z2672⟩,⟨Z3543,(R (R Z7752 u34 34) u98 98),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3817,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u74 Z1353 74),Z5198,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2136,(R Z6280 u75 75),Z2136,Z2136⟩,⟨(R (R Z3025 u51 51) u57 57),Z7150,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4055,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5414,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2300,(R (R Z6561 u34 34) u98 98),Z2300,Z2300⟩,⟨Z3211,Z7513,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4507,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1824,Z5679,Z1824,Z1824⟩,⟨(R u112 Z2435 112),(R (R Z6839 u34 34) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3428,(R (R Z7688 u34 34) u98 98),Z3428,Z3428⟩⟩,⟨⟨(R u21 Z1151 21),Z4921,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1991,Z5865,Z1991,Z1991⟩,⟨Z2775,Z7001,Z2775,Z2775⟩,⟨Z3620,(R (R Z7768 u34 34) u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3674,Z7805,Z159⟩,⟨(R u32 Z1203 32),Z5001,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2020,Z6026,Z2020,Z2020⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7054 u75 75),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z354,Z3857,Z354,Z354⟩,⟨(R Z1407 u75 75),(R Z5260 u29 29),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2203,Z6398,Z2203,Z2203⟩,⟨Z3078,(R Z7330 u75 75),Z3078,Z3078⟩⟩,⟨⟨(R u74 Z715 74),(R Z4211 u29 29),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1605 96),Z5484,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2343 u77 77),Z6640,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7533,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1018,Z4611,Z1018,Z1018⟩,⟨(R Z1870 u98 98),(R Z5738 u29 29),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u112 Z2482 112),Z6867,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3488,Z7710,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3710,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1244 96),(R Z5091 u29 29),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z6120,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2890,Z7090,Z2890,Z2890⟩⟩,⟨⟨Z401,Z3876,Z401,Z401⟩,⟨(R u96 Z1440 96),Z5291,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,(R (R Z6495 u34 34) u98 98),Z2232,Z2232⟩,⟨Z3141,(R (R (R Z7358 u34 34) u75 75) u98 98),Z3141,Z3141⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4315,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1646 96),Z5547,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),Z6696,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,Z7561,Z3326,Z3326⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4707,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1924,Z5788,Z1924,Z1924⟩,⟨Z2647,(R Z6930 u75 75),Z2647,Z2647⟩,⟨Z3517,(R (R Z7740 u34 34) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z277,Z3765,Z277,Z277⟩,⟨Z1325,(R Z5147 u29 29),Z1325,Z1325⟩,⟨Z2084,(R Z6240 u75 75),Z2084,Z2084⟩,⟨(R u114 Z2990 114),(R (R Z7129 u34 34) u98 98),(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨(R u74 Z504 74),Z4003,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5378,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u48 Z2261 48),(R (R Z6541 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3181,(R Z7380 u75 75),Z3181,Z3181⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4399,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨(R u48 Z2407 48),(R (R Z6796 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3385,(R (R Z7592 u34 34) u98 98),Z3385,Z3385⟩⟩,⟨⟨Z1137,Z4779,Z1137,Z1137⟩,⟨(R Z1971 u98 98),Z5832,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2734,Z6988,Z2734,Z2734⟩,⟨Z3559,(R (R Z7756 u34 34) u98 98),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z310,Z3824,Z310,Z310⟩,⟨Z1363,(R Z5211 u29 29),Z1363,Z1363⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z6290 u75 75),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3044,Z7159,Z3044,Z3044⟩⟩,⟨⟨(R Z586 u10 10),Z4091,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1559 96),Z5427,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u13 Z2308 13),(R (R Z6566 u34 34) u98 98),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3228,Z7517,Z3228,Z3228⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z4523 u29 29),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1840 u34 34),Z5706,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u48 Z2458 48),(R (R Z6843 u34 34) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3434,(R (R Z7692 u34 34) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u21 Z1163 21),Z4925,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1999,Z5871,Z1999,Z1999⟩,⟨Z2780,Z7006,Z2780,Z2780⟩,⟨Z3647,Z7774,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3654,Z7779,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1181,Z4930,Z1181,Z1181⟩,⟨Z2006,Z5943,Z2006,Z2006⟩,⟨Z2797,Z7014,Z2797,Z2797⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3829,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1375,(R Z5224 u29 29),Z1375,Z1375⟩,⟨Z2168,(R (R Z6362 u34 34) u98 98),Z2168,Z2168⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R (R Z7310 u34 34) u75 75) u98 98),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z616 u75 75),Z4131,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1578 32),(R Z5455 u29 29),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u13 Z2314 13),Z6602,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3248,(R (R Z7522 u34 34) u98 98),Z3248,Z3248⟩⟩,⟨⟨Z989,(R Z4543 u29 29),Z989,Z989⟩,⟨Z1851,(R Z5715 u29 29),Z1851,Z1851⟩,⟨(R u48 Z2471 48),Z6848,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3445,Z7697,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z185,Z3682,Z7816,Z185⟩,⟨(R u32 Z1216 32),Z5053,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,(R (R Z6061 u34 34) u98 98),Z2025,Z2025⟩,⟨Z2841,(R Z7060 u75 75),Z2841,Z2841⟩⟩,⟨⟨Z375,Z3863,Z375,Z375⟩,⟨(R Z1412 u75 75),(R Z5265 u29 29),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2209,(R (R Z6411 u34 34) u98 98),Z2209,Z2209⟩,⟨Z3101,(R Z7347 u75 75),Z3101,Z3101⟩⟩,⟨⟨(R u13 Z736 13),Z4231,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u32 Z1629 32),Z5505,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2348,Z6660,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7539,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1024,Z4635,Z1024,Z1024⟩,⟨(R (R Z1896 u5 5) u53 53),(R Z5748 u29 29),(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6888,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3498,Z7721,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z261,Z3724,Z261,Z261⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z5127 u29 29),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6140,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,Z7099,Z2959,Z2959⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3881,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1451 96),Z5309,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2241 u75 75),Z6520,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7365 u75 75),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4339,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z5562,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),Z6718,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,Z7579,Z3335,Z3335⟩⟩,⟨⟨(R u21 Z1099 21),Z4727,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1945 u34 34),Z5803,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6952,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3525,(R (R Z7745 u34 34) u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z288,Z3774,Z288,Z288⟩,⟨Z1338,Z5189,Z1338,Z1338⟩,⟨Z2113,(R (R (R Z6255 u34 34) u75 75) u98 98),Z2113,Z2113⟩,⟨Z3005,(R (R Z7134 u34 34) u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4023,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1532 32),Z5388,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2279 112),(R (R Z6548 u34 34) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3192,Z7490,Z3192,Z3192⟩⟩,⟨⟨(R u114 Z922 114),Z4419,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5628,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2428 112),Z6813,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,Z7601,Z3395,Z3395⟩⟩,⟨⟨(R Z1143 u85 85),(R Z4850 u29 29),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1976 u98 98),Z5849,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6994 u34 34) u98 98),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3613,(R (R Z7761 u34 34) u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z3663,Z7783,(R (R Z61 u10 10) u34 34)⟩,⟨Z1193,Z4934,Z1193,Z1193⟩,⟨Z2013,Z5980,Z2013,Z2013⟩,⟨(R (R Z2810 u51 51) u53 53),Z7018,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z342,Z3842,Z342,Z342⟩,⟨Z1388,(R Z5236 u29 29),Z1388,Z1388⟩,⟨Z2189,Z6372,Z2189,Z2189⟩,⟨Z3056,(R Z7316 u75 75),Z3056,Z3056⟩⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),Z4155,(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29)⟩,⟨(R u32 Z1582 32),(R Z5461 u29 29),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2327,Z6612,Z2327,Z2327⟩,⟨Z3258,(R (R Z7526 u34 34) u98 98),Z3258,Z3258⟩⟩,⟨⟨Z1005,Z4567,Z1005,Z1005⟩,⟨Z1863,(R Z5723 u29 29),Z1863,Z1863⟩,⟨(R u112 Z2475 112),Z6856,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3452,Z7701,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3688,Z7844,(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z5061,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2029,Z6084,Z2029,Z2029⟩,⟨Z2866,(R Z7066 u75 75),Z2866,Z2866⟩⟩,⟨⟨Z380,Z3869,Z380,Z380⟩,⟨(R u32 Z1419 32),Z5270,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2214,Z6432,Z2214,Z2214⟩,⟨Z3108,(R Z7351 u75 75),Z3108,Z3108⟩⟩,⟨⟨(R u13 Z740 13),Z4247,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u32 Z1635 32),(R Z5536 u29 29),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2352 48),Z6672,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,Z7546,Z3319,Z3319⟩⟩,⟨⟨Z1031,Z4659,Z1031,Z1031⟩,⟨Z1906,Z5760,Z1906,Z1906⟩,⟨(R u114 (R u113 Z2553 113) 114),Z6894,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3505,(R (R Z7733 u34 34) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z265,Z3758,Z265,Z265⟩,⟨Z1292,(R Z5140 u29 29),Z1292,Z1292⟩,⟨(R u112 Z2067 112),Z6156,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7119,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z489 74),Z3885,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1458 96),Z5336,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),(R (R Z6534 u34 34) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3165,(R Z7371 u75 75),Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4367,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),Z5572,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),Z6729,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3339,Z7584,Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1104 21),(R Z4757 u29 29),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1953,Z5812,Z1953,Z1953⟩,⟨(R u114 Z2669 114),Z6969,(R u114 Z2669 114),(R u114 Z2669 114)⟩,⟨Z3533,(R (R Z7749 u34 34) u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3800,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u74 Z1343 74),Z5195,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6274 u75 75),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7141,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z531,Z4039,Z531,Z531⟩,⟨(R u96 Z1546 96),Z5394,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),(R (R Z6556 u34 34) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3207,Z7497,Z3207,Z3207⟩⟩,⟨⟨Z936,Z4487,Z936,Z936⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5652,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2432 112),Z6833,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3424,Z7611,Z3424,Z3424⟩⟩,⟨⟨Z1147,Z4903,Z1147,Z1147⟩,⟨Z1988,Z5862,Z1988,Z1988⟩,⟨(R u114 Z2771 114),(R (R Z6998 u34 34) u98 98),(R u114 Z2771 114),(R u114 Z2771 114)⟩,⟨Z3617,(R (R Z7765 u34 34) u98 98),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3670,Z7802,Z154⟩,⟨(R Z1198 u85 85),(R Z4955 u29 29),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2017,Z6018,Z2017,Z2017⟩,⟨Z2823,Z7029,Z2823,Z2823⟩⟩,⟨⟨(R Z351 u67 67),Z3854,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1399,Z5257,Z1399,Z1399⟩,⟨Z2198,Z6388,Z2198,Z2198⟩,⟨Z3073,(R (R (R Z7322 u34 34) u75 75) u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u13 Z680 13),Z4199,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1602 96),Z5476,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2335,Z6628,Z2335,Z2335⟩,⟨Z3262,(R (R Z7530 u34 34) u98 98),Z3262,Z3262⟩⟩,⟨⟨Z1015,Z4587,Z1015,Z1015⟩,⟨(R Z1867 u98 98),(R Z5730 u29 29),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u112 Z2479 112),Z6863,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3460,Z7705,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3704,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),Z5068,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z6100,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2873,Z7086,Z2873,Z2873⟩⟩,⟨⟨Z389,Z3873,Z389,Z389⟩,⟨(R u32 Z1430 32),Z5284,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,Z6446,Z2226,Z2226⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z7355 u34 34) u75 75) u98 98),(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z749,Z4299,Z749,Z749⟩,⟨(R u96 Z1643 96),(R Z5540 u29 29),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z6686,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,Z7550,Z3323,Z3323⟩⟩,⟨⟨Z1040,Z4691,Z1040,Z1040⟩,⟨(R (R Z1920 u97 97) u117 117),Z5779,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2628,(R (R (R Z6922 u34 34) u75 75) u98 98),Z2628,Z2628⟩,⟨Z3512,(R (R Z7737 u34 34) u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3762,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1307,(R Z5144 u29 29),Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z6164,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u114 Z2987 114),Z7126,(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨(R u74 Z497 74),Z3983,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1514 u85 85),(R Z5363 u29 29),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2255 48),(R (R Z6538 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3176,(R Z7376 u75 75),Z3176,Z3176⟩⟩,⟨⟨Z894,Z4387,Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5582,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2404 48),(R Z6770 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,(R (R Z7589 u34 34) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z1115,Z4772,Z1115,Z1115⟩,⟨Z1960,Z5816,Z1960,Z1960⟩,⟨Z2673,Z6984,Z2673,Z2673⟩,⟨Z3553,(R (R Z7753 u34 34) u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z300,Z3820,Z300,Z300⟩,⟨Z1355,Z5199,Z1355,Z1355⟩,⟨Z2139,(R Z6282 u75 75),Z2139,Z2139⟩,⟨Z3031,Z7152,Z3031,Z3031⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4063,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5417,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u13 Z2302 13),(R (R Z6562 u34 34) u98 98),(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3222,Z7514,Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4511,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1826,Z5692,Z1826,Z1826⟩,⟨(R u112 Z2436 112),(R (R Z6840 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3430,(R (R Z7689 u34 34) u98 98),Z3430,Z3430⟩⟩,⟨⟨(R u21 Z1160 21),Z4922,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1993,Z5868,Z1993,Z1993⟩,⟨Z2776,Z7002,Z2776,Z2776⟩,⟨Z3642,Z7769,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3675,Z7807,Z160⟩,⟨(R u32 Z1209 32),(R Z5004 u29 29),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z6030,Z2021,Z2021⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7055 u75 75),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z357,Z3859,Z357,Z357⟩,⟨Z1408,(R Z5261 u29 29),Z1408,Z1408⟩,⟨Z2204,Z6400,Z2204,Z2204⟩,⟨Z3080,(R (R (R Z7343 u34 34) u75 75) u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u74 Z716 74),Z4215,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1606 96),Z5487,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2344 u77 77),Z6644,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7534,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1019,Z4615,Z1019,Z1019⟩,⟨Z1871,(R Z5743 u29 29),Z1871,Z1871⟩,⟨(R u112 Z2483 112),Z6870,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3489,Z7711,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z247,Z3712,Z247,Z247⟩,⟨(R u96 Z1245 96),Z5101,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z6128,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2891,Z7091,Z2891,Z2891⟩⟩,⟨⟨Z403,Z3877,Z403,Z403⟩,⟨(R u96 Z1444 96),Z5294,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2237 u75 75),(R (R Z6496 u34 34) u98 98),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3147,(R (R (R Z7359 u34 34) u75 75) u98 98),Z3147,Z3147⟩⟩,⟨⟨(R Z774 u77 77),Z4319,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1647 96),Z5548,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z6698,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,Z7562,Z3327,Z3327⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),Z4711,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨Z1927,Z5792,Z1927,Z1927⟩,⟨Z2648,Z6946,Z2648,Z2648⟩,⟨Z3519,(R (R Z7741 u34 34) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z281,Z3767,Z281,Z281⟩,⟨(R Z1333 u10 10),Z5156,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6244 u75 75),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2991,(R (R Z7130 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4007 u29 29),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R (R Z1518 u77 77) u85 85),Z5379,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u112 Z2269 112),(R (R Z6542 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3182,(R Z7384 u75 75),Z3182,Z3182⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4403,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1770,Z5597,Z1770,Z1770⟩,⟨(R u48 Z2408 48),Z6807,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3386,(R (R Z7593 u34 34) u98 98),Z3386,Z3386⟩⟩,⟨⟨Z1138,Z4789,Z1138,Z1138⟩,⟨(R Z1972 u98 98),Z5833,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2748,Z6990,Z2748,Z2748⟩,⟨Z3560,(R (R Z7757 u34 34) u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z320,Z3825,Z320,Z320⟩,⟨Z1369,Z5212,Z1369,Z1369⟩,⟨(R Z2159 u10 10),Z6349,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3046 u115 115) u121 121),Z7167,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R Z588 u10 10),Z4107,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1560 96),Z5429,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u13 Z2310 13),(R (R Z6567 u34 34) u98 98),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3229,Z7518,Z3229,Z3229⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z4527 u29 29),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1841 u34 34),Z5707,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u48 Z2461 48),(R (R Z6844 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3436,(R (R Z7693 u34 34) u98 98),Z3436,Z3436⟩⟩,⟨⟨(R u21 Z1164 21),(R Z4926 u29 29),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2000,Z5872,Z2000,Z2000⟩,⟨(R Z2784 u117 117),Z7007,(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3649,Z7775,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38788 ok38788)
