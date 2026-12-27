import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s35861 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 810731500307120152) (lf 548875) (lf 548875)) (node (lf 2751766537) (lf 9298276005921082507318) (lf 2751766537) (lf 2751766537)) (node (lf 114912858300559) (lf 9224110701968642834440) (lf 114912858300559) (lf 114912858300559)) (lf 136905775440055)) (node (node (lf 9887797121271134789642) (lf 131953475477556) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3557072917) (lf 1157503178686709768) (lf 3557072917) (lf 3557072917)) (node (lf 52232641470535) (lf 693632409685622798) (lf 52232641470535) (lf 52232641470535)) (lf 1153061708849987774)) (node (node (lf 46732801187861) (lf 6641584554839210524696) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 141301337702420) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 1098987168514752532) (lf 138003407790235) (lf 138003407790235)) (lf 3162407)) (node (node (lf 121506572230797) (lf 7379517376979811090472) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486189767) (lf 1157536168196784198) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990887) (lf 9224281855247157641254) (lf 1990887) (lf 1990887)) (lf 3195235))) (node (node (node (lf 1171591) (lf 954848888547205148) (lf 1171591) (lf 1171591)) (node (lf 12483674284) (lf 1080981571735568456) (lf 12483674284) (lf 12483674284)) (node (lf 5436448785) (lf 5682236762817187397644) (lf 5436448785) (lf 5436448785)) (lf 136905775554777)) (node (node (lf 1171471) (lf 1135020364117164099) (lf 1171471) (lf 1171471)) (node (lf 7986470967) (lf 725157614727577612) (lf 7986470967) (lf 7986470967)) (node (lf 135804116164807) (lf 6125057700878335901710) (lf 135804116164807) (lf 135804116164807)) (lf 3285391)) (node (node (lf 14429905031) (lf 1080950782456741916) (lf 14429905031) (lf 14429905031)) (node (lf 17114325175) (lf 1157516374034399258) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 9224110711864247484442) (lf 14832853197) (lf 14832853197)) (lf 3522871)) (node (node (lf 12819095695) (lf 1117024660526923820) (lf 12819095695) (lf 12819095695)) (node (lf 4899528713) (lf 1157560357721391178) (lf 4899528713) (lf 4899528713)) (node (lf 24428642348) (lf 9224471026222716846154) (lf 24428642348) (lf 24428642348)) (lf 3162479))) (node (node (node (lf 110510650499205) (lf 927833887450095656) (lf 110510650499205) (lf 110510650499205)) (node (lf 846773498580074636) (lf 1080983771161509966) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1522263958689046594) (lf 6051225687487578062860) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 139105067229371)) (node (node (lf 113810124972175) (lf 6420169578360718196752) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639129) (lf 141296773791758) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 9224263827654508593166) (lf 14564384969) (lf 14564384969)) (lf 3293453)) (node (node (lf 1269787) (lf 9297996768450533867548) (lf 1269787) (lf 1269787)) (node (lf 2105533) (lf 1157562553523453978) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 9002956948562189631514) (lf 8523604047) (lf 8523604047)) (lf 3244363)) (node (node (lf 95119098552453) (lf 1080983769014026286) (lf 95119098552453) (lf 95119098552453)) (node (lf 119860593524939) (lf 7453115184498247565320) (lf 119860593524939) (lf 119860593524939)) (lf 16846315731) (lf 3342711))) (node (node (node (lf 1812062219) (lf 1135001672419401772) (lf 1812062219) (lf 1812062219)) (node (lf 11879702697) (lf 1117024663345496150) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369429) (lf 7748380185467472363532) (lf 48933972369429) (lf 48933972369429)) (lf 139105067245789)) (node (node (lf 82209907429036952849072140) (lf 7527172381168909221904) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1126004373065261210) (lf 1098966829294845966) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072629275) (lf 1125984577425457172) (lf 67626072629275) (lf 67626072629275)) (lf 3244315)) (node (node (lf 102815008776339) (lf 9297996769550045495326) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369576581) (lf 1157562554194542628) (lf 15369576581) (lf 15369576581)) (node (lf 1827025) (lf 7748542328248197529636) (lf 1827025) (lf 1827025)) (lf 3408215)) (node (node (lf 127005338443943) (lf 1117024661063794740) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027432077) (lf 1107960283042840584) (lf 14027432077) (lf 14027432077)) (lf 9298276040563618382004) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 1134990677303123992) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 8043708259921224646714) (lf 101716168335525) (lf 101716168335525)) (node (lf 122609439694991) (lf 9076545756577952743432) (lf 122609439694991) (lf 122609439694991)) (lf 140204310192311)) (node (node (lf 95118293082253) (lf 963870381587324982) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568025198314593222676) (lf 747686057956655112) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856315822162) (lf 909805195020632078) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1056889)) (node (node (lf 10671562899) (lf 7822230218754297856024) (lf 10671562899) (lf 10671562899)) (node (lf 4228309039) (lf 141303619682324) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029609626) (lf 1098989367538040852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863)) (node (node (lf 8117414157133615939724) (lf 1080973873006575656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007083520135) (lf 1157540566243360838) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876133) (lf 9224471006431507546150) (lf 1876133) (lf 1876133)) (lf 3342691))) (node (node (node (lf 1630343) (lf 1116978477548462108) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 1080977173957427276) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 7453124193896525578252) (lf 14027448521) (lf 14027448521)) (lf 1153058410315284664)) (node (node (lf 43432789811215) (lf 131955757334595) (lf 43432789811215) (lf 43432789811215)) (node (lf 16577405111) (lf 738678858970333196) (lf 16577405111) (lf 16577405111)) (node (lf 14967038151) (lf 9002749776382260445198) (lf 14967038151) (lf 14967038151)) (lf 3350935)) (node (node (lf 963870386017157254) (lf 7600842270470639566876) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 516145) (lf 1157533966220705818) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 9002758790178584969242) (lf 16980353237) (lf 16980353237)) (lf 3375425)) (node (node (lf 270365) (lf 7896026214343152943150) (lf 270365) (lf 270365)) (node (lf 13490512009) (lf 1108000967859552338) (lf 13490512009) (lf 13490512009)) (node (lf 24562876494) (lf 9224480037820018114642) (lf 24562876494) (lf 24562876494)) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 1134999473396146216) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702671) (lf 1135039061318139982) (lf 11879702671) (lf 11879702671)) (node (lf 118211795902611) (lf 7748326142271943819276) (lf 118211795902611) (lf 118211795902611)) (lf 1144052860663513306)) (node (node (lf 113811198828687) (lf 1080949682139791376) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622837) (lf 738678859104550926) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 9224281842053018107918) (lf 16711885013) (lf 16711885013)) (lf 3440913)) (node (node (lf 50029725442059) (lf 9150566931048665137180) (lf 50029725442059) (lf 50029725442059)) (node (lf 1450145) (lf 891802894830452772) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 9224480007033692536858) (lf 17114587355) (lf 17114587355)) (lf 3440975)) (node (node (lf 1026919682631073957) (lf 9372062977818008420398) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1679437) (lf 6051171642093026263048) (lf 1679437) (lf 1679437)) (lf 68727597867061) (lf 3506553))) (node (node (node (lf 15944059559947) (lf 900815587818102830) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879686289) (lf 1117024663613931610) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230546) (lf 7453376395475658784780) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9445872513900345000124)) (node (node (lf 114908697059465) (lf 1080977169930895376) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107771) (lf 1157562552718147598) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 945846087204503572) (lf 138003542139091) (lf 138003542139091)) (lf 3375389)) (node (node (lf 981871590655615122) (lf 1080977170870419486) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 15369674885) (lf 1157533967026012198) (lf 15369674885) (lf 15369674885)) (node (lf 1810641) (lf 9002956954059747770404) (lf 1810641) (lf 1810641)) (lf 3391835)) (node (node (lf 127005875364007) (lf 9372062981116543303732) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 7305604282303086018568) (lf 44535523139655) (lf 44535523139655)) (lf 2023543) (lf 756683906732064784)))) (node (node (node (node (lf 1122437) (lf 774704902311346204) (lf 1122437) (lf 1122437)) (node (lf 101716168319113) (lf 9298122885732774887482) (lf 101716168319113) (lf 101716168319113)) (node (lf 936862535504150670) (lf 7748542312855034740744) (lf 936862535504150670) (lf 936862535504150670)) (lf 9372063017957968232630)) (node (node (lf 112710479093893) (lf 954865381221621818) (lf 112710479093893) (lf 112710479093893)) (node (lf 1098981675520925860) (lf 1157536164036034568) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804250415315) (lf 6051225688587089690638) (lf 135804250415315) (lf 135804250415315)) (lf 2105585)) (node (node (lf 14429659271) (lf 7527109335172172431384) (lf 14429659271) (lf 14429659271)) (node (lf 8523341871) (lf 141304022384660) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 1108019656671526932) (lf 6241869901) (lf 6241869901)) (lf 3195187)) (node (node (lf 10551960966121102983182) (lf 1080980470076440616) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 127008023044231) (lf 1157560357452955718) (lf 127008023044231) (lf 127008023044231)) (node (lf 135255433986214) (lf 9224281872839343685702) (lf 135255433986214) (lf 135255433986214)) (lf 3260777))) (node (node (node (lf 40133852274697) (lf 131951999082526) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068316686594672459788) (lf 1117024662674407500) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16174948557) (lf 693631310173995020) (lf 16174948557) (lf 16174948557)) (lf 2056315)) (node (node (lf 43433863536651) (lf 1135026961187029059) (lf 43433863536651) (lf 43433863536651)) (node (lf 1107989974287311014) (lf 909815644810723340) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401685) (lf 7453232281387094294542) (lf 5973401685) (lf 5973401685)) (lf 3514795)) (node (node (lf 48929945329673) (lf 7379508363183486566428) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564861) (lf 1157536165243994138) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 7748524308352129875994) (lf 16980353181) (lf 16980353181)) (lf 3547567)) (node (node (lf 1319065) (lf 8043708253324154880046) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 1157560360539963508) (lf 1663051) (lf 1663051)) (lf 17181843664) (lf 3277173))) (node (node (node (lf 7379382255801213173892) (lf 837764093187670060) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105015105872015) (lf 9150566961834990714964) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953375891) (lf 7305649320498383061004) (lf 120410953375891) (lf 120410953375891)) (lf 1144052310303523002)) (node (node (lf 927837191354318991) (lf 1080950781651435536) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1531963) (lf 747675612126429198) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 9076897040647423164430) (lf 16711884953) (lf 16711884953)) (lf 3277077)) (node (node (lf 50031738707979) (lf 6641584558137745408030) (lf 50031738707979) (lf 50031738707979)) (node (lf 581699) (lf 945846092506480676) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 9002758795676143108132) (lf 14967038111) (lf 14967038111)) (lf 3195219)) (node (node (lf 1368103) (lf 7822347327737772490804) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 9076437670186895654920) (lf 51132458688525) (lf 51132458688525)) (lf 1675407239156768820) (lf 3244411))) (node (node (node (lf 42333143932939) (lf 1116988373153112110) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686353) (lf 1135043461646352504) (lf 16174686353) (lf 16174686353)) (node (lf 14832804051) (lf 9224263826554996965388) (lf 14832804051) (lf 14832804051)) (lf 8523833463)) (node (node (lf 7674638256168252850312) (lf 6641530511643681980440) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107381) (lf 141298250317844) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 891803990382395412) (lf 122610245066955) (lf 122610245066955)) (lf 3490079)) (node (node (lf 1286173) (lf 1135039058096914462) (lf 1286173) (lf 1286173)) (node (lf 125358554284164) (lf 1157540564095877158) (lf 125358554284164) (lf 125358554284164)) (node (lf 2105561) (lf 9224471005331995918372) (lf 2105561) (lf 2105561)) (lf 3375457)) (node (node (lf 1035927981128999046) (lf 7896134305132256542774) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5302214727) (lf 9076491713382424199176) (lf 5302214727) (lf 5302214727)) (lf 69826975031351) (lf 918813493921603600)))) (node (node (node (node (lf 9597689991) (lf 837755297094647836) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 1117024661466447930) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712209) (lf 9076743914961557405704) (lf 1712209) (lf 1712209)) (lf 2039929)) (node (node (lf 918820095555379332) (lf 1117002666804314179) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1098981675520925860) (lf 1157559253780561928) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16577667287) (lf 7748326143371455447054) (lf 16577667287) (lf 16577667287)) (lf 3219847)) (node (node (lf 14429905043) (lf 6420178592157042720796) (lf 14429905043) (lf 14429905043)) (node (lf 12819325087) (lf 1157515274522755098) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 7453223280784909303834) (lf 8389369933) (lf 8389369933)) (lf 3326259)) (node (node (lf 10671579279) (lf 1135039058768003112) (lf 10671579279) (lf 10671579279)) (node (lf 1035945575462789254) (lf 1157540566511796298) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 24159780904) (lf 9002956974950468698186) (lf 24159780904) (lf 24159780904)) (lf 3195245))) (node (node (node (lf 110510650499207) (lf 810740296400142376) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611185293) (lf 1080981572138221646) (lf 11611185293) (lf 11611185293)) (node (lf 16174948497) (lf 909804095509004300) (lf 16174948497) (lf 16174948497)) (lf 69827243499579)) (node (node (lf 9961593105863934074890) (lf 1135043453861691459) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639529) (lf 1157559254048997388) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 9224119712466432475150) (lf 8120901717) (lf 8120901717)) (lf 3211529)) (node (node (lf 14563877001) (lf 9150395794262824747036) (lf 14563877001) (lf 14563877001)) (node (lf 2105535) (lf 1157559254988521498) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 7748542322750639390746) (lf 6376087583) (lf 6376087583)) (lf 3260743)) (node (node (lf 160531650773029) (lf 9371873826633658515502) (lf 160531650773029) (lf 160531650773029)) (node (lf 12175202411205714526218) (lf 630578715964833800) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16846332147) (lf 3211639))) (node (node (node (lf 7379454317793767399556) (lf 954857684640227372) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288703017) (lf 9298276022413756923988) (lf 3288703017) (lf 3288703017)) (node (lf 1089988771796639890) (lf 9076536751577721241612) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 8389615677)) (node (node (lf 26939175854093) (lf 7379481334988652527632) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845873339) (lf 909815644944941070) (lf 16845873339) (lf 16845873339)) (node (lf 51133398212635) (lf 909811792090447892) (lf 51133398212635) (lf 51133398212635)) (lf 3408153)) (node (node (lf 120407194837147) (lf 7379481342685233922078) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369609417) (lf 1157559255659610148) (lf 15369609417) (lf 15369609417)) (node (lf 778329) (lf 7748524313849688014884) (lf 778329) (lf 778329)) (lf 3342675)) (node (node (lf 161631833489447) (lf 9150539922645040398388) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912724082829) (lf 747672307484491784) (lf 114912724082829) (lf 114912724082829)) (lf 136905641205973) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 900818886352986164) (lf 42334217805837) (lf 42334217805837)) (node (lf 20535787572) (lf 141304022384673) (lf 20535787572) (lf 20535787572)) (node (lf 16443482325) (lf 9224281840953506480140) (lf 16443482325) (lf 16443482325)) (lf 140204578889919)) (node (node (lf 14161240211) (lf 7895909108658213191704) (lf 14161240211) (lf 14161240211)) (node (lf 12685058221) (lf 141300532297748) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 1107976775717404692) (lf 122610245001371) (lf 122610245001371)) (lf 3227941)) (node (node (lf 85837127663781805736280084) (lf 1080958479843557416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468216364308684866) (lf 1157562554328760358) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 9445732885817342951584) (lf 9002902911963730853926) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3490145)) (node (node (lf 2751782949) (lf 1080983769550897206) (lf 2751782949) (lf 2751782949)) (node (lf 6375989319) (lf 7453223270889304653832) (lf 6375989319) (lf 6375989319)) (lf 1684415537855774774) (lf 1134986279256612880))))) (node (node (node (node (node (lf 17314627594) (lf 837753098071392280) (lf 17314627594) (lf 17314627594)) (node (lf 3288670217) (lf 1080973874214535226) (lf 3288670217) (lf 3288670217)) (node (lf 114912858267791) (lf 7453232278088559411208) (lf 114912858267791) (lf 114912858267791)) (lf 136905775308983)) (node (node (lf 86321394720901) (lf 1116991671687995444) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852171301) (lf 88519813005320) (lf 7852171301) (lf 7852171301)) (node (lf 65426781003847) (lf 738668406630416398) (lf 65426781003847) (lf 65426781003847)) (lf 2105473)) (node (node (lf 1243022086335823893) (lf 1080956279746527256) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16980091037) (lf 134148203487252) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675210) (lf 1107994367903711252) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211559)) (node (node (lf 846764701413228684) (lf 1080963977401778216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 113812943986823) (lf 945864778902454305) (lf 113812943986823) (lf 113812943986823)) (node (lf 16242229476) (lf 9002956955159259398182) (lf 16242229476) (lf 16242229476)) (lf 3228003))) (node (node (node (lf 11208351879) (lf 963856087936163868) (lf 11208351879) (lf 11208351879)) (node (lf 1425580) (lf 1080983770758856776) (lf 1425580) (lf 1425580)) (node (lf 5436416017) (lf 6051171644292049518604) (lf 5436416017) (lf 5436416017)) (lf 136905775554745)) (node (node (lf 25839664226315) (lf 1117009263874179139) (lf 25839664226315) (lf 25839664226315)) (node (lf 7986405415) (lf 88520081440780) (lf 7986405415) (lf 7986405415)) (node (lf 14430134471) (lf 7305649321597894688782) (lf 14430134471) (lf 14430134471)) (lf 3293443)) (node (node (lf 819742003801768070) (lf 6641584557038233780252) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 12819226783) (lf 891797393312587802) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 7305658335394219212826) (lf 16980353243) (lf 16980353243)) (lf 3359035)) (node (node (lf 14966579343) (lf 1144046258291195948) (lf 14966579343) (lf 14966579343)) (node (lf 5436416009) (lf 1157562556744679498) (lf 5436416009) (lf 5436416009)) (node (lf 24428249132) (lf 9224480033421971603530) (lf 24428249132) (lf 24428249132)) (lf 3211631))) (node (node (node (lf 92919001325701) (lf 963862685005930536) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 9298140911126400680014) (lf 1433647) (lf 1433647)) (node (lf 1522266157712302146) (lf 6125012663782550487052) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 139105067032763)) (node (node (lf 113811198713999) (lf 6641530507245635469328) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622839) (lf 725164211931660302) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 7748542316153569624078) (lf 16711885015) (lf 16711885015)) (lf 3326221)) (node (node (lf 17044376608779) (lf 7527172387765978988572) (lf 17044376608779) (lf 17044376608779)) (node (lf 1515697) (lf 1157516374705487908) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 9076743924857162055706) (lf 8523603999) (lf 8523603999)) (lf 3260747)) (node (node (lf 125905692598437) (lf 1117024660661141550) (lf 125905692598437) (lf 125905692598437)) (node (lf 13826097355) (lf 7748263089678137262088) (lf 13826097355) (lf 13826097355)) (lf 1126035163149394130) (lf 3375481))) (node (node (node (lf 5033287691) (lf 1144008871808360492) (lf 5033287691) (lf 5033287691)) (node (lf 11879702673) (lf 1135039061855010902) (lf 11879702673) (lf 11879702673)) (node (lf 51132995624981) (lf 9002758782482003574796) (lf 51132995624981) (lf 51132995624981)) (lf 139105067245757)) (node (node (lf 82209907429036952849055752) (lf 7600959357463881646096) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548349) (lf 1157559254183215118) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 747687700647411732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277083)) (node (node (lf 120409073901723) (lf 7600959365160463040542) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369674957) (lf 891803990382395425) (lf 15369674957) (lf 15369674957)) (node (lf 2105567) (lf 9002920925262728740900) (lf 2105567) (lf 2105567)) (lf 3424599)) (node (node (lf 127005875314855) (lf 1135039059573309492) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832738445) (lf 1125974681820758024) (lf 14832738445) (lf 14832738445)) (lf 9150688575524852891828) (lf 3506559)))) (node (node (node (node (lf 9798992004) (lf 1143997876692082712) (lf 9798992004) (lf 9798992004)) (node (lf 92919941079177) (lf 9298086856935755857978) (lf 92919941079177) (lf 92919941079177)) (node (lf 122609439662223) (lf 9224119709167897591816) (lf 122609439662223) (lf 122609439662223)) (lf 135805189939383)) (node (node (lf 112710479126669) (lf 131953609695286) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025317) (lf 747672313591545864) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856315822150) (lf 945833992576466958) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 2105599)) (node (node (lf 12282175635) (lf 8043591147639215128600) (lf 12282175635) (lf 12282175635)) (node (lf 4228309023) (lf 135250735710228) (lf 4228309023) (lf 4228309023)) (node (lf 9224362949183415074970) (lf 1107996566926999572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326247)) (node (node (lf 990895282853224588) (lf 1080976072029863976) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127008023109831) (lf 1098987171535028294) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 7748542346939895201862) (lf 16577781959) (lf 16577781959)) (lf 3178857))) (node (node (node (lf 13356032135) (lf 1134992876326379548) (lf 13356032135) (lf 13356032135)) (node (lf 3288702989) (lf 1080980472492359756) (lf 3288702989) (lf 3288702989)) (node (lf 16174948559) (lf 7748272099076415275020) (lf 16174948559) (lf 16174948559)) (lf 9445854497302812229816)) (node (node (lf 43433863553039) (lf 1117010363385823299) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292327) (lf 1157515273583230988) (lf 12819292327) (lf 12819292327)) (node (lf 16577650887) (lf 9076536752677232869390) (lf 16577650887) (lf 16577650887)) (lf 3416479)) (node (node (lf 963870386419859590) (lf 7822203199355556839452) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 499761) (lf 909811792090505242) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 9076545766473557393434) (lf 14832803997) (lf 14832803997)) (lf 3408193)) (node (node (lf 270361) (lf 9150404811357684154414) (lf 270361) (lf 270361)) (node (lf 14027399305) (lf 1157560358258262098) (lf 14027399305) (lf 14027399305)) (lf 24562876462) (lf 3309935))) (node (node (node (lf 110512261177481) (lf 1144006672785104936) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819226791) (lf 1144046260572897358) (lf 12819226791) (lf 12819226791)) (node (lf 133605361361107) (lf 9002704739286475030540) (lf 133605361361107) (lf 133605361361107)) (lf 1144052860663513274)) (node (node (lf 783713206245908614) (lf 7379409277394614468624) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416524441) (lf 1157515273717448718) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 9002956941965119864846) (lf 14564368537) (lf 14564368537)) (lf 3457297)) (node (node (lf 50031738724379) (lf 1117024659453181980) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105521) (lf 909817295487451172) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 7305658340891777351716) (lf 14967070879) (lf 14967070879)) (lf 3244369)) (node (node (lf 1026915284316102788) (lf 7822239241346715402292) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5436448843) (lf 6124958618387998687240) (lf 5436448843) (lf 5436448843)) (lf 66528305913909) (lf 3539321))) (node (node (node (lf 24740152582155) (lf 954858784151855150) (lf 24740152582155) (lf 24740152582155)) (node (lf 16174686381) (lf 1135039062123446362) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262711230484) (lf 7748524300655548481548) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1153060609606779068)) (node (node (lf 6493974569610265067656) (lf 9371873810140984098832) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107765) (lf 88521021014036) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439131) (lf 1098968476816801812) (lf 121510733439131) (lf 121510733439131)) (lf 3391773)) (node (node (lf 981886983952629915) (lf 9371873817837565493278) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125358554317000) (lf 909818394999078950) (lf 125358554317000) (lf 125358554317000)) (node (lf 2105565) (lf 9076743930354720194596) (lf 2105565) (lf 2105565)) (lf 3490139)) (node (node (lf 127005338427527) (lf 8043618185729653817398) (lf 127005338427527) (lf 127005338427527)) (node (lf 5436465227) (lf 7453178234893030866952) (lf 5436465227) (lf 5436465227)) (lf 69827109511255) (lf 774698305241579536)))) (node (node (node (node (lf 11074117765) (lf 783712101566103580) (lf 11074117765) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 9371909862027747311674) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 999913480378728590) (lf 9076707886164538376200) (lf 999913480378728590) (lf 999913480378728590)) (lf 9150697582724241866934)) (node (node (lf 112711552835717) (lf 1116994970222878778) (lf 112711552835717) (lf 112711552835717)) (node (lf 134153036562613) (lf 945844441561317384) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384979) (lf 6125012664882062114830) (lf 14564384979) (lf 14564384979)) (lf 3162371)) (node (node (lf 14429905049) (lf 8043699234030272217112) (lf 14429905049) (lf 14429905049)) (node (lf 8523341855) (lf 738675003700289562) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 1126034055449444372) (lf 8389369947) (lf 8389369947)) (lf 3227955)) (node (node (lf 10551960982613844549658) (lf 1080981569588084776) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1035945575865450695) (lf 1126008769299300422) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8120770601) (lf 9002956972751445442630) (lf 8120770601) (lf 8120770601)) (lf 3309929))) (node (node (node (lf 40134926016521) (lf 1116979577060089886) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686309) (lf 1135039061183922252) (lf 11879686309) (lf 11879686309)) (node (lf 14027432081) (lf 738667307118788620) (lf 14027432081) (lf 14027432081)) (lf 69827377979483)) (node (node (lf 43433863667727) (lf 136355548954691) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655833) (lf 945844441829752844) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 7748380186566983991310) (lf 5973401673) (lf 5973401673)) (lf 3547567)) (node (node (lf 10330573028833030774804) (lf 7822230220953321111580) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1564857) (lf 945844442769276954) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 9002902905366661087258) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 1319057) (lf 1080977171944161326) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 1157562559563251828) (lf 50033081294923) (lf 50033081294923)) (lf 17181843632) (lf 3309941))) (node (node (node (lf 7379454313395251101828) (lf 900814488306475052) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855780697969049742) (lf 9298140914424935563348) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 133605361344659) (lf 7453223273088327909388) (lf 133605361344659) (lf 133605361344659)) (lf 2072701)) (node (node (lf 927837191354310790) (lf 6641584550441164013584) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8254873627) (lf 1157516373229092878) (lf 8254873627) (lf 8254873627)) (node (lf 9150562459341049888920) (lf 738675003700232212) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3293461)) (node (node (lf 10404224882845128286218) (lf 7379454321087469649950) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 614467) (lf 945846090358997028) (lf 614467) (lf 614467)) (node (lf 17114587343) (lf 9076545771971115532324) (lf 17114587343) (lf 17114587343)) (lf 3227987)) (node (node (lf 30239724216359) (lf 1080977172346814516) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167996941) (lf 9224011622776840503304) (lf 5167996941) (lf 5167996941)) (lf 1675405039931916340) (lf 3277179))) (node (node (node (lf 24740957921293) (lf 1144009971319988270) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959873589) (lf 1144050660901109880) (lf 3959873589) (lf 3959873589)) (node (lf 134705007206611) (lf 7748542315054057996300) (lf 134705007206611) (lf 134705007206611)) (lf 8523833439)) (node (node (lf 7674638256168252833928) (lf 6862891440528599253016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107373) (lf 91270269943828) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 909818389160312852) (lf 138003676356819) (lf 138003676356819)) (lf 3522847)) (node (node (lf 15944730714125) (lf 1144046257351671838) (lf 15944730714125) (lf 15944730714125)) (node (lf 125358554316932) (lf 1098969579348983846) (lf 125358554316932) (lf 125358554316932)) (node (lf 1777825) (lf 9224480012531250675748) (lf 1777825) (lf 1777825)) (lf 3408225)) (node (node (lf 1035927981531652230) (lf 1080977172481032246) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 43435743043599) (lf 9224065665972369047560) (lf 43435743043599) (lf 43435743043599)) (lf 1684415537923154006) (lf 954842291477438480)))) (node (node (node (node (lf 1122439) (lf 900805692213452828) (lf 1122439) (lf 1122439)) (node (lf 828759099802173576) (lf 1135039059975962682) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436465225) (lf 9224317867551502254088) (lf 5436465225) (lf 5436465225)) (lf 8121147509)) (node (node (lf 918828891648401540) (lf 1135017065582231619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 1107974028146950152) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 9002704740385986658318) (lf 122609976631495) (lf 122609976631495)) (lf 3227907)) (node (node (lf 12282224775) (lf 6641539521041959993372) (lf 12282224775) (lf 12282224775)) (node (lf 17114325179) (lf 747682203089248282) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 7748371185964799000602) (lf 6241755165) (lf 6241755165)) (lf 3391797)) (node (node (lf 12819095707) (lf 1144046258022760488) (lf 12819095707) (lf 12819095707)) (node (lf 1035945575865442438) (lf 1098989370558283850) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 197920146653224) (lf 9076743951245441122378) (lf 197920146653224) (lf 197920146653224)) (lf 3244397))) (node (node (node (lf 110512261111943) (lf 819747495654899752) (lf 110512261111943) (lf 110512261111943)) (node (lf 12684992653) (lf 9150548944137946316878) (lf 12684992653) (lf 12684992653)) (node (lf 1728595) (lf 945832893064839180) (lf 1728595) (lf 1728595)) (lf 1702429936701104218)) (node (node (lf 9961593105864873598986) (lf 1144050653250650179) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639513) (lf 1157560353560641548) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 7453376396575170412558) (lf 8120901705) (lf 8120901705)) (lf 3293449)) (node (node (lf 14564139161) (lf 9371756723147742019612) (lf 14564139161) (lf 14564139161)) (node (lf 1548473) (lf 1107974029354909722) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 9002920919765170602010) (lf 6376054863) (lf 6376054863)) (lf 3293511)) (node (node (lf 160532187643941) (lf 1080981569990737966) (lf 160532187643941) (lf 160532187643941)) (node (lf 12175256454401242972170) (lf 5682227753418909384712) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 16443662547) (lf 3228023))) (node (node (node (lf 1006739467) (lf 963864884029186092) (lf 1006739467) (lf 1006739467)) (node (lf 3288702993) (lf 1080983771698380886) (lf 3288702993) (lf 3288702993)) (node (lf 1089990970819895442) (lf 9224110704167666089996) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 8389566557)) (node (node (lf 26939175854089) (lf 1080959577744588816) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819325083) (lf 1157536164438687758) (lf 12819325083) (lf 12819325083)) (node (lf 67626072694859) (lf 945840589646282772) (lf 67626072694859) (lf 67626072694859)) (lf 3424537)) (node (node (lf 102814874558611) (lf 1080959578684112926) (lf 102814874558611) (lf 102814874558611)) (node (lf 13758963845) (lf 1107975679092113444) (lf 13758963845) (lf 13758963845)) (node (lf 106390194915959185433296928) (lf 9002902910864219226148) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391829)) (node (node (lf 161631833538599) (lf 9150548929844295155764) (lf 161631833538599) (lf 161631833538599)) (node (lf 14832738507) (lf 909801896485748744) (lf 14832738507) (lf 14832738507)) (lf 136905641074869) (lf 3416479))) (node (node (node (lf 9887652997286160605194) (lf 927840484519862324) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 20535787574) (lf 725156514947497992) (lf 20535787574) (lf 20535787574)) (node (lf 1098999269854716114) (lf 9002956940865608237068) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1153061709118619870)) (node (node (lf 29139004497941) (lf 8043483061248158040088) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 111061479538708) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855819) (lf 1125991174495322132) (lf 138003407855819) (lf 138003407855819)) (lf 3260709)) (node (node (lf 85837127663781805736280076) (lf 6715398561528040243240) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762355195970) (lf 909835981346619425) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2900034) (lf 9224263840848648126502) (lf 2900034) (lf 2900034)) (lf 3514795)) (node (node (lf 2751782921) (lf 9298140897932261146678) (lf 2751782921) (lf 2751782921)) (node (lf 5302181903) (lf 7748371176069194350600) (lf 5302181903) (lf 5302181903)) (lf 140204444672215) (lf 702645109250031640))))) (node (node (node (node (node (lf 1106053) (lf 131951596429336) (lf 1106053) (lf 1106053)) (node (lf 3825541129) (lf 8043699252721969889338) (lf 3825541129) (lf 3825541129)) (node (lf 122609439695047) (lf 7748380183268449107976) (lf 122609439695047) (lf 122609439695047)) (lf 135805995245751)) (node (node (lf 95117487743109) (lf 1135006070465912884) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852171285) (lf 141296371138568) (lf 7852171285) (lf 7852171285)) (node (lf 103367511432038939215151174) (lf 747675606019375118) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1056895)) (node (node (lf 1243039680132481045) (lf 7527055291976643887128) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228341815) (lf 134151224066068) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 1126008766681628692) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227943)) (node (node (lf 990879889489084556) (lf 9150404808059149271080) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023060679) (lf 945864784204152902) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007269) (lf 9076743931454231822374) (lf 2007269) (lf 2007269)) (lf 3260771))) (node (node (node (lf 13355835527) (lf 981870486714081308) (lf 13355835527) (lf 13355835527)) (node (lf 1523884) (lf 1135039060915486792) (lf 1523884) (lf 1523884)) (node (lf 12396576851988690042896) (lf 6124958620587021942796) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 136905641107641)) (node (node (lf 43431850270731) (lf 1135023662652096579) (lf 43431850270731) (lf 43431850270731)) (node (lf 11437512784544570728486) (lf 141296639574028) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16577650899) (lf 7453223274187839537166) (lf 16577650899) (lf 16577650899)) (lf 3318163)) (node (node (lf 963857191877623942) (lf 7379454319987958022172) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 17114325167) (lf 891801247240732698) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 7453232287984164061210) (lf 14832853149) (lf 14832853149)) (lf 3506491)) (node (node (lf 8191210140627843104910) (lf 7600869301964008489006) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027399367) (lf 1098993768604794962) (lf 14027399367) (lf 14027399367)) (node (lf 200119438377004) (lf 9076897078030818508882) (lf 200119438377004) (lf 200119438377004)) (lf 3244399))) (node (node (node (lf 110511187370117) (lf 131952670171176) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154436111) (lf 9371927887421373104206) (lf 3154436111) (lf 3154436111)) (node (lf 1522266157846519874) (lf 7305604284502109274124) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 140204578660539)) (node (node (lf 113810124955783) (lf 7379400270195359711248) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416622761) (lf 693632416597884942) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 9002920913168100835342) (lf 14564384921) (lf 14564384921)) (lf 3211535)) (node (node (lf 32437673631771) (lf 8043735265026314502172) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515681) (lf 891802890870751265) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 9224317877447106904090) (lf 14967070935) (lf 14967070935)) (lf 3293515)) (node (node (lf 125905424130181) (lf 1135039059170656302) (lf 125905424130181) (lf 125905424130181)) (node (lf 14631403723) (lf 639585915219591176) (lf 14631403723) (lf 14631403723)) (lf 2007157) (lf 3408249))) (node (node (node (lf 5033385995) (lf 810743594935025710) (lf 5033385995) (lf 5033385995)) (node (lf 16174686383) (lf 1144046261109768278) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158293) (lf 9076545758776975998988) (lf 64327135158293) (lf 64327135158293)) (lf 1153060609606975708)) (node (node (lf 79724190736521) (lf 7896134284241535614992) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124077) (lf 1107974028549603342) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 891802890870751252) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293467)) (node (node (lf 120409073868947) (lf 7896134291938117009438) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295867525) (lf 891803996489564198) (lf 14295867525) (lf 14295867525)) (node (lf 1826977) (lf 9076707901557701165092) (lf 1826977) (lf 1826977)) (lf 3490135)) (node (node (lf 127004935774343) (lf 1144046258828066868) (lf 127004935774343) (lf 127004935774343)) (node (lf 990906280989769868) (lf 6051225685288554807304) (lf 990906280989769868) (lf 990906280989769868)) (lf 9298262528114529304756) (lf 684626312694005776)))) (node (node (node (node (lf 9463472261) (lf 711654507528044572) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 9371873833230728282170) (lf 101716168335497) (lf 101716168335497)) (node (lf 999913480378728646) (lf 7453376393276635529224) (lf 999913480378728646) (lf 999913480378728646)) (lf 9372063017957968363734)) (node (node (lf 112711552868493) (lf 1116992771199623222) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702859460773) (lf 1157516372826439688) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248672326) (lf 1098956382188765198) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2105597)) (node (node (lf 14429659283) (lf 9150395792063801491480) (lf 14429659283) (lf 14429659283)) (node (lf 8523341879) (lf 141303753916436) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956382669815962) (lf 1126010965704917012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391789)) (node (node (lf 1302559) (lf 8043708250025619996712) (lf 1302559) (lf 1302559)) (node (lf 118211393151111) (lf 1157559257941311558) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 9002920943954426413126) (lf 16577781927) (lf 16577781927)) (lf 3211625))) (node (node (node (lf 1122313) (lf 1144000075715338268) (lf 1122313) (lf 1122313)) (node (lf 3020201997) (lf 1080983771027292236) (lf 3020201997) (lf 3020201997)) (node (lf 14027448465) (lf 9002650696090946486284) (lf 14027448465) (lf 14027448465)) (lf 1153058410315055288)) (node (node (lf 25840603750411) (lf 1135024762163740739) (lf 25840603750411) (lf 25840603750411)) (node (lf 16577454263) (lf 747686058225090572) (lf 16577454263) (lf 16577454263)) (node (lf 9076798002144061571270) (lf 9224110705267177717774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3449251)) (node (node (lf 963870386419810438) (lf 1080959578549895196) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 1056817) (lf 909815645750247450) (lf 1056817) (lf 1056817)) (node (lf 16980353229) (lf 9224119719063502241818) (lf 16980353229) (lf 16980353229)) (lf 3440961)) (node (node (lf 1319071) (lf 7600959373956556062766) (lf 1319071) (lf 1319071)) (node (lf 14564270217) (lf 1157562557281550418) (lf 14564270217) (lf 14564270217)) (lf 24562483246) (lf 3342703))) (node (node (node (lf 110512261243017) (lf 783720897659125804) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745419407) (lf 9372062995410194464846) (lf 11745419407) (lf 11745419407)) (node (lf 120410819158163) (lf 9076491715581447454732) (lf 120410819158163) (lf 120410819158163)) (lf 1144052860663316666)) (node (node (lf 927828394321764486) (lf 7600770206279531741200) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16711622825) (lf 747675606019481614) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 9076743918260092289038) (lf 16711885001) (lf 16711885001)) (lf 3178773)) (node (node (lf 50029859659787) (lf 1144046257217454108) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105505) (lf 1157536165915082788) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 7453232293481722200100) (lf 14967038159) (lf 14967038159)) (lf 3293521)) (node (node (lf 1026919682362613892) (lf 9297996781644673400884) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535388921869) (lf 7453124191697502322696) (lf 44535388921869) (lf 44535388921869)) (lf 68727329169461) (lf 3187075))) (node (node (node (lf 42332338626571) (lf 963865983540813870) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879653521) (lf 1144046261378203738) (lf 11879653521) (lf 11879653521)) (node (lf 14564368595) (lf 9002902897670079692812) (lf 14564368595) (lf 14564368595)) (lf 1153060609204125884)) (node (node (lf 7674566190327676371080) (lf 1144046256412147728) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107757) (lf 141297579147284) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139083) (lf 1107975676205760532) (lf 138003542139083) (lf 138003542139083)) (lf 3359007)) (node (node (lf 981886983818403986) (lf 1080983767940284446) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 116561924391044) (lf 1157536166049300518) (lf 116561924391044) (lf 116561924391044)) (node (lf 1810593) (lf 9224317882944665042980) (lf 1810593) (lf 1810593)) (lf 3539291)) (node (node (lf 819750800968704134) (lf 9297996782744185028662) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5436465223) (lf 7748326140072920563720) (lf 5436465223) (lf 5436465223)) (lf 69827109511223) (lf 783705504496336912)))) (node (node (node (node (lf 1155205) (lf 810733699330375708) (lf 1155205) (lf 1155205)) (node (lf 828759099802173604) (lf 1080983769819332666) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 999913480378695822) (lf 9224281838754483224584) (lf 999913480378695822) (lf 999913480378695822)) (lf 9372063017957162926262)) (node (node (lf 112711552966797) (lf 1135009369000796218) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152768102564) (lf 1157540562082611208) (lf 134152768102564) (lf 134152768102564)) (node (lf 135804250415303) (lf 7305604285601620901902) (lf 135804250415303) (lf 135804250415303)) (lf 3187075)) (node (node (lf 12282224787) (lf 9298077831044803428376) (lf 12282224787) (lf 12282224787)) (node (lf 12819325111) (lf 738678859909857306) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 6125057707475405668378) (lf 6241869853) (lf 6241869853)) (lf 3277107)) (node (node (lf 86441664369572614550798350) (lf 1080983768611373096) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 963883583378350214) (lf 1157562556476244038) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 24160174152) (lf 9076743949046417866822) (lf 24160174152) (lf 24160174152)) (lf 3342697))) (node (node (node (lf 40134926082057) (lf 1134993975838007326) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686285) (lf 1144046260438679628) (lf 11879686285) (lf 11879686285)) (node (lf 16174948553) (lf 747674506507747340) (lf 16174948553) (lf 16174948553)) (lf 69827377979451)) (node (node (lf 9961448981879765196810) (lf 138554572243011) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8120639543) (lf 1157540562351046668) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 9002758783581515202574) (lf 8120901719) (lf 8120901719)) (lf 3383707)) (node (node (lf 10330573028833030774792) (lf 8043591149838238384156) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564849) (lf 1157540563290570778) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 9076689881661633511450) (lf 6376087639) (lf 6376087639)) (lf 3211591)) (node (node (lf 1351717) (lf 9150512897748741242926) (lf 1351717) (lf 1351717)) (node (lf 43435877294091) (lf 1157562559697469558) (lf 43435877294091) (lf 43435877294091)) (lf 140753663295664) (lf 3342709))) (node (node (node (lf 7379454317793297612932) (lf 918828887084392492) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719405) (lf 1135039061720793172) (lf 3288719405) (lf 3288719405)) (node (lf 1089990970954121427) (lf 7748371178268217606156) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 8389615733)) (node (node (lf 1187857) (lf 1080956279209656336) (lf 1187857) (lf 1187857)) (node (lf 11585104751533025091610) (lf 891801246435426318) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1794139) (lf 747682203089190932) (lf 1794139) (lf 1794139)) (lf 3326229)) (node (node (lf 10404369013426366930954) (lf 1080956280149180446) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 680003) (lf 1157540563961659428) (lf 680003) (lf 680003)) (node (lf 14966972575) (lf 9224119724561060380708) (lf 14966972575) (lf 14966972575)) (lf 3277139)) (node (node (lf 1324087980348211239) (lf 9150512901047276126260) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 6241755149) (lf 693629111150739464) (lf 6241755149) (lf 6241755149)) (lf 1675407238955171892) (lf 3309947))) (node (node (node (lf 42333143965709) (lf 819754092724666420) (lf 42333143965709) (lf 42333143965709)) (node (lf 168229171806260) (lf 1144052859924365436) (lf 168229171806260) (lf 168229171806260)) (node (lf 16443416787) (lf 9002920912068589207564) (lf 16443416787) (lf 16443416787)) (lf 8523833407)) (node (node (lf 1269907) (lf 7526974227183351070744) (lf 1269907) (lf 1269907)) (node (lf 12685107357) (lf 141298384551956) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 945847186716147732) (lf 122610245066907) (lf 122610245066907)) (lf 3178789)) (node (node (lf 51129237069845) (lf 7379472340983537303592) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 1157559255793827878) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 7453376409769309945894) (lf 2105553) (lf 2105553)) (lf 3440993)) (node (node (lf 1384489) (lf 9150512902146787754038) (lf 1384489) (lf 1384489)) (node (lf 6375989323) (lf 6125057697579801018376) (lf 6375989323) (lf 6375989323)) (lf 1684415537923153974) (lf 131951059558416)))) (node (node (node (node (lf 11208302727) (lf 918820090991370268) (lf 11208302727) (lf 11208302727)) (node (lf 828759099802157192) (lf 1144046259230720058) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436465169) (lf 9224470989938833129480) (lf 5436465169) (lf 5436465169)) (lf 8121131097)) (node (node (lf 918828892453732493) (lf 131955086164035) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7986421815) (lf 1157560353292206088) (lf 7986421815) (lf 7986421815)) (node (lf 135804653068499) (lf 9076491716680959082510) (lf 135804653068499) (lf 135804653068499)) (lf 3252619)) (node (node (lf 14429708423) (lf 6862900449926877265948) (lf 14429708423) (lf 14429708423)) (node (lf 12819292335) (lf 747686059164614682) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 9002749782979330211866) (lf 8389369885) (lf 8389369885)) (lf 3359031)) (node (node (lf 14966579355) (lf 1080976072298299436) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 1157559258209747018) (lf 1646665) (lf 1646665)) (node (lf 8389238829) (lf 9224317903835385970762) (lf 8389238829) (lf 8389238829)) (lf 3309933))) (node (node (node (lf 84122371432581) (lf 900812289283219496) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390243469) (lf 9298122896727891165262) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033618231379) (lf 1098955282677137420) (lf 50033618231379) (lf 50033618231379)) (lf 1702428837122097210)) (node (node (lf 96216999387271) (lf 1144052852273938499) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639157) (lf 1157562552583929868) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 7748524301755060109326) (lf 8120901657) (lf 8120901657)) (lf 3178765)) (node (node (lf 119309428007049) (lf 7896026204447548293148) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548465) (lf 1157560354500165658) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 9076707896060143026202) (lf 8523604055) (lf 8523604055)) (lf 3342663)) (node (node (lf 160532187676709) (lf 9150548926545760272430) (lf 160532187676709) (lf 160532187676709)) (node (lf 12175256455500754599946) (lf 6051162634893771505672) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16846348531) (lf 3252619))) (node (node (node (lf 1812045835) (lf 131952938606636) (lf 1812045835) (lf 1812045835)) (node (lf 3288670225) (lf 9298140915524447191126) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970954113170) (lf 7305658327697637818380) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8389566525)) (node (node (lf 44531361882121) (lf 7822230214356251344912) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845889723) (lf 945844441963970574) (lf 16845889723) (lf 16845889723)) (node (lf 50033349713947) (lf 1098962979258581012) (lf 50033349713947) (lf 50033349713947)) (lf 3490073)) (node (node (lf 120407060603027) (lf 7822230222052832739358) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369674953) (lf 1157560355171254308) (lf 15369674953) (lf 15369674953)) (node (lf 1827037) (lf 9076689887159191650340) (lf 1827037) (lf 1827037)) (lf 3424597)) (node (node (lf 100617059377319) (lf 1080983769416679476) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980237) (lf 945830694041583624) (lf 13758980237) (lf 13758980237)) (lf 9298276040563618513108) (lf 3359103))) (node (node (node (lf 9887797112474236461066) (lf 954862082686738484) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1482805) (lf 1157502079175065608) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9076743917160580661260) (lf 1761367) (lf 1761367)) (lf 9445881521099733975230)) (node (node (lf 46731190542357) (lf 6641539518842936737816) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091061) (lf 141300800765972) (lf 16980091061) (lf 16980091061)) (node (lf 120410684874907) (lf 909835981346619412) (lf 120410684874907) (lf 120410684874907)) (lf 3309861)) (node (node (lf 85837127663781805736230924) (lf 1080959579355201576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762757849154) (lf 909835987185123398) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1892581) (lf 7748542329347709157414) (lf 1892581) (lf 1892581)) (lf 3539297)) (node (node (lf 3288670245) (lf 1117024661198012470) (lf 3288670245) (lf 3288670245)) (node (lf 100948774286038799349235726) (lf 9002749773083725561864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140204444672183) (lf 756688304778575896))))) (node (node (node (node (node (lf 1204357) (lf 1116976278525206552) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 9371864826031473524794) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813078204559) (lf 9002758780282980319240) (lf 113813078204559) (lf 113813078204559)) (lf 140204310323415)) (node (node (lf 112709673787525) (lf 1144013269854871604) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 725164211529007112) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996333166656897094) (lf 891790796242714638) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 1056893)) (node (node (lf 1243039680132513813) (lf 6715425574329711493144) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341791) (lf 134149076582420) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 945866977925742612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711)) (node (node (lf 990895282853224602) (lf 1080966176425066536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118210990497927) (lf 945864782056669254) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 9224317884044176670758) (lf 16443547813) (lf 16443547813)) (lf 3309923))) (node (node (node (lf 1368199) (lf 131951864864796) (lf 1368199) (lf 1368199)) (node (lf 1523886) (lf 1144046260170244168) (lf 1523886) (lf 1523886)) (node (lf 14027448525) (lf 7305550241306580729868) (lf 14027448525) (lf 14027448525)) (lf 1153058410315284696)) (node (node (lf 25840603766799) (lf 1144030862041055299) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639143) (lf 725164211797442572) (lf 12416639143) (lf 12416639143)) (node (lf 135804653068487) (lf 7748371179367729233934) (lf 135804653068487) (lf 135804653068487)) (lf 3326211)) (node (node (lf 963870386419859602) (lf 1080956280014962716) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 17114325151) (lf 891797397272313882) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 7748380193164053757978) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 270367) (lf 7600878309163263246382) (lf 270367) (lf 270367)) (node (lf 14564270279) (lf 1157559258746617938) (lf 14564270279) (lf 14564270279)) (node (lf 8523472943) (lf 9224471030620763357266) (lf 8523472943) (lf 8523472943)) (lf 3260783))) (node (node (node (lf 92919001391241) (lf 1116985074618228776) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702695) (lf 1117024662808625230) (lf 11879702695) (lf 11879702695)) (node (lf 120410953392339) (lf 7453178237092054122508) (lf 120410953392339) (lf 120410953392339)) (lf 138005018534075)) (node (node (lf 113811198697607) (lf 7822122127965194256400) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622745) (lf 1157509776159227918) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 9076707889463073259534) (lf 14564368585) (lf 14564368585)) (lf 3244303)) (node (node (lf 50029859676187) (lf 1080983767806066716) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105529) (lf 891802896977936420) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 9076897047244492931098) (lf 14967070927) (lf 14967070927)) (lf 3342667)) (node (node (lf 810742502202318980) (lf 1144046258425413678) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14631420107) (lf 5682236760618164142088) (lf 14631420107) (lf 14631420107)) (lf 68727597867093) (lf 3449251))) (node (node (node (lf 1155085) (lf 837765192699297838) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 9298276023513268551766) (lf 11879686313) (lf 11879686313)) (node (lf 64327672045589) (lf 9224119711366920847372) (lf 64327672045589) (lf 64327672045589)) (lf 1153060609606975676)) (node (node (lf 97316511015053) (lf 8043708236831480463376) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094124061) (lf 1157560353694859278) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 909817289648668692) (lf 121510733439179) (lf 121510733439179)) (lf 3326235)) (node (node (lf 837756402579759250) (lf 8043708244528061857822) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15369609349) (lf 891803994342080550) (lf 15369609349) (lf 15369609349)) (node (lf 1810649) (lf 9224281854147646013476) (lf 1810649) (lf 1810649)) (lf 3539287)) (node (node (lf 100617059360903) (lf 9298276004821570879540) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 6125012661583527231496) (lf 1695823) (lf 1695823)) (lf 9298276040562678857908) (lf 702640711203520528)))) (node (node (node (node (lf 11074084997) (lf 756690503801831452) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 8043744288718243676218) (lf 97318121808009) (lf 97318121808009)) (node (lf 8191291231262545068174) (lf 7748524298456525225992) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9372063017957968363702)) (node (node (lf 95118293049477) (lf 1144014369366499382) (lf 95118293049477) (lf 95118293049477)) (node (lf 103366442524836) (lf 909815644542287880) (lf 103366442524836) (lf 103366442524836)) (node (lf 119311441748167) (lf 1107963581577723918) (lf 119311441748167) (lf 119311441748167)) (lf 2105593)) (node (node (lf 14429708441) (lf 7379517368183718068248) (lf 14429708441) (lf 14429708441)) (node (lf 4228243487) (lf 137449758998548) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 1098993765584617492) (lf 6241869909) (lf 6241869909)) (lf 3162419)) (node (node (lf 34636696870927) (lf 1080977171541508136) (lf 34636696870927) (lf 34636696870927)) (node (lf 127007486173319) (lf 1107994370789785670) (lf 127007486173319) (lf 127007486173319)) (node (lf 15503777959) (lf 9076707920249398837318) (lf 15503777959) (lf 15503777959)) (lf 3228009))) (node (node (node (lf 22541666230281) (lf 837756396606275614) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094009357) (lf 9371927886321861476428) (lf 4094009357) (lf 4094009357)) (node (lf 14027432137) (lf 9076437672385918910476) (lf 14027432137) (lf 14027432137)) (lf 1153058410180837560)) (node (node (lf 43432789794827) (lf 131956025802819) (lf 43432789794827) (lf 43432789794827)) (node (lf 16577388711) (lf 891801246301208588) (lf 16577388711) (lf 16577388711)) (node (lf 1777753) (lf 7305658328797149446158) (lf 1777753) (lf 1777753)) (lf 3482023)) (node (node (lf 1253401) (lf 6715425576528734748700) (lf 1253401) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 909811795781828634) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 7453376403172240179226) (lf 14832738461) (lf 14832738461)) (lf 3522881)) (node (node (lf 1319069) (lf 1080973873409228846) (lf 1319069) (lf 1319069)) (node (lf 972891882211819656) (lf 1108019659557224564) (lf 972891882211819656) (lf 972891882211819656)) (lf 201219084238894) (lf 3178869))) (node (node (node (lf 6198790635083801870468) (lf 810742495423397932) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819226767) (lf 1080983771564163156) (lf 12819226767) (lf 12819226767)) (node (lf 133605361377491) (lf 6125057699778824273932) (lf 133605361377491) (lf 133605361377491)) (lf 1135045111048782010)) (node (node (lf 927837190414786694) (lf 7895918111459421437968) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16711622809) (lf 747686058359308302) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 9224317870850037137422) (lf 14564270233) (lf 14564270233)) (lf 3195157)) (node (node (lf 50031738740763) (lf 9298275991627431346204) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445588753034933305504) (lf 945846087204503585) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 7748380198661611896868) (lf 17114587351) (lf 17114587351)) (lf 3162451)) (node (node (lf 1026919682631049348) (lf 7822338320538517733428) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6241755211) (lf 7748272096877392019464) (lf 6241755211) (lf 6241755211)) (lf 1675407239156768852) (lf 3219847))) (node (node (node (lf 24740957888523) (lf 131953072824366) (lf 24740957888523) (lf 24740957888523)) (node (lf 16174686377) (lf 9298276025712291807322) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771155) (lf 9076689873965052117004) (lf 134704738771155) (lf 134704738771155)) (lf 2089087)) (node (node (lf 7674638256168252850316) (lf 5829873772398985314328) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107741) (lf 90170758299668) (lf 8389107741) (lf 8389107741)) (node (lf 121510733373595) (lf 1125990074983677972) (lf 121510733373595) (lf 121510733373595)) (lf 3408159)) (node (node (lf 981886983952621714) (lf 1117024659587399710) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125358017413252) (lf 945847192018108454) (lf 125358017413252) (lf 125358017413252)) (node (lf 1777873) (lf 9076897052742051069988) (lf 1777873) (lf 1777873)) (lf 3318163)) (node (node (lf 1035923583082487942) (lf 1080973873946099766) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 52232104534087) (lf 9002704737087451774984) (lf 52232104534087) (lf 52232104534087)) (lf 66528440148023) (lf 810727102260609040)))) (node (node (node (node (lf 1351813) (lf 819740898585133084) (lf 1351813) (lf 1351813)) (node (lf 792726454291169416) (lf 9371927876426256826426) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 999912930287337614) (lf 9002956938666584981512) (lf 999912930287337614) (lf 999912930287337614)) (lf 9372058511608756486326)) (node (node (lf 774704907479523460) (lf 131954817695811) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134153036538020) (lf 1098966828892192776) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384967) (lf 7453178238191565750286) (lf 14564384967) (lf 14564384967)) (lf 3195139)) (node (node (lf 14429708435) (lf 1144046256949018648) (lf 14429708435) (lf 14429708435)) (node (lf 12819325103) (lf 738675009941438490) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 7305649328194964455450) (lf 8389369941) (lf 8389369941)) (lf 3309875)) (node (node (lf 10551960982613844549646) (lf 1117024660258488360) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1035941177416278150) (lf 945866983227408458) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 24160174120) (lf 9224317901636362715206) (lf 24160174120) (lf 24160174120)) (lf 3178861))) (node (node (node (lf 1188989886728896521) (lf 783718698635870248) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12684992677) (lf 8043744299713359953998) (lf 12684992677) (lf 12684992677)) (node (lf 14027399313) (lf 891789696731086860) (lf 14027399313) (lf 14027399313)) (lf 68727731871803)) (node (node (lf 9961593097067841052682) (lf 139654083887171) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8120639541) (lf 1098966829160628236) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 9076545759876487626766) (lf 5973401625) (lf 5973401625)) (lf 3178761)) (node (node (lf 84628054252200188107194376) (lf 1080962877084827676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564833) (lf 1098966830100152346) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 9224263834251578359834) (lf 8523604059) (lf 8523604059)) (lf 3227975)) (node (node (lf 1315079681447624741) (lf 9298086850338686091310) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12175256455500821782594) (lf 5239505895649074839560) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 16577896691) (lf 3162487))) (node (node (node (lf 7379454317793767399558) (lf 927836086473351212) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288719377) (lf 1144046260975550548) (lf 3288719377) (lf 3288719377)) (node (lf 981902380739747986) (lf 9002749775282748817420) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389615709)) (node (node (lf 9346855575561) (lf 6715398548333900709904) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107355) (lf 1157533965415399438) (lf 12685107355) (lf 12685107355)) (node (lf 51133398278219) (lf 891797393312530452) (lf 51133398278219) (lf 51133398278219)) (lf 3375385)) (node (node (lf 10404369013426501148682) (lf 6715398556030482104350) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14295867593) (lf 1098968479837356068) (lf 14295867593) (lf 14295867593)) (node (lf 17114587295) (lf 7453376408669798318116) (lf 17114587295) (lf 17114587295)) (lf 3293523)) (node (node (lf 161631296618535) (lf 9298086853637220974644) (lf 161631296618535) (lf 161631296618535)) (node (lf 14027432139) (lf 738665108095533064) (lf 14027432139) (lf 14027432139)) (lf 139104933028053) (lf 3375485))) (node (node (node (lf 42334217707533) (lf 837768491234181172) (lf 42334217707533) (lf 42334217707533)) (node (lf 20535754804) (lf 141296773898254) (lf 20535754804) (lf 20535754804)) (node (lf 16443449557) (lf 9076707888363561631756) (lf 16443449557) (lf 16443449557)) (lf 115457138711704186634616894)) (node (node (lf 1728659) (lf 7600761203478323494936) (lf 1728659) (lf 1728659)) (node (lf 16980091067) (lf 108862456250388) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 1098969576328445972) (lf 138003676356811) (lf 138003676356811)) (lf 3195173)) (node (node (lf 51129237020685) (lf 7822194198753371848744) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834058006599) (lf 1157560355305472038) (lf 47834058006599) (lf 47834058006599)) (node (lf 1712289) (lf 7748524314949199642662) (lf 1712289) (lf 1712289)) (lf 3473761)) (node (node (lf 22542605918217) (lf 1080981570527608886) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214671) (lf 7305649318299359805448) (lf 5302214671) (lf 5302214671)) (lf 1684412239320891446) (lf 1116971880478695440)))) (node (node (node (node (lf 13355786375) (lf 927827290380328988) (lf 13355786375) (lf 13355786375)) (node (lf 12550791341) (lf 1080977173688991816) (lf 12550791341) (lf 12550791341)) (node (lf 5436448841) (lf 639588114242846732) (lf 5436448841) (lf 5436448841)) (lf 113643749955258445950812216)) (node (node (lf 918828892453707908) (lf 131955220398147) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228309031) (lf 1157562552315494408) (lf 4228309031) (lf 4228309031)) (node (lf 14967038163) (lf 9224065669270903930894) (lf 14967038163) (lf 14967038163)) (lf 3260675)) (node (node (lf 14429905055) (lf 7822131141761518780444) (lf 14429905055) (lf 14429905055)) (node (lf 12819292319) (lf 747682209196195866) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 9076536759274302636058) (lf 14832853205) (lf 14832853205)) (lf 3424567)) (node (node (lf 122606218076303) (lf 1080983768879808556) (lf 122606218076303) (lf 122606218076303)) (node (lf 48933166964745) (lf 1107996569813041226) (lf 48933166964745) (lf 48933166964745)) (node (lf 24428642380) (lf 9076897073632771997770) (lf 24428642380) (lf 24428642380)) (lf 3342701))) (node (node (node (lf 92918464454789) (lf 918826688061136936) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915460010125) (lf 9371909873022863589454) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470404365078758056002) (lf 1107962482066096140) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 1702429936633724986)) (node (node (lf 113809185431687) (lf 5756068777307456864272) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639145) (lf 88520215658510) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 9002902898769591320590) (lf 14564384981) (lf 14564384981)) (lf 3244301)) (node (node (lf 972878685320454280) (lf 1080966175619760156) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548449) (lf 1125988427864424474) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 9224281848650087874586) (lf 6376054815) (lf 6376054815)) (lf 3195211)) (node (node (lf 99517413531813) (lf 9371909855430677545006) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 6124949611188743929864) (lf 120410416455883) (lf 120410416455883)) (lf 16577880275) (lf 3277175))) (node (node (node (lf 5033271307) (lf 1116987273641484332) (lf 5033271307) (lf 5033271307)) (node (lf 11879702701) (lf 9371927891819419615318) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 7453232280287582666764) (lf 1744981) (lf 1744981)) (lf 114852675792889672658288700)) (node (node (lf 82208726765350394861289480) (lf 7379517363785671557136) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16845856923) (lf 1157540562485264398) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694811) (lf 1107970178647539732) (lf 67626072694811) (lf 67626072694811)) (lf 3195163)) (node (node (lf 120409073885339) (lf 1080966175753977886) (lf 120409073885339) (lf 120409073885339)) (node (lf 14295834757) (lf 1125990077601628196) (lf 14295834757) (lf 14295834757)) (node (lf 1827033) (lf 9224263839749136498724) (lf 1827033) (lf 1827033)) (lf 3359063)) (node (node (lf 96218610196615) (lf 9150566944242804670516) (lf 96218610196615) (lf 96218610196615)) (node (lf 121509793849485) (lf 1098953083653881864) (lf 121509793849485) (lf 121509793849485)) (lf 9298276040563618513076) (lf 3383707))) (node (node (node (lf 9887797121270329483274) (lf 963869282075697204) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825639445) (lf 725157614459142152) (lf 3825639445) (lf 3825639445)) (node (lf 48934106587207) (lf 9224317869750525509644) (lf 48934106587207) (lf 48934106587207)) (lf 1153061709118423230)) (node (node (lf 46732801155093) (lf 6862900447727854010392) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992669) (lf 115459526115348) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 945864778902454292) (lf 138003407855771) (lf 138003407855771)) (lf 3326245)) (node (node (lf 103914386186381) (lf 7822230227550390878248) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393167559) (lf 909835985037639750) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990885) (lf 9002920926362240368678) (lf 1990885) (lf 1990885)) (lf 3162467)) (node (node (lf 3825541157) (lf 1144046258962284598) (lf 3825541157) (lf 3825541157)) (node (lf 114912858300615) (lf 9076536749378697986056) (lf 114912858300615) (lf 114912858300615)) (lf 136905775440087) (lf 783709902542848024))))))
set_option maxRecDepth 524288 in
private def p35861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a741c7db0dd53a063a98e7f8f7a1f4273ec239012d39ee2c385828ebf1f7c3af47978f9a1e5a34ac6950f2e167a73cce2f03ad39de00d8e589ceb0d2c1a08017002a0902739c575069a0d2c04680ee930f1a444c34de18b7e378239dc76f0e7539c60328dec8d531c2c22286a90eb139be70387008d371a6c3704e6d831a055a72bc6910d1e395a735c6a90e1539a6385837d1ccf1aa439e4e6586aa372a362c7cf0d89398e2518029025939861a883f31bd9387e70f81da9c270a8c7098e0e9cbf1cec3b787089cbb0e741d08a9d00220dba350c7150d42396e34f80029cb3004400549fd8d221a3c2c989fc9c530d547144e578b26298272ac0191c9703dc0054e298906372e1be8445125b1cd43e787508e831ef43a0403b8d1a1a2c01d864d0c9216e42de85c112591a4e3498002925b0b4419c81d1068e0ac4348892d17560a8c714492d85a224b46e582a31761372e1aa82a31bee2c32496c2d11ca51bfe35486fe924f00541ee837291170d54221488980ba372236fc34706820a4a366c0031b9606f2352c7cd0d9909d60fa81ca807715ac2b1803b0a0a1354347868d0d1622242be85810c960b444458e2d166a2e9c2ef827505360a8c5d5858b0c222e2423e8351124e24b438187090d321a9436f873b06fa0f9c1e183dd16022ad454ac05d02e60552493c3470682090c0e98223051e2cd4348856b069a0d040df8239030e2c0455a8173124d24b659a86910ad60d341a081d703ea07e40fd8b55152a003c0c38b010396087c11c8ab502e624b213ac57d0b021a3434785df04fa2cd413a870f0e221a5434c86cd0e06392a4f9c5a713e5392e2be85810d1a1a3c2ef827d0bba117c0ed81d9048607e41118b5504722ad470b8b009c5b16042be868f0d1a0d547168445088611f422f85dd1c96394e13d8e518e2a1a84726c7851c99393e14981cc9c9b0d542bd4e4b8d1e1a2c14d82a30c222ec2716c3550b0215f4347868d0d1615c42b587510eae1a6435287350e2e09ec13c829b054609f42ef8bb10b1618445c6847d06f60e741d08e2d1531392600d800a9c8f0d542e485c704f237542214e458ede1d5a445c2d111160d5470182d109aa1a44347868d04f2390c53883550b96390271fce3f0af5390e1aa85cd1c8315ec2218e3f8f0a38ce3d48754911717142c0857d0d1e1a2c445858b17120d446f9829b0c2211f47198e3d8e6a38ee34c8e398f0215ea719c3510ae215ac1bd839d07422a54716c011130b11ec1b8488b83a21a3c1a3833905622eac151827b0e2a1a843c2861b111a15ea444c03b0ad6158c28281d10ae20d1c19c888b0b7216f432382b11c5a2eac5d382a3130a12b444482a31c6526160e88339069626142038e3784a6089a4c2cbab0546074419c83470562261471ac029072d26160e8868f06960d1c1d48a950436186c0fd89849c5b38b41aa8e338af61e0434c82270e0638c612181da9c5f15ec38187cf0f0138b61aa84d505462ec470586a10eaa110c2328b0c911700ec26a868f0d1a1a2c32582d10b06222c14d82a30c1e2eac1aa8e2d0d42382a716c3550d1e1a3438a875504f2110c13e845f0bc22ec46ff858916b9222e0e88691068e0ce471682b1111637ca716c68f0d161834255847d1c4a2e24715c3511be538961aa844504f637563ab876f0e2d223e12281da91131a3c3458355111a223c44485eb175500ee26a81d10d1a1a2c1a383390b8213ec32582d1007637841588dd51c4938a64458e209c4f1f3c3884e259b5638947108ba09c4b38947108b3c9c4b01946ee83bd1c42388e1f88b909c430a8c6f9c57b1be609ea700c01500153786347868b15e31294306403b8b8213ec346868b0c9637842b5857503a20b445788e0107ca00ea500c5cd1401387e38186990e2209ea70ec0ff161100ee07b803a9c3703dc22c4e1987a637ea01dc0170afa0d2c1a38e1900160dbc01d821a9c330d1c1a08293002e07326f0c57d0d1e1a346f04e1782e6041a70ac29b0251384e0ed8e119b5a1c42706c6990e060762700c57d0d1e1a341a38341002608e40e782931bc311d42ee4af18afa0d1c1a08e0105222bc45ce8e0d1bc22ec4707c2a304f537865ce81d10d2215d42b1834b068e162c2068b8d042a37841f8898e9c1b0d4c7014e0b8f0a15ea578c69115e22d341418dff0e2a1a843c288810af52bc61a9857b0f0a1a8438a8df71bfe2bc2704c70f1c0f1f3437a4e059bfe380e6f9857a9c031a3c346834706820a3c2ef4dff850609e26fec7cd0d7937ee1a9869c9bf336bc3a04df7850a37d62bd82791be71e146f8c7a90e291a6e3de869a939317c44e44def8bde29326f5c0651bd537b66ee83bc9bd715ec1f887871bd30ef46f3c76f0e8937960fc8b4c9bc700940054de183f22d6234ec3bb0e821a746efc69b000537766db87409bb736e439f4dd98d1e1a2c250860c9baf0d4c2bd4dd58ae20d341a380f70052128c1cc8dd38252002c022813e9ba3076c6e0cdc10e05373e2bd87870d471a9435180029b9b00840054dcb8dea1f343494dc982e602026e3c019001537161be8dc38e6a370634c8dbf8d2e000a6dec57b06fa36ee3c08db98f9e1cd26dbc69d1b6b1e0c2bd49a58d1e1a344d289b50b9226da6d9c4a308b936c62ce8a6a9b5f1ef43c14dad8f9e1c0a6d5c35106a62e0221fc355087d) (ReplayFast.packedGroup 6 0x541a383410dbe0a3c2c382390395080e00a868b0d22038c10180df1e4615d42b5834d06960d1c1a0828f052606d42c3820b037e268c12a82ed03e6048c07a8187012e0934078471d8d1e1a2c750430f8d1e1a3423a85bb0bb90bb60718f230406037c347868d0ae2158c2c0858f0b1a177423a84ad02550956346868b0d2229d417680e312e6080c3478a731e46245c15d81ab00ce1a0c0ee89c7061e095474b46db8232002a357c32f026a1cb4356c7c70db5038e06f80e3022a3802071c2030d161a4479189170d1e1ab42c6860f0b6e16fc346868b0d2229d43478a730ae215ac1a38341052611ec07146ad93fe037c345868f0d2229cc7918917057612f40d580670d1a29d42b5834d068e0d04357800b00260a3c4f286ad030e1b2e4a6851d01f605f451781328d5b1a34345869114ea0d0406f86af00160d1c009828f13ca0bac365800d0d1e29cc7918917057612f40d586830aea0d341a5819901e223b438e813315822a1436d82a101b61ab43bbc72d065d1c76348868b01be1abc0058341068e004c14789e51e46245c07d894d011e02447848a348d5f1a2c347869114e61abc2f7811714c91abe07a86ae8d971a4434583470682004c1478b5d161a0a044f246af84060744345868f0d2229cc7918917057612f43468a750d0615ac1a6834106721abc0c385c5129a187c28e82ef0f861f1435a86ab0e3a1f64152865f060a18c41708a1c8407037c348868b0d1e29cc00a800b01ea080c4b98115022e27fc53286110bde2cf45bb803b1daa2ed4364c2d31439080e346868b0d2229d41a0801501be002c07a856b069a061c4a682ef1e46245c35785c50d1e29cc15d84bd03561a0c1a5834706721b2435586d90e561f1409a861f005a17a410d82b1133627fc1018f1c8d931a34345869114ea0d0400a80df001603d42b5834d030e2534177851d1e46245c35785c501ee06ac03386830ac61bac3ec817b0cbe051c318850714d91abe346868b0d2229d43478a730ae215ac1a68347068203dc07a829308f6061c4f28a5712761724584442196ea2d640fb8a9881c7295c70e89e481c317142e4829313c9037e06f80210aea0d341a5801b01e1037e00d8021005215d42108eb901be1a2c34888ed0d1e29cc7918917097a06ac033868d14ea1a0c52580e3138e02ac12b8ad701c20fe41f886cb15b61abc1ee8777146a14642ad40e386960ce40ef825281bf1a2c34888ed0012001479189170356019c4cd802f04ba006c7858ee70d5a1b2407180df083a02845258e9d08413b9e017868b0d1e1a4453982bb097a06ac77344218d161a442ba834b069a03c44768563083a10845258a3507ba103a791ced91e463a66348868b0d1a29d43478a730d06042474c810d021603dc07a8973129a29944ff8611096a17bc15a830b167a2eac0a381451c8e287430f8ed50f961c8615286b30e413c8e790800a8fbf1f7c38e4f218ae20d341a3800d027d3a662b5834d068203d40c346dd9d3205ea09bc2bb0c3e04dc3e4877b0db93c7e011800a9e3b0c2c197417d85de05f2787c6910d163c3c348868b144d3c6e3ef86ec9e3317e478bc7110f731f3c3dc4f1585a637ca789cdd504ed3c46347868b09561832784c6910d1a1a2c7848a749e1f164c4cd4f0d8b0e0732784c6910d163c22785c6910d1e1a2c539899b0b26289a784c59d13453c1e1a0833903ba3c1607a82e1044d38762e48e1c9e07009c0054a358d161a4451a4f018056086a77fc68d0d160a8c5da8efd8c960b7c01d4efb854627fa3bfc77f0af537e62bd8df9077128be37587db0db1281e5038637145d179e00682408bc3179c2bf85e0927703fc07e893a9df3004c0054ef7802e004410e4ef586960d1c10a821b1de7003c6e349ff8d221a2c4ff4ef181ea39da777c68f0d1a0d1c1a085850bce0dcc00b828e9ddb00a40054eeb81ea002a774c5bb0b053b9e36d81349dcb15c41a68347027d3b8e2708b989dc31f6c3ec4edf8b923b4e7698b589dbb186c5864edb8f9a1dfa76cc571069a0d1c00d813e9daf15ac1a6834103153b561a0833900760b82769c2811611399e2e08e669da30d4c03183b89d9f0fc45ca4ecd8d221a3c5344755888a1a7e00187550f521a7a765c19902d11ade3e686b69d9338bc0ed4ec7800e15ac1a6834102d23b16041818a9ccf1a34345864909fe00ea385c70b1cce0dea761c4a307353b06014839a9d7f03e40054ebd850e06f275dc68b0aa615e275cc56308293ade19c85630349056e0ad800a9d6b06bc0c34eaf835e149475747dd8fba1f7c3eb4eb392c61412758c5b90b053abe2a385789d5b131c23d4eab8852151c75289ad0af20efc754c4c706e516d634884350b693a9e34885b49d4b147c29083729d470efc2074e9f8e560cba4d6c4291d3e15e24b1c45708b21704284495992c602ac054895892c7258c05389ac9d4316dc3074e9f874e103a74ec3830015184630885810c293a6e359877c9d33156c37587db0ee53a5e19782310e561f6c3864189835e14bc04a81888ef31f6c3ad46b18d621de42ad4e95877e1412749cd6d09ba359a748c4cd0c591b863de86e095532aac554834e96bf2d7c5b0834e9d1f16f42c14e8d837e0be41484af395e62bd41a74e8b8a5a19b2744c3590b053a1e3a087529d0b1dbc3ea46c78e0a1ef436347238fbe)) (q (ReplayFast.packedGroup 6 0x2eaa4d5ca5d0c6a297a4d1c7890af5266e23e837c92e729c44cc8593144925362ba8571075e24ee00c8e58922f1a344ff89eb0c6627b2476c6390071238e3ec8a450c6a290a46dc57d002a0dba3ecc68d0d162824506863314151f5e46d80a912b51f162ba85630b1e10323e1c3d315791d6e2d380388e5b1e0c6eb470b87a61c2a395c69112d11c6e1ce870d8af636ec1bc470b8d2228a202cc95911c5015e02c800500ad1bbe17f818a8ddb09a407746eb8b5a0ee46f387aa8dbf26ac4e489bc8db310e413880f08d970c0c33546c9884e3a8a35ac42f0a4215e2359c43701dd062e0d7818a8d5704b4093801b058e04fa34dc55d0ac20f9234cc4c10a9a10a42bc45598042032a0a9c0030d36054a211c0211dd50ca62de864a861f1c2c0ec430b823207ca175c24d044d0ade2c585bf1bb10a261ee8098826b06ac09a425b8892002a12ac5b70c1908c6006800a8407128c092419780220ea41b741878b0a0c3a0bec0171dd505e61d48054826f16dc2c141338332094a087c5850b0503ee1ad800a81c71a3434580e18b72192a06fc407078d036e07b85bb1b65036635986f2808f0ea402940398d221a2c2b5834d0682037c01c818b129900e607080470d561a4434580e3007239dc06c80db14ae0d5c51340398d1a1a2c3488a75008e1aac3758039068e0d0474c8917051e1cb44f240e38d161a4406f8341069600e412089a30aea0d34039822d11da03bc0798e770446089407a824d1daa2d0a070c03901be0d2c1a08a3504823c2201cc0fb01c6011c355875b0d1a1a2c3488a750a3a1a3c539803906ae295c2e384b908d603f448b8e991ced00e6348868b0d1a29d43478a73068e0d0407080e301f6011c355810f06ba28d4007802d0fb21bac346868b0d2229d4177851d03521a3c53986830ad6158c32f863102660f4c0c38917097a00e40bc8137028217a412a8afd08ea141c1e241338c621a34345869114ea0bbc28e81a906820ce40bd814105c21b2201cc68b0d2228d407d80e3001e22dc0b9807507a623b401c800b0af61e0434c87a302660f0c1f385a8826703d4598410f801e1a34345869114ea1a3c5398a570b8e12e4087875b0a3a11aa087c6910d1603f409941098b120dc207dc0e3001e1a2c34881091e16043c4f280fb0267245c76c8e990015043e071800f036a011c35587d90e1a1a34345869114ea0bbc28e868306820ce40df89a3021e006436f85c50cbe18c40058225022303d4170410f8d1a1a2c3488a7505de037c2ba834d069603bc476807304b608c2084c68b0d221a3453a80470d561a3c53982ef0e3606d408489e5021e06fc787410f8d1a1a2c3488a7505de011c355851d01c606a437581790282003c2c481cb04162bd476a82248213172415b828881c71a4434580470d56036452b857506960d3406f80f311da1bac2b8834701c604fc48b80fb13ca04241ab8a3500ea3c2453e81bf005e266a084c68b0d220d341a38571027e245c07d89e50aea0d2c06f80f311da289c78580db037e01cc4d140e38d161a442ba834b069a037c07988ed0d1a29d428e81a902fa01d451a8357144e1a2c348857506960d3406f80f311da15c41a3813f150a00c448b40d98d161a443ad868d14ea14743478a730b8e12e423586910d1615c41a6834701fa036206dc68b0d2215d41a5834d01be03cc4768571068e29f401880d9827e245a023c68d0d161a4453a81a901be1a3c5398575069a0d2c36c80d913ca011c48b84bd057604d4099802d01fa03cc52b88ed005e00c44cd8a2701b606fc4d183570b3a28d206dc34b068e0872023c0df0d161a3c3488a730aea0d341a580db11da011c07940db8d161a3c3488a7301b6299408482b901c6266a084c68b0d2203644f280db14ca1a2c34887c50d1e29cc2b8834d068e04fc1758ed9068e1a2c347869114e612d4341834100161ad414985c50c3d038e1a683470ae204fc76c868b0d1e1a4453984b50ee61a3453a851d03521a0c0268043144e108c2ad853f12e6042400540db8d161a44395868d14ea0bbc0d4868f14e61a0c087810d022604444b989ff056a0c2c197868b0d221a3c5398571069a0d1c09f80db008e23b206dc6910d1609744cd80430015036639586ef0db21a34345869114ea0bbc0d480df0d1e29cc3418575069a0d2c15b80e3122e080c2ac84b514ca043c089897313fe0c2c1978197014203bc47680db0d221a2c19480d9032e043c4b940db8d161a443478a73040612ec51384b514ca156436c80e3122e0adc39586ef0d1a29d417781a901be1a0c087811312e627fc185832f032e097406d899b009a29f2023c04700923c3a35ac68b0d1e1a4435a8a7284071a2c347869114e60adc3468a750b921a0c3e2861f0db2038c48b8571069a0d1c09f82eb04061ad6086810b14ca17bc4ff42eb808a010c78742039db2002a0c3c68b0d2228d41b78075009223b2071c2b7035212f407d813281bf1a34345869114ea1a3c53980671e46245c0d584bd0576080c4f286cb002a1a2c34880e312e6037c7918917035615ac1a68341030e05040ad82eb001628743eb815d060e1ad453686ed0a72064a175c68d0d161a4453a868f14e6080c4f285c905d6005406f868302b6002c50e815d14da144c31b865e8e5b06ac28e80fb02f90bb630d8b3c84ab3b7458442038406) (ReplayFast.packedGroup 6 0x734079829300aa17741ce845f04f61c5c3b787571d32222c5c44e998e223a5e3e787351d030d441bc4dd78ac6297434585810d1a192c16f856b0c92141406a8023049a034c1df82230b1e15d42b8834b0682375c12083af11b539a670482789caf0354126802303da163c34585810d1a297432582df0c92088c2b1856b0a0a15c4003857d069a15d41a58e2d041608e41d780f3019e0efc1b74e2d81aa1a2c2c0868d14ba192c16f8649049a088c2b1856b0a0a15c42be868f068e0d0414785df08f615f41a58341124e09026ebc0d5049a088c011834b0682032c072824094bb03542c785750ac60d0419c8dd7049a008c716822700160b8472b819913ca032c52e840c9caf0d0419c80d51bae093411382e11c5a008c005858d0b1e15c42b184ad03323946092803d0195179e0e085e70439375e06a858d1bad38b606a8341067209347824dd795d22b9c6e2c67100711e260de86f58af63b6c37a40d58b021a3434580d50c96192416f803b13f21c64393878913f613ec6eb8b6c93f739445b849f985a216042be868f0d1a371206ac0d50b1616042b58563068e0ce44fd82b11496009400589f90946116422e835f072a101c521850893f30094005858b06720d1c158856b0ac627e420383c70a0e27ae0cc89ea93f30094005858b06720d1c15889f9148606641c589eb93d603324fcc56b0ac6140c4fc4e239662376270ec27d0bbd2cc65988ee316692cc626f84db166127ee06a858b149627ec07b856b0ac6380e07a8506942f15ac2b1850901f2140a4fdc0df01ee285a48bc91711da27ea50bc0f513f3162c345834106720b844fc8b7916422ddc5b882d30ce2137c50b49f986820ce4170858b068e0ac43488e03176a2d045d68ba309ba0a8c4fc4e038b160ce41a382b11c0637624fdc68d13fe245c31a89fa9c0723b448b82a3167a13845d04dd98d221a3401c8a6b0c6a28526e8c6910d1a00e43198a4881ab16042be868f0d1a1a2c06a864b05a20b7c01d8b6906a2380c6e2c27904fa177c5ba828515e936ee2e389909b6f138c33b876b0ef61f8a52bc017039528f632a857b0c7a39fc3c14a378aea158c1a58341081a033c0428240938f0d444e34a138d22287a508c68d0d1628f451f8633146d26ae346868b135623b450986331421288e3de87a4941f283c7678ba2941f2ed45d68b411746137471449ef8b26291a4d5c68d0d1626ac50747d18c7e06466db87d081ab1a3c34581910b2227bc01080d517120d5452b861105362bf407a81990016288c0924afd97120d545ca8f151651295e5c48355004211f43058a5701ea0664005812314c325340b484d513f9295e5c48355172a2ca426f89fc81ab0084347868b06a2035407a81990016295c30881250536288a52bc02101ea002c0cc847d0c16048c01e80cd07ce1af201ecf21069a15d41a5803c944725340b3898785a237ca4a6cf211dad03564f7868f0d1615ac2b1850714ae0a6c308847d01aa1af41f383f1078e2e6459884df0de51af61a88dbc81ab11f41a0833905c2089c12182250452158c2b5850706a200842ba857116f22eb45a0894d000e04345888a230d7a035402a898703f62a7a511cb7903ea39e235ec3510aea15c451180d5873a0ebc1bd804f0e66035407287cd157a1af402e817300f525365bc834b068e0d0419c8ef5129a002c511898703f207ec5af800f153d288e511815109ba28945d183e7078d288e348868f144629a42c9899494af0d0419c82e1044e090c1a88a571bb236ea52bc34106720b84113824306a22bf24f7c68f0d16295c4f78b9506820ce417080f71b89295e347868b1ba227be4f78a60935f1a4434789ae93df03e42ba85630c16295c0cc840d13dd3746347868b06820ce4170822704861294308829b004203dc7008dc51ba137661a88ec89ba30d445bc8b41157a01746e84dc59dea25345014dbb9e2a2c82521c02114852d0e7238e2c95fb3b245bc4a8586720d1c1588b95172229145b4453f80ba373a0c8c68f0d1615d42b1834b06820ce45748ad706a2292c1298415044e0b44170819115be14fc3798a7788fa29ce51486108de70d444fe453f89aa136c1e38ada8323050411385e914ee1604348868f087603e4539860b14ae117456d816307e21cac51c853f03221bcc3988767091212d45234a398d2228e2539c68f0d16298625286109497292c5744a3b8486387a4f8c9f10bda28ea4fbc6910d1e29842f689f693271a444c94a659c462e82501c0390d221a3c4b98635130e28642c98a0292e71a44347868d12e5264e4c98e571441297e31f8e81088926be4e1897d0b2626ba52ec4fd1d8d295e2c084fd08b9292e19c834705622b4c5738a458ce23bea521c0f5033204b2517c0f5033205ba514c29b1be5266e39a899a944f11f46de4a2586a2371234bc7350f9e1a5a50ec48313fb38fc22249ef869a15d41a58021024a002c0668f21007b00f407949838d22260c4fe89ee941b1d5c22246a986a22ed45d682a309061aa40ed4a0b85462d740078a9c9413384c5da49838d22260a4f6ce2f03b127ae1a68571068e048c01e813e937f263c5238593143d26a633885ae8bdf1a3c34585ee8dbf1a444d945ef8dbe17bc2f685eb135117be345868f0dbe27fc2f789be93cb00840cc80d293931f3c3d149c79cd2076a4decbb1030e))) (q (q (ReplayFast.packedGroup 6 0xe2638580d501421a441a68223071217bc2c58b77048a26bc1c086df07ee2e841e189b91ce63adc3eb45ef81aa02842ba85630bde27bc20a8e2d0dbd27be2f782270e16035405085750ac63b5420a89b914ba1b7a4dac47d053618422f7c0d513f22da41a88e2d0e362d0a1c4c389136a17bc2f4834706720ac22f7c70b094617ba4dac3890bd2035405085750ac60d1c19c89ef082a38b415889b493df0e242f482270e16035405085750ac60d1c19c82b11daa10544da8a5d137313f41e349b5934e1a3c34589b90bda26d24ddc3510e191f162f589f4871317a4113870b01aa02841a68347067227bc15889f90eb61f144fb88cf05be0e241c28eb701ee04b23e2c38113761f124fcc24501a927be2f4859093a71c2c2c089bf8d1a1a2c4c1c4fb0c911efe3d487be8fa71ea43e948e58be2260a385c8e508fa0354050870b0b1e0ce41a582530b160d1c11189ef137e085410d81c1003e002c1ca89b7009a0ac409549bf81aa0284385858f06720d2c1298227137e0b7c4e949bf8e16162c19c858f068e0ac44df838901aa02841a58253044e239423e834d0ae20d0417080f51ba527de1228b771b8a2de24f7c0d501421c2c2c783390696094c1138223068e0e041c789bf042a070400580f513a73b544fd89f8937f0354050870b0b1e0ce41a5825311ca162c4dd8245135d26ee1a3833916ee00e42f882b1130526de1a68563067203d40d249658a0200ea472c0d501421c2c2c783390696094c1a68575068e088c11388e512ca085410d82390382007c077800b137626dc76b49bb869a158c19c81610349259647280d501421c2c2c783390696094c4b283850eb626ba4b2c8e501aa0284385858f06720d2c12986910eb626ea472c0d501421c2c2c783390696094c111834d0aea0d1c47282150436003c11c801f001603bc4b28a39136f0e144d5c10d00a1259606a80a10696163c19c8253068e085410d801f001e002c113858b07160ac407a8ed516ee27dc01c48e58e161f1451c8385119f284c348868f13dd1f161c0838b13251c2e2b88563136e1634256857501aa028420a85810afa1a3c346868b069a15ac1a383410e16192c32482df05a2141475b88cf004e1f140f481e1043e04b400381cb051e00e42ef88e507f62e445c485f11ca523961a38341051e1a44347868d148e292476f89d28f8b158c34585810d1a1c2c32582df0ad61924282834d01aa028475b8575082a0f0c34882231ce61f143ad87d68f8b158c2ba80d5014226dc20a868b0b021a34385864b05be15ac32485050786088c7398341031216342b884ad069a3adc013834711ca078c096812b000e04fc10587c491cb009c2b1857501aa028420a86910d1e07b44df85750ae20ebc74c835b0217042c02748cf8ac615d406a80a1082a0f0c2c688cf03d228e401c83fb13ee2e42467c0d50142088c6eb8e73119e259405388e48e1726dc2c6870b044e07844d58a37147e03d474c8a02947f26dc2c689ab146e1c2c2b1857501aa028420a868d0d1615ac28383c714ba2cc447149ab936e1c2c11381e103d215c42b1858d095a15ac4d5850701ea3a644c949ab8ac615d406a80a1082a1a3c34583c7135629745da89f193e228fa385c5710ac626dc2c684ad0aea035405084150ad60d0419c82e11db2009c07a8e9900162b040f481e1025a04a44c1803902c63c842f883c707ca2aec52e870b17412b06013800b0d221a3c1118e5703c626bc3ad8ac09caf009c72b40438086087276cc34106720b842b88563136e1634256857501aa028420a8ed903d207ac51c8a5d078e05940b1812c9db30d0419c82e10ae2158c4db858d095a15d406a80a1082a088c51c8a5d07860f1c73981631daf375c467c0ab0166233a4dbc0d501420ce41a589b704a61a3c345822705a23b6423e861105363b5c16f8ed513f609ea76cc0d501420ce41a58253044e1604346868b1dae192416f84d51daa2da45b88e2d1cc93b5e06a80a106720d2c129822706820b8407a8e991d4226bc06a8245168702842b18575082a1a443478e2d1583284c4f7c9ef0d22263a4dbc0d501420ce41a582530ac615d420a8347056215c4256868f0d1a1a2c11382d115822a147638ac7146e0fec12285ef137226d44db8bab0c662d0a560c0d501420ce41a58253044e0b7c5608ed51c593b1e05085630aea10542b884ad150a0fec51c4ea38a02192251bcb95146e2ed2563cac716ed3a861a58347042a086c0078e489d3315d42b88e77075d2b062c0868d0d16192416f84d51daa2da45608b769c5b0fec5b44deb8c662eca6ebc69113752b1e5b4848316e12b067148b7094bb0fdc1fd8b80946f120c5d647c586960d04144824081ab1604346868b01aa163c52e864b0c920b7c26a87c515ae2b1c1a88a3709f637ac56d4a3794ba1a2c2c0868d0c961f1406a858d15ce163c56b83510c921354168857d0d1e2b7c24184450eae1dbc38b827904fa177c560828515c51f1634585810d1a297432480d50b1e0d342ba834b049a008c1118dd7001638b427d87c5146e033c007823901e538b606a80231bae002c00b8e2c9caf0d2c1a381ed0382087402181289baf03dc00380d5049a088c011868b0b021a3452e864909aa192c168858f0afa1a3c1a6857506960d1c1a08e570536078c08a810b01a6032c1f38dd70472) (ReplayFast.packedGroup 6 0x18563c1861506f91e0e1a88e3c8e1719c43e841bf826600f42bf83c506c6116a099c631007a15fc0e880d50d1e1a2c2b58563037e2e0436f860f0c1a0a6c23e8de10a062e2457e84db0e1604ca36fc631141106fe01e80d5037e37841bc857f0d1e1a2c06a860d0c1e378408f8121023215ac2b186310a0611f414d8dab0aea10341a6834105a23b540b4800b0dbe29744f58ec501991b7e06a857f0d1e1a2c47146158eb63b220dfc6310ad6158c0df85091daa29920dfc1bf1b5615ec3c087cf0e6a074419c8347056215d42b1840d0c620d2c30a837d08fa290c12988e88c2b15d42b1840d03a229745258703048627920dfca6706f100f606a856b0ac606fc6f086150b0616f43c1803d078e141c07a89f703a206fc06a85830b7a1e0c01e8b9506960ce41298ae9048a0fec36f403d81aa160c2de8b951bc207942ba856307ce105401e8a41044d00f601085bd0b6e2ecc76a80f50332002c302803d0196090c5018e2713691e0e0df80d50c2a160c2db8de103ca1f645c6857b0f021e0c3c287cf0f7a1ea43d1879b0e2a245c1e183c90caa167a48bc3e7122e089c51fc2430b59245e1688a3e8fb306fc06a86150b0616f40e88de103ca15ac2b1834b0672245c11382530fb20f1c28380f513ef066453b47d9844e090c1f387d8922f06fc06a86150b0637840f2868f0d160b4476a80f5148a0f1c26a816314ee245c1fd8adf1be627dc3794a45837e03546f08ed50b0607941f38a4494ef008400580cd007a1812522c0f50aea158c20a80210332002c302803d0196290612187d99c7626d2302c1230c0a049230ac7d9037e18545ca8a0b807627d616f83288c2b1f642ba8563081a06fc06a81d11bc215ac30a8329175a140c5d181331682137476789f482670d2c19c80f502de04cc11349f58d222902194c68d0d160ca230ac7d9037e03546f081e50d1e1a2c1688ed505be2e8c76786148fb31f645c081bf01aa37845c484db0ad6158c31885031bb21f645c081bf01aa37845c484db03ca0b4451e8137171927ae56d8adf09b638923ecc1bf01aa37844f583798ad6158c31885030aea10341bc8a5d07e22b6c517856b0ac618c42818e2286f31f64476837893d7158c06a8de10c6215d420681e506820ce416882e101ea27d452e875b07e22b6c70f8021053627ac00549f585a2245e347868b0af61e043e7873514ee0df2471ca270c190de6346868b11c506fe48b8a0b01f207442ba8563068e0ce41588379137213f420a80210332002c0df816886f3074419c8347122e03542c182b10b76399c34785750ac610341bc8ba3176a2ecc76782a30c3627d21bcc1d1122e399c5428a0b06a2074419c8347056229145d083f10af61e043c387cf0ede1cd43a2837d06f211f472e8a4307923b445254a4583a20ce41a382b1148929962ba8563081a00e46ec867114ca3742505ced503a200ec5428339122e0d2c113824304a61c0e1a8857b1cf21e040fc81fb0f9e1c0c0ed80f70042282c0054a09972237145ca493d83a20ce41a382b10ae2158c256834b1581245e2b88563095a07441a583470672299c15886a91582089a354c1d106720d1c15885710ac612b42b583410076141c54282270486089448b8a0f16822ed45048a370d520f14151814b031224f248bc5630ad600ec28381d106720d1c1588691122e0a8c59e8bab05a6137c50a494d833200840b38125129a002a533c5710ac612b40e8834b068e0ce41588ed514ce2b06521825294cf074476a82df0ae2158c2568a8506720d1c1588a6707f6290c5254a6783a2299c4f288e991d2292a533c1d106720d1c15885710ac612b42ba8a431d7128fe13c828515f1284e26a83c4933739d400546159be615ec14d87810c2a1f3c4cd4a0385a209e41428b1093ef0a6c23e8614936b1a3c34587350e060df44da81da93a72ddc5b483510d1a1a2c2b88563095a2dc4563837d0e6a1f3c3888751088a110426a89d304f20b44476864d16f1274e22f868f0d1a09f42f08b750c36173453349a5922e0b4470f496b86a20de41d08e77153925a6346868b05be2594326472b9b860de2385c2d11c4917be06a8de116e22c842b5856306820ce41708b790a0e137c6ec45e7850606da1c4c5ef007107961a883551711035606a858f0e5506fe4a6812281ab06fc1c481e103ca1c2c1a583470682088c11380d501f2179c00540d58ac615d406a80a1037e10541c481e103ca1a441a6834106723adc17089d314ba27dc00589f912d21b7a395c3890e1603dc75041bf8e16035405085750ac60d2c19c841504a6089c0df8a5d1c5a26e476a41bf81aa028419c834b04a6088c2b18575082a0e242c0857d0d1e1a341a68347042a25ac11c81bf01de177c39588e9848a1b7a395c0a106720d2c129869116ea1cac47489a492d70e2406a80a1136e3a824b4c96911d3029c47448eb92d6029c47549fb8d1e1a2c4fd8def13fd27ee2f585f113e927e61a68575069603c400680ee93ef03dc38543898712163c2b1857501aa028420a858d0e1627e45c883fb13ee233a4fcc3890b1e158c2ba80d5014210544fc8039119e29744e983fb0ce22e524fcc3890e1627de07b858f0aea15c41d789ef803a39621c4c0d501420d2c19c825307111f163e289c69327186c2fb48e58caa173a3ebc6910d1e291a2f7c8e51325)) (q (ReplayFast.packedGroup 6 0x297403186150af60a6c3c38df30ede0b443a2864d09aa0ef2194c03f01262b5c2b18575082a2e240f280d50d1e1a2c5ca857b0f0e1dbc3a287570dbe0ca41e384d5088a110c23e860d0b6e1c7e5c6846515f10ca65c08a5d09b60ca236fc03f1411024e01e803f16d20354099829b03ca261c175403f812600fc347868b01aa17be2df8af08653018c1de41c5849a008c0694093807e00f406a868f0d1a1a2c04985bd06521924307860d05a2135414d847d055e38945b840938126071423e85ee8d2f0fec6de45ef8ac615d420a83510bde0f1c26a857b0f021e1c3e7876f0e6a1d5c1be83fb088a2b7a2f7c3510fa236f20e2c1c5007e1a3c34582af0c210de626d8dca838b158c2ba8093082a00fc1a8803d06960ce45bc8b7104a62b4c1fd822705a2071423e8dcb09aa136c1e38b6c838b1a3c3458a72812703543d1809283870f1c0b180d2812700fc1a8803d0bde2de45b8819901ea0084005809308fa06fc5308604837f0354347868b0c1e0a6c0df409381ea1a3c3458611129a0a6c4c34085855e04ca01fc68d0d16021401f80930b82260a049c03f010a024c01e85750ac60d0419c81c516f1042e1fd8e28807f021434b83c709aa00fc1a8810b07f62b7c50e8ae6821700f4042869707860f1c26a803f01261f140e185010ac60ce41a681a50ae212b41a88575127a2eac6e58481004e0de42dc8647044e089473986df03ba233c1d7835b0216002a36fcbb1004e2eac06a85710ad60d1c0f88e8d161a11ec142846513a10de601385710ac612b406a868f0d1a1a2c341834d068e0d04325858305a20d646f988cf00720a6c186812b0cee1f8409f8b0d0f8e082c38f8b5d051e0a9414082b513a900fe0428697078e15c42b184ad012600f406a86df0f8a0de401f86470b051f160428697078e13541a8803d158e27f45b846df8dbe2de234bc0d50ac615d420a83e70d2e1e8e099829b049a089c1688e2a8dbf0934113834106721b7c1704697807a274a0e1cae907f6070a042c09306a200f406a868d0d160d342ba85630672103434b80850fb21f443d185c10b06192432584d509fe0b440d288e90f8a11445148043804e03541a58347008523a61a888e8927b1a443478039147217ac52347a386a22ed45d18ae900c61e8c1de84d5127a289c07b845c927b1a4434785bb1766186c52347d981aa0d0419c86a906f20b842e0803f0b05021601e80930d2e15d42b1840d06a21a343458571095a02143e881c30fb20b7c326822709aa24f430a88e997422b9c03188e8927b15c42ba81e703ba03d400588cf00220eba3ecc093007a1a5c04287d106a21f645d58ba115ce2cf403184dd11d31e8c1de47d9812615d42b1840d007a1a5c04287d103861a2c346856b0a0a19341688571095a0d443e2ca290c29070e2b88563095a28dc51c40858aea158c20680d5069a0d2c12680230266034c06781ef022a0214111403f81aa0d2c1a3824d004604cc06980cf044607bc08a81c3001600fc10e46978aea158c20683510d1a1a2c2b8834706722ddc5b68b7907e20ac430a84ad0b82192426a84ff0af62c843c380651bd118564fd868f0d1627c2049c5750ac60d0419c863101261f1430a81c58d2e0b841138225049a10541e383c301ee03542ba857106960d041ee8e750482002c2c4801d0b060ebc22581088087002c0f88123038a010a3e2c56311d215d42068093007a1f143ec837981aa0934011813301a604541bc491788fa1af2474c03d012615d42b1840d0f8a18c41a0833905c21aa43ecc7d10fb1238e31f8e850e891f661a880390ce22e8457380630f4637441de47d194ba0fc456d47c58d1e1a2c5bb8b6d0ce20fc4526861b030e2dd234bc0d50aea158c1a5834701f226e420a824d004604cc36f822303de002c08f81c10d2d1e8e1a88ddc8d2f087401f80ca86f303541a685750696093401180cf044207bc042c00b010a00fc07940938c620d442ba856b0ac60de430a80270f46089c112824d082a0f1c1e1850701ea002c04986968f47185401383790ae2158c256863106a215d41a0833905c21b7c07a841500160f1c0b181251e421a5e6e28ae715760fec02d80030d2e25aa36fc0d5049a008c09981ef1e0e0664728800a8c2b00f46e28b7686f3158c318803d0aea0d0419c840d0c2a0de417080f50d5237141a88bab17422b9c1f884db00c625ac6ed83bc8d5309344f246158ad6158c31885030ae212b45638b6d07e228421c4c027025904ce126802303e500f6346868b007a15fc09983891dfa2e521c4c38901aa00f41a8868f0afe1a2c307829b0c2a18321c4c351026600f42bf81d1068e0ce415886a91cce2ed477f86df01ee0e2430ac47d0c290e2601e857f03a20d2c1a3845d08b213f41ae8ed5071208940e182148dbf27fc348868f0aea158c2068ba313e63b3c3e246a98dbe1aa4381c96900751aa62b88563095a074419c8347056204cc3818a4314ce1aa236fc5710ac612b40e88339068e0ac409986df127a290c381878385be089a381ca371d8e292a36fc03b141d04ce01e857f01aa1a3c34581330dbe183c306829b08fa37840f28b89037f15ec3c38df30ede23b45064133807a15fc06a868f0d161e0c0e8834b067204cc113824304a61c0c49e86a8826704cc76a8a6701f213f40df47838c1e183423e829b06a2) (q (ReplayFast.packedGroup 6 0x1a8a793c01f07310436005810d00a93c9602580f0808301040794ee19dc21d32041c1670106032a791c3c908be1ec23ebc9c30fad3c8626d81a69e3b1efc7054f138f0600ea788cb7905462ed24fdc05b13f51f6e02d87da9e1f2eac3388bac96232c443388b0c9e1712ac3084f099baa222a706ce0d0ded3c1671c877d0b353a5e1dc8e970e7d26be10589ae93871d6c348868f138526be00e81ee919f26bc3ad88ce951b08040fc8a8c9dff0b0c3164efd8a3e142277dc01706dd3bd61328ea69dcf00ac0f94ee38646069276fc04d059604fa76ec58508ee0e9c00a83709db736f42d14ed98bda165a76bc5c109fe03e422d4ecf8c36165a764c0d3019a3b1e13180f29d8b0fc41dc4ec3898a04fa75cc29b03e11d9615181d88e4b1d943924eb789fe03e45c84275845209d2750c33d06860a4a74dc2f904be0d3a6f4c6510c96148c6f44ab5956a2acc1a74b35966a2ccc1a74e998c36166a0eac2a303a93a4615182769d1b186c2e84e8b802e1624728826f17120dba743c26b1d4d3a1613e81cc9cfb0a8c0ec81f5171b2e340e64e7b824613142564e7393e209da733c3a11d013986241837a9cbb10ac1cb4e57858a086a729c9d50f0d394600b85890b6a09bc13581ca9c770a2c7864e2d87920dca715c6190bb9389e2be83969c470cd410e4e0988be116a6f7c6510c920bdc3364de985fa19b26f0c2c30c551e961f987a51d01376e0fd81d89baf161423a83729ba7135423e8b909ba32e5422d4dcb89d213cc2bc4dc38c9e19b419886809b7b1e5c3bf4db78b0a0dba6d7c4751b5711645cac00706e52e462e0845c971b09f413b472d87721d043964b8988623a9a5c0c42b1d4d2da61de8e8711152d0e39d837a9653119422049d389ba274a57ec01100a52be622f888a95e3117c573c01107520dc2197c2bb065d2b5e1d2839695a710b42064ac783ee06e2560ce3d14ed2a16213836e94ef0fc41be4a739bb60ef2378c6f10e49299e1e48a6588be0dca530c4d5034d297e168816694bb0a0c13b4a4d873a117c1b84a4b8cde192a523c5f70b260762397c2fd0e5d29161d0837a9483186c2e947af8f5e15ea51cc36f06e60e74513c45f06f624b64968440943b1a8c38b827694230a2c1048f0c941f0a1413b47a98b121ea2506c43301e10c0e2988303031528263ba870e94070f8c1b941c784fa071a4fdc0d700fd27de1f98a2493e70e741bd49f184fa178a4f5c2010371275623e83e70735274e1de8e870f0d274626a864e936b391437e4983860219b24b5c2810fa125a67898440929b090c0f9493d873a23a61f383968fb7035c3eccddf0d7e01fa3e8c2770f9f38240de47cd83ea090c0f747c78b72043a366c2810d991f162328cd48f7b16241b947b18b12005c1b9478b80521e2a3d7ce4508811ea600b81ce8f4b0ee41ce83c906dd1e8e2dc8e7a8f370ea400f80508f1b0f4c1dc478b80263baa3c3c4dd034d1dee0148eea8edf379c1de476b87e60df2375c35514bd1a1e1a986ea82f300440bc40478022011a0bdc1a902f519de34286768c3f1a2430f437b86a20dea32fc6870cbd0ee61a983b887770d4c1dd43b786a60eda1dec35307791d963bd876a8e4f1dec3b246f18ef61bc2001c72700051c6639387188dcf1c9c37346d58e4e1b52361c7270d8510963b784248dcb1dbc37246d38ede1b4a360c76f0d811aee3b786ba8ec71f1c3b1475d8f8e1d723b4c7db0ed11e163d487b08dc71ea437146d18f521b42353c7bd0d4d1e063de879a8d7f1ef435f477d8f9e1e3235cc7cf0d711dd63e687ae8ee71f343c5457b8f0e15ea2adc77d0ab51dc63ba855a8e9b1dcc2ad474b8ee2156a212c74d08491a9e3a5842480071a9c00144458d0e14dc31985131b6d11061aa8440834f0d542224193834e064a0cac1a703290df61a8837c8ddf023c37746c98a8e1b223abc68f1d211b2e34686ca8ddb06cc37646b383661aca144c0150511042600b81088e8b00a4761473581aa3c42398c0131cf91cbe3468e8a81e706cc07940ed836603b2075c1b301d503c60d980f081df06cc0774185835e06120c1c1af030516ce34885b28b631a442d8413f836204fa336c68d0cd918be347862e8d031a2c340462d8d1e18b2315c68f0c5518a634786288c4f1a3c31341a5835a069233fc68b0cfd19f6345867c8cf71a2c33d466b8d1a19aa334c68d0cd1199e34686668ccb1a3433246d983661b6238ec0d50e39062617f81888e53194c327432f865e156c74d872e8e3f1ca41974715865e1cc439746df8332033230ac025073517be072809a86f30d442418378882f15ec6d787a48823105c2b084108887018c730434d8486089a187c351061d0ca61ee8240812736e437b40438482088a01fc29b04f500f606a868f0d1a1a2c04983290b82192432584fb05a236ac01e8a290c1d00f601f809306521a2c34685c10c9213ec27f8dab0aea158c206864b05a203542c1803d16d20d3419c8b910fb22b5c0d28df30c2a0a6c22880428653024c06a868f0d1617bc36f41e585a2038e1148224812700f401f8b6901aa1a3c3458329012616f4157860e81270ca401f809315ae158c2ba8415171207942b88b91095a18541e384d50a022ca4030857b0f0e1e143b787a90dca1d5c38a84430e6a0b44071871e8e6b09e40aa810115f11856346868b1702) (ReplayFast.packedGroup 6 0x1cd4348868d1b6a09ec31a88b4837f1cd40df888292ab1a3c06a868b0afe183c14d860d08fa18d471241bf86aa15fc06a868b0d1e183423e81be91071cd42ad863100723c3c1aa86710b0a2ec432a8dbd0b411cd62c487350d161a342bf864916c21cd41e283c90ab61a2c346857f0c92220c11683dd1579220e5d683551db51cd639a84d50ab615fc346868b0ad6158c4aa85070c9625941688883134200f2441c68f068e0d041aa8bab0b1216141488b55174e0a0c30d888293431dfc4d1857b0ee61c6472289a10af639144d187190efe1dcc06a8df304f20a6c4fe8bab16e22e9c0158a1983e207d476749fd8d221a3c34681a7111600e42f88bb11c8627762e58a7093430354347868d1be609e414d827d0bc2117c4458bab16e200ac0f881f51db200e24aac73509aa156c06a8955175a0d547058e33034e11f451b80f50052002c1b0839892fb0d544fe47358afe1cd401e49799c5e223a4aac57f0d1a1a2c75146eb8ce21baa4a5c3511b9d240e00c8ebe91ab007400547d789fa0f122fbc241044917b61ee83c28ab7156c251803c8ab703dc2bf845909760da400544bb805200f20c9c3f1143d010e021803c82bf00ac1cc404382be064c5d1835300860e7425d829b01aa00a41cc83970956277478844bb9c721ee406a8029073211f425585f71769112611c801303950e8e06a85750ac600ac1cc839708fa104c4c9829b0265064e0c9843f00860e742ba856313861f5c20980250d221a3c1a980d50ad6158c6da8e3914461df42d68597048607d43c181ef007614145908b7109ba29a20c9c43f00860e7406a85750ac62e644e187d706aa104c012839908fa160c2de8db51c722e84511877d0f7216b42cb85f7048607d40e981ef16d9043606a8582808f0d545cc82b71e89010e021819309aa00e4346868b008e19344d082df1daa0d4c5b6404782be011c021803d03260e741a5834717462de41a9857b1bce04342e4821b07ce003c18883b91da20194574842316810c461e48196821b0d4c53c80390a6e0e7406a86831eba144c1888a9f003e003c0864311934639ac25d859307461ac473c81d90fc60c442f64047808600f401c81930a6e13542c984bb02be0e7406a86910d0615d41a58347042a3d74422851312f202840128399072e011c4a58ee5120606ac4d08ba3153e0e8c018855b11aa036407980c3018238044be895508920c440ca84dd1759268606a868d0d16160c32685bd05a20b7c4b7803b16ed011e01e8979004a010c1a58347042a011c01e839d01aa25e4012839706960d040618a1892f300f41ce80d50aea158c0148f508db7091473c4043808600f41ce80d500560e5c1cc834b068e26f40f781f3043a1b6c0e08222808700f41ce80d500560e5c1cc834b068225e44d089bd14b600340214a5b8aea035401583970ac6104c4de839912f20d2c1a080511433039402145ed8bda19da4d0c39d007a00ac06a83971342277677389bd8aea158c126841293430e7401e802b01aa044c1cc497981aa0154105811303e1015600e805492df17b46f94055801e082c02a48e9801e3d620c9c39d0d221a340c98973116a3d6a2e4c0d506960d1c4b741938b260e740c983c90b3a25e20c9c15f073a064c2e48dfb06a60354031857b15d2379c01e802511d20eda2e4c19306a60e746fd8e0b0af6018c7198de7076e0f9c2e4496f872e007c78045c981aa252c22f888b137a10fe06a82558b82160a0c9c15f17460e744a5845f03262e747a381871c163d545cc419388be0354347868b0b8a186c2e48ba10b7a183423e819317320d5471f843e83271a441a38341088e0a4c4ee415f873a18c401c8f670c6a18cc32b86590caa26840af80d51e8e252c0c9857b1bce09545ce8dfb076e018c1f3896f15c509567a3857b1bce382c719845f01aa061c12a847d087e2e646fd83b700c60f9c4decadf12df00f4012839684ab00e406a86910d1e1a2c52d85eb04aa222c4de494b8aea15ac1b8836b089700541f241938ad618c42b18503087600e406a868f0d16112c7a9860d0ce226f20afc0390d221a3c2ba856b0ac629a450c8a310a12057c0b183e50282252c4b780670626150c0bd81930dd126867b3839d0d221a3c1e4859d1e36268473a836e9e370e741e48f670b3a164c4bcc69106de39d47b1897883273c6c0c94f678d1a1a4445a839d12e63d6e3bf87970b3e0f247b14a1b8c621a443468341067203e450b82e111db29ac4768a1a8be719c42f947d781aa3d6c3eb49c381aa0f9c7ad89c29ecb36f42d24f6386de3bde1a583471ded043608683989ec3007c02349e1850627827afc1f903ad3d761ce89729eb73cbc1cb4f598416072a7abc28703753d56719888a93eb00f415b856b0ac6140c4fa85049ea715ac2b184470a053c2678482789ea3104c1cb4f4f83f206e473781d69e9b075c7a5ce6b0f293d2614d82769d0b07d47424f4786aa0d4c5cc818717393d161aa835317322e840c3861b17393d0e797800a9e83007c118415b8012001c2b5834102b63ad279fc2ed167124b6496837c9e7b0f9c1cd847d1e7729841e34f398c3617ca4dfc5c1137d3cde0c581689e6b0e6c22783c69e671cec7404f318aea15ac2b1834b078e141c211819900820332797c34b06720094796c02b04a52aee3388aba9e5709140eb4f2980c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7407b80f50a0a00ec75a85830c9a16e41688683072e0e6c08c8117129207140f981f1043e3c9404b46838ad603dc07a85630a0a011c1a9894914521a0a4a4c5710ad611ec3468b7116ea2c8457a84dd08ca391c529471d929e03540c885830b7210fc02383530d1a1a2c2b8856b0ac60d1c1a080f50a0a3ad423d82930c9a0b4438e8949160237dc5d34949868e0d0414980470d1e13745768b3908ca0a144ec471d8d1e29444a489df0b9a1c724a7c04703220354347868d0ae215ac2b18347068210fc2c185b901ea141475a847b052629bc4a78a5913ce040457684dd160126560fa8714930f2a7c1008b6092e7056c55e822d16c11f2e348899c8e3b040458447159c721df42cc443f832210fa341c4bb01aa26f40f94675888e1412339c0e500a1196616f82248c1f0b4413c455b80be12e61a98dce85db12ec005410d8322043215cc691133e1a443468db105d9056e01e815b056e064406a82b91b8a3ba45d8442583f6075a15cc655007200f40ad82b7008e12ec1a98a1b1b6a1e042cf83d31c022aea0adc55b007a056c598825d802a1dea0adc56b0c62158c281804706a61a44346815b007237645358f0f05a219545d38a290e39056e0c880430ab615ac31885630a060054023803d09760d4c06a86910d1e1a3434180391bb229a453586710ce619d432c86550cae38e4705857b12e61df471984b9001616640ad82b9034e251c30f847d03521f243e5839b0d621c541f383cb04ba10922adc56b0c62158c28180470ab6183c2ba856b07ca011c17683d3119e25ce1a98e40919f117c7778ab908ca2a92307c35306960d1c1a08339156a017c1e9869c8ab715d42b583e5008e1a44346834b068e0d0419c84db156a0f4c51a86331465105e1ce8e80808f00f420b819101aa15d42b585630056011c1d48011032e0e641cb855b07c9011e02381910086105c01580d50c1e2a42023c6910d1e011c459460f9c161dfc6f887730b3207d410081f1169a0a6c00b8b8c882f00f43078025119e090c0c880d50d2225cc1cb83e7008616b444b841692e700f4348868f130e2e6415b8ba112e63d1c4c8c61b1165261e1aa8973919e00f41218b6d1cf207ec1d48a90919f00f45b6897317420adc4678b9905360d544c3822692e700e43388f131745183e5b6819101aa1a3c346868b068e0ce43078ba30b0600ec50585b90b820b7c3c18ba105622e745cc864d04860a8c26a81db13fe1c243838e451be2069c44582770bd62802307c03d16da0d1c19c8973056e2e8415882a30c1d25ce01e8adb00522db406a85750ac60d1c19c8413048a0e6c4b9898f89560ac24b9c56b0c62158c28188cf17420a8c4d248cf8d1e1a2c785475b84f61c446d6888e8c1f27fc01e82b70ce22e822f7c6c501710bb63488a2c832316240c8834705da0d2c10e83a90079172600685ee8843381c0dd41918b120bb41a58347042a087400e8341007a1084120801105da064406a85750ac617241cc855b882603944d58e0088430bb40c8803d0b9226f4111435d89ba222a176c2ed06ba00f42bf80d50d221a3c346868b14921084306837f12e51086346869105da0d74524803d0b121a3434889990d1e29c401c897307520dfc53185eb16ba080454e43a386a61cd2176c03d0b120644348868f0b0a0bb45a68b9d0caa2e8c2108ba10c3622cc4cb8e0b1bca29e43df83a316d91086345868d0afe192c168864909aa064406a868f0c1a183c15b847d053638945cc42ed807216141ae803d05da10845d9868b0d1a15fc32484d50c960d4c6da8741077a0b7c0328b38884315fc06a868f0d1619c431986351762183430782b708fa0a6c7128ba685db162401e835d0b0a0d4c0c886910aea158c32a82ed16c236d43bf8a230ee616b4210801f005600945468413131d108612180d50d221a3c2b8856b03de2de40fc89971d9e171c5da8991056e11ea176c58505d90d8603283bc85db1a2c346857f0c921354325835303220d1c1a082df13ea0a4473886910d1e0bb44f08b1886bb27142c28a5b0eb60f9c01e858901aa233c012839b072e0d641b0835d0752265450b857f0d221a3434586490ab60ecc76689c1049a10842e38a4e8ab700e4348855b1bd628b24cac69113160ecc4ca8a17942e002a467c9c50b0a296c1fb83e7007a1624348868f15962b8c467835d075228dc54049c594b61d6c1f3803d01aa1a4434689c51e5e0e6c1cb835906c228cc1d98a6b142e3d0a53ecaab040229f250bc1910afe1a34345856b0ac6114450b850502ca192a52dc75b07ce00f42c4819101aa1a443468b4d14b627147978999072e29e60c883a904022a4252dc1910b122d341f3803d0d221a3c2c28b9d119e0d741d48a91146f08046dd8996919f03541cb8f2f119d28ae20b89a8934300ac0f845f39e3a17ca4b2ce0b12ab37c413b47359bba0eda2adc6910d1e28c42e38a2a837f0d5472041918ab61cd44aa89a10e6a25542ad863100723c3c4b281bf04521a4434688b50b3e0f240c88a1e92ab06fc114873506aa25546da87811cfe167c1e48a1f844a0f1416884d50c79255639a80390ce219544aa8585176127f61f385ac92ab00e43198954938b1a4434689c49107090c11141bf8072156c39a81bf110625942d089a18caa16145d349658f3e1c643c0868f01aa1a2c2bf860f0536) (ReplayFast.packedGroup 6 0x131c2a3851f08520352528c3c3078e0e5c1cd89998a8a2662527c43301e515462a88ee29453004c11c844913fe28a40e74a498caa175251fc4db16d128de770865e946b136c4454a33800a28b611282230396073c50582f1145928a61788a2894630b7c0b64a2d862e28a6130808e943714bc0c54a178a56062a505c1cf058a072a13ac27514811e7e2d186c30f3d28060078211039927fe11c801308920b140e7471d80561c724fec0d7006d27e6007820b13cd1cce39987730b3127d629380d493cf072c17c81cc93c700ac1cd49e185ee08924efc2f1044927762be81f093b3109c20949cd8f5616b24e2c5530d01083600e820d03d9270e2c78ee69383133c76f49bf8a8e153422e49bd89f62e424dbc22705e6088a4d6c24704d6088a4d5c5530cfd269616b8167133f0bfc1124271887209c4753499d8f72266e33885f8933313040c843bd87ee0ef24cbc64d0ca208942dc89829317062c0b5498785b208924bbc3db074e03524b9c58f005625ca4bac223062a0afc4a7497383de0afc113831512c32584113411f882200ac2aa84110826163c214811f073125be11d822492c3088c4a7c26705e6023a4a4c1ed12830c5411349018466088a467c023119d23b60d981b1003a003c105804e91a706cc0d688cf849a032a1a0c58b06811f2e1fb8ed08f8710ac77a47938e761e4a38ec58f072d1c0e21a85b08d6b006c7754699897e1a462a680d48d1f11f40978e148d1b13841de468b86a637b22e4c0e5001a1724341c0990c8f0bfc75a457981e615d613182228ae3130c316456b81ee12942df84588ac70b3431744bb8a9e0c84304867c887f089c11182f304d209021afc3010cd50d3e26882cf027d0d2e0fd859b1e9607621a3c4d1098a18421a0c02909560e6a19cc4d10c5d04ae480897f01fa248a093c127001204aa188c4fb07890ae6111831704490a5e290852708b50a5604f809904d203c201cc0391d350a4601c8dca832300e435a418980721a620c3c0391d55044601c8eae821b00e44d640d5807215e2047c039069d00f614b833b052900ee0068021027219ca01cc03d007600e438189bf011e2dc401580d50322160c2dc8ba70b7a2eac348868f0c3622cc71c877d13923b3c2ca81f5073a07bc4e18a3e811f0d5401c80d50322160c0478647044a089c114824300763b6c71c83c9139227f41e1408f80760f1c1e283e707923b6c71c8229139228fc111404789aa06fa01fc2d1044d00e601d803d021a03542b585630072101c01283c707860e5c79a8507084606647988087019900e601c803d06960d0419c82530446089c17080f5008d00e601e80d5005600e40f981ef007e3c1c005403f807239d41114039807a00ac088800b002a043401c85bf0b6e093401e802b0222002c4fc803f0ae215ac1a38341002e0a4477b801108f6061c32a81890d221a3c34689dd011d061e1a3834105222b8c55c8a9916b23b4c06b820111a5023e348868d14a900e601e802b00760434088800b049a03541a08339011e089417080390b86128c3eb835b073100e601e802b0222002c15c8015007e00e455d81871e1e0d5401f867116ba08b458882810f110ae601e802b0222056e00b800a811f002c4fc834b0682023c00b8240811f023c188411186820ce4088815b087615ac2b18e0306be0ae401f435f82b610ec2b585631c060d0419c8111007e1a4401c86350c662852188c28900750bb6116878885731a4434688ec83131a4434689e282b709344db810d057216dc2df8ba701ea00fc32a803b0d1a15ac2b1834b068e0d0419c82e1166a141c11282d3078a056c4b08189028e250215cc10d007e1a341a3834106720ae45d585bb01f20a4c5d88b0d05c22cf432a828505a6273215ccdc5007d0ade02d86a284eb39143d9415b8caa1a3444a8a3c8233166413a85a2808707d40e6403f807600f40c880d50b061a44346804307920f1401f8355116a2eb42ce845310ba011e014899a807f00f401d804307920f0c2038ae907ce03544d18db50e32288c2d68243048a089c5bc82d1005600fc0f94043807a064406a85830d221a3c0148043056e03dc25185bb176a002c1cc8bb30c360d6c5184043807600f406a8bad06aa36d42bd8edb14463914114822304863cf42d6403b808e12ec01e815b0076010c1e481190ef6002c5a080f700ca2eb426e8dfa8087056c01d803d008e0ae43e182ed0f16010c2b58341047210fa176c03d0076056c15c819106222a7c023835306960d1c5b0821d130e0bb437a89ea85db1a4434682ec85730ae4021819106de0e74023835306be08a44ca81ca887f3ad404f435f808e0d4c76d42b98076056c01e8191032e1a441a58347043a261c4c540438076010c00a8e75002e25cc3e540438076056c02380150f8500ee01d8119087e010a08cc5750ad6112a021c03b002a00ec73a803b008600e40c880d50b06089432382b902321a443478a30823303540c885830b72089416f85bd008e046426e8f3e8233011c1a9819101aa160c11285bd05a225bc5d54043807a011c0c886910d1a0d2c1a3834106720f4c55a81971cea005c77b88cf14fa010c08c82ed8b3a266208cc97506be25da01dc2ed007615d42b583e5032203542b880f70b0616e423d8372807700f425d804703220354346868b0aea15ac2b1834b0682)) (q (ReplayFast.packedGroup 6 0x6bc2bb83491d4e251a244c7710ec61222479c1ad035e06c4479814711fd39762bb83491d4d28562bb83491d4e285259cc1b3035e0cfc1a48b390481391e59683d3154d390e1ee80150bda0f1456d818706dd39062418b2891c7019416984e10d1a19c44714e3f95c60352717c32504a616343404e1584be0902701c5251d6937b629286469bd70b1c265813e9bcb09340f74ddd812a286a2edc2c90bb618ba134c26901e5376603080029b9711dc23c80d493a701944e94ba780c62e9a6e2c39908520e6a6dec2f9051d36ee1e28427078d36c6008836c976b14841f24bb38efa1bda5d8ce5b0da237c40838bad829609e25d5c3a91e4d2e9e1a983f71bd92e8e0038eca9743155c33e4b9d8a4204242178a589733093c124808e940700545014b7987ba0f025b6c28116b306f45aac1e504f12d361d383708d33109c2e082970b822e4434c845a95531b4437d4a7b801a371a378c52d0cc917de19882dd14de296a183cdb5032b288c2d640b1860e0b543788194815b0054211406b800e0262034c06b0ada1594034843b0a0a140c0d781ad05be02b2035c069087615cc2b684d500d60f9c1df80b10bee117c53d888b0ea236e423d8585082e0dba53dc4d500d201ac55480b08bef01ac05883e700d2135453d806b077e1ec40d981af051202c41ba85730aee0db41d78b4d00de006c2fb4b4d868a06cc0d6834900322e344678214967b08b40dc4aa987ce29ea550c1ad03620014003812494f706b40d88005000e29ec732498f88fa3992058c98f167a2a84058802b00de05f44c78b3d15422d3459e898f15422aa4034806f016200ac0d681af0362135414085f7000e059c16882790e2e391453d81a68bef0cfc1a4800b02ca17da554c345067e0d2419b8aa900b62b22550c1b3035a233a4c7caa100d60efc56d8349066e094c59e898e969b2a8c02d8abe95432cf45b2806b036606b40d780b1155e01745928aa1155e017407a8b249543059c1688559035a06c412180c71622387a4c7c22700de0594051c345035a0cdc0d880290246263c092406f80de016c0308aa680df2a8402e8ac280d71cd41e183c9036606bc2bb834900020a2475380a315423b6c037806b11912cc60ed827b1563090c01f40af80ae014400782148147028c2bb83491d4e00046da8a23036606b42d680af014a234253dc47d0249250e0918127005212b2466c1ad0362009c07a82af024502c6557805b15a902b607a8166814706cc0d680ad0162028c46647bd8536049a39ac1b3035a2cc2034cb550e6a15cc0d981ad0aee29ec558805b16da2dd43de83af118a250c5a6806892872ddc27e88e187422a1a462cb59170901a60d981af118a2384034894296ef0e8454947bd836606b439a8a7b16aa2ac402d8b6d119e2dd41a28349036200645c680cb019a07d410a824307ce0efc0078dc700a20e743de844d170a2dbc0eb8aad9cbe3a0253dcb550e6a0d140d981ad0aee0d240d8806100ba2a845ba88cf155e2ab47538b7907ce2ddc065824314f62e340fa821503ae003c38480510e76105a5c6c1b3036200440274a7b80ba2ab45578573068a06b40d78577069229ec10d83af03f60e84492814312a52dde5568aaf0ae60d142bb834916ed2de65568aaf0ae60d140d981ad0aee0d240668b77803229ec10d83af03f60e844c44b75836606b45b8c025080e03325b6cadd09fa2b0a5b4c28115d52d860eb8b1c96bb0e740284b5989fa2c925aacb3d0e692d361df8b30967b06cc0d7828895630d1419f8349066e2ad427e8aa68e6b1cd40d981ad035e2cf45cb8ad900b601845588b2d0e6203e45a5816705a200540d981af012e08a457d828116831f3c13c4b3d8e6a06b40d7806500c62b0c56e80f902ce0b44031805f154206cc0d787311592000455f82811be91cd62b281b3035a15dc39a840d1663008406647358e6a0d1419f8349066e0094598805f167a080c55a4b3d836606bc59cc01501311cd60d981ad004203342b28577081a2cc40d981ad019a0f9c1e484d50e692cc65cb8203835a06c407b8202964316fc2c1473580021cd258cc6551ec926060d681af001605a400d8a868a87150c1898194921f129415848df836606c44c0890f005e237a588c29b024523160d981af00da01c44624b0d858207c253cc42d14f12c2616282bd03e119d628f85450ce92c060cc8a2f01ea059c292818a95eb13042564aed803604b2574c4df1115236e1ee88da95c7131c25f8398847f15742b48412847b08f411f808e95bf100c2058acb01aa0e9c1cc4adb880e0f0a565c37f14aa3bec2938108957b16d472e8ea6957709943e185b50e392ae62c68e8e9557130c31346b78d6e00da552c027055607ca54fc547082927762c481cc80ab00740078055058e0b044ee81cc8d6708e41124055809e1acc02a4a9d864e155c0d24a998a4619aa548c66b0bc92a361128227046e08cc540c24b011d0ae611c82b894fb10ac2d84a2994de19fa09bc587026d0ae61118225057228a21afc52d06bd29e613180c301dd29c62a486450cf929be192831b044d29a626684c90211250618e894094c70c944e24a5b8c9a19442dc866c945b005c2c48a2c86bf0d7c4f0866a8643154c190867c94a7294c1e14a598a8a035426084bf021129560c4854d021212fc06a4a53802e16243de83c51df6) (q (ReplayFast.packedGroup 6 0x6cc04b4f0b85f60be47858f309e6b1e142ea4f31867a0bec17c80f1012d3cbe3ba877e9e4f15a420a49df85f2277a792c6550c7916960de85a51e371e0437c4f1781263a02718c2770fa21c441148dad1c62088a789cdd508813c4678b89929e1f1cf41bd4f0b813e10cc04b4a6b862a023a1ecc3d914d51a0e1ec83c3085a1a0a323c64701353c062bf857d1e013c1e17a8eb49df7190c77d4f01891e2b8c22c4efb85ee19a277bc26104391a461e38dbb0d213bbe04c82ff01353b9e1f888e29dcb06ec4aac9550df53b86192867e9dbf148c3324ed98dfe1c6475c4ed585063ae2504ca090ba93b4e26e83ba9d7306ec0fa8eb904ed3b4638c8b6c958f268c37f81f7158e3b3e7178e788d071a0c04d4ecd85a628f2765c4830f5d3abe27683c49d571bf40dd4ea38a3e149c1e24e9b8caa0b4c31e4e759ce21d643c34e7180ca000a72fc37d07ce3cea72ec00d1c91391e0fb8ac703ae38be11488828d3313ec1888699078d379628f80d49bbb11f43d74db39c0e1c3c6ff4daf89ba019434e442183ee10843874ba189562e06014839896d30b7c3284b61850606ea59fc9b113452cee37f871916da322259ac4db037d2b7e7358df315972ac40ed4a819c0e37c45ac4a758ba611f414d8a718c32184a536c23b130d29ae1ef80d494b7141c04e4a2b85a6137c7844a0793320f1a502c52313051e9603187a4865f06ac19749f78b122b7a3d7c3550f5d0aee0d582ba93c7018c4fb4083800a020a02ac20b00a927162c48aca92ef0e944bb4905884e241247ac5bb11e926c61a880029303003435a4949849625222bcc2690af125ce4b989c29203091c4804673801a19ca4b8c5851b5d08660118de4842f08641a1821692db03dc6d9468d80ca1a324b3c3250d0105e600f81788fbf009c3ef495f85fe37722edc4c90bb5080e014820292b7163c4f14339864e2e820afc58f02bd0b3e1678338928f0c6c53846ef8b123bea365c52b0ddd14c629886ca9243135423e845c923b07c40f98209040e2a0248cc42d01dd245618085290cd5244e2c7858292230a0c1408c8c920b15a42b7842906de0db447fc58508f523d623a8459000e0dc2286c3fb048a271a285c50d0aba142a473c465037d234651187048fbf163415781f28daf09bc5c042a5826a0a943ef86d6905f15f41eb836f0d5f10a41e144bd83a206b40d78349066e0284122825312310aee25e82bb0d5d1f662c685828f43193c32685bd13891e661f3868a8e6f06cc0d6896711ce029c4d846398b7e128422e4539954e035c543432f897a0cba1dcc4750cd9052e06b8ac28163144c31b84e4813b038c39b81ad035e05ac0a58639165a02743d081b311fe2c543988aa700be02c429c8b3f0c9e194c2d287990f3a36b43608de7077201fc1f381ad015220bc56181c516c114e60d681af02d6052c31c809d165a0d4c7b2863111a206b40d7816b029618e404e8565066e19fc48e40b1829606b40d7816b0c722cb40d98731154e017c468873706a602743d08565067e15b41a481b10fb22484488891311ea14e448a82e7167e02c452d864f0142029c33689051c5e1e8a490c921005e003c543493f809e2a1a374c2d50e461ba248ac33f0ada06c431886370cd62452490c1f5036606c40178a87009e00244c0491d940e18cc31a8a0491ff06d44688b39044923864e485aa91a315b431c8577035e0f9400a81b3012e08a40d6816b02961cc458a8b2d06a62da43c44737835a06bc0b5814b0c722cb42b28345067e15dc2b68349066e3a9c39b8b3b0d02296c3358b3f0ce2234459b85bb166a136c53648d1835a06bc0b5814b167619c432a8a748e6f15dc1a48ea7068a0cfc2b683370b7a16dc2df866b167e2cdc59a865509b629aa31cc1ad035e05ac0a5833f0ada0f1c113822507ce0f14121822907921cdc3368b370c72234447085bd16322cfa470c1ad035e05ac0a58565067e15b419b8b3b0d0228ac52d8b3e91a315941a2833f06920cdc1aa8b350b7e170459d8681167e22c63388655117918e60d681af02d6052c19b864f167e26ac32a8b19116222f431c88948e6f08941138565036606bc19f857706921cdc58e824d082a2b0c2c788d1079208a41a2833f06920cdc11c858711da2a9c2c18a870b762cd41aa87da8e6f0d24113824307ce08940d98337036207441298b75018e2c9447f80170e6e0e7402888e08e6f3a040ca873691ff06cc0d7833f069223461448240813b06cc0d783c91c8e02743988b38905f090c0d981ad07ce20ba3d0c14b035a06bc0b5833f0aee15b41a487a10cd62cfc753895f12da18dc4b847a19cbe23fc48e814b035a06bc0b58565066e1a042de8729035a06cc2bb83491d4e234433781af0b521e843cb859f0b420f2403a8229013a2a9a47fc91d029606b40d7816b067e15b447f8a5b0aee0d2475383e7036606b4468892112b620be068882e924306b40d988d112da19bc12183e7036606bc2d587a10f2e167c2d083c900ea0ecc11483c1013a311a47fc565066e194c47f491d835a06bc48e48ff8c9a251c340482f81562b0a0a5c1af11fe20bc0a781ad0296247672e8920905f23fc0d681af127e24740a4882f1b9d397e19f856d14b524fe0d788ff028e15dc1a48ea7127d2856336864e91ff28540d688ff028a15dc1a48ea712d9251e2de864e91ff) (ReplayFast.packedGroup 6 0x3fde0f889c1024d28ee17882928e0b08e451d86b2832b06543824ff5850a25927a4c2851e913fce49e85989fe319843244fef976616627f6c2011f3d3fae205840301a93fa610085989fcf3cec6654fa99f5209ea7f2c50107893e360fc8f8c9fc738bc0dc4b6994c614045b44fe180ba30a279dc57d00123f7a525c65314951a1e1fb86868e9b3cec27b84ed1e7d1396272876916562cbc3a64a3b84460b4451d4f3b878e3cec1e24fdf880e2dd45284fc5878e3f141e14fdd87ce29c27e2c3bf0e3a26644ad4fc1892a0e62769c0651da52cc6232888a8ef30fec65243e9858618ba061c35107d23f047e285891f9a030c5988df705a2089c12187789f8f03dc7e34fc581ee3f127edc57f1bdd3f0e26e81be9f833f047e18fd989ba3f5e03283f10d153f0e2c483e906a23f5c07a8f7f11ce3f0c26d8d209faf16142c48fd581ea34727e0c0c307d23f041a885890b0a339c6b1876d1ace3f0e14284650afe382c4738f9b1bed3f062c48f9981ea3462581c4650f5d1c6e07b8cf487d31c6c1f4477987e20c1a235c22d02f50fbe07b8fc287d33e6406183511f8216146848f5909ba01942bd868b1bf606fc72283e907de0f3c3c3847f08d61de45814fc181ee3f024d6c9ad0b653f4e0d481ab02053f4607b8d069f9f341c07c8cd89f9b03dc6744fbf81ee3efa583c0f519b12c0e5838b030e993f2e3a38ec49f931b0437e4b3181ee3582307c2d11bed0bb630786b2818703dc06141499cd61c6459840c38b12030c0a482ed1f92252c02e8fc69f93162462a4fc781ea346a7e2c5850b1235a27e1c0f51a813f062c28d0e9f7f03d466d4fbd81ee30ea7dbc6f70df636b46f88f5f15632ac46ff4fa38d7e02025acc05d0d462d627cac2430ab13b3602d8c909d37162468e4bb1845a168a2d7c2430b5e185a4cfc22d1d79060e0c182f5133d2466136891894e3090c183476d89be3b320a4c5891f7a0bb41a8857f0afa05243b6858501ea252c02e8d1d08ca0a1470587af1f461e1423e84830536174c5388d1e8edb3dfc390c05d12950ad6384871716610526176857f0afa16147df8fb708ca0a1415a80f50e42052470b8a2b0e2e1ecc352827904ee29042ea85d30e9e0b4414d86530c321104445847d09aa184c3278d728e4334547ca8c90856b0a1423283b106a2016c5d880031cb63a6c3ac87b51be2120c240888b0baa174c13c827701620ad418287210ed93ede7dc8fb69f7f3ee46718f9519053ef617680c306a230cc2c28c5708ca0a1407a8c41029215ea7ddc06117613ee602d894a9f6f32a47ca8d509f6b03d466a4fb381ea312a7d8c0f518613ebe1408c3c85db0bb41a885851bea3d547d741499c8a1b4c1a881489f5f030c1a886a300ba1a0c61e4fad80ba1a8a176c5851f32030c1a880f519ba30c414182ec9f57099c12040b78d8a02da061c58901853ea60ab86e50e2d030e1ba83dd01853e9e38b82789f4b13ec1e34e0d9c1a3e7a7a6c1fb1e9a16627d1c35115bf2b7c4d14fa18a020f1a7cfc28103752d6637e871716b13e761408e309f371e14168872989aa1ca42ea4f9986a23d527cbc6f70df636b46f88f5f156209e27cac0090e193e4e1a88f289f231a8c7c7c1f90dfa1c247c6c1b91c5e3d7a7c5c2430f053e2638b86fd16d9071e38c81f5038e09e27c3c1f3057e07ba2d7c66f0b5d3e161a88dd89f0713547844f8183ea1d927bfc0f519a5389626a8e249eef0d447aec0611b9d3d6607a8cdc9d370d440018c1d8e7a1d6472f4975825e0412399c3fb1d011c36469857d049a04cc10c897505d5172612687de81871614061441783de07cc15f821c81871c347ac83c307ce17240618733082d1c6e1a8868385063dda20bc3c507860f9c003868301823d7422683510e360db2061c35107860f1426a8e9b0d06030c60e83c509aa3a6c14183c307ce0d4400480070afa259471c877f053636e470381f31efe113420b4f7f97ba30147bec1f91ead3a6e1a88e9a9beb0d442bd4c1d982e2f7c07c831105022fbc6fa8c1c9d372ff45fd8e0b01f20c443e98be51d3630027bcc24d04451cce1d082010e663a02386c3c307ce0d4438683c509aa3de220bc41706d93dee15786129ef30e740df800708be0db278dcf1b0b453b4637f8ed09eb317241ee8007078a0f0c341842d01e20a5419e815d1eb13dde7058a810efd3d563bf8e0b1c0e37c45b64df585a637d2341c0070d06026c04c82ff1ea9172607a85c895532aa40824f73850a0412341c007078a057404c45c98b92001c2f683dd078a151c7b986831eeb241420a46838bda0f741e28547000e1a0a7b9c00716723cc27b2c2d31c091a0e273844d0d0603541d68db09763000c5d88759111517261ee80e5000e0f147b285c89ee30804755c6a31d553dbe4da8f569edb1bfc7ab4f6387923d8a0a4c6a3020e05244454f6b8aba15a42064f698b5a23447af4f6783f208046024f658a4a02627b1c39d06d93d761a880091c720c1c6dc82431d02032c1d080e517f53d6e26e83f11cc92a7e2f683dd120a2a7c1e24f559d6a02547aa4f599d6a022c7aac5250789025e04b809b0a5e3ad27a9c54d078d3d4611a82249e97151c77e4f4788fa256a7a2c39d08fa057a7a1c4a307313cfe1ec80d507fe0f0a79ec3c70786151429085069e7710141ec4a0d812e283404f4f31835e)))) (q (q (ReplayFast.packedGroup 6 0x6cc1a481b103ea086c5ae830e93273c744c9503987f623645be47bd835a06c46dc8dad06fa076c23e87bc934f05a4592495786de0e7483548d7934e235c05489569c9f0d1419f80071c9d36be2b9857712260eba035c1b3035e01aa46cc3f107ee2b52366c35106a62df20dbc0f501ee06cc0d688cf04520ca43668b9715fe2ccc1a9828120721a8c0db46cd836606b446780f504520d5446c8daf0d9a2baa194c33f06920ca26d7c8d906aa2d043668afa96830f244acc3551b5d23660d981af00de01a4144809d05a22d041408afb00ca2baa0dbc7170dfa03dc01385730aca06b40d881b704ee07d414d81f1024e163486348cb842a2e321c7c5650aee0e3c20a40b3878e15942bb83370b061924340858b082901660d981ad12b2016446c80b3119501660d981ad00b143562b281b3035a15dc011840d0199434e26a90d185a20272867c2670435433633885a8a1970ea410d50c98a4e11ea863c58f09591e4e1d0859b0f260dea862c4cb024d430e00b89dd129e073a3c8c7850f2143060f8826103e542fe13680f2a17b32c41f88cae8fbb10a40c4837f075e16140088ea4863f0c7c094465f834a0084094453d8a7a18d433b87dd0cbd42ee00d81229b6f36dc23d5045a17234bc8228d8aa17342e46cb84e11a6142e626e84db1a6d42de2dd85e4a16b16240e5408981121bb2045c433011614bc1f250b384720882107c233041e072a858c52b08f542be38381d885f70bec0c5447388e6423a535c2bd14d542b61aa86a2948f1ee46d68db909060a8c5238e609457119451547a7935219c43d350ab855e009c0f850a98a3e152406a4bad975a222a853ce931a42346c26d8d189d273a4c27084df1ac14296208811f0aaa3b8c4e1427184e2033a71fce3f0829428e013812293bb005c4ee5031a062361c69384e11af940c681884df09b63492818d0311a5942167519084a1431484284509f95da37ac09347a78c7e1f4c3d3509ba136142a84ecea50a0d426e283852107854266129825f0449425e01181eca12b14ac75a5093867a3ad2848c5bb00121164002858520fd423e2dd845aa11b1334313508b813210b405f8294a11316ec23a8458a10f16041e2845b08ba149c842c4bf0d211cae1d0872a83fb07f40dd50838a3e12fc2a280d4a0ff41fc1b846258c4a13440948125063e0ac2840c99907b606241e3507f86e6266422d507d8a8e035283dc1f51dc927d61b8836f097e27d283cc3dd06dd0c8e12f8322a0ef016c6e0507584fa3c225b4cb691f4104de2c58136a0e7321c02d8c368edb0d543b649f7804a27da474c01d11d141660099058a04710a4811507186a6268a837c3530af541b61a886a29ce30d4c738475586aa1d52835c3510e55020e0038082935f00744d74e9b8b0a3a6a02ac34300a92e765ce87b091eb161447a4673803219ca3cdc0110f3525c62dd89709743162c5d0432382de0c8c129506989aa05ba55ec26f1579419e1758cc0a01f004c807506587ce0f02386c0230e19418e168822091a700ac469505785023422806c28519f9185620386149fbf00947ef4f1385a20baa73ec7390e7a37c44fcce6b1cf9010e241804282a305440d341b99c0e0a6c80681b88293120c1518149183923a64fc88ed041623a411990568b3f167c2ca40439e2611043a887591b5a1c640218e90a0c31c8c16a505f81ea34da021c27d04e6010a789c4831e26383a82ec0f51a2d416e07a8d22a0b307340e782090479415e4a4808ea0ab03d466b4f199e3209ea829c4830881414613e8106a09f120c375504d88be18f2825c45f209316dc31ecdf10fa618f413c500d83ea07b231ed00d0c791f662db87d89eb7120c7ad504787e20de2822c4df1b212da65b48782a08736b47038f8c8c7719c431d464d8cc219321b0c4dd06c13f8e13680f09f3b153c33d4e5389ba1d643a38e5306c139be1518f9c83ab07e40ea4acb9596383a0eacfe31c1e0b4411282270452090c0dc8e6f03a93f8e388870f1b5a381c7f181d4a0830c9c34050178546388480b89a2a07f03d468a503d8546223a6e0cdc1111d37561698ae91baa383a3ccc57b1c8a1e1c26e80650f3140ee3518fa6a07301940308cc29e173c2c14950379a76018c64d50358452026a819c75f09151e6623e87990735296e19b856d067e0b8452d4ff78b16002407a8ff6a06313746c04a2b850a28aa817c497072938ae78d81b895532aa40dd459f9c56167a816ce6b0dfe3e324aac9551f3d2e7e5cf89a2a0570b4407181b88e4b1c9416a4b9f8e321bfc0048eb885732e7c15c8c76a05303d466f49f18c3227c2813c0f51a3d409670587bf1335408e2b48561085e141c1e0502181ea2f5280fc05f188526be47689aea03b018c02f8c24a03703d46904a0796ea101c5038adaa03308e40e750179cd62b2a48ac5e3122a177a584c2db044126be4fc89af041623a40f881cd04be0c74584808ea02b0a14524404380860762809cb090071404618d8680a01f0ae411c8f309c57194c71548d391a609344b94ffd85460ad22b8c5e50bba0b242b84ff79fee1f7c7fe83410aaa3b8a806c65304fa1792805c58b1d1d402607b8cfea00f03d407b8d30a00b0a146ad50038e1e1dd45205001845219627ffc28714813ff61a08ff701921f7a7fdc0f71a1d3fde15784ab1fee2e827fcc2d104f5) (ReplayFast.packedGroup 6 0x29fc241860387f624b225ec57706ea159420a8573095a016456e8ae509062882185c539128506de02c8acf14fe07ec4c4414b8ae615941a281ad066e06c425682b1024d028e1a88f3080d7052c05180f5107606dc035858b0f8d01ae0db806b014603d4004814b068a06cc0d6833f06920cdc0d8830b0562049c25e8b0b15e61e6c46f82a315060e2c066821b04a62afc0fd824512f512f61aa830b0b0a11f40048007068a06cc0d68349066e06c43cd88df070a0e2c1b880cd0436117c12984410eb21c6425e803f04f112f613e82811e1a2c546ec8ac8861724bc41d41b7814603d40358009000e052c1aa8573068a06cc0d68577066e06c457b8b250b0a237c1858127053606dc15881e303d2013c06583af15aa37641b880611cb61d6422f8df11116434c13d41b7836206b4592830b024e0d542b281b30aee15b41a48337055e06dc5be8505081a13740668ad504a6236439b430b86aa15cc2b281b3035a15dc23e84ad0b1a06dc5be840d019a23644e941b7836606b40d78289155e05cc0db87351fba15620dbcb650aca06cc0d7857706920cdc56a841504a6091425e88c1015224a2051c14b00d606b40d781b1014606dc0938123217611f4002802115aa180c18581688c070d542b98577164a37643ac83af0882117c2c28370836f028c57b814b00d60d541a281ad067e06c414d85390b6e0abc5b2862b024a11f4305860303b220ec3d1828f168e0a040db845f0b0a178a315c1ad035e008456a8dc100d201844d345398ae615941a281ad066e06c425682b1004e0492051c14b00d606b40d880290146048c092829b08fa14e20ecc1ad035e076229cc58f035a06bc46f81d982ce05a41688e24836f06b40d88123024a0a6c23e8968829701ac2b98345067e15b423d829302962bdc01481b715d607640ad8355068a06cc0d681af069206c4003879b0f6216244ee8a830792073c10d82290e62233c55187db157d0766582833f068a0a4c0d981ad035e0d240d88aef05061e6c541821d0402254449181bb028642b437e41b780522c140d681b101ea028c091812521b60a6c23e8b0b02b62bbc1418f1104ed052e03581ad0362052c07a81b705020a145ab8b8b0f1600a40518ab702460494476829b08fa2a5c0ec84410eb21c6413d82d1013a0c2e26a80690ea907660d981af036203fc08088bf002e035c2118ae0836f03d403581ad035e06c40a68b8b0052048c092829b08fa09dc38b8e45034e13540b4414d81ea06b40d7846502ce05a41688f8282970cfc1a282930ada15cc23d806b0aca06cc0d8814d164a2cdc014828508ca2374484814b162a06dc282809d05a209e438b870f1c8a381c22081bb08fa07d40178aa1127d06de0d981af03622dd4561879b051214e20a5c1b311ba06bc49985770ada06c43988aa700ea273c3cd83e5150e2dd40a5414d80d606cc0d7814d05020a145ab8b8b036e05cc3988ab6836f0a141408b570ada15cc23d81b3035a06bc1a48337036e231c48f81d909ba2e6c5ba873115c22adc05380d712562a5c476825283b306bc1aa8945111601a434f41b7867e0d14149856d0ae611ec2b281b3035a06bc1a481b101fe22fc47780170f6204242c489dd2196073c0db88fb0a0a0efc5ba88f701522b820dbc58f036206bc0d688ef0052053c479843d043e23e4185800a829b0cfc1a282930ada15cc23d8355036606b40d78349036205142328b8b0f362a5c0db88f11186246c0178031025624c4865821d0f6207640a7814d207507662b281af0ada24d40348505077e3d1c3aa41b78aca06cc0d681af0ada06c407e817311fa2adc0a382890a0a242a0a2c1ad035e24cc4ae8147028a3c22035c345036606b40d7833f069206c45c281d90c560a6c851800701ea2ccc41d8aff125e1e6c5d2829315260a144678add121a2acc506873100d606dc5a8490d836606bc06b8173118518ae57f81b103661e6c54981d921b600a41a281ad035e0cfc1a483370c56049423e890d125e20ec7008ab5119e2b74005816700b6035c00b82d116a20a3c13d82810fde1a82497c5850b1e3ac2486cba9174a241e7888a0e8c5707642c780f50c56237e2c28eb11077159452d462b83b2436c5d48573068a06bc19f81b1174a0a4c3158a0f050a1c3c3ba861b148224e407e890c83b300a42b98345035a06bc19f856d066e06c40518b6f000e03d45998aff21c62ea415882a3024e20ec0ec8ba508f60a4c14289cb120e03f449741d996de0a8c0d881b30f362a4c1a283490b0a0dc422f821b11be3ca413b87110e2e36b436981d9006a0412794c27d0502438241dcb6f036206cc3cd8a93068a06b41a490cb06fe03340fd8ddb15ba20ec7948708a1c706c40d980a30f362a4c57f800716de0d140d68349174212ac86581270536376c3838df1141e09dc5d2827d05021614870c1cd16a10c3e0d981b100220c3c0274f0f80063c3a798c0f51666002400380c3157206cc0d68b6f21c22b7439a80cb07ce090c3de8dbf00d2017404e8ab3043e3cc2870c24500c20fec3de8dbea1bf080c2528b8ea1bb0d4c1e98df8a18f2a3c8638b7c832715dc1a48ea70ae60ebc2b2840d15b229fc56a83a10325436e01581ad03623fdc2558124a1b32bec1428b9aa1af2e9c56a50c78ae615942bb83750742103c1d7805896bb186c1a5430f868a)) (q (ReplayFast.packedGroup 6 0xd1419f8349066e2d7c1698b1481730d4486a806f00061a8c39e871704ee02e40a182810ed62d2a0a1c76b15f502e655f8281159102be02c80f70ae60d140d681af067e05a427e80a3015e16ec23a85850ad60a3c31685e2815f01640d681af01ee05a427e80a300d2059c1688203068a06cc19b81b1015e0014550812308fa129415888cf017240e451240b986a22b847028ac8815f0d2402c81ad035e03dc0b484fd0016009c00d82030aca15dc211840f066e094c1118e87036e1a7c81c84bc814706cc0d785770ada1bbc39883e480d702e436381d680b301ac02c80a3174a0d442b98345036606b40d7833f0ada0d2419b81b108f62bfc057814316661cc455a805d0d4626c438b873d141e0a6c093810908fa27ca0a1c0a300b22e9457f828500d60d440d681af01ea059c0b482d100d240ea057c0a300b22e9457f8285067e0d14149856d0ae611ec035814b02862dbc0d681b1015e006c0a280f5024a048c23e829b061d051602c806b0296050c5b7856d014615cc23d833f068a0a4c57f8ba5050a02bc00d8b51166605140fa8b8c828b06cc0d68f570dee1bf46d68f93118102be5a880af1525050e46681e3107502be1a281af069206c40e881f7042604aa02cc0a300d60d442b98345035a06bc19f856d06920cdc02c80af0012009c00d814308f60a4c0a682d1013a059c0348589028a2bcc5418aef050607dc755414586920d141098465050a05144bf8b1d150e07dc58a414d828602bc00d8021004e0164051806b0ae60d140d981ad067e15b423d8293056a1194142814d028a237413c895d163a2b0c38880a9014e1ef215ac345067e0d2419b8af3150616245778283084237fa0a1c0af0036028c0358375028507663508dfe829b0a140a64143800a15b42b98577075e2612057c0a300d60dd41a880af018615b42b9847b000e15dc1b8839d075e26545c640af80d6052c0d681b10246050c41d81250c120a6c23e860501460d442b680af00d237ba0a1c1ad03620762057c7550d46135438b8ff9013901660d681af00b203d40b4806909aa01ac051814b119a2dcc1a881b10d460ad414d8329024d01661c780a300d6052c41d81e3166e0dd42b983450aee0d2402c847d015e0ebc2c4801b119502be1a281b3069206c40a1801b015d050e5b98351068a06b40d78349152e086c1d081fb06f624944a9873d0286000a02cc06b0146052c41d8b370616078c1ba8573035a15dc0d881250042006c54b83af15c20dd42b2857706920cdc1d0841504a601621c7c06b0146052c41d8b370616078c1ba85730aca06b42bb8349066e06c41c781250042006c20a8ae104a60ebc54b83a100b10e3e03580a3029620ec59b830b03c60dd42b981ad0aee06c4747860b024642ec010838f075e2a5c1d081b6865311f43aa430b86a215cc2b68007018611ec1b88373073a0f241858b9b00ca0fc474b430b836606bc144853f156d078e0d681b1055e428c0618ab8829701ac1ba814b03c60dd42b281b3035a15dc467841483c701ac1ba814b004e06cc0d881ad0ae6159425681270a7215b4051847b01ea030c14d8aa10aee078c04e82d104f60f1c38b870f0e3239147038371075e23b402781f503ba088c114830b06522ebc59b8b9b09061e1a194c5e715de39045ad430ba0e22e5a0f1c06b06ea06c40d685730aca12b4093853901ea030c14d814b014615b426a85050786078c1688227044a0774727832883c706cc0d78289068a0cfc1a4833704f61c5c3728e4503c62ccc55a8a9515fd078e0d3888b09062ebc2328b0a814701ac1ba85730aca06b40d880a301ea0c2c05180f5035a06bc0b382df035a06bc05180f503c605a426a816705a2006c01088cd00d615942b685030b0a0d141a4821b0ae60dd42bb83af000a16dc19b8583071e094c0db83c304462ddc194837113ba117c83a41e3814616dc07a81ad0362048c092860b021d0766091812508fa0a6c0ec40a380d620ec0f181b1035a180c093847d0f46048c31585851d6217fc2c680070b7206cc051804f00a207d41bd88bf0e7a2dbc7358f2b1183075c7ca8adc917f16141bd8a390e720d5c6f88e330bc6069c13e84d521a209e2051c585000e0dd42b9857701460ebc51383708c57161400381b3035a06c41ce805106e2028c22f83a1125a0f9c066862a8f4706c40d68603024e11f42c2806b06ea15cc2b28577000a009c010801b082a0ebc1b881b708be2ddc49683a10c570fec53f460383c6161403583750ae615942bb8349066e0abc31580210036237c1298415075e3a9c0db8b770c061a7a0dbc57706923a9c1a2821b066e094c0db462b80d60d440d981b10c560044027805103ea1cd61ce87148c5715dc1a48ea703c6161441d85b900d60dd42b981b3035a15dc1d7862b0e6a156412183e705360dd42b28577081a160c3058aa106de0efc04e82d104f61c4439bc9c90b5918ae1a281e3055e0d2410d857300d60dd42bb83af0aca0cdc1298415036e01ac315869f874229fa315c06b16ee15dc1ba8565082a0d2419b81e3055e094c2c2883b0f8e180e157857306ea15dc1d7860b15420dc422f860306ee12f61d08a89048a26ca0f1c585107616e403583750ae615940d981ad0aee0d240d884ad02962a84093802711be078c0f48b8d1d4e032c6d7837108be12f45bb83a11536) (q (ReplayFast.packedGroup 6 0x289e00f81970752389a077c26301dd28862a3841293ef0b8418b822293132624333467d8b0a16ec6e84325864a19f24fac281050a34724f9c06500ba30e24f0c06509c21a2a4e9c2a31c19273e23889b313960dfc1e28f6a93970db41b58007138b15fc22d49b388aa115c2bf8b948bff0c542ff49a785e6266616e808e8b6b09bc2da499580c61a2a4c4c30113c1261621e8535091125fe5d1842292f7149c4bbc42f01a925ce1788317011d259e26d8dfa92c316642d187810f1d257600b802b0b1e07bc4d089dd216a235e18e88d692ab11b406a49539f42140416f87a092a3249c4608b78929f00144a2c3c31287061c1e2493f87ba14fa49cc3511c7a3982463c475118d24d621690be92670174766493183420664495c0c9044e26dc17047a3918a36ec2518029080e101422b8ea30f4524a60fd8ce2924b07e45ec43b586a638e46dc8b3f076a3a02491c36f07921cb218fc31f0349247e68e828519a524766b1828519cd246e1408cdc921f163c4ad8dc50a8e0352486c5470a3e11b43a680d5030e2a12485c58108b12426092812d09960cda47ec021033204921a2c021068923ee0148f4291f3030c2c148f78aae0c9c2e4868091e73b8430848e191c238e2478c8f117fa0a145eb48f185060a045ef48ef8a9a0dbc21388cc91db11647a5845c91d716ec23a805891bf12fc25648dd89b61a2a02cc05908b1033e00480ce91b313b406a405980b241fa46bc0592025233602c89f491970164842469180b21a42463c05921211f7602c87dc918b016484348c380b242a2460c059210522fe02c8a6a9077016486147bd80b242023d1c0591c7d1e3602c90588eb701647e2474d80b23faa399c0590e991a6602c869887b301641ec46cd80b23cfa363c0591b951aae02c891c8d430164721469f80b227da11ec05904791a7602c8a8c8c5701645cc460b80b22662304c0591739181602c89c48c0701644b045ff80b2253a2f3c05914b1176602c8a328aef016452a457580b228b22b9c05912ed15b602c8a508acb01644b9453f80b2294a01cc05900710a4602c8290832301640c8418980b2062229cc0590d55061e02c8186897b016475d410d80b2043206ac05901a9023e02c808e884301642be839b0a8e371422c8f011bc90ee62ec84c9059e18bc1548128859b15f401382af03e2184c16685d9099218ba1c7c3d707850dee02c8025072a420c1e3430d8d0a0c343bb408d811a09a20cfc19f1d910d2607786ed0ae90d160cc8a43067f049419bc2c1027d0ca602c80f700220ea42518395073215f42c0820306e225b414b842708da41f2187c1bd1f9227ea15ac5850fb1080e2be838106dd078e2c48a5683b3170422a41b7844e385411241b387263a241e141b195f20db20a5c007029506be1aa8dce835b136c34e41938b16160a0a6c35307ee37e20a2c5890b05050e26a8ba682570e74084412180be1e3205cc3c90ddd028e7c2873d0e650276002837080f738bc03d4069952a1b846ef405980d2016410180f7035a06c405c802721460abc14d81ad035e048404e8b2514be0a6c04e8b2501422e3c21d8565036606b42bb83370146135446284ff081e2e4c33e90390ce223ac3d3409d80c202740ad812a813b028416882d3013a2e4c26a84fb21ae2df2095c141036606bc13d87170dca1a8c36682b505122bdc26a8a95155d04860d981ad119e2b5205cc14300420164101806916ca04ac05c812115aa2d942b281b3035a15dc1a4833704a6105412288d6824301a402c82030286008456a8b65025603dc21d8345066e048415889bd0b7e2e4c22e88c505a61d6a0a1c05901ee0d140d683370362053409240b980b2080c366806916fa2d940958ad500c61a8c38480b8825701a402c81ad03620a6c15190df024d02e6034805904062b544478b64816710541e3406980b203dc1a281ad066e06c4034801b2176004409284a511aa0ac2057c28112a901a602c8069040615cc2bb83ae814706b40d7816880df0d44787406986a2016407b81ad067e0cdc0d880af0172078c03780b3024e048c85d802100d2027416882e10146170422d84750256050c5968b4b173601840ec414388fa278a095cac315922b64570806503b101a626a80690cea04241b8836d0b0a0f246fd8349068a084c19f828f035e06c45b58afb16962a3c86c81f7025502ce03780af0172078c02c820301ee0d140d681af0aee0d2419b81b1056212942df845d024a135403480210036094c05982950792064c6fd90c6816715dc1a4856d066e094c1f286ef1672088a037c0af0172078c02c80f7035a06c403784a50b7e049c22e9089024a006c14d80b30b12050c0a2871681670cfc1a2829300d20a6c1a8834904360734350814280df02bc05c81e300b203dc1a281ad067e15b419b81b10562049c09190bb004201bc04e82b505c2162408485c1077202ca037c1af03660a24037847d088e0db41df81b70d3e0c2e1fd8a24856b06bc0d982890aca0cfc2b68349066e027417082410b82088c4b3845b08ea37ba0f1c05901ee0d140d6833703620014550814d921e048a05cc059040603dc0d6833f066e06c401390a3024a002c14d847d002e005405c81430e2e051404e82e1078a17040a5c36508b505161a880690d45050e13b827b05a2027427d814305022c3c1698aea8287) (ReplayFast.packedGroup 6 0x1bd468847298afe1ca44454b9f935a3d52538c35300c6373a4d6c5850b12030c5cf89ad0506372c38689111a1229c41aa8ffa9a1316141f383f71d5a34224d6c5890b0a00f44d647038e0629f41cb4b9f8b12161401e8f6f173e3e5613285b2973f0a047ca49ad973e26b44404f9591022e7a7b7c2810afa00240f981ef053641ea7b6c58501863f9c6c94f558b0a3d5467b8283018633c42c4803d0afa00247b7877f1c0a381c168898517b20ea41cb83e7069a0c1a7aac5890b0a00f47b682811ede3d527c1cb2d07893dbe7b78a7d11013dbe2be8009072e1c0c4404f6d8502030c7689071134622046ba85b107ae3d2e21583c29cd30a047348f9e9e8725cc1124aeb86a62baa5cfc57d173d3cfe12185649e6308a45cb46f58dea3e7a794cf571e2f1bfc8384f119ede2cc2538ca710ac91f361aa857d00121dfc3d7877308fa0e641cd839d07ce1f342cc4f0f87ce2d42786c353205a268a784c06509713c1e26e8b309e0b3c1c2b480f09df70d542be87989dc32eb40834ecd9ce2394a764c52d0c9d3aee03186a29d5b15f400483970afa00241cd83c70c160f0a755c1fb1e553a5e1a1833b04822ea64fb82248dbb139c06a468785062612196c063048a1a1a195c67f0b7a1a020d4c1a9065a0cac36e497b8a8e25ec5d48521077e258a487c26103ba084a1c4c2af0711147e28f8ae3121d3a5632a8a089d2300ac2c7801117560ea45468ab7072d2a364828ad6930b08040dd47a380422a3229ec4b113090ace07b87a2854b0acc15242e985d214f234bc3510d2d07a603281e88e5b018c3964e8988ca2aca1a2c0f506890dee203837a833f15840cf4e7586a639d2727c3511c15243e015890e9077162441d4139803604e216dc00705b519f623a867c935f00444d74ab580522ad247ec0f511f90ca600f83289c87005483c420f801e083a2ffc2bf0bfd190e17b864295c316fc5704ac38a422b0a52ac0f914a9294e07b8a5292f7131c4bd4e418a463bea2abc557208137b621b804b1fc52c2e004800701a603345858ded1d8d38fe26180d49c4f10dc0764b0b80122c2c7644e2587ae15e20d6c35507a6017c0d64769843a085c15f89c28bfb17f43b488c09bf3109c20a8495892a03523b4c67507ae0dba2fec4471d59134619384d10bfa197a3b0c7690ec1261628789849bdb10cc1b74de588be1eba6e8d0610e3d372e6e58281050634026e5d00519c936be1488b9099bb40cc3a541a58a960c640b181a497bf153c8084bb389ee0f1a494ca6f0d012496492820112512ebe290854501a92ea629085471d2913b62a384ed07fe0352504ca0904f12e96141822d0f9f1f3c6ff4b43968637d259fcb3f0bcf13d406a45778a7e0f5c1ed85e70aee0f1a539c3f114e629da5d1c0291b892e7626e8ba695332a64142828318652e6e0048007156e0e625ccc4311d0d2e5e1a983d31db52e561ce8703108a1c5234ac6950efd2e4e2df845c93770e844dd4b8f905e1b1c1b94b8d8056163c0f74b8b89f22de2395c3510e5502e61ce80b8970b136c22148eb8b0a23aa5bec2851ad12dde093812901ea0692492c92517ad1746141877f0eea174254ccfaf18ad190e3218a9896eb182c2a2801507c223325b9c287148207e47b687b496df385c2ea86d50f692dae2018025074a0e525b2c3d701a92abe2f69079124e10a45574b5f800a151c2a580d296b70d3c0944b5786aa1dfa5a8c245060d2d2e1a085bf15c215ac07b8a53121a25b25a3c475211d0e3e1ff838e8f9b1f3418344218afe108259fc45d08b62ce624d8b3788e20352599cf2f148101a602e8068965b0f6c1eb84050ae6162c7e080d4964b02646f6809a963b10bc1f24b158b0e16ec23a87b1021217742668190961f041c0b8816c8bc715f42c085e2961710a421b80cc960b10041e1414b8b0a11d42dd836b02960dc209cc0f7092604e4094418b92fe28bc17a818a95ff07d44ee4afb8186002a57bc0211c01079e2c0857f03e207340f781e703952bce2a2850895df1c4c13c450d85461432575c3f7060d2b96031906c877b018c1de40b780b6035c05b8dbe95c3001c0028add8b16128422e8ad988b22b561cd8dc50a8e147c57180d4959f009c0f648f791ee2a7245fc2f1117d06ae29d84b70356106c1bb8ac98e961d7c2434ac38a8e109c06a4abf84c20d0c19a8602956f153446649af8b1226ba55ac4a9080a0e52559c28520063a42557c6c706ae13dc1e2412b88be04aa553c555137105a60b7816905ea286a551c2c30c021d5a550c42d01a9235e30d8f0483d313846fd41e783ce07a446b49a18b1e268254dc26d01d52a5e1518dda8f23186c74687910b352a4e1d08f1713d51f863b187e0951f1c740af84270c092a260fd8ddb1512166a546c559126a034a544c29b0c3229fa543c22d0b492a165d9859a95070a8c5ae4a7f8afe15f425286128d9704740b742db9dae13fc32c82df0d9605b2123c22504460b6c16b824694d70fc4799906e861f08b41874a318a0228c252dcd590506364a52ac57f09fa295422e42cd8afe1294166856a94a7128c529472d87e61cb2123c247011d296679785d28843108422e4a57894a128c6c74a558afe13f4465845a94a715fc22e80290841103e2a38009000a1b241b68373085215fc2078a5188b2139c0c44a338d6a0692516c2cb0425)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31a40c2822d050e05cc40a88110c870be440e45c786a20d4c6c78d8d097e171a303c35106a634bc67e8c69030a05cc40645c78c4e20ca178c6071d1e162430382f11d1e030c2e380e10d320d541a88a5a8b8f181c1788e8f018619bc070835506a21a646c985891ab2171c34381bb181e07e400888d51aed171e37b86fb139237c455885aa85e317a41a9835506a2295c6c5428f912222542e3889281c316142dc858301c2181c2a7892882fb03dc34c40e181c205f42dc858508ea00540dbc0f700b103860be85b90c9a06dc324817d08ea16142dc864d036e17742f282c90a8a2c5407082f1051d06de23a86610cc61f743048643036d207670a82268fbb19f458e814a8c9b05f427d83918cfa1ef40a5417d86a60d541a8817d1b1616141c88015155d0e461a8835502fa1f1c2dc8c6b0722193440e85b902fa0d4c1a883551b161f1c6358391078616e40c487dd1fe120762dc817d06a60d441aa8d8b0f8e31ac1c8858519fe19347f2836b1f8a34c423c86c702e606141e1842b104d19361a9835106aa362c5b285451ea50e461a883550b0a130426184bf06d617742f181090792194c13e8a871ab105f624b84a90b72244c2c288d9103a19342b483e10ca23ac428283910c961e0c32c817d0601193606a8baf0c992366328838f11b1244e4898b65125d3fbe11681f91c552d961ed8b64925f0d4c1aa892f1afa3fbc6b0858506a60d54758858b1b3639bc6834fef8b0a0d4c1aa80171d620b6416f900f070a34e46398109119a341c84a84311fd705cc41349139fce20762c285b90f8e244c1c2858b0dde20727f3c3c309da0f12419c61b10653f8e26a90649fbb0f0c1e283ff0db93f36338861b0c4e22ea42ac4231a7120761a983551ac2341c6be8e6f1b3501de03b807300ea215203bc81d00ee20427e4c35306aa31cc60880d719853f162a28fc18a9a0f02357c6af06d53eee45380ff01fa221c17d882c950b186c54242638c3620a2020c42313ca03341318040977f2b6c29080de8c1f00a42038ab507ae3eec1ca42758c1e09d249cc7af149a24e213acc4f18c60a0c5df80f701ea318461a8c4308ca09d47834bbf989e2efc6314fbb892e03525dfc35313461bfc3438e77177d183e63183530762183c61a89dd050a07d4599812b11ad3ede2e080d50522127c22e460f98c6183c01e4faf88be004402c460f84fa317c1a9877f0eea3a3452086530caa117c63381090f6210bc5da8c3508ca31842e0860f0c9d3e464b684a30b023b02799cdf507f63cca28fc58d0c72128428f8458918b13f446246dd89e21b727b7cbaf078d3db602d8061186125de71a8ec1095225da103c2070412023a3c6c2070412161c3c6828d011d3d1646b8f4513253d8e25f90c49eb30dc4864836e94a3120c3b549bf818615fc4df840d1e86294422d49bf818615fc4df4f439d46131c06a40398492093c01c8f429e7701846124f1d80ca018c6104f0f803e36ca77dc67111c1147e015851e812726140498a448f2708043c94ebb86a63aea756c0c3001e23526d9c0c31b650c8625d832107350de61f983789c9b120c60e4db3894210826d2c01507c20db2564c02101a525ce162897286030c0470a43778a760ddc2598ac8921f0afc4874d13886603b2688c5ed08021e62687cdb30d0d2e7e5fd8ca718aa03b406b87f51b9d2df630d8f1d0be92b2e06186a08f33030c4938e430bda1cd675184c70b97102406a43ef85462b2a061c0090afa030c38185cb07de16142c4803d0e6a03dc6b48b7d0f3222044b28d4f1bee0a8c1688d6b044e3f741a04aa588ca2e7a39ac3550186172c1f785850b1215f40048735050a3f5477d8d631e763ab465483e7060e2d441218d51154a07bc7c386028e6b172c1f785891a1e0d5406183ef0b0a16240048fd51df61cd46b18d511e763ab47878ca89a1f0d547058df104f20b443c28e3308ca29043e685d50e5219546b940c38b960fbc2c28589018641746ad80f71ab21db41aa84651c9a372c6af8df71c661e1416887288b9716241f78fcd06aa161467580c319ca3dfc00485cb1df6338c6738f3b1d5a0f9c5a88c8294eb0e9c24783988f9b0d542bf857d050a11947fa8a7516511e662c28589050a00f444087348b970d5400387350efe1f342e585cd0ee6117c2ca8f630d2907ce0f881f303ea090c3cc4d099be2283a5cfc3551f7526d64da8baa961b0f741b649b588fa26d2502cc9300ca32c24dac465050e2ca44d6874f03ea1a944ba8178935b3d5c4da8b28927b0b2c58647bf84023fbc4f54799860e24f438a43ef935a0fba39ac57d00121dfc4b28773053607cc0f8824303ea3fcc18343ef973e0fbc7db8b9f03f22d841f745f987c60db21f7cb9f0b0a07e42fc83ef06aa1bd42c28f588bf307e42c487350f3217e41d4821703f216142c480f7007a343c14088391f2201940308f6d1b311e662c280c301ee364a2fcc5850afa00241cc847d17421efc1518799015e17e437d47bf81ee36923cccf9f215e17e62c2857f1be21efc70785f905a20b4c33782251a261944502864a8e6b0d540fc8585018634440fc879906aa15f4004873507311e6621d83550b0a030c2be8009000e34241518f15015e344c6808a8d0952125c06a89650f32415c7aac3db1d5d34261aa858501863424688c6f51a0134261aa85850956) (ReplayFast.packedGroup 6 0x96c1c284c580223952026c2cb098a04fc1c284a509460044402804d0fca14a212dc3850946096a321c655106515c62c285bb0ae214b4291867c84b7190c1c281f506a60d446c7889304b6004416287e51b1a14a4555861b073a013445188070f2203fc67e47e58b0a16ec0db42c586a60d440708d910ca61f9212dc89306a60d4412d8c69197603846c88643070a303454d80d7058a1fe43f2c6551b1a16142dd8570858b1fcc070835306a214c43f38cfd020203f43f787e5058a3b0a449c643100920ce06b87f8900b0d4c1a880e11b220e1423a8d8d0caa11c433285290f7b0d4c1a88d8d1b1e42343de47cf86a60d4463485bf06e60dc402c8cfd085e0f9407c852d0a5e34bc3dfc1731055096e1c284a504b517e606a83af0bf1190e2528384870f0054321866106e1096e1c287bf04b60034251849f092603dc475835106a6363c0708d911b1a19543e780d50bf20e1c84685230f791f3e1d58528870f11c44e2864284b70e141a98351181a123c24d83870bf2096c06a83e10ddd096e10b802b04b617e600a84710bf1096e00a848f0936035412d8da48f7f0e1425187be870f0e1c24d848f002a0e9406a84950c851efe016838501c20d4c1a88d911b1e00543e784c1075e15a41f08dd71556363433287be8f9f0e1407b88eb0a530d441a98d8f01c236445558d8d0caa186c45c8edf0cca14a429689ca8f7f19543dec61b1171190e2388a02870b0d4c1a883551b161ef43218387070a2af4333c35506a6366c07087cf1b39190e1aa83530f7a366c0708d9d0f7e366455586550c3622e433285290cce042419d86428f7f07d41a983550f7a20143df8d9b06a2362c0708d9d005212a41cb87bb07ce005400b8c731ac22cf437b89c921991efe1aa83530f7a366c1a88d8b01c236742c782171f3a3a2c3df48058b0a0d541a98d9b06a2362c0708d9d0022065c25488cd08621f3e7ce87bf8ce222da3dec35306a20d542558d8a8f77161454688cc8c8714b43338db1067a0872178cea71dea09bc5c640e18c8611440f782f10056163c38180e115ae10b420187f5151a141600a80111f911256061800a85e30bc4070c49506aa0d4c22886431b3603846cc8aab0b62264224ac4ab03dd0bc6321835506a611446be81ef095612541aa835308a2190c6cd80e11b322aac30d82f0892b0d541a984510c8607bc2b78561005215a40708243048a330c3a689e515ae14142c084948f6f22cc4228593112d1a463278bdf0c9113ee1d2837106d6001427d4643894607ba2e3c3a5003e2b9c6d8857d09f7109c56b445183de03847aa84510b82126c25084fb092b37bc5ef8dc288a33d540f7838f08a207bc7aa85fd0b8e0e3c24a80e1098212fc26284350c1e190c00a8b0c8c8716c41aa80ed112e20143fa80311832186c60b460f803e39622fecadb140e183a2e3c1ef1eaa171c1c785b11165125625384948b8f0e3c261845181aa151434842f190e23e5445941ef83de0bc42e084e908e203dc22d41ef85e217040f780e11bde0d441a982f109f6111c3048d5701c2363422884ff0bfa171c114822505a20a0c6878279181a1c4438788d51b5a381c7c68d748b8f0bc427d835106a6170422380e10c12355c6c681ef0b8e363c555861b1146217c4c1864b11720b442e687ce8b8f0bc427d835306a2171c63484470c12355c24882911b4a0e741d587bf1819171e17884fb088e038427f860906a20d4c6ab80671a5e171c6c645fd86a20d4c6ab8d2f1b1a005463485c799fa06141438173007a2052178c0e106a60d541a88d8b1b260bc400a801718d633fc6ac822d133e0a1c37e86e50bfa171c26a85011a6206140b98a95102a204416886428b8f0d441aa80e11b2617f41a98d8b03de3f6c1e288cb0f7a171a178c35106aa0d4c6c582f10c9b15dc6ac42f185e217f61a9835106aa3d546c542f186a20d543268c6b01c2364c0f782f1174a0b444cb42f18bfa030c17845fd86a60d441aa8d8b0a0203842fe854f86e6182c1b842f186a20d541a98d8b0a0234c42a282f10dee1934635822d0dfa1b0435c80010a9e392460782010f6e13041b683c91b9233fa3dbc35106aa0d4c6c580d516ca2c141b68cbd073a27f2330c3ab01a919361a9835106aa362c2f683dd1d5e06241b6836f0a9f12fc47f42f186a60d441aa8d8b05e217b41ee83c51d5e06241b6836f1182030c72e842d181e40d44f542f186a20d54070864d1b2507be070835306aa0d4423e866f0a9e0bc40f78d8b11be364c6ca8af50212356479c87bb0f6e1e04703866106da0f241ee8bb118d519861a88355002a1936635899f19fd171e1a88355021235641a98d8b0002249c1b8836b18d600441e4822d19fe303c4cf86fd0d8237244fd8d31197a14040c54435800e030c1b841ef81ee0bc433780e106a60d4423e86991b1a363c21a857d0b122aac6ab8f390f6e381c67e835106a6186c1438f57130a07d40fc8c0d1aea22cc00e8f9503dd10d6178869901c2153c2e38ed709fe12fc23880d5086a2f7c34085570662262a2e3c69905e203842a7864d097e111c23880d5086a19842ab85c6886b0d441a98d8f1b1a00541f0836f086a189c4c8466186a20d4c6978cfd05e231a40c28173104a053c5ef88188c9b1a641a883531a5e170467e80e11b1a0bc422d805909d2251c30480151aae)) (q (ReplayFast.packedGroup 6 0x2d94378835506a20f2406e8cff08ee364c07f8327050a05844d5832b0c9e16c4397888081ff0c6c1a88355077e03fc0a0900681ff0d441aa8d9319fe31ac698818502e62094406814f10323d8c14288151d4222fa06ec0c3000e0d441aa86f1095e0f9c1b8839d075a133c6078cff06a20d54635835301fe05040b9818501ba208441188250a1e14d42718761090d03fe1aa8351200d03761a8835518d62e1c5c18d31030a05cc4108823104a1fec28780ff0a6a121c3af874b05a603743538aee8de311b433dc0f708ad193663881731a6d0c6e1df82b3063517ee30d88068a5b3eec405431b880a0bc418d857302bd0c6e2028b650ace0c6c3188407080a109c1f383dd0ae629f42968603021229a423b8665174218c433d87b703ea0d5432685fb1b0a22c46c1464d86aa332c4588ccc8bf709140ca8f2a8a5b183c21a84cb02f224643cd431b880e10141df842705e20f742b98b6502be14b418d85fb0212183c301ca7d0c0501ae06b81f700d5180e10b800106aa2e7c7b388448bf70c6c1b28eec8b4b22ec45585f11119153e3d48a0b14750c6e17883bf080a15cc5b2852d07b6002421a8b2d073229f426484770b02153c6f7868106620c6c50a454f86aa36a44c88da68a5b11b4294c43508ad12fe411882d0bd620a224ec2451c25124642b8b99113d0e1e5cc88b685e30f5c1ed83630312182c1e342c587ba03e40b4429786c6182c14b83db03120f1a14bc36309820bc41d783570c160d641ad80e106a60d541a88d8b1b220b1424e85bf01aa0e1c14b8cfd0a5e14b463487cf01f219546978d8d02e6177441285fb0c6620b2162c35106a60d5c30583551b160384162837f01ee2d1a1bfc6f10f790bc6251836306fe0d04178438d840207ec6b0895d1af90bc61b1837f0c160f1c1c683630792199c1788e510a510e361ee85b10ccd0d8e1c68527097e0354254838d0a4e12fc06a835306aa0d441b183dd093e362a1b1c38d0a4e0d8c1b28ab711820f1c1f2447385ee19aa1c6c54f071a10d408483c908e61c742488bb50d3614a422d85810afe0e5c00288cc8a530d4c1aa8d611afa3fbc6394491871a11cc00a83710afa38d2239c54f086a0d4c1aa83511b1611cc00a83710afe161422d852909222eba239c35306a20d546c583e5176a0a5c23985bf0a51153e1c68f6f098607842d887b6871b04240f0835506a215342a785a516ca130c3018d5907160e3438187b68c0715345b284c307ba0f240f0849706aa0d44635822d0f6e3a1c71588530b26217a2d2c54f0a9a04241e4835306aa0d446b08d8b07160e342d287bb1a0e0054639822d05023c6c0de45a586a6153c1aa80e11b3a04246b0854d03c2366432a85a501aa199426188491136164c45c45a587920d4c1aa83e318e608b42d282871a0d153e2a783db09463daa2a7c54d05f7124c06a41e1809a0bec0f0854d0a9e124c5b2454f85f607842a6854f0c9a013430184c103121b744e7464d897e2cda301c6ef06d636c410b854f03c2153402682fb09361c3420a454f83c2013417d80e10852109c377854f139636946d884fd1d2e3bdc227454f83c2109c02682fb088e0f120f0c0e1009a0bec32684c1097e0f1c0f085ed09fa10d408483c306ce002c74b844f04c2077c10a444f8c06088c4db83350481078617d804d0c9a15bc26084bf078e113c27e810901c2153c4a880110b06085c0f08e971c46180a326c04d0c9a0f5c7b7464d8786013224dc48f09362d94326849b091e2d941ff837f16721b744e5464d871e1b741e045f995960054005838d0bd90bee070835506a20bec32686f91b2e17e41a883551ab200843c08d31200e0664700893b0f4609844878a2d02451e060fa835506a233fc1698e688df30bec02684970952101c5b283c28c9b0bec010804d0bf219346888e008c9b093437c45f98aee013217dc35506a20bec2fc87810c9a35da3c0c35106aa01342bb8c6b03ea356459e86f71b5a075c12186f9844626dc7d5464d85f60d441aa804d0c9a0bec1a883550f7e17e463580e11b2e01340fa8b3d045a1bdc37c877d0f02168c2cc85a107920e7432a8fc506d6364c3ec88de8f7f0bec1a883550bf231ac0708d9703ea16142c48d931ab2195459e822d0df21e042d045f9809a17e4013801b0f7e162410b47bf87ba253c72145f9809a00541ee80e100163bac0618e431bda17e45928fc08bf300541ee909d07890bee070804d092e12ac2548b651f3a17e43df82fb0ce21f923dfc35500520bec666838518fa1fbc3df8c188fdf1fbc44e47e580520d5444e838518fe1f943f7c0110752289c6d889191b6e14ac03ac0750fe91f961aa8c7f199e306c3dfca9b0f23035c3fa45f985f622da1c2cacb1c010bee13785b284b703e4462407580ea209a026c3850926096c1c280e106a60d4425180f7004236440268475088e11c46c6866519fa19547008c69031634bc0c287be809b096c010838501ee17e42b48e0106a60d441c284a301c2364402687911b1a199432a8809114a33f407e80ff10560bec442479184b600841c280f7093e1e4402680e10fca2d1c00b85090332048c48787a28bf30d443c88353070a128c0708d9114ae129424f825b0bf203543f7801719fa20142b88d8c900b0d4c1a881f518d2355c59e86fb0f0a1fce32a82871d191fbe0108e4a8f23) (q (ReplayFast.packedGroup 6 0x109c039836311fa34e41a88d8b081600941cc857d1a0e162c6cd8ae70ce6149c3638c7301aa06146cc81730992098a039c07f06a60d5404383511b16109c1e483a707521d3460883e30a5e16c4639882700e607d41c64073873a2e544b0893500e61fd2043c07f010e0d4c1aa83511b160d04147814f06ae08aa147c07f052e10c4333422b80fe021c1aa835306a2362c01283411b36053c4ad839b073a0d641d48d7d0b0230441518ddb06962a0c38386191b3237c473941d980fe0d4c1a885c508aa07642df8d910caa0dfa0d9c58101b218b419d82c9152103662c085e301b21772043c1b301ee0084043814f073603ee1ab890a810f08ac0d980fb06a601fc1a880f7211236345bf8b7b04ae0d54043841907c210cc634827f1a5e258c22f8cfd030a05cc142881f1046206c5b7865b06ed09fe01086de84af14842938456810f008407b80d508da258c4f28199010e0332115c0f70042068c0668087159103ee07b802101f506ce07b8021036603ec1b141b38042128c24f80f703c2038403f835306a215a4217843315fa30340c78b470dbe14220c7c35106a603846c881e11b1a199432a87f9113600cc42440bd8022240a043c433017a002c04380111d8d053e0128394828f169c45b40c1803e0e52040c35506a214ec242407f81820bc403f808106ae03f60148394813b11b436e408180fe0bc4060809d075203f41eb83550b620f741e380810a92152c27b835f0af22dc445b88b5029e162c0d985b7028e333c32a8cca829f0d5407f8147913e1fd4054883081ff333c3388ccc813b0e4c1ca857d013903f65b2857307260e542be8005169902062788573072610d4485407f87b60f5c1ee80c105e20f241a8807f13723e940408185078e0d7c27886dd08da051c1688225031e095c07e8a29105a14b445e88a7099e03fc084814f110d03f61a88257000203f441586351a6e037463840fd86a2095c326822b0c6a277c14988a5058e03f440442579a0a0b4c66b422b86a2193431a88a5020222120a3c46d1f4a26e41a8814710b22044428886113ee277c42780ff0b0a42da0a3c46d078e13c47d289b9031e051c17982e1066a0c6418a82410212133c0934147828e20620c7c585162a16ec2f2814f9d2e36f20a3c891112a0d4407f887713be00f41498a69058e0a3c40180fd1a0103fe08085cd1a01036617e866a810308a406082f100fe3e944dc83d707ba0d441e38575044a0d7c26a86dd05a212bc23689f705c60bd44ef8081186e31c4628828110fa221440a80fd0caa200463684cf11e902061aa8351045608b46af8d17168a33940b98a951056208440a86e10dca195432b846904fe1c4c3ea875d04f60c3431f407f87ba0d541a88c6b04ae03641aa835101fe33fc27c850107ba31ac1e480010b461e74360808100fe28a41ee835106aa31ac0bb80d901fe13e45b284af0a02365c5c38b8301820bc40a38491083a0d541a885410ee219c43b1848511522e6442d4147870e218a07fc35506a20f7463583c9000234c467f80dd8f3e372206cc3c701830f7406084090aaa154c2af85330aba0c6c1df82f106aa0d4407f8169030a03646358cbd19fe34c40b9880d105a208c0c780dd0c62051c2f484bf0be23bfc40b414786aa0d4422240dd82e62034412814f103220b41aa83511b2e19c423980dc81b30bc41df831b018215741ee80ff0aaa05a40c284090aa6157c2138351018a26f45c984570cca117c1b2800b0576036400d80ed028e2fa469b8c450c8634ca0a3c351028e31b463882f7850a0b4c74a42bb86a2341468188b11a01051e06c817301ba20b40a3882281ff0f7406084090aaa154c2af85330aba0c6c1df82f106aa0d4407b8cbd01ea0d541a88cff18d6030c698818502e620344168823104a063c0a7881901fe18c415d82f70c8219b42c18313088b12343f086768627208c41680c3000e12fc2f885d7102e2a8c1b842bb82e6208c416864901ba16f42dc8147897e17c46f0881681ff0d541a88d3102e620b46cb867106be03760b9835306aa203441688251056063c22240d986a233046138c95197e05cc32a882a818b11d42dd845481830c6c1df842705e20f241aa835107ba2d943788c6b01ba03640628d590576303c00883ad01fe0064060800b099610d207fc31b084e1052062c6f1002e29a41aa8351082a031453e88b3001622a445b85eb1b2a045430840d986360bc421383bf07ba2d94378835506a2037463584af07920d4c07f8c0f057635645348415014229f445788a9116e20c44598537062617ac24284450ece1c9c45a80d90fc6150c33b81470c6214c441342bb845a080471540ff96ca00441d68e4905e20efc5b286f101fd030606080c500a1095e114822d0aea356207fc3db07ba10d423b80fe81bb0c6c1ee82f1077e0f6c5b286f101ba095c15d432b82e633fa184c35506a207e41008d7713de303a15dc4270b620d541a88c6b19fe05a469881851fd5095e18d8427082a066406e82f1084e2d9454e80210192155c3ef84d11276002c2d8801706b6085c3db40dd86360f741a8835505e20efc1ed8b650de231ac5c383c901ba117c26384c9099611dc67f8d9301fe0a141958d31030a2a7408a817316de03240608817103620a440987fb0fce1974184825700620aea195c2f1084e0efc18d83dd07b6) (ReplayFast.packedGroup 6 0x85c1a9835500ea03dc6be4075848a01cc377838106a60d5403a869f01ee330a03ac0730f6209ac1a9835508e214ac3988c7300ea2272178c017042d09ae2d9826b11050b8e07b849f0042068c48442c9891e3f7215dc0c308410a5e2ae855f08f50a3e039825712e206241e1426f800e030c1b74263928a0dba12bc4e7139e0f02115c3a7032e007c6d8857d15c506ae0cb857d175505e60cb83a902f2161416787b6832b01cc1e2419180e60f0a08dc0f7005224242aa854b1f210136026815f042d03f62388b391b5e2cfc4768392811b11b41d3843506d60db40028f0081173944377407f867e04b2039c0fd06a601fc1aa80730116330c1a88d8b011a2eac2c7858b1afa366c81e807f06a60d541a8808b1b1603f404683a901822eac039858f1afa330c12283e70329023604683e3023606440d5821703b3162480741ab83ea03f41a9807f06aa01cc0458cc306a2362c0af895b073a04346f683e70aaa16643c787f51062288c05385ac8323022c03f835306aa30440c7c3511b1605de1c68844823b1624224411b823a16c2046c35300fe0d540458c1100e6344c7e4808d023609bc5c4408d80fe0d4c1aa8351011602346c5411b80e6344c045807f0235047607e807f06a60d541a8808b1b1601cc21383e1085e10c421980c102373f243fa40fd80fe0d4c1aa83510116362c03981e1052e0f842198f6118223f24046c38d0fd1022e046808b023605d4046808b01f201fc12b811d08da03f459f8581170103f6046842701f905d607c8257085e0d5c1d385e708ad047607c825708ae116427a85810afe13ec06a844b1699046e251808d80fe0d441a9811b03c2022c07c808d168e363408e807f06a60d4413e828313ba355a08ec07f06a20d4c08d80e11b22022c07c808d168e363432a8cfd02ea117c22d857f1312221401e8017201e002c08e816882eb175450487b305a21b4c587411b86a601fc1a8808b01f202345a38d8d19fa0a1422b845f1d6e364432a8a0905a208944af816c811b01fc1a9807306a232ec04580f9079202346c685850b76422423a8b7500b218246348cfd0022355c140830f1819023603f835106a6022c27f8d9107920234305844706c6042432a83e11aae31a41418a86811b1714046808b09fe01cc364835100fe0d4c5bf8b7b01f205dc22c85bf1b1e053c19c811b19fa0a140ba41778b8a01fc1a88353011613fc6c884f500e61b245bf835508be0d5c0438cfd07c20a1476f8c69031e19543d9889b115a22843698f73020e05dc0d5408d811603e403f835306a20644844808d1b1a16fc22c8cfd141e0a143878775031d064603f835306a2182c223836302120f846ab8c69045a25ac67e408d80fe0d4c1a88d8f011613fc03986c916fe2dec07c90891b1a023419c811b19fa283c142870f0eea063c0ba411b81160d4c03f835101f242246c684f506b60644266800b0c36046c2d2418f80fe0d441a9808b09fe063c6c8408d86a601fc1a8808b01f242246c684ff1b2213d403986c916fe2dec67e8a0f050a1c3c3ba808d02ea063e22f8a4882eb0d54084803d10f621fc43c887d0836119c1bb408d80fe0d4c1a8839d03220eb42678c0d024a2d74046414f86a60d4414d82a3025a02360138d74811701fc1a98351011a053c67e808b1b1a02a607b9088811701fc1a98351011a053c04583571a5e02a46c882d3050a09e43898e7f1e4a135433d40a981160d5c0a785c11c35022e0a7835300fe0d440468d2f11ea363467e808b0a52117c17b8d9101ee2e42045c14f11ea063c046807f03b2152c279807f06a20d4c6c880730d9236346978cbb16fe2dec1aa8cfd1dbe195444d88ad114220d420d80a906ee1fe40ba808b105507662908087086a3aca0c7c08d06a601fc1a883e118d210cc21385610ad234bc0398cbb19fa06140b9881f0fce02a405586071dc6204a0a7c07f06a60d4404680e103c2053c1b185690ac20f8421985090fba063c606801b15f9053e217829681f716fc2c584270c72115406183571735023603f8073094603dc014808d0e8a039e07d8394811b03dc2518427011a0d5c4bd8456811b00a41cc8581144225b2043c52712a901ce0438427052e01cc03f808d0a4e11b423a874d158612f407b835306a236345c98daf1b1e3f346c8408d810e109c14b807300fe0d4c1a8808d01ce10342a380c503b23632073c07f010e01cc2138297011a102c1d381910cf50236213843508ae11642a38ac30b0210340128a7480e7021c213807f06a60d541a88d8b004a102c039836302be0e646be857d0b16366c04680e701aa053c1a983550d8e132426585fb1b31053e1a9835506a2362c0848ae71ac2085c7b385b11089039e03f83c906a60d541f1852718e604247f78d60811b0d4c03f8355010e01cc21383631a0e04bc47e8d39011a0f8c29785b11fd631ca046c07f06a60d541a88d8b010e109c039836302be35f4097814f182207ec47e8d390816341c06a808d0d8e3b740848c73030a085c0b9880e811b04bc03f835306aa0d446c5802500e6021c21383630732162c6cc808d086a134c09482c30c51023603f835306aa0d446c58025010e109c03983630732162c6cd861b02be35f4097814f182207ec683845f09922dcc44c88471ac200c43fb8935011a039c72b87a8829f01fc1a98355010e)))) (q (q (ReplayFast.packedGroup 6 0xd441aa8079002a01d403985ed0a7e0f9c21487c31ab209bc7b4800b061235dc0ef88448113161423b892680f301cc1e2802f00ea01e42f685b10a8e1054063886e80f300bc039807902ee10542f640798a8e0f0a017c07315b601cc1e1807900e60e3c01f8405005e001401583830b621bbc1b682170c063a8c36684c90f6d00be044840500f200bc039838f01da0e14053858f138643040af8abb074e03540ab821d06760f142918e15028d03b601789a1014f055c03c838f007e0e14301408980f200bc1c7803f03c217e430289a10c0501e60398011144e007c0d5820303c203bc7b0402f80e60e3c053807500f200bc00a82950a6216c40a3886f063a097c7968384805f01cc03c80a7007e00bc1c783551836333c63f80d700ea03b43f68ef50fe901e600881970067007c24a402f8112029c01f80330056163c0c88385064203b401781dd12ba3bd407f80790fe903fe1aa8195116d01e61aa811301ae03fc03c8ca682270d5463e8c550ce201e6100884a805f00cc2c7802b03220e140768089014e0c841aa803f00ea3e1c01788730fda057c43680ff032a035c3ab8c7d0bd621c2019c0730a7e0224019831d04a60d0c1584033807e01d41aa802f006615f4350838f042e03b441b87ed00f2069406b81fb18c100be04480a706aa00fc03a81e10bf212ec089883710e61ffc0ca802f006a1fb47138868832b19c460c40898b160abc04481951ec2055c01985f9007e01cc1e1838f0c0500ce044819502ae3d8401f8073042600cc18e83c304a60e3c30182350135084e01f8005002a0644301839a8067022403a87ed032a20dc0ab8f6106aa00fc0d28033005e21a43ff83a7066d069660281f917f5065603981e105e10226039808903c20afc6f6826d03561bbc109408981de007c044838f01d9022607785ed003e1b6400280a700e60ffc84580890a62051a077c385032203bc37681e3087d06461ff8ad6814f01cc1e1802907fe029c228803f00e61ec40d583850c06057c1d38fe6814f01cc7f2845107860ffc2028f43014e3b8c0148073035609bc48440a780e60f0c1ff840500ea3d0c43483c509da132443880750b2621bc36b8836807f01cc0538adb062201cc1e2803f03220654053807309e20f0c7ee828f08de39041124191832a01cc05383c51fba089c2378e40807f065403980a70fae01d40c8803f10ce0f144db844d034a0b844a08e628323029c0c887c3028e1014147c073014e1f5c771825f07fe06547ee82c91e86057c12989411ec5065603983c300e6065427880a707fe1b743eb8adb051e0a6215dc33d04a50a662478b810b02386a147c48f07020e0c26782bb0b06114c135c31f0249062600a8b24814f01cc1e183c509ce029c2c2847512e206241b540a780e60f0c53e80a6828f01cc42e88b50b3a227204fc015013d029e039853f014d02ae1698278814f0d4401e82f880eb029c039828f1bae051c055807504d6090c1e183c5136e088c3eb82fd013a425417b842d05120a6444042fd86da0dcc21489be85ef01cc053828f1bae02ac03a83511b950a3e14782f700ea02ac135835105f3372c440428f828e029c039858508ea0a3c1b542f7802a02ac121822305330be414c83430481051e03a80ab06a60d446ab80a7048601cc17b8147007a25c46eb88c703c20054634822d0fa20a6c0f68d750546295a17bc07501560d4c1a88d57050233f20a3c26b1101034621484bc8157055c03986ef00ea09ac121835306aa0d4417b81ef05fa106421484371152227c3fa81470a7602ac65d83fd01a21d242ab87630bd2123217ec07505ee07bc05380730dde1ec42638daf01ee029a17bc35300ea0d440538073002e375c0ab8d8d0f6211c41358d910cca195445a42f38802172a0abc0730a7d029e03a807306a60d541a88d8b014e14fc0ab40a785e601d41a8835506a6362c1218073197a0f0c1138547034a105421680a682af008403a835306aa0d446c58073160a356417984d50486000417b8d77044e05dc168843f019606340b18d3102ae1b947c742f780ea0d4c1aa83511b1601cc5828d5905e613541358243000205dc635822d10ba089c4db843f05a209040658267031a058c5678d3105363ea2179c07506a20d541a981951b1505e637787b1135e131c1d741778f32380203ac26b00ea01cc0bb808d02f20bcc1b7836b15c211d431387b685e701cc0bc817700ea0bcc07e83a50946023417b85810b820bf41b989b3000a001c1cd8a21126201fa17ec17700e601d417980fd074a128c046811a85ef01cc0bc817700ea0bcc07e83a5094602346d5811b88e2046c06a417994a605da07ec08d0022065c51383a9003e014c101857f018610b407e836c82ef0bcc135807500e605e40bb42f380e62b6c03982f305ee17e403a8243171a14fc1e1838f087e3d8430142f780e62b6c0d5826b00ea090c5c68355108a14fc1e183c5044e01e41c782230c06069411a80f1014d05de135807506a60d540bb8c1080f332cc0fd8bce80eb3cfc03a407780ee1fc43f380790fd5029e13587f5014e20c203ac02900e90bce0468fdc85e306ac29f821680eb01cc0f081ab042e14fc03981e10356085c37783a50b1201d413690bf13fe432a03ac07303c206ac178800b04860d4c1aa8075019e03dc6be8245198501d603981e10356) (ReplayFast.packedGroup 6 0x2bc4e9829b1a7a184c30b856b174625b431088c2822f2d2c69e41139c1a3362088c587201d00ee000857b0b8a10ec01d8a6a81ff00042418992807700041ce83a117ca1a8c75d80110036017c6488afb188200ec7ac40fd8002030c2bf8db31e1e147c0128be51a2a32440fd86da81df000470540ed875a1982070c2811551031e26584c700a102e662f827518c9029e06681170015027e2a28e3e811b157c09f408b8986188431240818332032a03cc0011cf101d664e83f31a7901ce2df845b11962e4a01fc3a1155a1092018c0011b9d00be0008edb01721c52000c08d06a600fc1a88001005e01d423a8d8d08be00c46c780730df61e145204073807e00041a9835100e6355c017808d010236440f78eb700ea06f403c8229130e4252039c353000200fc1a8802f011a02046c881ef1d6e34bc03a8cfd08e201cc2c4900f18d206140b9808b104d02361a9803f06a20004017807508ea40346c64081805e01d423884750c6219941a9803f06a200046c6865519fa117c01880730baa1ecc3da86d30dfe041c0b880791aae1ef4377407986a600fc1a88001005e01d423a8d8d19fa01cc0de899f0452027c6344075811a00fc000835306a201cc3d88d570062363c01780811b1a0a0c03a81f503c23b9401e887f01ee053c2f88339110d01d6000835306a200fc03987b11aae02046c68283007a20e403a80791ae901d603a808d807e00bc03981ef0b8211640618daa80eb00fc000835306a201cc3d88d5701023634141802f1b221954046807513650236000835306a200fc6c682831b2200c46c7847d011a09dc4ce8710811b00fc1a8800106a636446c680311b1e00bc14d849f0926009c0f683251f99020601f800106a60d4403987b11aae00c46c7802f0cfa16ec4b885851bae231c26a80e103c20dac00a8d9119fa13046348281045a06f44b586fb05360a8c31e8d7505a607c469784eb036500c601784a5006101e601f800100e60d4c1a887b103f2355a03ac03d1dbe2212018c02f01ee00c4039802f12e216fc5c9845908e211b406a88c30a9601d430882cf024d01d60008353007e0d4401785bf00e625c422c846d172600c446180350b1a35d467e8d8d00ea0a6c0ed8d090e0d01de8078c68806b18341f48616806300bc2df80350062116201ac0f7005d00c622f841900e600bc4b8803f00020d4c1a8803108520eac6068077006a176c4ee8d571b96080441c4035807e0d4c1a8800100e600bc67e89711b1a17a45bf8b7b00ea00d46ba81fb084a20fc423884310821c24380861d0a7602043698e070ebe3d5c3a58d570a3641444ee407780020d4c1a8856f0ac233f46c6802f00ea158c4e080351aea10943838df11e92015e3088129024e00841938a9d1d6e19fa01ac02f0b7e16347bd4031807e00041a9835108be15bc039802f19fa25c46c685bf00ea1bbc6ab8287006a00c40fa8f570dee1bec6d68df11ebe35d42c68f490c2500c601f800106a60d4403986ef1aae01d43db8439006204bc08286cf0da236b437d8f5f130a35d46068011003a014a018c00106a60d4402b8c0d04021fa441e80310ff900d6000835306a2117c6c685e90c32158c31782cf0bb60b0c2e9880110fe21e441c88750f6a12dc01a81f90e3209e418282a4807f00bc5a58073000200bc01f80fd011a128c02689710c4e01ac2aa807701aa1d34086842b0f6d01de0178073011a000401f80fd009a01ac251897100ea15a4238823f139e1ec40648111007a2e3441b886b10ca204c080892480d700a407b84a30e8a0e547c88581074a152c59b8458809b128c07b802900fd00fe03981e10356000401f804d005e085c4ad802b13820e9404680f7025236bc03f8931023d00fe039802f011a07840d586ef074a046c3d8402f805e01ac03b85b51bda00fa03bc07300020d4c1aa83511b1607840d586ef009900fe000835306aa01cc1a88d8b00d607840d58c11005e01d43fa85051f92026c01f8229047235f46b0895b13d60f9c39b86f680d70d4c000835500d63044000835306aa01dc1a88d8b00ea16cc1c68265106d01de000835306aa063a035c02f00020d4c1aa83511b1601cc51381ab04563d8411f854d154100fe000807500e60d4c1aa809b045208e47a78d60805f00041a98355005e0d446c5807500e616b41f38a27182200fc124824d0b6635f40fd8f4d108a0e743778216807f00041a9835506a2362c01780750b5a0f9c0128271007d00be000835306aa0d446c5807500e61eb4735802f007e234c6be8f5f0116358201fc07510dd00be000835306aa0d446c5807500e609346be81d703ea0e347af8c111ac20ea4377400180ee029c03c821f005e00fc1a8835504be31ac03983c3078a14fc2a387c314f23564120833105fe03b469884ef0002001c0088167181e03243c88cbc800300fc039890501aa00040618ea904dd00061f380a7007e00bc1a8835500f231ac03a80010016059c0638a33197a009c607806b1aed03b6017803f06a20d54053807307861f0c03b825f00f214fc12082ff104e0cac6354077807e00bc1a8835500f231ac07680770606029c03981470f860f0a03bc07300ed03b6053807900e629e41e140a7807e00bc1a8835500f231ac03a807310de022c6ac822d109a3d2c74340798bda029c03c8075085621ba053c02f007e)) (q (ReplayFast.packedGroup 6 0xbc08f82f71a4602a469480011a5634b4705878505e102a62c280a885ef00046958d2d1c161e1406d8d2905e31fcc66a411f800234ac68a85c1023e348c1788be700221f1c694861b01de37c447c8dc70ba237fc649865305a2274422142f1800208041d088d70f8e34a2136cd230f8a3b2a054c14b073a2d0c23e80a88437000410d826d1a3d0ba622f81be851b0e7414642cf8752007c14642a597de3df45ea421b83aa086a0a5c475029623d41b585452141092622f805884370004152802f1a420924151816717ca0b3c68b82bf1756086c74d42cf8906291c3a88f20859b009470042cb91ce334a164c4830ea9092600082a30492346c2c28ee8858711d48448b470ae22bca152c001054a0b0c0fc87c71a8e268c37f8b608587075415242bf8022007c5d583a911de0e5a155c001158d0a9668f8001054625943e3891e8533411c66b428f89063c82146c39904eb11f47904271800209b60fc89a30dfe09967cf8cde84bf017c83642499a3a3fd4669422b80021a8a10dc47d1325084e0008e0481b7128c06d42038536024a0f8c48303df000456041238002405a08fc5c10052128c4b680f715b1045e151809280af048c2a88128805f000408f8d2f005e045c02b858d135e2fac0f781f507421c520f7c02f03b6015a08fc02f022e015c00b802b1fee002a02bcd3d023e34bc02b8117002e120c2c48938823f000469e8117005e25740fa811f1a76235c1ce81e1951e1bba08fc02f022e25740f082ab040e0a3411b87a8822f000468c8117023e34ec017858d13461bfc85581f516c1047e01782b5022f000468c802f00ae34f408f8d3b0c361dfc3b981ef1a5e03fc08b829b17d600740f8857d143107c60088d2f1a7a077402b41ef800234f468c811f1a7600bc2c781e105363d144c9820108fa2eac5f541e1800200bc015858f03e5047e00080571a7a161408f8d2f090615ec39d8a4517d6004449c41dd890624e208fc0011a32015c21d8585005e3a445f5820113461bfc08f418f8b1a063a0edc58d215506de1f38f46834307d45c682430b5504ae2328b570eea405208dc1a10ab100be00081b702363494767802e823700040db8589002e07d44ee81e304fa08a408d8d3f03ba076a08dc001036e07d44ee827d00ae10ec08d8589025606446978cd90c62077469d846511ce382c2bd87af02ae14d43c2873b096a164c2ea8e810a260fb427241dd8002046c0db8589025607d40f1822913ba09f469280570876064469780170bd217143bf8edb1c9e25943cb83c91be2074c14f85a1147209e4470851905d104ae5f581dd025606dc5f581dd005e08a43d48abf1cad04ae0db812b03c507760fd8d2483b734ec79781d780022c6432a83c914ca17520dbcd251a3207e466c82811f2e3e7a0c8c0110b160ea400f8190832b162c003800903230e6454684a71199046e00081910236162402b8d251a7a010c6978ae7032e149c1d48cd91d1234ec23b819508fa03041f3874d16a2325a0cac1910236162402b8d251a7a010c6978ae708be0a8c4b4844104fa1d444ee8dad1f01064669e8d2517d6059e151813183f6024a021c0170b1239f4021412b845200ba021c0170b12010c0958e60822f120c3c94093800227b202bc093026234e408b8057022716342df82cd0b05015e08b809317d634e466c8d25022603dc8448d3b00ae0a6c5078e111bb5015e2b5846d01ee42245c9805713ba1ea413385630436184419982cb0a92197c093405781ee2e4c2b58deb0bb6427c2a580568263003c69c80f71c91045e08b8d250126005c69c80f71e05045e0008d3d0546024c00b8589022634e407b90891a7633641428a0f143a1c446d6800b0eca00840fa8c9713ba279c02d829313fe311a049cd3901ee024c008811711aa349208bcd39022634640b380930b7e116422f8cd9050207e471880e1053604bc00d8128812734e407b81171a5e2fac1d08d19040234e40b385bf0bd2044c5958b2f08b2117c66c82811f3e038404986f70dfa1bec0988db90d721b4c3c290891d0200dc0838d3b0a761074244851d0ba9063e0fa90aa82cf046c0c7801102ce34e209cc0f7053604e4576862713b617c42ab89e8831f346469e818f1a760a0c08b8d2f17d608044c283a11509063e08980a91a71046e69e8d19023634920c2c79313e2024a0a3c00112c9044e0898d39028e06140078166830b000423e81171a5e2fac71e8a44828f051c08b8d2f08fa346469d828301262fac69c81130022059e07b88d4828f346423e81171a5e34e42dd858508ea3364140809317d600440db411f9f3e3362089c47d1a72059c0898d3b023e051a089cd2502ce044c68c8589002e34e42dd8475036d044e0fc811282cf349469c82a3028d055e0008a58828f129469e411b9cde336208bc0011a72046c2c7814702be2eac06d839d1a76055c68c895d03ea235c08b415797d61a1c10086f70efa3a6408b411b9a4a046c2be858b1a7a33640b38d3b02ae2acc5788bea82cf34e425180a8823734e469284a317562fac06d8d3b023616240ab8b211a79055e1518a970e0e37c45078cd8823734e469284a3023634620a7c0011b81036e2dd80f700522b6406d4147894634e208fc90719b1046e0fc811b1a760a0c0dd86f714a62e043be839d0b36160c30d85bf1a79046e0fc85bb19b2) (q (ReplayFast.packedGroup 6 0x4cc08980ff08a901d621980ff006600bc14c841700ea0a4414c837888a70bfc6408ae519ad110e2388c94882f10cc07f8033005e105c14c8442882f00cc07f8433005e105c14cc02704420a44218829919bd0a461488d1e886700cc01380f71cb211cc07f8469005e00cc2268485004e10c41848e0708a610ca242cd1f1a2e324468e83f31bea186c4dd873b007a334c5f2876b067e0a1409c447381fe00cc1108467805629d43a28329214a013203acd351a92350c26d807486f3009c054847108ce0fcc031837919b60a0475d83570f560a6c4a689a888e3327c8238c98815342e4054429999b60a646704455805e105e8538ba719210a466908d17208e346a12ac93d0439088601582190e1a093415f8417066a0cf413382e1044103fe01982550b9203fc3e38291003a00bc2398a7101fa2f1a148c7c708a9095623880ff00660954013802f0f8e11341488484890f1cec6f387a4890b351c6a08d3303e6326a12ac02f006603fc23882550e1a1f1c013803d08620bf4077830d0866335c6408cdf1b7237c437f82830c361dac52e8453027311f409c40d180560342239d037006111c601980ff11a600bc221ca71005610c464040ff806600bc07f85c908e103fe019802f1a3e11cc68b87c71a3a110c6fa80ff0e760a6c52881331921110e3e38d1d1a363f1c2e082550e1a334c648844313ea11ee26a8e09000111ce469847194e232420f9c48313c5034606881f288df117c2c2904888d303dc16144678862338222dc0231c01115e4a58be888ab0a4421944538d0e2f52228c20107191136099824d04320bac2ff822280eb00bc64e80751329112e03181b78d1606dc3aa444589b62e9a219c91b077110c614083b8885728946e9868a877303bc1868df10dfe3ae2148c30d0dfe03bc6f88ed484db0a6c14740fb989a29ec64e40a9974e325201dcae51be900ce01780a9006600ec69680fb04da0a44696426d89b616142db826d00be310c00a8309037e0b3e3b9879708be0dc41b9839d0792167a136c26d0702348a148cd2909b60b3a07dc033015200ec69380fb05210e061f888dc807700cc68a8b1f163602a42f4802f00763a3c3e380c31a520e046918e4f05fe0c346f88e330f0a1cec37f82831bfe1a1c1688be70e5200446e38c930e5a110c3b583cb0a790e063e38d291d1e030c141838100c6017c64982cd18850e061c0860f17cd034614d8146807700cc68a802f1a4e09543e380c31a520c2417f8e070d0e2f9c0088dc71d76324a019c0d1005e10ac01983c100750b2e7cf8ce0806710ac0548033059612ac5d542cb83f20e345ea83091c0e2614343891a8067034421580330876347485382ca8067034421580a9005e00cc01d81f90612381c74780c3167a0aac1dc80111b8e39746228c2107e20e4a1dccbe917760fc41c98af7178d00ce05480d100663a3c06183b900222eac1d4801f1b8e11f425383970817104c6f285c6877307e410b83b880673a3c0198217081510ae08780a8881b10ec0178d171a42429c1f883b5966a0e8c22f83b488172f940fd83b9972a2e82087c5b7021d0a9636385dc8077345c01d8d1c8067004401940d1881a02a407d80d1052303dc2df856b094a11c4236845d08661422101cd3317d203f6148868681a302a4068802f01fa0a9421881f90b7e15ac252801b0b060ee41018a7e854b345c17e8db91f8e00446e38c910886374c3b540fd815203ec068843101f90a4637f830c81fb00bc2df80fd0b0607e414882fd061236b43be8e07054a0e84544429199ae3ca469940fd8856345a07dc0a90b7e043a068c0a901fa102c05485bf09422b8406d80fb052200240618a7507320e6c01a80d108e23a9422a429181b612842df863908b211b42198efc81f702a407d8009088903ee06d84a10b7e29d41cc8dc5073600d414880fb139e0342222c0a90b7e036c250863908b211b456a8035004a19e43228441a132089a07ecd1b0b7e03f42c14439848a01e2219c549006910c60618e8e88570c0c3a083f114d60e4c09083a11922310453d8be4876b0f241b5839d076910861158fa6883b38cc57c863c883738cc187440d9a36102e0fc83091c0e3e7c66d43fd93623f2a1f4c45f0ad50f8e115870887830bf482183088003000459943ab80023bea1d2c00116f90e4e0008b50871b000437a41f3800207ca1c3c00116b10e060008f7086ff000434a4069800201a21bbc0011ec90d8e0008a3c816f000405b435b800225e21acc00111c10d5e0008a1c86ab00047d642b780020ada1a9c00115bd0d46000907686970004812434380023d7219fc0011fe90ce60008f14866f00046ec432b80022c62183c001060d0c9e0008714864b00042f9432180023b6a18fc0010e150c6e0008dbe8627000434943118002377a187c0011cb50c3600089a2861300043bf4303800236d217fc0010af50bf60008e388007000400142f980021f6a17bc0010f11054e000815285e300046fb428f800237ca10dc0011c41047e0008682815300bc10d80a91a4e047c1478d2c859f239c66a428f800234ac7058e3304da0a3c691426d800234547058e3313461bfc1678be7130a0a0466a411f843634ac0548d270f8e34a4136821b0152349c3e38d291a2a047c5f389b519a9047e000821b0f8e34a468a89a30dfe1a1a054c21b1a2a) (ReplayFast.packedGroup 6 0x66c3c186590602254a09ec43b027a08d40d883c102a20e445de8183874207ec1934151827a06c41e0814112760044061815103060f8c747882f0b620e4461982ff1c9e39146f88325007a315c54c8465175a24da1f1c39118b106c609e83c1075606c2192ce8f0b7a0f8c1e4837f0642194c11482250446261c168862b04f2188c70e41b1872231420d5c58b1fbd04f62468375078207442218325002a0f742f687c7078a0f9c26a8e291cca11f409e8cab0b7a00d209ec061066e06c2076c3dd01da3972078c3dd002a17e41c7813d03560cf40788eee891b0f0422185ed07ce0504536848d027b1ccc565860f027912361c98ca2890b2d9450944698062115e02e80611845110e1e084430686308a221c3c1028210ce4998030883737d420bce450e76120c72f43d98792372211ac141017d05de0bb83c3078e13dc1ec417788120bcc1ec8eae806b0f1427b84150ade10b401a809b14de191411a8e36817f00541ee85ed120a0f1405f8176881b0a5484980f0836341ac3ac839d036105460fe8e4d09060a8c7fe871904f639140a843e3878a13dc5c7435785460d5a16ac3fb072508568298a4d1cc104f62b78567002a0f7475a829480a70b545b28fe680a30144029813d157e0852060c06101810ed61b684d505d10eae06f84f7177e101c56d80250bfa15cc1ca4189802a0f744a28e42817f02fc0c4439180ba00c21bcc93b01db03b4137434d8836222a182c305064b15f446d801507ba250c2f643058afa236c49385ed105e1cd216ac40517650b2e02e81fc853301840a741fd84563ff2062c391018903ee141822d05ed03061f18f2a806702a4019857d005e03ec06083f103fa0a6426d83b4853334b42c68d4909262fcc00882d483fb0f040fe41ff80be1a2a0fec03301820dd407d80a90afa1032060c02f015200b401980c103fe17a40fe8d372172164418f8ba705a20bac22141fd8066030413880ef1be20c2470381fc84e3345c2c78d14818303ec017802d015200cc06082710b1634dc85c81f905960c2470382fd1b5a2e9c64a8e4712762fa2138c1d10b2209c46a484db03f20a64165cb3508be10d4161c39d064d0a665d38c9d004a0c2470382fd1b5a391c005801117e109c60fc83091c0e0b2c26d902b063d030601680a90066429c0608d21063e0b441a683ab1a4103ee01780a9005a00cc68d8d4501f60fc47868d270b1a350c3388303144616a207dc02d1a62346c019829903f2162c07d41ff886634d42c78d2a8183345c2c58d1e815302a40038033005e030413882c303fe41c437f871905aa2db47da858d20510b562be81dc83ff07fc83842c384e200bc05490710dfe1c641618b6d20a90b0e01980c1005e09c483887190dfe02a42c78b6d1f690a66693858f1a6109c606080a9000e00b4019857d1a3634542c7858d1a2e077468f40c1805e3c34054802f0182345c1f8830714d6090c1ce822304de0996114820387920c82060c02d1a3600cc2c0857d0b16347c0b38be515ce0ea422f821b037e1ebc16884d508fa089c3288a63018104e602f8c4c815300cc01780a9027241bc838873b1bce1bfc38c848509262db42484139805e02a468b83f120de2b9464880211c02002c620801100be1cac5f240a9805e00cc054813920e21bfc38c81fd8b1e2db466a4139815200cc2c5802f03f241c437f8e6b04ca07e43b240fb9a86274c66d40a98066163c2c5802f1a2a347c0b38be520e239ac81e893b192100b6019802d0b1a11c40548d14805b00cc2be802f027209c4077830305fa37c43a08db9091a00b469a8d2b09262fc40088cdf0f4a0a0413c8f13193900b607b802f006607f409c8271091a0bf46dc83030e820c243ba85810afa0b0c016820301f6017c16a8456840716042be82031f5e0a62016c02d0926080a16ac01100b21e9422f8dc7082d0a6666b8d33050e0002138c13903aa09c209cc1fd006600bc6908d1f0532345c2348cd31a3a00f44fa861b09260cfc192813917c901d6077807505ed07f6017803306f211c40fe858d015107f6017803306f211c4247848d0b2210ec83881fd03ff3b447df41fd892641bc6f3873b20e21c6437f86d50c6212441408fd31f3e0bdc0fe814715ca09e40ff82d1060a0b9416a82eb0e462b1438f449189222f52249c3a114d512462be80111b8e1e94640448f891a18c45938b231a6a335c140907105ee051c37f871905420a740fe827905ca3742246c58f20e21bfc66a8f9f04020ca45f3448599ae11ce768907088e300bc0198f0d06f30a6468b843b20de29ac57283a119222f9400c80111f8e002a14cc57d0b16163c68f8d150546334c0b38be506f20a6222ac3c9073a09ba229c0f715ed10ce2c6858b1a45092607b8fb681f716042be8249002201643d2845f01f6105c53d8c311ffe312a20bcc811ffe326a124c5810afa2fbc5f88bd517760a1c00a824900010de623a8ae685330cfc68e429185460cfa07fc245135102a666a808586120a0454080ee80eb37c45aa4033806601d4042829106f20a6407f802f015200742188452815302a418482ff0ee63aec5e383a11fd10de607f8299006608840178379082e004415f80c311a9105e0158a71193e32645e3906f16ae08047228773051b0a342cc437981fe0a64019822108a90a66019811300e90a460198075055e))))) (q (q (q (ReplayFast.packedGroup 6 0x32c41868e6b06522a5c5e640db821a01ac2c780db198a00ac2c7806b021a3294644828707710436159810d00d60d6c28f410d827a04321adc35b0219147e5a58d64821b0acc28f806b021a3532294cce71ac6148e14280d08a3f0acc28f449b845a0c82159c49b071e03dc159858112da027422c42b3805203dc159452182be256c20285728a3f147c07c806b021a128c1949089180603f46bf451f868600b21bbcd8106ee35fa28ec2811911133e2188c8885672e8c47d8745080a0acc27e84cf0db90d6e151835a8a370a04055448d891a09e228cc25b14aa160a289ccb107823292284c2851aa111c6671828319ed119e168828e88bb0a8c049c0931d0a051a1a5c2d305e101ae1a583b1009901660e690cf039d0136529802901ee128c00b8329009a160422e806b00b10e961ab876504fa2bfa1a5c46706960ec416d8f0908e10d2e1a583a50b16036a1a5c3a508ce0ec453885090afa144c655834b1959145e02f8c22869719c415185bb06060bf41a58e7f0f7211f42fa8619051e051c169827d0066177c07c865308ba135431d451388ce07e483886ff1cd63e7c3b28c8e8a13036c1d2c5090b16119c53890710a2632ac6548cad05460e92289ce6b0dfe119c0fc81bb05061d946684509876201362518ba30e8a104c2af855506520132267c4cf04d501ae486846d00d601fa161c95d03c207d4161450584862baa233c4670a090e9633883a4821b163c08645058a121414018450f85b62812284c0f709460c3437f8a7119420ca48448bcb0d0e32d2282c3b100be018c612878b140913fe2c4854e80830084020432f8d120cba028c1b500a106560618194829716140a540d98afa036227dc0c3161513d62a68df889db030c5cd42b385663e42275c3d70d5d0b1627e82c489d3001484544e79d5a23a2272c5bf15b90c1600a830484af0f6c12b44e380be3c72130c26112e512ae2be8b8e88cf163c1d8810d89463b045c0810d08cd05d63e58de705fd043601484a3065229d40ba804d0aaa043427589ce808b108c2558ba111fa011421dc4cf0689107e23e897c81530f0420f83c101520b362ad8c54815302a414c82cc883f29c465340a9878235641e08299015239dc5fd40a987e200341d0803f1d02090c39e87831ce202a214cc41f001a0f046b080c30012339c7cc84e31aae10ec5fc8ae70322065c1d4845f0a4e359455982a31ac60a6423b8ca50e9a37741ca443b878200340fd843b022e3592271c3c1001a107c7cc81410186001c0c18bf90062018402e8ca518a60394536809704520c841e48373212a0262269c3a1064d107e1e0841f19d213247bf441f883e138c272800d09a63bc405444d38186134a272c4e3001a139422a806501521e0c12183f1060d139606180070782129c82e44e381860f040068fc700ca13646ac819115ce35ac22f82a3156635a4271814f194d138e0618ae708ee0afc0cb83c90a4e16041d4819101ea00243a6839506fe19d4329869089b3019422a44d39682065a20fc0c3000e0f04006841f17f603d425380a8883f07ec1e0800d083e132405484d320ba0fc47c5803e89a7074410b83c101862e5404981950546409a20fc3c1169e3f1c032822b0e122a5c6b5841f08763562268c199134a2c02265c4a50ad604a422f897485b703e416d422f8b8225b427484a316d608ba264c4dd00ca030c00384c2898f1374261c1bf14ce37ea260c281084112fe1fa84b119b912f624186f2883f01944d887ad0e7a0fc41fe8a770d1641ac20f853509b212cc24486850b511156001873d0e8e0fc476284551d0112ee1f88e28895f1374032868a894f3f0c22f8b4106e512860428d0a893f017c0d744918aae192a247c97f0a56062a020c199008112366f880ee890f06348344443850240040de432385be1e0c191865885b713fc75b82db05be1b2c005443b8186402a1efcebb0f5609141fb85ac8717000c3a3824987e20d820c2c585211211d423e8184845f11b412441a59cd61c641f7417788fa422209ec1f9087103c624382fe81932cec186405183a207dc0d2404f85023b8201ac06500c23f82006c17d001900662a6838b082900361e0803503a20324078813d1ab200340c18bfa801b05dc00c80e5001a01441ce84cf009e07d4193413d875603c601a83c1194e03c416a8d5881e30744064813d01e106ae35b831281930f0401a81511a3602561c88c54806b06ac01a8fe51f42140411782df0f061964064809502d50246211809112fd08be0e8813d9fca0f7c28082df0f0617dc7a8825281db3f9451880950cb100d60d5843b017e00d409e8c9101da0b5468b40ed81e206aa01ac1ab087602fc09e81ab045e17b41ee83c509ee3abc0768015060a1f1c0e8803506ea0f9c20a842d013608a4549403587ce0f1426a8e2906ea2fc42de898f006908be21d80bf07ba0f1400a83050f8e13540788d3303f23c4466b41ab82a206ac1e0813d162e2c4c62081491a3e37d4184835306061cec3b9829b1446334c117830706fa16a40e9847d07f319bc2cb83258c321842117cdf51c8a18c41f383f907da0f0c1e383c907ae0f6c26a84f706420dfc06a8b31037e08bc28b84af146d06ae0a8813d07820c9468b81ab0246347a192c151027a0f0464883018362310211acfa3062106c602d803082a303d47f2850102d2) (ReplayFast.packedGroup 6 0x3fc15181a5194e1f04117899a88173bc40138e0118aa00c402d8ca70d52100e0cc8401080509ee018827b0773106c68f43939956016c62c438d9942016c627427b87723bc420d8d5304f617b457b83e7072632aa13dc37518b2016c655852f0042066423e89a5183a2c0438c82d104f60a6c1c6854d033d100e2bc88ce8773009c700841b18b2016c655824d033210fc2ac439b833a05a21cbc3c3078e13e45b240ffa07a234407f4091812213f40cc81690fad024627e80910fad0e3601081991cf6290a1b4c0231d7d0ca6211836906510e1e2528b92865311b457b8041088e0d1218ec5bf0d1624845124317a08e32b218ac0d70bde0c6a020c0f5091e06640b4818b06d615a47b58040859f16146b28309059e3b2a172c47708f21b1c1798bb283ef0b4c0fb42a1a09a2ba214ec465202903fe1fd80fe851b33bc690806918b50a0e6768d1f00d2316213ac0c3000e077212cc72b1fc601a20fcc05d061d07de26f806883ab135403441bd878a380c27441bb86aa316a06dc3e707f617b406d4197995a300409ac3fb048a00fa037c3a100dd040e1d08f32814f00ac0cb40838052040c04183b1014e00c4032805f026a07dc1c690290016005461f413583f20e345f0410383aa020e0818083062e00ac09a808314e2234c647410381060ec40538c090056163c2188be0810700a40818451032e020c081805105fe0c3417e80ef1c8a1bfc3be87d319f6136c59a845f040206ec146827d0b0218ec329813d0afa17920cbc13514e201441d8858f1d9a00cc018805f11a6097460f408388e6020c1d884b900ca017c019825d1869020e04181358502163c1dc40838b1e040c02883b1014e080404182831a1e3b6477282d10eb21e543da829b1d323a344d090c1073a194c10e815f0e3a0ccc23e8a610f41020e2c788d30f8e020a081c029062a01441d880a705fe03bc18486d31be2381c0cb8281071a3f4c0a38279037a07d414d829d0542096417289a11516302c74f8777166a02ac74186ad08c6118409a846b0205065e02883b1014e065c0318274832f0bfc7228bd917c6163c0cb43158762029c1848e070062018c0328033088609d65ec88d31789086626d88dd05fe130c1f38e450afa09d41cd408385fe3aec6464051809a014418a8d6b076208640548d6d05fe379c1a083e70d1a00cc0228082862b01341d880a700a22fec0b3821885570b5c79b4219809a01446a780510b1e01341d880a720de41c438c8ebb194e086412681330ed20a6c133906304f5014618a82ab009a0ec4053805120e21bfc7cf8bdc862b0ec4053804d09720c7418a8c04863b018c1d880a7009a234c5e781e119150c560f08cf485bb017c05b84870d150b061408cf4857f06643d1421b9e1200ca0f0cf171fd902e623280b8809f013c0538ef1005d06466a680fb810a33ca053c2bf014e0afc07d8011009e007c77583a90dde0f242c4804d032207840ba8c9c83c31624008845c81f7013c15f80fb0022086a07dc5890752078437783c9014e403c80e80fa857f013c7788032845f11f4297421b803e3baa0cbc8dd13aa3c820adc62b044d04360428c3482130b7c3c186591c2a2694331849081f7053464940e98f0a1f3205cc2850001013e00883a91e1203a4026804f0172029c6e380c3086a064422f83c11aca375414c8d668173004400f804d01f63c240278011075203a405c837108be042478480e9009e02e41e0801107520dc422f82bf0b02065c00f830d0f5e06fc38c847d09aa0e544ec85530ca20b4416e821b04f2359413e8a011075042618681bf1cd6137c664903d1b4502e61d4801f0afa2eac1cb847d0a9a102a027c0111e1203a402680b9014e371c06181911d22013c6a640b98022007c02680b901f712540c840b99e1203a4086804f1a9a162480783a90dde0424293845f003e1ebc23e8395084e0f92027c0110752007c17f830d0da6391438c80b9009e0dc205cc0c30b0a08c46bf80fb0171013e22f804f19e503a678480e9009a3a446be81911b360a8c00883c101263582074cf09009a007c06185890b0a35846cc828304620e1c63940a78b120ea408486ef0a4e004400f900f07ca100c5b580e9014d043600883a9009a057c38e854d120a104a079c71913f1039e1fb88e281073aec653404d81ee128c02680250106101c30a80e715b5020e04180f3021a00ba041c3290946013447e80830876057a086c0f7009a00940ad832901ee128c84480f3045e147c295810d01e6013401280f709ca304c6b280fd1b3d0436151810d043503ce29681d1065214c4041c04d004a03dc27284a30332108c47e8a4305820ac419a831d062a034c2ac8083080603ca298c04d004a03dc0ad83b10a1114b6026802501ee056c19483b1009a009407b84e50946147c297802d0a5708bc295830901de381c6f880ab0a5914be47e8a4305822504158452d9aaa2614605452b894603dc844813c8a3f234c026422f809a03dc25185c1045e1162284cf09005911c60fd8bbc88d33be41adc0c3201d0d660fd80788273019409c431788a233e215dc01320310436169810c856704f40a342878452090c1ac8a4b0b4104f623882810a110136159804c80d7088c1128317057627da026c04d00d504366d0833f1a1901ae159806a81b711a4648406b80d6043406d8b4b198e)) (q (ReplayFast.packedGroup 6 0xfec1e183c7195a32a41e484d50291006600c806f007e02a402b8e77025a124c0ce412d97f204d46a6405793de009c2c682af2182076c02b821d0cb20b7c700833b103902a601f85c9025a35840548d4e825b24ec03d83f1095e00cc06dc2df059901ee5fc81831a9900fe01f807b01b6358465380631cee2fec0cd8e7717f61f7c0138243062d036e73b80db002a002c013819d025a065c2498134832f35345c28ca0825b065c6aa412989b60e8c53381be81b739dc03d83750822036c853850b025204b410b819f131a11c462741299cee015a06dce7701b604a20cfc07b03ca067c5e48bf900b623720cfc07b033e04d609a8ca483cb35340cfc4db03fd04a60ce8129184604d4627419d97ea2f241ef8bf8825306c413d40db9cee0abc3ef802704b211f41c48129033a0d3c479403f927617a457b803f16a62d3c6b08bfb18aa0fc402f83fd0d1641ac5128511079a14d41cf8488807f00fc06d8033095e359c092cc5303ee339a06dc37501b6062c2b48f6b0af209fa06dc4d51cca11f41a285670abe140a01fc02107ce0fc46b38c5319ce07dc01989e504fe067c76385690a06062a00cc06f00320b24006803f0592003473b80db00ae2fd468a8ca100c21caa02bc58d055e1f7c0ed80272182095402b403f8b92345457b8391189d006603780191cee2fec01f8ca707f604940cdc1351a9d04963ef80270486380403f8c54807f39dc5fd85c915ee353c02383e7080224c42bc8559048600fa023c02115ee39dc0a182ca803301bc023812504a639dc0f28019045e01ac114819b09aa0a940dec1bd1c01094e198833d04a626da0cdc3c507920f740cd832b025908be73b81e500320dd413b84d502c626941528015045d0a960cd812d02920d8c077865507920b443e9881d143d09de73b81e506ea0f141e38dbb07920f6c1ee84f5082a154c0cd86bd025a09dc0a480ef0caa10f41a987850b9e0a6c1924277871a00c2096cc01195a316c0968d54833732a46a88c5717fa04b6122807f80b60c5200cce7706ea16142db8583060a01fc0358e9700321354732847d025a151c7938506825b16142db8583060a3a5c1e1909b06be157c2a5812c803316142db8583078a0f1c6dd835f003210542af8555025b36f409f85df0c02049a03fc5850b6e160c182837504ee135427c8e6508fa058c0968e77077e1054131856f000a01fa0b1c19b02c61102096c3c3072e0f5c1af812c84ef0f141e38dbb073610520f2c3fb1792060c650414986c607941954125808e0492096c5850b6e1884152412592762bdc010814905960f9c2008931081215e42ac827708fa2424096807f024a0a6c1548567069e00e428383c506be17841a982b284ef090c0a4802115ee24ec60e892d1cca1c6422f84d5078a3a5c1af8b6500721264096812505360d3c13b89c70bc204f2165c3c71e7a426c2af854b00fd052657b893b033226940a183e7080210242bc85590c560aa4521847d0932121473241438786389413f4047808e042e2e489ef0b1a0abc3ef802700ae24f409f855f14520d1a023c04713de0ad415780271c02042c23e8389025206741a78a290c21042e1fd837d144a1ce402d8e3318ae2ca461940478b9227bc15a8ca9055e1f7c013824b1906119402383e7135624b423e8b5b0c21011e02383c680f70fc43bc406f829201ec037810b0066050c6b58d4f1ac201940fe41438702120c0a18f5b194a14346a6414395ee39d46a682cb18a5042e03d82df021635ac6a78d61059a0a8c1f88323194e223c26a80630ede1c22085c2df021635941668323028632aa085c2df059a0c8c26a810b1c520fc428942cd95ee1342037c14900f60b34019806f1ac20fc46b0806513de1cac5fd406f80f60b3401989ef061601bc24183819fb23592037ce7517f2314c02e806e859b01ec16f878313de0bac12182cd1ac22fec653802707e2018c18bce01062a3152166c9ef059a0c2e0138e00859b09642418d6518b22ffc65583f105b909660d284270a2e32920d2c30b144a0fc4652407b801a01ec6a9841b1a9d01ee0d2802713de38041668bfb18aa33a402e817306221afc12c8ca707f6035c03d831484b3017412682eb04460b4411483d904b10b3620d872118b1069601381a4859303b40a841a59c0205441dc8d1a829306940a48e9307020b240138021059a0c5c0328d6485930b241c0431782160c5a1c0cd6d1ad63b9c6b042c99d2605040058015059235cc16982828593120c1648e75047701746294149834a10ec0a441bd87ba17b411d81bc8293102c010838102920d0c6554149829200c40308ca08877009c205ce01012a0e4e1c98d7319da07dc62c439389063074001805d18b6137c169904e870335b46b5840b1a9d0b3621d8d7307023592117c423153d06960d28033059a08bc6b68d6b1a9e358407f83f1194e2bdc2978c5508fa017c512422f872635cc6b283f109b62e9c732822f19550e4e1c98af7087700c418b80631ace03fc6a6439386ea00c421d852f0886062c2ae83928887151428183938ace12b2166c3931ac2009c70082cc87270dd40138e01001600c402083930877120c2138317862e3292213c9e30827016c629427b994a32b40d68c2280831c3412680410d5206642ac8b5f15a5069613d81a51a35102e07f8ca6834b35ac6b6840b1a9e) (q (ReplayFast.packedGroup 6 0xf141c183b48117094c01480f5070a002c0ce83e7080a03541e28b6502d22cb41af857306ce0d9424b818d170216040458129033e02dc62c408b8116177206ac19d080a03d4014838f09de058c1df80d5074e125c1cc89090afa0daa0cfc3c502d2286c0c6816d016e0b4424e8c4e833b00a41cb83a7205d066e014838518b63aac15b870882bf052c0af8bf9194a00ac07a8e0118a6016c06b819d06823594338819a833b0f9c11f80b7031a06742a38502833b0aac0b7419b8636272438e839d034206aa0afc58f005615b4202838f032e0f1427780d5074e125c0af41978a42125c5b2414b8056163c6568d6718020e142b2856d18b6090c1f3807e8287011c012814b028635820a5c14b008e065c022819b1a9a05046b2867105463e640cc852f033a11f425484d50a06149452f86ea833b28bc29782d108fa3c620cdc025080e037c1cb84d5074e107c1ca4197804a359c0a1c407070a050a0a5c8d3008f00b46ab802d17ee011c651813b09f2062c0a58c50831700547ba85ec829700b40d88ca282770f141e383c907ba0f9c628805b05f238bc18a4047805a05246a5814b09de03d40238af700420664166840105e6269416885790ab2090c3158e1f02762c420a5c3c507b60f740c54149849a008c22682eb060a100c0e1412f87522b9c1c7837a82170ec410d407b847600ca01fc0a3097100b600c803f025e006401f810b05b605f4016807b1eee329203dc17d0b9203dc73b807a82170064085812f85b605f4016806507e21364215410b80320b6c0be802d0b8235940858ca51f2601840d28709061e11f407b903d0da22e4484484591a9a13cc6b1845f19ce009c135812f1ee5042e00c82db02fa00b46b280f71cee2bdc6298ce700ba05cc0fe8d4d05d604b41688091831a054a025c0f90122042a01fc03f009600640a483b1005a01941f884d90639052600c814901f20fc41c38ef109aa1a2c03184931791052600c83750762042a025c04b007d04b60e288cf085a15e2025c3b10032012c284812d0972018c6558123194104b607c84b90616028a094ccab1952320c1488ca081ff018c4f189210d15028e031851680970ec400c80a3005a012c03283f10d1613846b981fd1aa9012e1d8802d00ca0fc4011824d0e1a0bac4db82e106660cd44a48319043a233c008804b1245028e1f880a3122e14ba051c01901f20ec41ba804186d2116c020403f803203fc01f8d6702523294096802d1f26028c38b839d0156052c48e412d994a03e416a8f331a9a0e844f78bf88253006409480f70ad60e1c73b82e31df904a600c80bd0b9201ea085c0bd01f20ca42b5403f81fe04a400c807301ee0e1c0b28e77032e042c26a803f04a60a92094c0ff02520062039c0f909fa01ca094c0f70ad60e1c6e6809d06ca2c1207fc019029204b46b38d65194a03fc6a680f7004e38040948ca4825b0dd400c8161025a065e07b8e7707ba17b470083c5004e13a41298e0282c313f44dc87d71b76105455382c4829300640b081491ace35940cb802d05a6383c38b80f715ee08ec115419783a2006405e807a829305240b281231ae6347c676834b1add059607b858508ea2d1c844825709d613c417d4161803205846b38d4d19ce059401682d305e2358c07b8af7168e075462941658032008c1ba80f906d23804020416181ca052468a80f715ee1c84627414981f20242072c02305d609342268223136e096c1708333066a252418c821d048203944674135868600ca096c0cf006104a62098030819f115c4998c4081530b44136406f834624c484d83c680931d0c8258a3e80330064024806f1ac213647e3406f815201ba066c299207d02a60548fd90186339c0668ab905323532066c0071aca120c5818d630b720b3a054c0f5006501be0378fc71ac23a4c7eb406f815201bc06180071d2603343b680cf0196358a067c2d30b6e107472740cd8186001c6b380cb80ca130a054c0c3000e406c7cc809587e204a2037c0f50066429c03782d3209e0e02037cd730976359a024c01901860124037800d15723a3c18282ff189e0d5481f406f812a030c003826307ba032c0618007012a098c1ee83c9009201bc06185b70fb2393c1bf832105fa08a44e4806b044608940a0824305a2406c05485aa812b344404a80cb98aa0bfc1aa8fc6812b0124688809500df01bc18682ff0dce06ec169876d09be33ac54a8c56812b344406185b711f2393c17e89c9012a0f241bf83210452088c112824305a216b42d583e7078e059405484d5051902a6319841c812b001c1e18409095501be7bf901b02563f52024c0c3000e012404a805704c60f740378c550362329a037c049012a030c003805704c60f74037827507c5015e6888056812b003406180071a9e07746a9405780120934111843f136e032c1208abf022a2b3a024c0c3000e01246b58fc700ae098c1ee809480af344462a805700ba07f46a7406f8186001c0ee90268093030c003804904c60f7403780f507260c02037cc2301ea10ca024c0c3000e0dd4688805701ea3a5c02484011262102484e83c506be2d942c888f90b861b1c21a83ad0eae15e42f080390ab10126688805701ea3a5c00483c71e7a426c26a854b09f62b24066824f0562049c02482e90869015e004824d05d610fc06580cf02c20c64495403f87ce) (ReplayFast.packedGroup 6 0x346ab804719463aec12287090849011e00f804d005a00f401f8d4b001a355c5fb8ce505b6345c032830f063607f43688dad1aba376c14d80f7004215ac26584751b9500fe016801f009a339401e817d1aae00fc5388ca2807f01340be8d5705b6345c03282eb05a2114c0968c51031a05cc0a9401f807a00fc023804f003e00441d4806f071e0e1400580530692031c21a4047805a356401f803d008e355c0248ca300962e7468b404b8a0a1e0a024c0111b8e012414c8d4a809300446e380c31ab20bac16f84a71a2d011e01f8011005a00f40068d4b003a002c061805704c60f741868151019e000a01fc03f0092011c01e804b00d601441d88b9d174e00cc26a80cd064501ae0288c83194201ac655858b1d1e1f1c654906f01de3914074406b82ce2f22025c03f0092014401e80470b1e1f1c02583f700c6163c3e383b108962e74001831b09aa00cc3a386c505be1e0c3e58243079202ec0c6816f02d6001c061826f06e60e9c858404b8b1e320c2918ca88093011c01f803d0092012c0358bf91a9a07ec21c406b80620034030838d1a2a2b2c076404b8a26003465040498b1e1f1c02488f101a10126186804b066e163c3e3804b0a520124056404b8056163c6528565025215b2024cfa11fca10140cb4047807a00fc02383b10436234c16f8141019a0b32023c8d3004a0eac6a682991c02036c03d8030807f00f401f802d17ee328c024878304860b7c0a080471aae018c1fb8ba70636135436280bb031a41740b740478a0204ea01fc02d1ab233945a48b45007a00fc6a5800d1aae011c68b84af1cea01947e183eb07ea07f4230846319b9011e16f814120ba0b3201fc1d1049a11343c182710e1a356401f8d5709ba0194023824d044608a45cb8c50807f0bac168824d0f06339405f8c5100ba05cc048812c807b00fc025803d005a0134651802d009a012201ec03f098a00f2025c02d007e01340258ca3008229c46ab4069802223aa025c03f017a00f6016803f009a2fdc01e8d4b0096328c0348d1703f60302034c04d005a328c07c80411aae018c5d3814f09aa0a8c1c38d5c809700b401f804d007a352c6af804b1a2e01a47848d5680d300b401f804d1abe00f46a58ce5009600b40268d5f1a2e0b4c17881651ab5012e026802d00d2355c025805f08a63142025c0f9005a0134035804b1ab901ae00187c1009a0a8c1ab899b02ee372a034c04d00e6048c6ae40498686345a020c04d02c100f601f804d005a2fdc0208ca31abe00f468b82d300c20c3c6f880ab1b9611d42dd85850c7a1354270813b1aad00f601f804d005a2fdc0208ca31abe03e40248d5708222e9c1fb8ebb09aa1c5c5a3803d1b9609e4168863705ba05b44eb8c51030205fc3344049809a13f409d404180460934016803f009a357c0208d1705a603946ab806509c2278418783e70dc639b40694041809a03e40a48040807f0124034804f007e022c051825300d6013c00f838f070a3a5c70a8349089e3d82051c75b07fe163c1d484ed13dd022e027806f9fbe15f4097406980d2012401f806f0066022c065803301463c2465240a3973a028c67340cb995a2e746b3406f80d200fc0378ca70686346a051c06105a6137c19b90ad061e1d6438b86e301462ba2037c03f009201a403780cb01ce01ac06a81011906338c49280c08203039c0fb8c4f184611c406040e785a6137c01585650eb60e1412183e70f4e039c5eb8c8300fe30ca073ca2b05a6137c0fb8283056a315a065c03f009201a45f28c91015a01ac68a8229048a032c1e183e700fe310406acacb0379032e1e483dd05f23102056c02b0aca1d6c1c2824307ce01fc620406f995a30041d8814b03363552034c049007e01a4037808b80a23582037c03f009201a401990a701160094065806f002a3804056821705a62fe46a681fb172a0c7c0ca8d6481970124045803f00d200cc7848124815b019410c40a381960552045c049007e33bc6b68d2100d2359c85388e71ae216140568015094d01be2c7822080d300941c783850af201bc5b84049807e00b46728d5f1ab2345c04580a3194601845158d5b09be0b4c2c280691aae039c1de83f700923572034ca2b1ab6161400884df05a6098c1ee80688197040405540a39a2e33946ac8a2b1ab6137c00885850146032c6ab40a39276356426f82d319ca3444034c06918a1022e0168ce51abe356401f8d171456356c5fb85850116328c5ce81f71aae314472185ed027600540c3408b805a33946af8d59007e345c5158d5b0b0a07dc6288015094e02fc6ab4047802a130a01fcef1007d01161ee85ed078a241427784f906f2105201fc0470116097401f80a3015a011406a8c4f08e2045c62c40d5835a0142051c0ad00a2136c46980a3036d02b62ad8c5a8117011c0168ce51ab200b46af84db174e328c0458d4b01aa02b462840d589b62d245a2805f03fe0c6c188822b061e1d541f583f51b5a1d0438b8e3307760fbc51a83d108c23372045c4db174e328c0a0802301164174700408b89b62e9c65181990259011e0a1804701aa35845fd808b02bf15943ad812984860f9c18340d58286011c0af80d517f23534652812904ba314a094c24500b60d4418a82a307ce0d046b240d5816e022c5fa8bc9177a016c0fe8bff068200a406a8f82816f0e1400a83dd0bda)))) (q (q (ReplayFast.packedGroup 6 0xbc204fc087013e156c2c4801718f60bfc2538ebb1f663734616409f8ab6021c2c48017013e129c068409f802e0c3417f80031d76027a068c465166a0a1447380ef067e0bc426b86d10f0a0a7c08385d505de1ba40bd409f81d204a2043c1d9010e027c055c0ab18e902ee1c8802e8157005c17f82b706aa02f4662409f810e027c16d802f07220b6c0178285067e0c341a1812305361b5461480e318ed027e04380bb005e0a14026833f061a0a8c38c809f015601744d88d908177021c142801701f2002c018833f01de0a8c3c2809f00b602ec2118cc88177005c2c480d103ad027e08483e918ed021e0ec809f010e156c00b8589009a31b4625806501c1027e04380bb020a170400b8589050a01340a380ef05360a8c3688df104f20b4409780e7013e385c22f837106e610bc1f28bb51d91027e026809f18dd041604381048177021c00b8285009a041407782ff1be203dc6e680bb056e31140558c70820b0a140a380ef05360a8c368894b019a038c09c40798472004c382810504e6220c03c410581de37c41764087802e013407c800b020a021c097c03100c6017c0108c26820b162415d89ff00e60a4a043c0f9002e002c0438017129600dc02f80211859021e018805f050a005c2c48141061a0bfc19f86d50e321cec6f3829f04f20fc40f78e8109660e741b7837107921a6c043845f076e10640ab8107020a14d4173851503520cba096c0f700423be2065c013019504a602f8065189104963a98743018d045e2118cc682270a5c34d83728217285c50d83728213042463c40d581aa07e2084c6551e6a03ba080c3fb139903fe55a86c681db137c20e40e9884630aa073ccd7013e34d206fc27d091900f66f1803d0846068c84e80de81cb017c070c3f101c20ff2071c021013d03861e4895681b703dc47540d9985e010c61540d7802e23aa06ac6d11c2d034e031805f185d034611485d8819f0c3400180cd806a138c0174079861a071c03c40cb847a072a064c9a702b5031e7698f2306b9031618d8dad074902ee6138c950176330201cc039044502f6211802e81770f4c0f440b580be3862057c01709fd00f6004803c811734440454083836a020a02ac055003d02b60248d4e814f0ec402740a5836a007a024c049003d027e07b84ca80fb15f40d9407385ae25ba037c5bb0b0a11d4062858309d6095c36e80d9099a027c47a404b8b1e16346ca401f8096007c0164053850a2a92022c0f10afe030c03e403781e215fc03e401f806e007c05380ba803f00dc00f8ef10215007e00f8053006e012c0228981185208b428e82f6808b004400e8375008a01ba00fc053006e01cc00f80c880e7014c0258073006600d44a54073806e012c008801d00df2bec13183c9010a126c60f4053806e012c037807300a600741188141014a02147e74053803a08c40a08011014a37d4061873b1c8a0854029858d094102960088375008901ce01b806f026a007e008801f07ba030c131406f80de3bc401b406f8096252c0428f6c806f029403980bb006e03e4844847d03de012a01bc04b017601cc01b80a500de124c5e78bd309b612f415a8bd080df03d403740a580e602b405d8037014a2f3402585bb01f20612056c03700e6012c0428c8b19120ad405a407d87e603fa01bc073006e02ec03e804a814b16ec28c407d81f2422423e8696806f29c40258073017601f401b803100b602b46394037814a00dc01840a587f61a5c181847d0906288c60987df055e16342db85ae80fb01cc025803100b601f401bc2ff0e761aec01b407d86ea01f40578bc280fb0bfc0428417056a2f8201bc201074200dc0528e8080e7032c03980c7017602f408f80f90062017c013807c817b331405e8c88819729c408f8073018e02ec07c803100b60c2c63a40738176031c065811f00e612e402f802701ea01f2039c02701ea01ca065c11f0176032c056c0150159032e02580c71f7200ec63a40c7817e047c02583751f7202bc0428c3c818310343238294817f244403a40bd861a084c37f82d101c63af205dc04b06ea021401880bb19023db4057803281770dd4030806500ba32240578c1e816b106c647407f87420804193407d9c0230b2025c04b0035015e26a83131bfa0c6c36280d700fe02d41d9818d00fa05c40b5404b80ae012c0428c86814f03e44f7404b94e2015c02580a700ae02be00a83dd0bda022c70080af078a1f5c207809d085a2c92057c3dd0bda0f142a3818a814f06c402b80a7010a41ca053c22b1f1230da02bc05702be00ac2c780a7099d015e0af802b0b1e029c0d880571c0200c4030805280af029c015858f00ad02b60138eea81470bd45064091802a23aa045c0c3031101ee02d8061188901ce6448cc519862f34232820101c226b434780ae80df1f1c15a85b90f0604240f58e0080d70f4c0a6406985b6325202bc4311871014e2188b068097021467e40498046006c126822704460b441148048803300646ac4049861206e4147403f810a006a01ec40700de0e1427d401f803a08c200dc01f009a00b40248ca3007e00f40258d4b001a355c00d80f7046231441e9832c8097007c026802d0092328c01f803d02fa355c02581131ab9012e2e080f7009a01a46ad8dcb08f62e9a024c01f098a00fa023c0f7070d00fe016801f009a2fdc01e803f1a96) (ReplayFast.packedGroup 6 0x331c072801f0002015416d80ce800305f464480e5198a0a1401a802f1dae117c0004035803e00c408e803481cb03dc01880810d32143a071d00f00910386128811a812f004c11c86b3141a3c1404b40dd8ade15845b2853e81a71404065c0f506450156009858714221e34065400f84163ab4273800f039a015415e824d212d0346169805d098103160218d548183240405b409b9202005c2ba853f07ae002c05a85790182026c4d3869c8137005c2c48ab90aee0ccc1048a1103ce27745b482bd058e049c5bb88f70135030648080c5049a233c104811503d902d610580b509ce277412682bd041902f61168c62801b00a400640b78d3a0b644cc40b59d5a139c8078054814b087c0f182610f51026e2ae84f71bdd024e7788c9280eb006c021c043008e1724052406f8b16043a023c043008e162c0da810f0169011e04d80fb0126011c02181b50b7a0c34042807f17b200447788e7719aa030c04588f9186a20bc03a8f85045a04f4642832105ca38b2023c0930136010c03782ff01de391402380b700fe3bc460140b79afa3604017903106ee0b4c2378ae8808f011c03a80b7036a01d4140830d0dfe16dc2c28583060a043459e8ef1124902de0da813c808f06d403a813d050203bc2db8585017a33540238cfa80df03ec0da806f0169026e021809b016e2d8c5b385bd076217a40da80c11aee0c2417f87971bce391406880330cb20b7c143878281a325641b0835d0f0e0f3c1e584be818306d406040b7816e0bfc6f383f1076206d405e824900661e0c12183068137026c02140c181ee129484480b4813703042f482ff1bce391404d8b6716c635ec26d8f21166a0ef42588caf01a2259c46e83cf07960fd466e409b85fe379c1d881b507e20924090803301ea026c6338af71d7632e204dc3f105fa36e426d8b350746117c1e48e81073a0db400a810c8087010c0da80490136020c07d40d180be0194069409b836a012404d8043036a0124068809281a7317482d8af681a303440f880fa81a3030407d40c982423092060c0bd016f03dc0da855b021a024405ac13d00e9010e0da8049016a013405e80b7036a0c3404280750dfe30d409e8b3d0b0a010c49240b5836a012404d80b5010a106c67840bd858201d205ac075036a0a0409e816519e9026e0428cf88127021467840898112324c02d8c428113017479d4081878200a400d407987ba249c7218acb071e11e474e86c71716030202cc01300b20a2c13e858707ba249c721808908be0ebc4829023086e2de404d828909aa056411e817102ba041c36786a5055a14e46dc874f08fa29140d38cbc808f0b4c0764029815e00a2021c38f15ce0ea407f402980f200a40218017016a048c0238111002e02f401480470b0e02042dc819318ee0bfc1aa82b7022e00ba040c0bd009a00a40648c771b360bfc06882b7198d00a603c80bd009e00c4031806500be0374014809302620d64151824301a604e44f28081057e10b413481e281bb2edc5dd80d9802e108a064c0bd012704dc02340598b6e161c0e7809300b102f603c80428127188c48a4043817a010c6348093036232ea05ec0bd0086156c0648a71184d03262ad8017008e161c2538423188902f602380170086156c06d8c6a810f021c01c4093802e108c05d408784662afc0e540438126021c02180c9017a0b540c18031179a3bc406640bd802e06bc02e80bc81a3005c6d181f70179032600b80c9198600c402e885481930adc12281008087005c023858718e6010c63b85b703060b5417f8e4f178230a4722820f01a2108c017803918f2137c16982a0807300e4062c2370191024e2ad8092807300e40e74093810e024c06240d587e2092439f87431b7238cc7408a4d06b9024e00b80470b0e0bf40498db90efa272414d8a7707e211f418385a903a60fe2068c2111c75031600b80470b0e031402184a701e2313421180d8818b011c2c3845d18f9021e00b80db008f02bc0438047016300a42344087802e02c40238087016b30e417f8031056e27cc6448b071bc502c60438047002e162405880290016129c2ad8fb08163011c02680870161011e03c80af0b12011c06a8087016a33f40438c3700be021c00784c71de2335a05ac04701aa02d4043800f1bea0b546448423005e27cc85640b5801e021c25380f1093e3ec4062404781aa021c0688c37010e33f40438cff001e02d426a804708ba340a068c0d501a2021c16a8fd11de63222068c0d5001e034206ac589010e035404380dd03062f6a06ec08701ba005c07240dd89262ee206accfd0ab630da068c08705fe03c412f8c1f1f7a3732062cdcd183d02c6683855b1875021e04380af8a7e09942ba40ab80ba0372043c079010d027e11c85890f5202bc4ff896f0525021e04f80ab01a2027c071808701c2005c2c480c500ba119414280ef061a239c58182f102ae1e140798535096a02c42ea40c588ca0a1406a830f084203141a686d11c661e147b98b290baa12dc29a80b181621d8424540e1802e038401840e3850a034404f8589010e31cc634846502123a248058c7681a3021c04f80d1050a038c23280d50256119414280ef11ce2c0c19f82f10da21e14240829f020e175417787250161038e00b894b01c3017402d802f0846330a068c28518e61194021810918ee16f407788e71f36)) (q (ReplayFast.packedGroup 6 0x2407a802f003600e46218081001200fc1e9800701ea013c07b80c309862e5c0ba903104520004505808680730024017808100c100d61148574805f009c057801a804f02040214009806a00e407b8009005e03d402b8d97004e0b4c19c830d208a0c7c14d8337009604cc65e40578072002401780490186001c02b802709be0c0c25386e119fa0b4c54a807680af00240618007094e0c346c8833700ae419a004c00701ee012406180091572403c05080c101360ccc1048a11054e044c34081e703da02946f4402f807203d40618035200e41540178d33017204ac69a8ab920bd00be07a8049000e00d401c90070186284480780c1188a417c0d68027005d00d61618048804f012400380f5004e015c34e82eb142200d202bc0f7009203742ba82370126015c29f8901149e15dc07a80c3000e0b8418c833312820384093808d00f500e601c80af009100e601c809500ba3c2407b8049000e030c6ce8093182a0e840ee8327031e368a02ec049012603dc04c80950092027460883a1064e00c40fa805d023a31ca04ec007012a137c1ba80c3037e117c1b98435085e0ebc2b380c301c60f9204ccf09012b012407a802f012603d407b80490072026400380c3092602545f640998126124c5f94039809202d4024800901ea00e404e8049013200e404f80c3014e0e4415c40a784ea03dc0248009007203d4053809d813a00ba053c03100ba0124061800901c6026c63940a18186001c0e781cd04ce082405b403981ee012401c80f507e2124c5f6806506b643745e1403981423d6c0f984930186001c024890101ea40845e380b9007228445f740a18132001c06180d501ea124c5f8409f8092002404ec93f013502660618ab88127030c049800e80af012418280c3000e0f74721817900ae408c214815d16f1024e105844880c3132401f402780c216248078027013501862c480a1002e037429f85770a42018403d855f0aea08dc807800f1202024c508869d027e023c18c8941024d024e06e853f0aee14842c4900f001e028400b806100f6157c1d78f5880f7427405940618a7e15dc29080dd002e1624807800f00c20f9c1e3809d06e20e740188f3300f501862c4900f0062018402d807b13762eea048c0471a950226253803e810700940ec811f1a9501fe06f81c880fb13546fd406f8102013406d8017009200b2033c1d90722318202bc3e1013210dc377404f80ca407a012c0671af201346c180431aa2013c01f80a7180e009400083f700ad019e0128001009e00ec01f4057809e00fc012800100c61a2c25788dd1a52362416f87830d66090c02b8c62804b0094631804f00b3156c01f402580b200946bc804f007e019c6948065025a0e2c6c140678026108a012c04d1b06010c6a8804f007e33dc012857d201e318c03382d100de0364694406f89ba2a5437086e30249019e0218d510afa403c631804f007e3cc41124025804a01346c180431aa233dc027803f00ce34a472984dd0d861b9c2348c63152a0b44112822907a62222033c04301b23542027c0671aa214fc49f804f040501a6233822480cf021467b4059808e3542027c229017a15d46a8403f832200fc0278c5e807f027c2c2803e809f02ec018805b0002010c06c8d4c808306c4000403fa01e0642016c043003f00b46a54001807e32c40008cb3008232e400f81ad1849007e027801b0222007a027c0851909010601f8041003e013c5e58001196632142c28cb105fe07846f38e450036031c649900f0cb23cc46124041995e0c0c3a0803f1962000465990bd092609240648bcb1302324a00fc03f003e321404180011966119401f8cb1008201a201fc059190a005c01f405980b2007c0008cb300ce32e45ab8775053a321202cc07d196e01bc0008cb300ce32e42c280ef1c66321417f80590d6a324c574835508be249c6124059995e01f465b8585000232cc03382fd1b722f2c73383ed148a120423f83a116ae1e5c3b985c5159a2b4403f832700361654102811900b2187c61287c907aa1ac203ec0890b0a0004659809108be01f40ee8cae80fb16141b983db06e217a40338b4d0ae601f42028976812300046598067197203bc7198ae91d96324c3bd8cae81130004659806719722d5c3ba801f190a119430d88e480cf01d4033893f1849019e03380d300e5020e6428001196603bc7198cb11e0e024a039c089006101a65e58caf092632c2020c0a71796171403480410b16007c0008cb3166a03f465c801b0b7a0512020c0011966020c00d81bf09ba1e2c649401f803e01cc020855b185901ce00a80290b1232d422482bb13fe082c7854041998a00d6057801f817e006a000c01f01ee010400d800101ae32d2000c0011972324c16980348083000465c801f19260c3438c851b1909007e020801e806b0bc4642401f803e324c0488035196a01cc067811f0035033e2c489ff05260aea048ccb100d340740184035803e324c07c8cb1009a32bc5a380912112135480e847d14e5007e7848cb080030004026817d19763c24034400181ca007c2c480e51572039400f800102fa0fc400b858905fe07bc39d8de708fa3a0475b839d06de0f24762900f019900060be8cc7006a05f40728055019e000202ac055003d033e07288c7129100d60be80e5003e00d402ac1f50416134c5e6403582fa) (q (ReplayFast.packedGroup 5 0x112400c80cc800b000419d8003120200343868ead012e0332001c0011202000c7bc8007000a00740048a0d02fe003c10390b480230b44246400f84962c22004c0070002007401580031ef20034004800f00b62f040818c68801f32ec02a81e280130074015805f00c62edc2498c26800f000400180070afa091c112820905a201fa003c0010006001c19d86ab053601a2003c001048e000e0008003049a008c0e080108007000411c800f120216cc11b8229001a03ac001800700b60c841e486ef05860e747998c68800f30a4190807100da232400b85890215000e02f8063176e124c1618c26800300041ba8043003e001c012400180ea00842c4900f001a00fc0148017002a00040018ba7088a135406580088007003401f806300061d1c3e583d3173a310a014c02d01623184006803f00be005c00a806b000100960178000804300b4006803f1aee00a46788585004200240428d4b201e06b462e4021812200b46bb8029001a00fc0888c5d00be0f4c0128d230cb20b7c019807d004100960068024806708a40b88234805b0134016806f005300a40418c5c805f0034538803e805b0134016802f000f005c003402f801a00fc0008017008900a60068058800f001c6e64023800e3c7a005c00700150086003816c8037008c7bc81c1046e25240474019849a0a9c84b401185d602a484b400d815e01d2004c007004200fc004804d1af600440008af7001900260048d55002e006c00c8d7a803700246aa8021007e16246c380170076000421184a71a5900260038021007e00246bd803b000224ec67d8021007e00246bd803b0002006c6338c0b04be1bf47f640098012319c02c8021818a001c0198c0b005e0f240148c67002e002c01a82f900420002019c0070052319c49d8040805f14fc0624029808624fc6aa40278d3a0122012c959007d006e0038af68023001c1f98037137600446054019802a000400481b118cd00560038de2801b156c633400999f6001c00a8de300023d040268d8704ba34b402980250b0a01e4044400781ee001c00d800d015a002401380f51a4e1c6c2ba853f011608a41e480ab18c100360048047000f03dc003801b01ea00a400c800d010a336a006c0f70036001c01380290032022c006802f2012365c0688c6a805f009c045801b010a1c847de4027800e006c07b8027005e00a400c402f804e006c00480f501ee349c03380ac804f002407a81b500660f0401f80650036002407b800708aa35da003c081001203d4013803f1596001c039402781ee006c00480f51a4e019c028400781ee030c00383ab0079006e01781d9004e006a017c0270102) (ReplayFast.packedGroup 2 0x2040188075000200344808003000e00243868ead000a009c06682390026028c5d44009800200240098449057609f400581df002242ca004c0010012000c480800d019a006c0114009800e000c000800d06660cec4ff82e105d60332003c003000200340608209000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35861 : (runProg 6 (evenMask 217) (s35861,get4 s35861 0) p35861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h52 h54 h55 h57 h69 h74 h75 h85 h89 h98 h116 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u56 := (R u55 (R u54 (R u52 Z2841 52) 54) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35861 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4071,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u52 Z1005 52),Z5705,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2007,Z6805,Z2007,Z2007⟩,Z3034⟩,⟨⟨(R Z272 u2 2),(R Z4455 u56 56),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u25 Z1315 25),Z5960,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2200,(R Z7038 u74 74),Z2200,Z2200⟩,(R Z3262 u119 119)⟩,⟨⟨Z478,Z4939,Z478,Z478⟩,⟨(R u96 Z1560 96),(R Z6208 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,(R Z7262 u74 74),Z2341,Z2341⟩,Z3498⟩,⟨⟨Z706,Z5353,Z706,Z706⟩,⟨Z1797,Z6572,Z1797,Z1797⟩,⟨(R u113 Z2512 113),Z7611,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4163,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z5775 u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2045 48),Z6886,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3081⟩,⟨⟨Z300,Z4643,Z300,Z300⟩,⟨(R u25 Z1373 25),Z6030,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2229,Z7082,Z2229,Z2229⟩,Z3324⟩,⟨⟨(R u75 Z558 75),(R Z5069 u56 56),(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1605 96),Z6300,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),Z7410,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3579⟩,⟨⟨(R u75 Z767 75),(R Z5503 u56 56),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u52 Z1828 52),Z6624,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u56 56),Z7816,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u56 56),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u56 56)⟩,Z3818⟩⟩,⟨⟨⟨Z180,Z4283,Z180,Z180⟩,⟨(R Z1147 u118 118),(R Z5828 u56 56),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6932,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3138⟩,⟨⟨Z335,Z4754,Z335,Z335⟩,⟨(R u96 Z1445 96),(R Z6104 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),Z7144,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3378⟩,⟨⟨Z618,Z5146,Z618,Z618⟩,⟨(R u96 Z1651 96),Z6348,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z7471,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3665⟩,⟨⟨Z921,(R Z5577 u56 56),Z921,Z921⟩,⟨(R (R Z1919 u69 69) u97 97),Z6723,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u113 Z2936 113),Z3857⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4363,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1232 96),(R Z5857 u56 56),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2140,Z6964,Z2140,Z2140⟩,Z3190⟩,⟨⟨Z377,Z4859,Z377,Z377⟩,⟨(R Z1515 u89 89),Z6158,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2315,(R Z7201 u74 74),Z2315,Z2315⟩,Z3445⟩,⟨⟨Z656,Z5266,Z656,Z656⟩,⟨(R u98 Z1754 98),Z6400,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u112 Z2474 112),Z7539,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3718⟩,⟨⟨Z969,(R Z5647 u56 56),Z969,Z969⟩,⟨(R u98 Z1963 98),(R Z6762 u74 74),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2995,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,Z5727,Z1017,Z1017⟩,⟨Z2018,Z6816,Z2018,Z2018⟩,Z3044⟩,⟨⟨Z287,Z4491,Z287,Z287⟩,⟨Z1333,Z5978,Z1333,Z1333⟩,⟨(R Z2212 u11 11),(R Z7045 u74 74),(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u75 Z539 75),Z4984,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1577 32),(R Z6224 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2345,(R Z7269 u74 74),Z2345,Z2345⟩,Z3505⟩,⟨⟨Z721,(R Z5378 u56 56),Z721,Z721⟩,⟨Z1801,Z6576,Z1801,Z1801⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7631,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4179,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1095,(R Z5792 u56 56),Z1095,Z1095⟩,⟨(R u112 Z2061 112),Z6893,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3100 u116 116)⟩,⟨⟨Z309,(R Z4679 u56 56),Z309,Z309⟩,⟨(R u75 Z1396 75),Z6046,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2233 75),Z7092,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3328⟩,⟨⟨(R u75 Z562 75),Z5107,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u32 Z1629 32),Z6316,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z7420,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5526,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1848 98),Z6646,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u56 56),Z7832,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u56 56),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u56 56)⟩,Z3823⟩⟩,⟨⟨⟨Z185,Z4307,Z185,Z185⟩,⟨(R u85 Z1177 85),(R Z5833 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2113,Z6939,Z2113,Z2113⟩,(R Z3152 u117 117)⟩,⟨⟨Z346,(R Z4764 u56 56),Z346,Z346⟩,⟨(R u96 Z1452 96),Z6114,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),Z7151,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3394⟩,⟨⟨Z627,Z5184,Z627,Z627⟩,⟨(R u96 Z1655 96),Z6367,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),Z7488,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3683⟩,⟨⟨(R Z931 u81 81),Z5585,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1924,Z6734,Z1924,Z1924⟩,Z2959,Z3863⟩⟩,⟨⟨⟨Z249,Z4383,Z249,Z249⟩,⟨(R u96 Z1241 96),(R Z5863 u56 56),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2157 u34 34),Z7001,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3207⟩,⟨⟨Z386,(R Z4879 u56 56),Z386,Z386⟩,⟨(R u32 Z1523 32),Z6168,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,(R Z7208 u74 74),Z2327,Z2327⟩,Z3451⟩,⟨⟨(R Z666 u69 69),(R Z5288 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u98 Z1758 98),Z6416,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u112 Z2478 112),Z7549,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3735⟩,⟨⟨Z980,Z5651,Z980,Z980⟩,⟨Z1978,Z6784,Z1978,Z1978⟩,Z2999,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4131,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1029,Z5741,Z1029,Z1029⟩,⟨(R Z2026 u119 119),Z6856,(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3048⟩,⟨⟨Z291,Z4527,Z291,Z291⟩,⟨(R Z1355 u89 89),Z6000,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2218,Z7068,Z2218,Z2218⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u75 Z547 75),Z5003,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1581 32),(R Z6232 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R Z7290 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3555⟩,⟨⟨(R Z746 u11 11),(R Z5399 u56 56),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1811,Z6596,Z1811,Z1811⟩,⟨(R (R Z2626 u116 116) u119 119),Z7775,(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,Z3797⟩⟩,⟨⟨⟨Z159,(R Z4239 u56 56),Z159,Z159⟩,⟨(R Z1116 u21 21),(R Z5811 u56 56),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2070 112),(R Z6902 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3105⟩,⟨⟨Z316,Z4703,Z316,Z316⟩,⟨(R Z1408 u89 89),Z6070,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2243 48),Z7099,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3337⟩,⟨⟨Z580,Z5117,Z580,Z580⟩,⟨(R u96 Z1643 96),Z6320,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z7454,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5561,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1871,Z6704,Z1871,Z1871⟩,(R (R (R Z2887 u116 116) u118 118) u119 119),Z3847⟩⟩,⟨⟨⟨Z189,Z4327,Z189,Z189⟩,⟨Z1191,Z5844,Z1191,Z1191⟩,⟨Z2122,Z6950,Z2122,Z2122⟩,(R Z3157 u117 117)⟩,⟨⟨(R Z350 u69 69),(R Z4780 u56 56),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1466,Z6119,Z1466,Z1466⟩,⟨(R u112 Z2287 112),Z7170,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3417⟩,⟨⟨Z638,Z5195,Z638,Z638⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6374,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2434 112),Z7498,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3699⟩,⟨⟨Z936,Z5625,Z936,Z936⟩,⟨Z1933,Z6746,Z1933,Z1933⟩,(R (R Z2968 u50 50) u57 57),Z3869⟩⟩,⟨⟨⟨Z256,Z4411,Z256,Z256⟩,⟨(R u96 Z1247 96),(R Z5869 u56 56),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2167 98),Z7008,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u55 Z3222 55)⟩,⟨⟨Z404,Z4908,Z404,Z404⟩,⟨(R u96 Z1546 96),(R Z6180 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,(R Z7218 u74 74),Z2332,Z2332⟩,Z3465⟩,⟨⟨Z671,(R Z5308 u56 56),Z671,Z671⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6424,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u112 Z2482 112),Z7565,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3758⟩,⟨⟨(R Z986 u81 81),Z5681,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u55 Z1989 55),Z6791,(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z3018,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4147,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1039 u116 116),(R Z5747 u56 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2030,Z6867,Z2030,Z2030⟩,Z3052⟩,⟨⟨(R Z295 u69 69),Z4579,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1359 u74 74),Z6020,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u75 Z2225 75),Z7075,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3320⟩,⟨⟨(R u75 Z554 75),Z5059,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u96 Z1601 96),Z6296,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z7403,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3561⟩,⟨⟨(R u75 Z761 75),(R Z5413 u56 56),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1815 u97 97),Z6604,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u56 56),Z7800,(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u56 56),(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u56 56)⟩,Z3811⟩⟩,⟨⟨⟨Z174,Z4263,Z174,Z174⟩,⟨(R u85 Z1127 85),(R Z5824 u56 56),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2076 112),(R Z6909 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3121⟩,⟨⟨(R Z323 u3 3),Z4723,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1431 32),Z6092,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),Z7106,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3352⟩,⟨⟨(R u75 Z600 75),Z5124,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1647 96),Z6340,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z7461,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3647⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5565,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1894 u53 53),(R Z6714 u74 74),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u113 Z2924 113),Z3852⟩⟩,⟨⟨⟨Z193,Z4343,Z193,Z193⟩,⟨(R u32 Z1212 32),Z5850,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2133 u97 97),Z6957,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u54 Z3167 54)⟩,⟨⟨Z356,Z4816,Z356,Z356⟩,⟨(R u85 Z1501 85),Z6138,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2304,(R Z7194 u74 74),Z2304,Z2304⟩,Z3433⟩,⟨⟨Z648,Z5225,Z648,Z648⟩,⟨(R u98 Z1750 98),Z6392,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u48 Z2457 48),Z7532,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3706⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5635,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1954,(R Z6751 u74 74),Z1954,Z1954⟩,Z2986,Z3874⟩⟩,⟨⟨⟨Z267,Z4431,Z267,Z267⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5950,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u98 Z2179 98),Z7015,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3250⟩,⟨⟨(R u65 Z450 65),Z4915,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1556 96),(R Z6200 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,(R Z7225 u74 74),Z2336,Z2336⟩,Z3491⟩,⟨⟨Z694,(R Z5323 u56 56),Z694,Z694⟩,⟨(R (R Z1788 u3 3) u51 51),Z6448,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2487 112),Z7602,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3762⟩,⟨⟨(R u52 Z993 52),(R Z5698 u56 56),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u55 Z1994 55),Z6798,(R u55 Z1994 55),(R u55 Z1994 55)⟩,(R (R Z3025 u51 51) u57 57),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4079,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u52 Z1008 52),(R Z5713 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z2010,Z6810,Z2010,Z2010⟩,Z3035⟩,⟨⟨Z284,Z4459,Z284,Z284⟩,⟨(R u25 Z1316 25),(R Z5962 u74 74),(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2203,(R Z7039 u74 74),Z2203,Z2203⟩,Z3264⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z4948 u56 56),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),(R Z6221 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2342,(R Z7263 u74 74),Z2342,Z2342⟩,Z3500⟩,⟨⟨(R Z718 u74 74),(R Z5359 u56 56),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1798,Z6573,Z1798,Z1798⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z7615,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z5779 u56 56),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2048 48),Z6887,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3082⟩,⟨⟨Z303,Z4663,Z303,Z303⟩,⟨(R u25 Z1375 25),(R Z6034 u74 74),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u75 Z2230 75),Z7086,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3325⟩,⟨⟨(R u75 Z559 75),Z5075,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u96 Z1606 96),Z6313,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),Z7414,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3589⟩,⟨⟨(R u75 Z768 75),(R Z5505 u56 56),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u52 Z1837 52),Z6628,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u56 56),Z7817,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u56 56),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u56 56)⟩,Z3820⟩⟩,⟨⟨⟨Z181,Z4291,Z181,Z181⟩,⟨Z1148,Z5830,Z1148,Z1148⟩,⟨(R (R Z2108 u9 9) u57 57),Z6933,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3141⟩,⟨⟨Z336,Z4755,Z336,Z336⟩,⟨(R u96 Z1446 96),Z6110,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),Z7145,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3380⟩,⟨⟨Z620,Z5148,Z620,Z620⟩,⟨(R u96 Z1652 96),Z6352,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),Z7472,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3666⟩,⟨⟨Z922,(R Z5581 u56 56),Z922,Z922⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6724,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R Z2942 u89 89),Z3858⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4367,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1235 96),(R Z5858 u56 56),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2143,Z6968,Z2143,Z2143⟩,Z3191⟩,⟨⟨Z379,Z4860,Z379,Z379⟩,⟨Z1519,Z6160,Z1519,Z1519⟩,⟨Z2316,(R Z7202 u74 74),Z2316,Z2316⟩,Z3446⟩,⟨⟨Z660,Z5269,Z660,Z660⟩,⟨(R u98 Z1755 98),Z6413,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u112 Z2475 112),Z7543,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3719⟩,⟨⟨Z971,(R Z5648 u56 56),Z971,Z971⟩,⟨(R u98 Z1968 98),(R Z6763 u74 74),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2996,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4119,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1018,Z5730,Z1018,Z1018⟩,⟨Z2021,Z6817,Z2021,Z2021⟩,Z3045⟩,⟨⟨Z288,(R Z4499 u56 56),Z288,Z288⟩,⟨Z1348,Z5979,Z1348,Z1348⟩,⟨(R Z2214 u11 11),(R Z7046 u74 74),(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u75 Z541 75),Z4986,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1578 32),(R Z6226 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2346,(R Z7270 u74 74),Z2346,Z2346⟩,Z3506⟩,⟨⟨(R Z723 u74 74),(R Z5386 u56 56),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1808,Z6590,Z1808,Z1808⟩,⟨(R u113 Z2615 113),Z7769,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4183,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u54 Z1111 54),(R Z5798 u56 56),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u112 Z2064 112),Z6894,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3101⟩,⟨⟨Z310,Z4683,Z310,Z310⟩,⟨(R u75 Z1403 75),Z6048,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2235 75),Z7093,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3331⟩,⟨⟨(R u75 Z563 75),Z5108,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u32 Z1633 32),Z6317,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),Z7421,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5529,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1857 98),Z6648,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u56 56),Z3824⟩⟩,⟨⟨⟨Z186,Z4311,Z186,Z186⟩,⟨(R u85 Z1185 85),(R Z5834 u56 56),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2115,Z6943,Z2115,Z2115⟩,(R Z3153 u117 117)⟩,⟨⟨(R Z347 u69 69),Z4774,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1456 96),Z6116,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),Z7155,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3395⟩,⟨⟨Z628,(R Z5187 u56 56),Z628,Z628⟩,⟨(R u96 Z1656 96),Z6370,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z7492,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3691⟩,⟨⟨(R Z932 u81 81),Z5591,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u54 Z1927 54),Z6735,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2962,Z3864⟩⟩,⟨⟨⟨Z250,Z4395,Z250,Z250⟩,⟨(R u96 Z1242 96),(R Z5864 u56 56),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2162 u34 34),Z7002,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R Z3208 u118 118)⟩,⟨⟨Z400,Z4882,Z400,Z400⟩,⟨(R u32 Z1532 32),(R Z6174 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2328,(R Z7212 u74 74),Z2328,Z2328⟩,Z3452⟩,⟨⟨(R Z668 u69 69),Z5291,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6418,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u112 Z2479 112),Z7550,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3739⟩,⟨⟨Z981,Z5658,Z981,Z981⟩,⟨(R u55 Z1980 55),Z6785,(R u55 Z1980 55),(R u55 Z1980 55)⟩,Z3005,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4135,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1036,Z5742,Z1036,Z1036⟩,⟨(R Z2027 u119 119),Z6861,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3049⟩,⟨⟨Z292,Z4543,Z292,Z292⟩,⟨(R (R Z1356 u74 74) u89 89),Z6002,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u75 Z2219 75),Z7069,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3317⟩,⟨⟨(R u75 Z548 75),Z5024,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1582 32),Z6293,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R Z7291 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3557⟩,⟨⟨(R Z747 u11 11),(R Z5404 u56 56),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1812 u97 97),Z6598,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 Z2648 52),Z7779,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3799⟩⟩,⟨⟨⟨Z160,Z4243,Z160,Z160⟩,⟨(R u85 Z1122 85),(R Z5812 u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2071 112),(R Z6903 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3108⟩,⟨⟨Z320,(R Z4711 u56 56),Z320,Z320⟩,⟨(R u32 Z1419 32),Z6074,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),Z7100,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3339⟩,⟨⟨(R Z588 u11 11),Z5120,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1644 96),Z6322,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z7458,Z2401,Z2401⟩,Z3642⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5562 u56 56),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1873,Z6708,Z1873,Z1873⟩,(R (R (R Z2888 u116 116) u118 118) u119 119),Z3848⟩⟩,⟨⟨⟨Z190,Z4331,Z190,Z190⟩,⟨(R Z1199 u119 119),Z5845,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2128,Z6951,Z2128,Z2128⟩,Z3158⟩,⟨⟨(R Z352 u69 69),Z4786,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u25 Z1485 25),Z6120,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2292,(R Z7188 u74 74),Z2292,Z2292⟩,Z3418⟩,⟨⟨(R Z639 u9 9),Z5198,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6375,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2435 112),Z7499,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3701⟩,⟨⟨Z941,(R Z5628 u56 56),Z941,Z941⟩,⟨(R u54 Z1934 54),Z6747,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R Z2970 u50 50) u57 57),Z3870⟩⟩,⟨⟨⟨Z261,Z4419,Z261,Z261⟩,⟨(R u25 Z1255 25),(R Z5870 u56 56),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2168,Z7009,Z2168,Z2168⟩,(R u55 Z3225 55)⟩,⟨⟨Z405,Z4910,Z405,Z405⟩,⟨(R u96 Z1547 96),(R Z6182 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,(R Z7219 u74 74),Z2333,Z2333⟩,Z3467⟩,⟨⟨Z676,(R Z5309 u56 56),Z676,Z676⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6438,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u112 Z2483 112),Z7566,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3759⟩,⟨⟨(R Z988 u81 81),(R Z5683 u56 56),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1990,Z6792,Z1990,Z1990⟩,(R (R Z3020 u51 51) u57 57),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4151,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R Z1040 u116 116),(R Z5748 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u48 Z2035 48),Z6868,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u52 Z3054 52)⟩,⟨⟨(R Z296 u69 69),Z4583,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1360,Z6022,Z1360,Z1360⟩,⟨Z2226,Z7079,Z2226,Z2226⟩,Z3321⟩,⟨⟨(R u75 Z555 75),Z5060,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1602 96),Z6297,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),Z7404,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3564⟩,⟨⟨(R u75 Z762 75),(R Z5414 u56 56),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R Z1817 u97 97),Z6618,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z7801,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,Z3813⟩⟩,⟨⟨⟨Z177,Z4267,Z177,Z177⟩,⟨(R u85 Z1129 85),Z5825,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2083,(R Z6910 u74 74),Z2083,Z2083⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨(R Z326 u3 3),Z4727,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1432 32),Z6096,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),Z7137,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3357⟩,⟨⟨(R u75 Z601 75),Z5126,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1648 96),Z6342,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z7465,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3649⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z5573 u56 56),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1896 u53 53),Z6716,(R Z1896 u53 53),(R Z1896 u53 53)⟩,(R u113 Z2927 113),Z3853⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4347,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1215 32),(R Z5853 u56 56),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2134 u97 97),Z6958,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u54 Z3175 54)⟩,⟨⟨Z359,(R Z4822 u56 56),Z359,Z359⟩,⟨(R u85 Z1506 85),Z6140,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2312,(R Z7195 u74 74),Z2312,Z2312⟩,Z3434⟩,⟨⟨Z650,(R Z5231 u56 56),Z650,Z650⟩,⟨(R u98 Z1751 98),Z6394,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u48 Z2471 48),Z7536,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3708⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5640,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1955 98),(R Z6756 u74 74),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z2988,Z3875⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4439,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5954,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2185 u74 74),Z7019,(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3258 u119 119)⟩,⟨⟨Z471,Z4916,Z471,Z471⟩,⟨(R u96 Z1557 96),(R Z6202 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2338,(R Z7226 u74 74),Z2338,Z2338⟩,Z3493⟩,⟨⟨Z695,Z5328,Z695,Z695⟩,⟨(R (R Z1789 u3 3) u51 51),Z6569,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z7604,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3763⟩,⟨⟨(R u52 Z999 52),Z5700,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u55 Z1996 55),Z6799,(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3031,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4107 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z1009 52),Z5720,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z2014,Z6811,Z2014,Z2014⟩,Z3041⟩,⟨⟨Z285,Z4463,Z285,Z285⟩,⟨(R u25 Z1317 25),(R Z5964 u74 74),(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2210,(R Z7040 u74 74),Z2210,Z2210⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4970,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1573 32),(R Z6222 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,(R Z7264 u74 74),Z2343,Z2343⟩,Z3501⟩,⟨⟨(R Z719 u74 74),Z5360,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1799,Z6574,Z1799,Z1799⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7616,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4171,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z5784 u56 56),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2053 u56 56),Z6888,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3094⟩,⟨⟨Z304,Z4667,Z304,Z304⟩,⟨(R Z1385 u11 11),(R Z6036 u74 74),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u75 Z2231 75),Z7087,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3326⟩,⟨⟨(R u75 Z560 75),Z5078,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u96 Z1607 96),Z6314,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),Z7415,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3595⟩,⟨⟨Z774,Z5513,Z774,Z774⟩,⟨(R u98 Z1845 98),Z6642,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7830,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3821⟩⟩,⟨⟨⟨Z182,(R Z4299 u56 56),Z182,Z182⟩,⟨(R u55 Z1167 55),Z5831,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6937,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3147⟩,⟨⟨Z344,Z4758,Z344,Z344⟩,⟨(R u96 Z1450 96),Z6111,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),Z7149,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3384⟩,⟨⟨Z621,Z5173,Z621,Z621⟩,⟨(R u96 Z1653 96),Z6365,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),Z7473,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3668⟩,⟨⟨Z925,(R Z5582 u56 56),Z925,Z925⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6731 u74 74),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2946,Z3859⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4371,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1236 96),(R Z5859 u56 56),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2146,Z6969,Z2146,Z2146⟩,(R Z3205 u118 118)⟩,⟨⟨Z380,Z4877,Z380,Z380⟩,⟨(R u32 Z1521 32),Z6162,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,(R Z7206 u74 74),Z2319,Z2319⟩,Z3447⟩,⟨⟨Z663,Z5286,Z663,Z663⟩,⟨(R u98 Z1756 98),Z6414,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2476 112),Z7544,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3722⟩,⟨⟨Z972,(R Z5649 u56 56),Z972,Z972⟩,⟨(R Z1974 u118 118),Z6779,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2997,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4123,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5731,Z1023,Z1023⟩,⟨(R Z2024 u119 119),Z6848,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3046⟩,⟨⟨Z289,Z4503,Z289,Z289⟩,⟨Z1351,Z5980,Z1351,Z1351⟩,⟨(R Z2215 u11 11),(R Z7050 u74 74),(R Z2215 u11 11),(R Z2215 u11 11)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u75 Z542 75),Z4988,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u32 Z1579 32),(R Z6228 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2347,(R Z7271 u74 74),Z2347,Z2347⟩,Z3528⟩,⟨⟨Z724,Z5392,Z724,Z724⟩,⟨Z1809,Z6592,Z1809,Z1809⟩,⟨(R u113 Z2616 113),Z7773,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3794⟩⟩,⟨⟨⟨Z141,Z4187,Z141,Z141⟩,⟨(R u54 Z1114 54),(R Z5807 u56 56),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u112 Z2065 112),Z6898,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3103 u116 116)⟩,⟨⟨Z314,Z4687,Z314,Z314⟩,⟨(R u75 Z1405 75),Z6050,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2236,Z7094,Z2236,Z2236⟩,Z3333⟩,⟨⟨(R u75 Z564 75),(R Z5111 u56 56),(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u32 Z1640 32),Z6318,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2388 112),Z7422,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5543,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1859 98),Z6652,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u56 56),Z3825⟩⟩,⟨⟨⟨Z187,Z4315,Z187,Z187⟩,⟨(R u85 Z1186 85),Z5836,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2116,Z6944,Z2116,Z2116⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z348 u69 69),Z4776,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1457 96),Z6117,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),Z7156,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3412⟩,⟨⟨Z633,(R Z5189 u56 56),Z633,Z633⟩,⟨(R u96 Z1657 96),Z6372,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z7493,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3694⟩,⟨⟨(R Z933 u81 81),Z5606,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1928,Z6740,Z1928,Z1928⟩,Z2965,Z3866⟩⟩,⟨⟨⟨Z251,Z4399,Z251,Z251⟩,⟨(R u96 Z1244 96),(R Z5865 u56 56),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2164 98),Z7006,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R Z3210 u118 118)⟩,⟨⟨Z401,(R Z4900 u56 56),Z401,Z401⟩,⟨(R u32 Z1534 32),(R Z6176 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,(R Z7213 u74 74),Z2329,Z2329⟩,Z3460⟩,⟨⟨(R Z669 u69 69),(R Z5303 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6420,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u112 Z2480 112),Z7551,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3741⟩,⟨⟨(R Z983 u81 81),Z5661,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u55 Z1983 55),Z6786,(R u55 Z1983 55),(R u55 Z1983 55)⟩,Z3006,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4139,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1037 u116 116),(R Z5743 u56 56),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z2028 u119 119),Z6862,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3050⟩,⟨⟨Z293,Z4547,Z293,Z293⟩,⟨(R (R Z1357 u74 74) u89 89),Z6004,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2223,Z7073,Z2223,Z2223⟩,Z3318⟩,⟨⟨(R u75 Z550 75),Z5027,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1599 96),Z6294,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),Z7398,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3559⟩,⟨⟨Z748,(R Z5408 u56 56),Z748,Z748⟩,⟨(R Z1813 u97 97),Z6600,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R u52 (R (R Z2649 u50 50) u51 51) 52) u56 56),Z7780,(R (R u52 (R (R Z2649 u50 50) u51 51) 52) u56 56),(R (R u52 (R (R Z2649 u50 50) u51 51) 52) u56 56)⟩,Z3800⟩⟩,⟨⟨⟨Z161,Z4247,Z161,Z161⟩,⟨(R u85 Z1124 85),(R Z5813 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2073 112),(R Z6904 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3109⟩,⟨⟨(R Z321 u3 3),(R Z4715 u56 56),(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1420 32),Z6076,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),Z7104,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3341⟩,⟨⟨(R Z590 u11 11),Z5122,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1645 96),Z6324,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z7459,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3644⟩,⟨⟨Z883,Z5563,Z883,Z883⟩,⟨Z1875,Z6712,Z1875,Z1875⟩,(R (R Z2892 u116 116) u118 118),Z3849⟩⟩,⟨⟨⟨Z191,Z4335,Z191,Z191⟩,⟨(R u32 Z1203 32),(R Z5848 u56 56),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2130 u97 97),Z6952,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u54 Z3163 54)⟩,⟨⟨Z353,(R Z4795 u56 56),Z353,Z353⟩,⟨(R Z1490 u21 21),Z6134,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2295,(R Z7189 u74 74),Z2295,Z2295⟩,Z3420⟩,⟨⟨(R Z643 u9 9),(R Z5204 u56 56),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6376,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2436 112),Z7500,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3703⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5629,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u54 Z1944 54),(R Z6749 u74 74),(R u54 Z1944 54),(R u54 Z1944 54)⟩,(R (R Z2971 u50 50) u57 57),Z3871⟩⟩,⟨⟨⟨Z262,Z4423,Z262,Z262⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R Z5871 u56 56),(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u98 Z2170 98),Z7013,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u55 Z3226 55)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4912,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1548 96),(R Z6184 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,(R Z7220 u74 74),Z2334,Z2334⟩,Z3488⟩,⟨⟨Z678,Z5317,Z678,Z678⟩,⟨Z1765,Z6440,Z1765,Z1765⟩,⟨(R u112 Z2484 112),Z7597,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3760⟩,⟨⟨Z989,Z5684,Z989,Z989⟩,⟨(R u55 Z1991 55),Z6793,(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R (R Z3021 u51 51) u57 57),(R Z4035 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4155,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1041 u116 116),(R Z5749 u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u48 Z2039 48),Z6882,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u52 Z3066 52)⟩,⟨⟨(R Z297 u69 69),(R Z4607 u56 56),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u25 Z1364 25),Z6024,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨Z2227,Z7080,Z2227,Z2227⟩,Z3322⟩,⟨⟨(R u75 Z556 75),Z5062,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1603 96),Z6298,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),Z7408,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3572⟩,⟨⟨(R u75 Z763 75),(R Z5477 u56 56),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1818,Z6620,Z1818,Z1818⟩,⟨(R u54 Z2754 54),Z7802,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3816⟩⟩,⟨⟨⟨Z178,Z4275,Z178,Z178⟩,⟨Z1133,Z5826,Z1133,Z1133⟩,⟨Z2084,(R Z6914 u74 74),Z2084,Z2084⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z332,Z4731,Z332,Z332⟩,⟨(R u96 Z1440 96),Z6100,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z7138,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3372⟩,⟨⟨Z611,Z5132,Z611,Z611⟩,⟨(R u96 Z1649 96),Z6344,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z7466,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3651⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5574,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1897 u53 53),Z6717,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u113 Z2930 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4355 u56 56),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1218 32),Z5855,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2135 u97 97),Z6962,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u54 Z3176 54)⟩,⟨⟨Z366,Z4831,Z366,Z366⟩,⟨(R u85 Z1507 85),Z6142,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2313,(R Z7199 u74 74),Z2313,Z2313⟩,Z3437⟩,⟨⟨Z651,Z5240,Z651,Z651⟩,⟨(R u98 Z1752 98),Z6396,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u112 Z2472 112),Z7537,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3710⟩,⟨⟨Z967,(R Z5643 u56 56),Z967,Z967⟩,⟨(R u98 Z1957 98),(R Z6757 u74 74),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2993,Z3880⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4443,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1307,Z5956,Z1307,Z1307⟩,⟨Z2189,Z7020,Z2189,Z2189⟩,Z3260⟩,⟨⟨Z472,Z4924,Z472,Z472⟩,⟨(R u96 Z1558 96),(R Z6204 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2339,(R Z7257 u74 74),Z2339,Z2339⟩,Z3495⟩,⟨⟨Z697,(R Z5336 u56 56),Z697,Z697⟩,⟨(R (R Z1791 u3 3) u51 51),Z6570,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2506 113),Z7605,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3764⟩,⟨⟨(R u52 Z1002 52),(R Z5702 u56 56),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1999,Z6803,Z1999,Z1999⟩,Z3032,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4111,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,Z5724,Z1016,Z1016⟩,⟨Z2016,Z6815,Z2016,Z2016⟩,Z3042⟩,⟨⟨Z286,Z4467,Z286,Z286⟩,⟨Z1327,Z5970,Z1327,Z1327⟩,⟨(R Z2211 u11 11),(R Z7044 u74 74),(R Z2211 u11 11),(R Z2211 u11 11)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4979,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1575 32),(R Z6223 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,(R Z7265 u74 74),Z2344,Z2344⟩,Z3503⟩,⟨⟨(R Z720 u74 74),(R Z5369 u56 56),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1800,Z6575,Z1800,Z1800⟩,⟨(R u113 Z2557 113),Z7617,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R Z4175 u56 56),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z5785 u56 56),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2058 112),Z6892,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3099 u116 116)⟩,⟨⟨Z308,Z4671,Z308,Z308⟩,⟨(R u75 Z1394 75),Z6042,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2232,Z7088,Z2232,Z2232⟩,Z3327⟩,⟨⟨(R u75 Z561 75),(R Z5084 u56 56),(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u96 Z1608 96),Z6315,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),Z7416,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5524,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1846 98),Z6644,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u55 Z2807 55),Z7831,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3822⟩⟩,⟨⟨⟨Z184,Z4303,Z184,Z184⟩,⟨(R u85 Z1175 85),(R Z5832 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2110,Z6938,Z2110,Z2110⟩,Z3150⟩,⟨⟨Z345,Z4761,Z345,Z345⟩,⟨(R u96 Z1451 96),Z6112,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),Z7150,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3385⟩,⟨⟨Z622,(R Z5183 u56 56),Z622,Z622⟩,⟨(R u96 Z1654 96),Z6366,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z7486,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3670⟩,⟨⟨(R Z930 u81 81),(R Z5583 u56 56),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6733,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2958,Z3861⟩⟩,⟨⟨⟨Z247,Z4379,Z247,Z247⟩,⟨(R u96 Z1238 96),Z5860,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2155,Z6970,Z2155,Z2155⟩,(R Z3206 u118 118)⟩,⟨⟨Z382,Z4878,Z382,Z382⟩,⟨(R u32 Z1522 32),Z6164,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R Z7207 u74 74),Z2326,Z2326⟩,Z3449⟩,⟨⟨(R Z665 u69 69),Z5287,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u98 Z1757 98),Z6415,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u112 Z2477 112),Z7545,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3724⟩,⟨⟨Z979,Z5650,Z979,Z979⟩,⟨Z1977,Z6780,Z1977,Z1977⟩,Z2998,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4127,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,Z5738,Z1027,Z1027⟩,⟨Z2025,Z6849,Z2025,Z2025⟩,Z3047⟩,⟨⟨Z290,Z4511,Z290,Z290⟩,⟨(R (R Z1354 u74 74) u89 89),Z5998,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2217,(R Z7051 u74 74),Z2217,Z2217⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u75 Z545 75),Z4992,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1580 32),(R Z6230 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),(R Z7275 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3553⟩,⟨⟨Z738,(R Z5393 u56 56),Z738,Z738⟩,⟨Z1810,Z6594,Z1810,Z1810⟩,⟨(R u113 Z2617 113),Z7774,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3795⟩⟩,⟨⟨⟨Z158,Z4211,Z158,Z158⟩,⟨(R u54 Z1115 54),Z5810,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u112 Z2067 112),Z6899,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3104 u116 116)⟩,⟨⟨Z315,(R Z4695 u56 56),Z315,Z315⟩,⟨(R u75 Z1406 75),Z6066,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2242,Z7098,Z2242,Z2242⟩,Z3335⟩,⟨⟨Z565,Z5115,Z565,Z565⟩,⟨(R u32 Z1642 32),Z6319,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z7453,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5547 u56 56),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1869 u116 116),Z6702,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3842⟩⟩,⟨⟨⟨Z188,Z4319,Z188,Z188⟩,⟨(R u85 Z1188 85),(R Z5843 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2121,Z6946,Z2121,Z2121⟩,(R Z3156 u117 117)⟩,⟨⟨(R Z349 u69 69),Z4778,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1458 96),Z6118,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),Z7157,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3413⟩,⟨⟨Z634,Z5190,Z634,Z634⟩,⟨(R u96 Z1658 96),Z6373,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z7494,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3697⟩,⟨⟨(R Z934 u81 81),Z5618,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u54 Z1932 54),Z6741,(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R (R Z2967 u50 50) u57 57),Z3868⟩⟩,⟨⟨⟨Z255,(R Z4407 u56 56),Z255,Z255⟩,⟨(R u96 Z1245 96),Z5866,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2165,Z7007,Z2165,Z2165⟩,Z3211⟩,⟨⟨Z403,Z4904,Z403,Z403⟩,⟨(R u32 Z1535 32),(R Z6178 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2330,(R Z7214 u74 74),Z2330,Z2330⟩,Z3462⟩,⟨⟨(R Z670 u69 69),(R Z5307 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6422,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u112 Z2481 112),Z7564,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3756⟩,⟨⟨(R Z985 u81 81),(R Z5668 u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1988,Z6790,Z1988,Z1988⟩,Z3009,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4143,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1038 u116 116),Z5746,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z2029 u119 119),Z6866,(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3051⟩,⟨⟨(R Z294 u69 69),(R Z4575 u56 56),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),Z6018,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u75 Z2224 75),Z7074,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3319⟩,⟨⟨(R u75 Z551 75),(R Z5053 u56 56),(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1600 96),Z6295,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),Z7402,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3560⟩,⟨⟨(R Z749 u11 11),(R Z5412 u56 56),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1814 u97 97),Z6602,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R u52 (R (R Z2650 u50 50) u51 51) 52) u56 56),Z7781,(R (R u52 (R (R Z2650 u50 50) u51 51) 52) u56 56),(R (R u52 (R (R Z2650 u50 50) u51 51) 52) u56 56)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4259,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1126 85),Z5823,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2074 112),(R Z6908 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3115⟩,⟨⟨(R Z322 u3 3),(R Z4719 u56 56),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1426 32),Z6090,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),Z7105,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3351⟩,⟨⟨Z591,(R Z5123 u56 56),Z591,Z591⟩,⟨(R u96 Z1646 96),Z6338,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z7460,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3645⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5564,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1892 u53 53),Z6713,(R Z1892 u53 53),(R Z1892 u53 53)⟩,(R u113 Z2921 113),Z3850⟩⟩,⟨⟨⟨Z192,Z4339,Z192,Z192⟩,⟨(R u32 Z1209 32),(R Z5849 u56 56),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2131 u97 97),Z6956,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u54 Z3166 54)⟩,⟨⟨Z354,Z4814,Z354,Z354⟩,⟨(R u85 Z1500 85),Z6136,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2300,(R Z7193 u74 74),Z2300,Z2300⟩,Z3432⟩,⟨⟨(R Z644 u9 9),Z5223,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u98 Z1749 98),Z6390,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2437 112),Z7531,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3704⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5630,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1951 98),(R Z6750 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2984,Z3873⟩⟩,⟨⟨⟨Z263,Z4427,Z263,Z263⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5882,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u98 Z2176 98),Z7014,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3234⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4913,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1549 96),(R Z6198 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,(R Z7224 u74 74),Z2335,Z2335⟩,Z3489⟩,⟨⟨Z689,Z5320,Z689,Z689⟩,⟨Z1770,Z6444,Z1770,Z1770⟩,⟨(R u112 Z2485 112),Z7598,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3761⟩,⟨⟨Z992,(R Z5694 u56 56),Z992,Z992⟩,⟨(R u55 Z1993 55),Z6797,(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R (R Z3023 u51 51) u57 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1070 85),(R Z5764 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2041 48),(R Z6884 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3075⟩,⟨⟨(R Z298 u69 69),(R Z4635 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u25 Z1371 25),Z6028,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u75 Z2228 75),Z7081,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3323⟩,⟨⟨(R u75 Z557 75),Z5066,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1604 96),Z6299,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),Z7409,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3575⟩,⟨⟨Z765,(R Z5499 u56 56),Z765,Z765⟩,⟨Z1827,Z6622,Z1827,Z1827⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u56 56),Z7815,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u56 56),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u56 56)⟩,Z3817⟩⟩,⟨⟨⟨Z179,Z4279,Z179,Z179⟩,⟨Z1138,Z5827,Z1138,Z1138⟩,⟨(R Z2105 u9 9),(R Z6915 u74 74),(R Z2105 u9 9),(R Z2105 u9 9)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z333,Z4733,Z333,Z333⟩,⟨(R u96 Z1444 96),(R Z6102 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),Z7142,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3375⟩,⟨⟨(R Z617 u74 74),(R Z5144 u56 56),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1650 96),Z6346,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z7467,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3663⟩,⟨⟨Z920,Z5576,Z920,Z920⟩,⟨Z1899,Z6718,Z1899,Z1899⟩,(R u113 Z2933 113),Z3855⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4359,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1229 96),Z5856,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,Z6963,Z2136,Z2136⟩,Z3181⟩,⟨⟨Z374,Z4839,Z374,Z374⟩,⟨(R u85 Z1512 85),Z6144,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2314,(R Z7200 u74 74),Z2314,Z2314⟩,Z3443⟩,⟨⟨Z654,(R Z5264 u56 56),Z654,Z654⟩,⟨(R u98 Z1753 98),Z6398,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u112 Z2473 112),Z7538,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3716⟩,⟨⟨Z968,Z5644,Z968,Z968⟩,⟨Z1959,(R Z6761 u74 74),Z1959,Z1959⟩,Z2994,Z3881⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4447,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u25 Z1310 25),Z5958,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨Z2191,Z7021,Z2191,Z2191⟩,(R Z3261 u119 119)⟩,⟨⟨Z475,Z4926,Z475,Z475⟩,⟨(R u96 Z1559 96),(R Z6206 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,(R Z7258 u74 74),Z2340,Z2340⟩,Z3496⟩,⟨⟨Z705,Z5345,Z705,Z705⟩,⟨Z1796,Z6571,Z1796,Z1796⟩,⟨(R u113 Z2508 113),Z7609,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3765⟩,⟨⟨(R u52 Z1004 52),(R Z5704 u56 56),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z2004,Z6804,Z2004,Z2004⟩,Z3033,Z4067⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35861 ok35861)
