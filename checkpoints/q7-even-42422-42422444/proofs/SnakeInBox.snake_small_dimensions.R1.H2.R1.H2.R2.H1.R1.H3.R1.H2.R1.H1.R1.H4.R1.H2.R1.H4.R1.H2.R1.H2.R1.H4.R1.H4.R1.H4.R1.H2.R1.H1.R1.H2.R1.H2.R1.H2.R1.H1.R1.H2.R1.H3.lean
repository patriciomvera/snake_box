import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s22366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298276022413756923988) (lf 57349) (lf 57349)) (node (lf 1499191) (lf 7453376396575170412558) (lf 1499191) (lf 1499191)) (lf 1794139) (lf 3277107)) (node (node (lf 9887652997286160580612) (lf 1157554856539291668) (lf 9887652997286160580612) (lf 9887652997286160580612)) (node (lf 17114325175) (lf 7748380190965030502422) (lf 17114325175) (lf 17114325175)) (lf 15906676933) (lf 1144026468625399884)) (node (node (lf 117659959230615) (lf 1157554859760517188) (lf 117659959230615) (lf 117659959230615)) (node (lf 110514274869385) (lf 7453376409769309945894) (lf 110514274869385) (lf 110514274869385)) (lf 66528305913909) (lf 7527091322972686172188)) (node (node (lf 101716168335497) (lf 1107960283042971656) (lf 101716168335497) (lf 101716168335497)) (node (lf 981902380739748034) (lf 9224471024023693590598) (lf 981902380739748034) (lf 981902380739748034)) (lf 2089087) (lf 9372062976718496792620))) (node (node (node (lf 10000343173) (lf 141303619682337) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925158) (lf 9002686729286012026900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369885) (lf 3195211)) (node (node (lf 113261375783055) (lf 1098966829831716886) (lf 113261375783055) (lf 113261375783055)) (node (lf 1515681) (lf 882796790993436708) (lf 1515681) (lf 1515681)) (lf 66528037642281) (lf 6715371526736136437776)) (node (node (lf 14698373279) (lf 1157554860163170378) (lf 14698373279) (lf 14698373279)) (node (lf 119860459299010) (lf 9224317884044176670758) (lf 119860459299010) (lf 119860459299010)) (lf 8523817079) (lf 7822230222052832739358)) (node (node (lf 129754989985965) (lf 9076680864566774104072) (lf 129754989985965) (lf 129754989985965)) (lf 134704470319253) (lf 3260675) (lf 9371846809433940754486))) (node (node (node (lf 22541666230281) (lf 1157540562082611208) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622809) (lf 7748380189865518874644) (lf 16711622809) (lf 16711622809)) (lf 14967070879) (lf 3514795)) (node (node (lf 46732801187861) (lf 141304022384676) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111747322053) (lf 1107993268392067108) (lf 117111747322053) (lf 117111747322053)) (lf 139104127393965) (lf 7895909108658213191704)) (node (node (lf 86441664369572614550765582) (lf 141303753916520) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 43435743043599) (lf 909824988243640370) (lf 43435743043599) (lf 43435743043599)) (lf 113643749955258445950812216) (lf 8043618178033072422952)) (node (node (lf 11879702673) (lf 666610817155891214) (lf 11879702673) (lf 11879702673)) (lf 65426781003799) (lf 3211535) (lf 9150566947541339553850))) (node (node (node (lf 900803498022609028) (lf 88520216346638) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8389107757) (lf 9002902902068126203924) (lf 8389107757) (lf 8389107757)) (lf 1826977) (lf 3408249)) (node (node (lf 954862087250813060) (lf 882803394304573490) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 118211393167559) (lf 7231925408891845099558) (lf 118211393167559) (lf 118211393167559)) (lf 16175177905) (lf 9371846792941266337816)) (node (node (lf 1368103) (lf 6124985639985762959368) (lf 1368103) (lf 1368103)) (node (lf 14027448521) (lf 945863680867319876) (lf 14027448521) (lf 14027448521)) (lf 1144052860663513306) (lf 9372062974519473537064)) (node (node (lf 1482805) (lf 7231871352502177021966) (lf 1482805) (lf 1482805)) (lf 9076798002144061571222) (lf 3359007) (lf 9298113888429124780108)))) (node (node (node (node (lf 1589380) (lf 9372062999808240975958) (lf 1589380) (lf 1589380)) (node (lf 65424633159703) (lf 909805197034340366) (lf 65424633159703) (lf 65424633159703)) (lf 14832853203) (lf 3408193)) (node (node (lf 1171471) (lf 1157562553120800788) (lf 1171471) (lf 1171471)) (node (lf 516153) (lf 9076545764274534137878) (lf 516153) (lf 516153)) (lf 860231) (lf 1144052856904466556)) (node (node (lf 84628054252200188107210772) (lf 1157562556342026308) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 972891882211819656) (lf 9002902911963730853926) (lf 972891882211819656) (lf 972891882211819656)) (lf 1675407238955171892) (lf 7600977378459460927516)) (node (node (lf 101166412513416) (lf 7453232278088559411208) (lf 101166412513416) (lf 101166412513416)) (node (lf 1744981) (lf 1107996566927245386) (lf 1744981) (lf 1744981)) (lf 9445881521099733975230) (lf 9372026949020989390894))) (node (node (node (lf 1543577607) (lf 725162012505718792) (lf 1543577607) (lf 1543577607)) (node (lf 8120639543) (lf 891794094777729044) (lf 8120639543) (lf 8120639543)) (lf 14832853149) (lf 3342667)) (node (node (lf 1140973577) (lf 91270269943844) (lf 1140973577) (lf 1140973577)) (node (lf 2105505) (lf 91266444738596) (lf 2105505) (lf 2105505)) (lf 68727060930637) (lf 7822230214356251344912)) (node (node (lf 14631256220) (lf 1157560357721391178) (lf 14631256220) (lf 14631256220)) (node (lf 5167996997) (lf 1125991174495862822) (lf 5167996997) (lf 5167996997)) (lf 8523800663) (lf 9372026940224896368670)) (node (node (lf 11879702695) (lf 945830695518486536) (lf 11879702695) (lf 11879702695)) (lf 9003002018649834406084) (lf 3350935) (lf 8043744286519220420662))) (node (node (node (lf 79791760605864921497911300) (lf 1157559253780561928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1548475) (lf 9076545763175022510100) (lf 1548475) (lf 1548475)) (lf 17114587343) (lf 3342701)) (node (node (lf 99516339658901) (lf 1157533967026012198) (lf 99516339658901) (lf 99516339658901)) (node (lf 117111747289221) (lf 111057654333476) (lf 117111747289221) (lf 117111747289221)) (lf 1135039063399170220) (lf 7526983234382605828120)) (node (node (lf 270367) (lf 1157560360539963508) (lf 270367) (lf 270367)) (node (lf 13893198023) (lf 1062947375842918450) (lf 13893198023) (lf 13893198023)) (lf 136905775325369) (lf 9371783751342576058408)) (node (node (lf 16174686381) (lf 6124994650483552600078) (lf 16174686381) (lf 16174686381)) (lf 119311441748167) (lf 3277077) (lf 9372062984415078187066))) (node (node (node (lf 122891) (lf 88520618442772) (lf 122891) (lf 122891)) (node (lf 16980091067) (lf 1062930883168501780) (lf 16980091067) (lf 16980091067)) (lf 1810593) (lf 3506553)) (node (node (lf 30238650343447) (lf 945853789087875122) (lf 30238650343447) (lf 30238650343447)) (node (lf 117661570228418) (lf 801732000116785190) (lf 117661570228418) (lf 117661570228418)) (lf 16443662547) (lf 9298239960631389061144)) (node (node (lf 10846928735012546469894) (lf 666607518621007880) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 16174948557) (lf 1126007667170279492) (lf 16174948557) (lf 16174948557)) (lf 1144052310303523002) (lf 9371765739143089799212)) (node (node (lf 64324987412501) (lf 747675610448707598) (lf 64324987412501) (lf 64324987412501)) (lf 8120901719) (lf 3195173) (lf 9150666036628746534988)))) (node (node (node (node (lf 2483101701) (lf 9372026973210245202010) (lf 2483101701) (lf 2483101701)) (node (lf 135802102669479) (lf 1062927584633618446) (lf 135802102669479) (lf 135802102669479)) (lf 138003676356819) (lf 3293509)) (node (node (lf 43432789811215) (lf 882794047717539862) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564861) (lf 9002893895968383074326) (lf 1564861) (lf 1564861)) (lf 581671) (lf 7895891089861657165840)) (node (node (lf 101715094462613) (lf 108862456528966) (lf 101715094462613) (lf 101715094462613)) (node (lf 50032947060747) (lf 909818391173873702) (lf 50032947060747) (lf 50032947060747)) (lf 139104664461525) (lf 9371909845535072895004)) (node (node (lf 12483674284) (lf 9002758780282980319240) (lf 12483674284) (lf 12483674284)) (node (lf 64327135043605) (lf 1108000964973756498) (lf 64327135043605) (lf 64327135043605)) (lf 2105599) (lf 9371846808334429126708))) (node (node (node (lf 2617368583) (lf 801729253485199368) (lf 2617368583) (lf 2617368583)) (node (lf 12416639157) (lf 1062930883167944724) (lf 12416639157) (lf 12416639157)) (lf 16980353229) (lf 3277139)) (node (node (lf 82209907429036952849072136) (lf 111061479538724) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1663171) (lf 1125991174495322148) (lf 1663171) (lf 1663171)) (lf 1639371844329504812) (lf 9371846788543219826704)) (node (node (lf 10478164998020239958036) (lf 1062964971585765458) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 121509793849541) (lf 9224471006431507546150) (lf 121509793849541) (lf 121509793849541)) (lf 1144050661371822262) (lf 7822230227550390878248)) (node (node (lf 1564847) (lf 1125974681821446152) (lf 1564847) (lf 1564847)) (lf 9003002017000365523092) (lf 3547567) (lf 9372080996614564446262))) (node (node (node (lf 92919001325701) (lf 725162012908371982) (lf 92919001325701) (lf 92919001325701)) (node (lf 1564859) (lf 801722104512135188) (lf 1564859) (lf 1564859)) (lf 778321) (lf 3482023)) (node (node (lf 117110136316053) (lf 91270270484518) (lf 117110136316053) (lf 117110136316053)) (node (lf 8412670170696942895236) (lf 115455700910116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17047617742) (lf 7379454317788934766616)) (node (node (lf 1319069) (lf 5534662808028219293704) (lf 1319069) (lf 1319069)) (node (lf 122609439662223) (lf 7453376426261984362564) (lf 122609439662223) (lf 122609439662223)) (lf 69827377979483) (lf 9371909852132142661672)) (node (node (lf 168229171789875) (lf 675618016410648590) (lf 168229171789875) (lf 168229171789875)) (lf 135804116164807) (lf 3326231) (lf 9298140907827865796680))) (node (node (node (lf 3020136459) (lf 891801246838079508) (lf 3020136459) (lf 3020136459)) (node (lf 16980091053) (lf 747680004066017302) (lf 16980091053) (lf 16980091053)) (lf 2105553) (lf 3277179)) (node (node (lf 30238650327047) (lf 1107983375673507890) (lf 30238650327047) (lf 30238650327047)) (node (lf 40136939708425) (lf 7305793449980110340134) (lf 40136939708425) (lf 40136939708425)) (lf 16577880243) (lf 7526983236581629083676)) (node (node (lf 12215238823) (lf 7305586267904576503816) (lf 12215238823) (lf 12215238823)) (node (lf 1728595) (lf 9002920943954426413126) (lf 1728595) (lf 1728595)) (lf 114852675792886373586534460) (lf 8855355984270085161004)) (node (node (lf 134702322573461) (lf 9224119712466432475150) (lf 134702322573461) (lf 134702322573461)) (lf 14564384981) (lf 3326245) (lf 9372062994310682837068)))) (node (node (node (node (lf 565253) (lf 9372063014101892137072) (lf 565253) (lf 565253)) (node (lf 135801968418983) (lf 9224480000436622770190) (lf 135801968418983) (lf 135801968418983)) (lf 16846119115) (lf 3408201)) (node (node (lf 113810124972175) (lf 88520753217558) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548473) (lf 1062931982680129558) (lf 1548473) (lf 1548473)) (lf 8121032777) (lf 7822122127965194256400)) (node (node (lf 7969822190145161560200) (lf 1107994370789785670) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1486237360290619402) (lf 945847188192903206) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 9298276040563618382004) (lf 6715371534432717832222)) (node (node (lf 1417261) (lf 7748434226463977652232) (lf 1417261) (lf 1417261)) (node (lf 134705007206611) (lf 1126035154961088616) (lf 134705007206611) (lf 134705007206611)) (lf 3162371) (lf 9150666023434607001652))) (node (node (node (lf 4765048839) (lf 1157533965012746248) (lf 4765048839) (lf 4765048839)) (node (lf 12416622761) (lf 6567788569145960087572) (lf 12416622761) (lf 12416622761)) (lf 6376087583) (lf 3424597)) (node (node (lf 1220629) (lf 17247830052) (lf 1220629) (lf 1220629)) (node (lf 11953868503918762827780) (lf 909834881834975268) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 132507057627309) (lf 9372026932528314974224)) (node (node (lf 1302559) (lf 1157562557281550418) (lf 1302559) (lf 1302559)) (node (lf 990906280989769924) (lf 891810589734125618) (lf 990906280989769924) (lf 990906280989769924)) (lf 66528440393833) (lf 7600878305864728363048)) (node (node (lf 3288670225) (lf 6124985643284297842702) (lf 3288670225) (lf 3288670225)) (lf 65427317907539) (lf 3178765) (lf 9371846811632964010042))) (node (node (node (lf 110511187435657) (lf 882794047180668942) (lf 110511187435657) (lf 110511187435657)) (node (lf 16845856947) (lf 882786897804951572) (lf 16845856947) (lf 16845856947)) (lf 1827037) (lf 3277173)) (node (node (lf 117110136283269) (lf 1157559255793827878) (lf 117110136283269) (lf 117110136283269)) (node (lf 4899528711) (lf 135247849914404) (lf 4899528711) (lf 4899528711)) (lf 1974385) (lf 7822230218754297856024)) (node (node (lf 10773132750418941878276) (lf 639585920856735752) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 7583965257) (lf 9224263857341322543172) (lf 7583965257) (lf 7583965257)) (lf 1702428837122097210) (lf 9150666016837537234984)) (node (node (lf 102266796671155) (lf 909805195020763150) (lf 102266796671155) (lf 102266796671155)) (lf 122609976533143) (lf 3490073) (lf 9372062992111659581512))) (node (node (node (lf 5167620113) (lf 945844442366623764) (lf 5167620113) (lf 5167620113)) (node (lf 12819325103) (lf 82470351699990) (lf 12819325103) (lf 12819325103)) (lf 1876163) (lf 3506557)) (node (node (lf 118208171548823) (lf 909834887673495620) (lf 118208171548823) (lf 118208171548823)) (node (lf 99135754491495030974873608) (lf 8707745999584586399782) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 9224480056519836713138) (lf 9371720694350722990108)) (node (node (lf 57727112241161) (lf 909801896485879816) (lf 57727112241161) (lf 57727112241161)) (node (lf 185823505580115) (lf 1062958370959196230) (lf 185823505580115) (lf 185823505580115)) (lf 9445872513900345131196) (lf 9371900847131911159852)) (node (node (lf 1098981675520925874) (lf 801718805977251854) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14564368585) (lf 3457321) (lf 8855419056655101018196))))) (node (node (node (node (node (lf 90117) (lf 9372062998708729348180) (lf 90117) (lf 90117)) (node (lf 30239992635415) (lf 7748524301755060109326) (lf 30239992635415) (lf 30239992635415)) (lf 67626072694859) (lf 3309875)) (node (node (lf 9887797112474236436484) (lf 1098966829697499156) (lf 9887797112474236436484) (lf 9887797112474236436484)) (node (lf 12819226783) (lf 747680008495218710) (lf 12819226783) (lf 12819226783)) (lf 16443547845) (lf 1144031966183538774)) (node (node (lf 117659959279767) (lf 1157559257807093828) (lf 117659959279767) (lf 117659959279767)) (node (lf 119310502125705) (lf 7748524314949199642662) (lf 119310502125705) (lf 119310502125705)) (lf 68727329169461) (lf 9371765730346996776988)) (node (node (lf 828759099802173576) (lf 6567788562548890320904) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1089988771796639938) (lf 945866979402203210) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 17114816759) (lf 9372080991117006307372))) (node (node (node (lf 13221568645) (lf 725157614459142152) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651925142) (lf 747678904554389524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832853205) (lf 3244363)) (node (node (lf 927837191354318991) (lf 1107974029086474262) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 2105529) (lf 891803990382395428) (lf 2105529) (lf 2105529)) (lf 62129453998121) (lf 7527046280379342618640)) (node (node (lf 12483543196) (lf 1098989370558283850) (lf 12483543196) (lf 12483543196)) (node (lf 119860593516738) (lf 1062940778773151782) (lf 119860593516738) (lf 119860593516738)) (lf 69827109511255) (lf 7527091324072197799966)) (node (node (lf 1433647) (lf 891787499989942280) (lf 1433647) (lf 1433647)) (lf 119311307415701) (lf 3293443) (lf 7822338321638029361206))) (node (node (node (lf 40133852274697) (lf 88519813693448) (lf 40133852274697) (lf 40133852274697)) (node (lf 1531963) (lf 747678908983590932) (lf 1531963) (lf 1531963)) (lf 14967038159) (lf 3178861)) (node (node (lf 10182981059645284720644) (lf 801732003941990438) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 125907840344261) (lf 1126007667169984548) (lf 125907840344261) (lf 125907840344261)) (lf 1135039063399366860) (lf 9371648634557661675544)) (node (node (lf 10671546511) (lf 141304022384744) (lf 10671546511) (lf 10671546511)) (node (lf 114912858300615) (lf 9076707909254282559538) (lf 114912858300615) (lf 114912858300615)) (lf 113643749955258445145505848) (lf 8855274917277769089064)) (node (node (lf 16174686383) (lf 9002677718788222386190) (lf 16174686383) (lf 16174686383)) (lf 52232641372183) (lf 3244303) (lf 9150666026733141884986))) (node (node (node (lf 900812294115631236) (lf 141296774479886) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8389107741) (lf 909808495569223700) (lf 8389107741) (lf 8389107741)) (lf 1810649) (lf 3424633)) (node (node (lf 954862087519248516) (lf 891810593559330866) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 963883583378350274) (lf 7305712385186817523750) (lf 963883583378350274) (lf 963883583378350274)) (lf 1153054011597390000) (lf 8855355973274968883224)) (node (node (lf 3691323431) (lf 6567707497755597504520) (lf 3691323431) (lf 3691323431)) (node (lf 16174948559) (lf 1062957271447568452) (lf 16174948559) (lf 16174948559)) (lf 1144052860663513274) (lf 9372080988917983051816)) (node (node (lf 31339638579237) (lf 7305658328797149446158) (lf 31339638579237) (lf 31339638579237)) (lf 9076770979996205891734) (lf 3408159) (lf 9371900864724097204300)))) (node (node (node (node (lf 1089541) (lf 9372081014206750490710) (lf 1089541) (lf 1089541)) (node (lf 101717107957927) (lf 9076707889463073259534) (lf 101717107957927) (lf 101717107957927)) (lf 14832853195) (lf 3178821)) (node (node (lf 17043571204103) (lf 88520752660502) (lf 17043571204103) (lf 17043571204103)) (node (lf 516145) (lf 9224119716864478986262) (lf 516145) (lf 516145)) (lf 860199) (lf 6641512492847125954576)) (node (node (lf 84628054252200188107210760) (lf 909835987185123398) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 972891882211803272) (lf 9076689888258703278118) (lf 972891882211803272) (lf 972891882211803272)) (lf 139104664576213) (lf 8855355975473992138780)) (node (node (lf 828759099802173576) (lf 7748380183268449107976) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 64327135158341) (lf 9076897073632771997770) (lf 64327135158341) (lf 64327135158341)) (lf 2105473) (lf 9371765743541136310324))) (node (node (node (lf 2617319431) (lf 88519813136392) (lf 2617319431) (lf 2617319431)) (node (lf 8120639541) (lf 909808493555646484) (lf 8120639541) (lf 8120639541)) (lf 14832804045) (lf 3162451)) (node (node (lf 3288473615) (lf 97867339808804) (lf 3288473615) (lf 3288473615)) (node (lf 9445588753034933305504) (lf 1062940778772611108) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68727060930605) (lf 7379517363785671557136)) (node (node (lf 14631256222) (lf 1157562556744679498) (lf 14631256222) (lf 14631256222)) (node (lf 7315497035) (lf 9003074048749571244070) (lf 7315497035) (lf 7315497035)) (lf 7986667575) (lf 9372080983420424912926)) (node (node (lf 12819226791) (lf 1062924286098735112) (lf 12819226791) (lf 12819226791)) (lf 8117540287063797563540) (lf 3416479) (lf 9371909859828724056118))) (node (node (node (lf 79791760605869319544422404) (lf 1107974028146950152) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16845873339) (lf 9224119715764967358484) (lf 16845873339) (lf 16845873339)) (lf 14966972575) (lf 3285391)) (node (node (lf 117108525703317) (lf 909818394999078950) (lf 117108525703317) (lf 117108525703317)) (node (lf 8412670172896167502018) (lf 1062960569982205988) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1135037413527748780) (lf 7822131139562495524888)) (node (node (lf 270365) (lf 1157562559563251828) (lf 270365) (lf 270365)) (node (lf 113813078204559) (lf 1098976173398753330) (lf 113813078204559) (lf 113813078204559)) (lf 1153058410315055288) (lf 9371846801737359360040)) (node (node (lf 16174686377) (lf 6567716508253387145230) (lf 16174686377) (lf 16174686377)) (lf 135804250415303) (lf 3293461) (lf 9371864833728054919240))) (node (node (node (lf 614411) (lf 747686058761961492) (lf 614411) (lf 614411)) (node (lf 12685058221) (lf 1098959680724336660) (lf 12685058221) (lf 12685058221)) (lf 1777873) (lf 3187075)) (node (node (lf 47830836387863) (lf 97867340251186) (lf 47830836387863) (lf 47830836387863)) (node (lf 1646665) (lf 9002812839971183280166) (lf 1646665) (lf 1646665)) (lf 16443662515) (lf 9372026936926361485336)) (node (node (lf 100617059377319) (lf 9002677715489687502856) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174948553) (lf 9076897070334237114436) (lf 16174948553) (lf 16174948553)) (lf 2072701) (lf 7600977387255553949740)) (node (node (lf 64324987297813) (lf 8707610878401625505806) (lf 64324987297813) (lf 64324987297813)) (lf 8120901717) (lf 3227941) (lf 9298239989218691383372)))) (node (node (node (node (lf 4630585349) (lf 9298276025712291807322) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669463) (lf 1098956382189453326) (lf 135802102669463) (lf 135802102669463)) (lf 14967070931) (lf 3342661)) (node (node (lf 43433863553039) (lf 891801246972297238) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564849) (lf 909809595080851478) (lf 1564849) (lf 1564849)) (lf 8121098345) (lf 9371630615761105649680)) (node (node (lf 101715094446217) (lf 141300532576326) (lf 101715094446217) (lf 101715094446217)) (node (lf 12175256455500821782538) (lf 8707773021182350671910) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 139104664330421) (lf 9372026939125384740892)) (node (node (lf 1425580) (lf 9076545756577952743432) (lf 1425580) (lf 1425580)) (node (lf 102762974726248130400518164) (lf 1099008059235991656) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105597) (lf 8855355988668131672116))) (node (node (node (lf 4764852231) (lf 882794046778015752) (lf 4764852231) (lf 4764852231)) (node (lf 12416639145) (lf 1098959680723779604) (lf 12416639145) (lf 12416639145)) (lf 14832738461) (lf 3293523)) (node (node (lf 936845490254913678) (lf 141300800765988) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1728707) (lf 891810587452260388) (lf 1728707) (lf 1728707)) (lf 1639378441399271468) (lf 7600977371862391160848)) (node (node (lf 12684861589) (lf 1157554860700041298) (lf 12684861589) (lf 12684861589)) (node (lf 130305886871749) (lf 9224480013630762303526) (lf 130305886871749) (lf 130305886871749)) (lf 1117028513516011702) (lf 8855247895680004816936)) (node (node (lf 1433743) (lf 9076897037348888281096) (lf 1433743) (lf 1433743)) (lf 9003002018649834291348) (lf 3178761) (lf 8043681238323460374586))) (node (node (node (lf 110511187370117) (lf 88520215789582) (lf 110511187370117) (lf 110511187370117)) (node (lf 16845889723) (lf 9224173758960495902740) (lf 16845889723) (lf 16845889723)) (lf 761945) (lf 3506545)) (node (node (lf 99516339626117) (lf 141298385092646) (lf 99516339626117) (lf 99516339626117)) (node (lf 8412670172895966150788) (lf 1098993765584617508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17047617710) (lf 7895963151853741735960)) (node (node (lf 1319065) (lf 6124958618387998687240) (lf 1319065) (lf 1319065)) (node (lf 13893165199) (lf 891820485338775620) (lf 13893165199) (lf 13893165199)) (lf 69827377979451) (lf 8855419032465845207080)) (node (node (lf 168229171806259) (lf 9224047654872394416142) (lf 168229171806259) (lf 168229171806259)) (lf 118211661586583) (lf 3375385) (lf 9371927884122838220872))) (node (node (node (lf 1946296325) (lf 1157533965818052628) (lf 1946296325) (lf 1946296325)) (node (lf 4228341815) (lf 801723200399769622) (lf 4228341815) (lf 4228341815)) (lf 1712289) (lf 3342715)) (node (node (lf 47832447049751) (lf 1157562555134066738) (lf 47832447049751) (lf 47832447049751)) (node (lf 57729259986953) (lf 7453367402570055188518) (lf 57729259986953) (lf 57729259986953)) (lf 16846315731) (lf 7895918118056491204636)) (node (node (lf 1384489) (lf 747672307484622856) (lf 1384489) (lf 1384489)) (node (lf 50033618231379) (lf 9076707920249398837318) (lf 50033618231379) (lf 50033618231379)) (lf 139105067245805) (lf 9150503889449974857772)) (node (node (lf 134702591025301) (lf 7231925395697705566222) (lf 134702591025301) (lf 134702591025301)) (lf 14564384969) (lf 3162407) (lf 9372081008709192351820)))) (node (node (node (node (lf 2483200005) (lf 9372081028500401651824) (lf 2483200005) (lf 2483200005)) (node (lf 135801968418967) (lf 6124994653782087483412) (lf 135801968418967) (lf 135801968418967)) (lf 9224371956933029675210) (lf 3457353)) (node (node (lf 113811198828687) (lf 141297311350806) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548449) (lf 1098960780235964438) (lf 1548449) (lf 1548449)) (lf 8121032745) (lf 9371648630159615164432)) (node (node (lf 12550660253) (lf 1126008769299300422) (lf 12550660253) (lf 12550660253)) (node (lf 120410416455883) (lf 8707809049979369701414) (lf 120410416455883) (lf 120410416455883)) (lf 9298262528114529304756) (lf 7379454321087469649950)) (node (node (lf 7315234853) (lf 9002812823478508863496) (lf 7315234853) (lf 7315234853)) (lf 121510330785941) (lf 3187075) (lf 9372026952319524274228))) (node (node (node (lf 1122313) (lf 909815644542287880) (lf 1122313) (lf 1122313)) (node (lf 12416622745) (lf 7231871355800711905300) (lf 12416622745) (lf 12416622745)) (lf 6376054815) (lf 3318163)) (node (node (lf 15944596496389) (lf 141303619682340) (lf 15944596496389) (lf 15944596496389)) (node (lf 1459208065542299652) (lf 945863679390810148) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 139104127590605) (lf 9372062961325334003728)) (node (node (lf 10551816850933027094542) (lf 141303082745960) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1062970472298815690) (lf 9002902918560800620594) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 66528440393817) (lf 7896026211044618059816)) (node (node (lf 7583703081) (lf 6567707501054132387854) (lf 7583703081) (lf 7583703081)) (lf 52232641470487) (lf 3244301) (lf 8043699252721969889338))) (node (node (node (lf 110512261177481) (lf 891801246435426318) (lf 110512261177481) (lf 110512261177481)) (node (lf 16845856947) (lf 9076680871163843870740) (lf 16845856947) (lf 16845856947)) (lf 1827033) (lf 3309941)) (node (node (lf 810733705035423876) (lf 1107976778603741222) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 5839118407) (lf 137447141605412) (lf 5839118407) (lf 5839118407)) (lf 13577380161132188991568) (lf 7379517368183718068248)) (node (node (lf 1315075283132653572) (lf 9076437670186895654920) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 5436416017) (lf 909834883848290372) (lf 5436416017) (lf 5436416017)) (lf 1702429936633724986) (lf 9298239969427482083368)) (node (node (lf 133053122248883) (lf 945833992576598030) (lf 133053122248883) (lf 133053122248883)) (lf 135804116066455) (lf 3391773) (lf 9372081006510169096264))) (node (node (node (lf 5167751185) (lf 1157540562887917588) (lf 5167751185) (lf 5167751185)) (node (lf 17114325179) (lf 7231871356900223533078) (lf 17114325179) (lf 17114325179)) (lf 1990851) (lf 3383707)) (node (node (lf 118209782161559) (lf 1157536168062566468) (lf 118209782161559) (lf 118209782161559)) (node (lf 99135754527527676485861384) (lf 9002893904764476096550) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2007157) (lf 7527082315773431414812)) (node (node (lf 57727112224777) (lf 945830694041714696) (lf 57727112224777) (lf 57727112224777)) (node (lf 185823505596499) (lf 1098987168515031110) (lf 185823505596499) (lf 185823505596499)) (lf 9445872513900345000124) (lf 9371909854331165917228)) (node (node (lf 1098979476296319124) (lf 7305793436785970806798) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16711885001) (lf 3522857) (lf 9150566961834990714964))))) (node (node (node (node (node (lf 90119) (lf 9372081013107238862932) (lf 90119) (lf 90119)) (node (lf 65424633258023) (lf 891790798524825614) (lf 65424633258023) (lf 65424633258023)) (lf 121510733439179) (lf 3326259)) (node (node (lf 9887797121270329458692) (lf 1157559254585868308) (lf 9887797121270329458692) (lf 9887797121270329458692)) (node (lf 17114325167) (lf 8707610882799672016918) (lf 17114325167) (lf 17114325167)) (lf 134156258156740) (lf 1144046259834699888)) (node (node (lf 1253401) (lf 1157560357318737988) (lf 1253401) (lf 1253401)) (node (lf 972891882211819716) (lf 891803992664358950) (lf 972891882211819716) (lf 972891882211819716)) (lf 1675407239156768820) (lf 7527172387765978988572)) (node (node (lf 101166882300070) (lf 7231871349203642138632) (lf 101166882300070) (lf 101166882300070)) (node (lf 1089990970819895490) (lf 1062960569982451786) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 140204578889919) (lf 7600977388355065577518))) (node (node (node (lf 13221666949) (lf 725160912994074632) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651826838) (lf 801722100888141844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832853197) (lf 3260747)) (node (node (lf 113261375897743) (lf 1157560354231730198) (lf 113261375897743) (lf 113261375897743)) (node (lf 1450145) (lf 909818389160312868) (lf 1450145) (lf 1450145)) (lf 66527500509225) (lf 9371720687753653223440)) (node (node (lf 14631026844) (lf 1157559258209747018) (lf 14631026844) (lf 14631026844)) (node (lf 1679437) (lf 1098969576328986662) (lf 1679437) (lf 1679437)) (lf 69827109511223) (lf 7600977379558972555294)) (node (node (lf 11879702695) (lf 909801898499457032) (lf 11879702695) (lf 11879702695)) (lf 121510330671253) (lf 3318163) (lf 7896125297933001785398))) (node (node (node (lf 40134926082057) (lf 141296371826696) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685107379) (lf 8707610881700160389140) (lf 12685107379) (lf 12685107379)) (lf 17114587351) (lf 3244397)) (node (node (lf 10182981059645553156100) (lf 882796797234806822) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 112713432342661) (lf 108858631045156) (lf 112713432342661) (lf 112713432342661)) (lf 1135039063399366828) (lf 6198817661073102192664)) (node (node (lf 14966579343) (lf 1157560360003092588) (lf 14966579343) (lf 14966579343)) (node (lf 14027448519) (lf 945853785262669874) (lf 14027448519) (lf 14027448519)) (lf 113643749955257345633878072) (lf 9150422822457658785832)) (node (node (lf 11879686313) (lf 9076464695083194810382) (lf 11879686313) (lf 11879686313)) (lf 65427317907479) (lf 3440913) (lf 9298239979323086733370))) (node (node (node (lf 900812294652502148) (lf 1157559254183215118) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12685107381) (lf 9002920916466635718676) (lf 12685107381) (lf 12685107381)) (lf 1810641) (lf 3449251)) (node (node (lf 1237015) (lf 909824992068845618) (lf 1237015) (lf 1237015)) (node (lf 113263121064130) (lf 7453286337776762372134) (lf 113263121064130) (lf 113263121064130)) (lf 16577896691) (lf 7896134288639582126104)) (node (node (lf 2751782919) (lf 7231790284410349322248) (lf 2751782919) (lf 2751782919)) (node (lf 14027448465) (lf 1098986069003403332) (lf 14027448465) (lf 14027448465)) (lf 1144052860663316666) (lf 7527082324569524437036)) (node (node (lf 29140480991253) (lf 7453232281387094294542) (lf 29140480991253) (lf 29140480991253)) (lf 9076798002144061472918) (lf 3440927) (lf 8855419052257054507084)))) (node (node (node (node (lf 73733) (lf 9150666044325327929434) (lf 73733) (lf 73733)) (node (lf 101717107957911) (lf 945833994053369870) (lf 101717107957911) (lf 101717107957911)) (lf 16846135515) (lf 3227973)) (node (node (lf 43431850270727) (lf 747686058896179222) (lf 43431850270727) (lf 43431850270727)) (node (lf 466993) (lf 7748515298953851863062) (lf 466993) (lf 466993)) (lf 974919) (lf 7526956208386795044880)) (node (node (lf 84628054252200188107194376) (lf 945864784204152902) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1663051) (lf 9224263840848648126502) (lf 1663051) (lf 1663051)) (lf 139104664576181) (lf 9371900838335818137628)) (node (node (lf 101166882300040) (lf 747672311913824264) (lf 101166882300040) (lf 101166882300040)) (node (lf 46734814781461) (lf 1062964968028962898) (lf 46734814781461) (lf 46734814781461)) (lf 1056893) (lf 8855337974269622157364))) (node (node (node (lf 4764803079) (lf 747686057956655112) (lf 4764803079) (lf 4764803079)) (node (lf 8120639529) (lf 945837291111481364) (lf 8120639529) (lf 8120639529)) (lf 16980353237) (lf 3195219)) (node (node (lf 5435957263) (lf 107762944606244) (lf 5435957263) (lf 5435957263)) (node (lf 1614019) (lf 1098969576328445988) (lf 1614019) (lf 1614019)) (lf 62129722466349) (lf 7527091316375616405520)) (node (node (lf 1286173) (lf 115459526295634) (lf 1286173) (lf 1286173)) (node (lf 7315497029) (lf 9076861025044543668262) (lf 7315497029) (lf 7315497029)) (lf 140204310192311) (lf 7527046293573482151976)) (node (node (lf 11745419407) (lf 1098953083654569992) (lf 11745419407) (lf 11745419407)) (lf 9003002018649834406036) (lf 3449251) (lf 9372026953419035902006))) (node (node (node (lf 84122371432581) (lf 1157562552315494408) (lf 84122371432581) (lf 84122371432581)) (node (lf 16845873339) (lf 7305712375291212873748) (lf 16845873339) (lf 16845873339)) (lf 17114587295) (lf 3408241)) (node (node (lf 99516071190661) (lf 1157536166049300518) (lf 99516071190661) (lf 99516071190661)) (node (lf 7822338331541218279556) (lf 1098989367538040868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16174932143) (lf 7895918115857467949080)) (node (node (lf 270361) (lf 1157562559697469558) (lf 270361) (lf 270361)) (node (lf 13893197967) (lf 1107983372787712050) (lf 13893197967) (lf 13893197967)) (lf 1153058410180837560) (lf 9298077839840896450600)) (node (node (lf 1466419) (lf 7453160223793056235534) (lf 1466419) (lf 1466419)) (lf 119311441649815) (lf 3326229) (lf 9371900862525073948744))) (node (node (node (lf 5033287691) (lf 1157516373631746068) (lf 5033287691) (lf 5033287691)) (node (lf 16980091061) (lf 1107966880113295380) (lf 16980091061) (lf 16980091061)) (lf 2105561) (lf 3219847)) (node (node (lf 30238247673863) (lf 1157554858552557618) (lf 30238247673863) (lf 30238247673863)) (node (lf 44535120453701) (lf 9076599816266155704358) (lf 44535120453701) (lf 44535120453701)) (lf 16846348531) (lf 9372062965723380514840)) (node (node (lf 11678318759) (lf 9076464691784659927048) (lf 11678318759) (lf 11678318759)) (node (lf 14027399313) (lf 9224480030123436720196) (lf 14027399313) (lf 14027399313)) (lf 68727732084845) (lf 7822338316140471222316)) (node (node (lf 101716973740181) (lf 9002758783581515202574) (lf 101716973740181) (lf 101716973740181)) (lf 8120901705) (lf 3260709) (lf 9372026965513663807564)))) (node (node (node (node (lf 172037) (lf 9372063002007264231514) (lf 172037) (lf 172037)) (node (lf 105015642841255) (lf 1107963581578412046) (lf 105015642841255) (lf 105015642841255)) (lf 14698569931) (lf 3342663)) (node (node (lf 81604190059559036492267526) (lf 909815645481811990) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1564833) (lf 9076707893861119770646) (lf 1564833) (lf 1564833)) (lf 7584161865) (lf 6641530507245635469328)) (node (node (lf 7969822190145161576596) (lf 1157554859894734918) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1486230763086635018) (lf 9002920926362240368678) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 9298276040563618513108) (lf 9372062967922403770396)) (node (node (lf 1523884) (lf 9224119709167897591816) (lf 1523884) (lf 1523884)) (node (lf 119311307530437) (lf 1108015258624950376) (lf 119311307530437) (lf 119311307530437)) (lf 2105593) (lf 9371864822732938641460))) (node (node (node (lf 2617434119) (lf 1157532865501102088) (lf 2617434119) (lf 2617434119)) (node (lf 12416639129) (lf 1107966880112738324) (lf 12416639129) (lf 12416639129)) (lf 6376087639) (lf 3342675)) (node (node (lf 7674638256168252850312) (lf 115459526115364) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1613893) (lf 97863514603556) (lf 1613893) (lf 1613893)) (lf 132507057823917) (lf 9371864802941729341456)) (node (node (lf 14832345237) (lf 1108000967859552338) (lf 14832345237) (lf 14832345237)) (node (lf 130306960629963) (lf 882803390479368242) (lf 130306960629963) (lf 130306960629963)) (lf 1144050661371592886) (lf 9150395800859894513704)) (node (node (lf 11745419407) (lf 9224479997138087886856) (lf 11745419407) (lf 11745419407)) (lf 1761367) (lf 3211529) (lf 8855337977568157040698))) (node (node (node (lf 110512261111941) (lf 747686058359308302) (lf 110512261111941) (lf 110512261111941)) (node (lf 16845889723) (lf 7305793440084505690132) (lf 16845889723) (lf 16845889723)) (lf 729169) (lf 3539313)) (node (node (lf 117108525670533) (lf 1157554857747251238) (lf 117108525670533) (lf 117108525670533)) (node (lf 1630279) (lf 129749620686884) (lf 1630279) (lf 1630279)) (lf 16107815086) (lf 7527046284777389129752)) (node (node (lf 1319057) (lf 6567680476157833232392) (lf 1319057) (lf 1319057)) (node (lf 8191291231262545068174) (lf 9002902928456405270596) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727731871803) (lf 9298140890235679752232)) (node (node (lf 102816619602099) (lf 747675606019506190) (lf 102816619602099) (lf 102816619602099)) (lf 135804116164759) (lf 3408153) (lf 9298239987019668127816))) (node (node (node (lf 5167521797) (lf 909815645347594260) (lf 5167521797) (lf 5167521797)) (node (lf 4228309023) (lf 909809593067274262) (lf 4228309023) (lf 4228309023)) (lf 9445732885817342951584) (lf 3391869)) (node (node (lf 10256777044238889312262) (lf 891820489163980868) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 57729259970569) (lf 7748515307749944885286) (lf 57729259970569) (lf 57729259970569)) (lf 16846315699) (lf 7527046286976412385308)) (node (node (lf 22542605918217) (lf 801715503818375176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1522266157846528083) (lf 9224281872839343685702) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 139105067245757) (lf 9298077842039919706156)) (node (node (lf 134702859460757) (lf 7453286324582622838798) (lf 134702859460757) (lf 134702859460757)) (lf 16711885015) (lf 3211559) (lf 9372026966613175435342)))) (node (node (node (node (lf 4630683653) (lf 9372081032898448162936) (lf 4630683653) (lf 4630683653)) (node (lf 135801968320663) (lf 7231799298206673846292) (lf 135801968320663) (lf 135801968320663)) (lf 8389369941) (lf 3490121)) (node (node (lf 95668115996815) (lf 1062938032812687382) (lf 95668115996815) (lf 95668115996815)) (node (lf 2105533) (lf 1107967979624923158) (lf 2105533) (lf 2105533)) (lf 7047028777) (lf 7526983229984559317008)) (node (node (lf 14698143901) (lf 1157540566511796298) (lf 14698143901) (lf 14698143901)) (node (lf 981897982156300482) (lf 9002956955159259398182) (lf 981897982156300482) (lf 981897982156300482)) (lf 9298276040562678857908) (lf 7895963155152276619294)) (node (node (lf 15906250925) (lf 7453367386077380771848) (lf 15906250925) (lf 15906250925)) (lf 134704470319301) (lf 3195139) (lf 9372062981116543303732))) (node (node (node (lf 13745036271623) (lf 1157536164036034568) (lf 13745036271623) (lf 13745036271623)) (node (lf 16711622837) (lf 7305658332095684329492) (lf 16711622837) (lf 16711622837)) (lf 14967070935) (lf 3408225)) (node (node (lf 29139004497941) (lf 141303753916452) (lf 29139004497941) (lf 29139004497941)) (node (lf 1459212463588810756) (lf 107759119400996) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 139104127590573) (lf 9372080975723843518480)) (node (node (lf 10551960966121102950414) (lf 141303619682408) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1062970472298815684) (lf 9076689894855773044786) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 66528440393785) (lf 9371765736944066543656)) (node (node (lf 7583703057) (lf 7305577264003856629774) (lf 7583703057) (lf 7583703057)) (lf 65426781003847) (lf 3293453) (lf 9298077849736501100602))) (node (node (node (lf 110512261243017) (lf 909815644944941070) (lf 110512261243017) (lf 110512261243017)) (node (lf 2056379) (lf 7748524305053594992660) (lf 2056379) (lf 2056379)) (lf 1827025) (lf 3342709)) (node (node (lf 954848893111279748) (lf 1157560355305472038) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 5839052807) (lf 1108019656671526948) (lf 5839052807) (lf 5839052807)) (lf 13577380161131920359472) (lf 7527091320773662916632)) (node (node (lf 1315079681179164676) (lf 9224011622776840503304) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 7583965201) (lf 9002920942854914785348) (lf 7583965201) (lf 7583965201)) (lf 139105067032763) (lf 9372026945722454507560)) (node (node (lf 133053390684339) (lf 78072305188878) (lf 133053390684339) (lf 133053390684339)) (lf 9076798002144061571270) (lf 3440925) (lf 7896161338824648720460))) (node (node (node (lf 5167620101) (lf 88520618999828) (lf 5167620101) (lf 5167620101)) (node (lf 12819292335) (lf 7305658333195195957270) (lf 12819292335) (lf 12819292335)) (lf 16242213058) (lf 1144021519950659638)) (node (node (lf 100066162573463) (lf 945863684692525124) (lf 100066162573463) (lf 100066162573463)) (node (lf 114912455614661) (lf 9076680881059448520742) (lf 114912455614661) (lf 114912455614661)) (lf 68727597867093) (lf 7822230220953321111580)) (node (node (lf 89464347826477860678582280) (lf 74773770305544) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410953392339) (lf 1107994367903989830) (lf 120410953392339) (lf 120410953392339)) (lf 9445872513899808129212) (lf 9150666019036560490540)) (node (node (lf 1098981675319574676) (lf 882783599270068238) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 14564270233) (lf 3162419) (lf 9298239993616737894484))))) (node (node (node (node (node (lf 141837671120900) (lf 9372026971011221946454) (lf 141837671120900) (lf 141837671120900)) (node (lf 65424633258007) (lf 9224263827654508593166) (lf 65424633258007) (lf 65424633258007)) (lf 138003542139091) (lf 3350935)) (node (node (lf 9887797121271134765060) (lf 1107974028952256532) (lf 9887797121271134765060) (lf 9887797121271134765060)) (node (lf 17114325151) (lf 9002758787979561713686) (lf 17114325151) (lf 17114325151)) (lf 974953) (lf 1144050657881211000)) (node (node (lf 13745439023113) (lf 1126007669787672644) (lf 13745439023113) (lf 13745439023113)) (node (lf 7969930299079227113608) (lf 8707755006783841157158) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1675405039931916340) (lf 9371846795140289593372)) (node (node (lf 96768366002312) (lf 7305658325498614562824) (lf 96768366002312) (lf 96768366002312)) (node (lf 1089990970954113218) (lf 1098989367538286666) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 17114816703) (lf 7896125293534955274286))) (node (node (node (lf 1006706695) (lf 1157506477221642248) (lf 1006706695) (lf 1006706695)) (node (lf 3825655833) (lf 882786895388770324) (lf 3825655833) (lf 3825655833)) (lf 16980353243) (lf 3293515)) (node (node (lf 1187857) (lf 1157562553255018518) (lf 1187857) (lf 1187857)) (node (lf 2105521) (lf 945847186716147748) (lf 2105521) (lf 2105521)) (lf 1941613) (lf 7527082309176361648144)) (node (node (lf 119859250970780) (lf 1107996569813041226) (lf 119859250970780) (lf 119859250970780)) (node (lf 59928551710789) (lf 1107976775717945382) (lf 59928551710789) (lf 59928551710789)) (lf 66528440148023) (lf 7822338308443889827870)) (node (node (lf 1450159) (lf 9076707886164538376200) (lf 1450159) (lf 1450159)) (lf 134704470204565) (lf 3326211) (lf 9371900852629469298742))) (node (node (node (lf 79790579942186610048679940) (lf 1157554855733985288) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 138001394393267) (lf 9002758786880050085908) (lf 138001394393267) (lf 138001394393267)) (lf 14967038111) (lf 3309933)) (node (node (lf 86321931657349) (lf 891803996489564198) (lf 86321931657349) (lf 86321931657349)) (node (lf 117111478853765) (lf 1098987168514752548) (lf 117111478853765) (lf 117111478853765)) (lf 1080994217999302828) (lf 6641539518842936737816)) (node (node (lf 8191210140627843072142) (lf 1157562559026380908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 122609439695047) (lf 9002956961756329164850) (lf 122609439695047) (lf 122609439695047)) (lf 136905775554745) (lf 9297996775047603634216)) (node (node (lf 11879686289) (lf 9224038647673139658766) (lf 11879686289) (lf 11879686289)) (lf 65426780905495) (lf 3178773) (lf 9298276008120105762874))) (node (node (node (lf 900812294652559497) (lf 725162013311025172) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12685107373) (lf 9076707892761608142868) (lf 12685107373) (lf 12685107373)) (lf 2105565) (lf 3473785)) (node (node (lf 17044108140551) (lf 1157536166854606898) (lf 17044108140551) (lf 17044108140551)) (node (lf 117661167575234) (lf 7748434242956652068902) (lf 117661167575234) (lf 117661167575234)) (lf 16846332147) (lf 9371909843336049639448)) (node (node (lf 3691307015) (lf 7748299118475156291592) (lf 3691307015) (lf 3691307015)) (node (lf 14027432137) (lf 1107993268392362052) (lf 14027432137) (lf 14027432137)) (lf 1135045111048782010) (lf 8855247897879028072492)) (node (node (lf 64324987412517) (lf 7748380186566983991310) (lf 64324987412517) (lf 64324987412517)) (lf 9076798001593970114710) (lf 3178789) (lf 9298140910026889052236)))) (node (node (node (node (lf 1409359877) (lf 9298239996915272777818) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669491) (lf 9076743918260092289038) (lf 135802102669491) (lf 135802102669491)) (lf 122610245066955) (lf 3260741)) (node (node (lf 25840603766799) (lf 801729254424723478) (lf 25840603766799) (lf 25840603766799)) (node (lf 96718788214909369626001440) (lf 882787997316579350) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 974887) (lf 7822104113566684741648)) (node (node (lf 84122774184073) (lf 1157540566243360838) (lf 84122774184073) (lf 84122774184073)) (node (lf 50033081294923) (lf 7748542329347709157414) (lf 50033081294923) (lf 50033081294923)) (lf 136905641205941) (lf 8043744272225569259548)) (node (node (lf 12550791341) (lf 8707610875103090622472) (lf 12550791341) (lf 12550791341)) (node (lf 64327135158293) (lf 1098993765584797778) (lf 64327135158293) (lf 64327135158293)) (lf 1056881) (lf 9150485879449511854132))) (node (node (node (lf 1543626759) (lf 1157516372826439688) (lf 1543626759) (lf 1543626759)) (node (lf 8120639513) (lf 81370840072212) (lf 8120639513) (lf 8120639513)) (lf 14832803997) (lf 3227987)) (node (node (lf 5435957257) (lf 108862456250404) (lf 5435957257) (lf 5435957257)) (node (lf 1630403) (lf 1107976775717404708) (lf 1630403) (lf 1630403)) (lf 68726792233005) (lf 9371765723749927010320)) (node (node (lf 6241361941) (lf 141301337882706) (lf 6241361941) (lf 6241361941)) (node (lf 114912724082885) (lf 9076897053841562697766) (lf 114912724082885) (lf 114912724082885)) (lf 1144050661371822294) (lf 7379508369780556333096)) (node (node (lf 1433767) (lf 1107960283043528712) (lf 1433767) (lf 1433767)) (lf 9002984002601856041108) (lf 3514795) (lf 9372062982216054931510))) (node (node (node (lf 110510650499205) (lf 725160913396727822) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819325107) (lf 7748434233061047418900) (lf 12819325107) (lf 12819325107)) (lf 778329) (lf 3441009)) (node (node (lf 117108257235077) (lf 945847192018108454) (lf 117108257235077) (lf 117108257235077)) (node (lf 8412634141899923931268) (lf 1107996566926999588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114456239) (lf 6715371531134182948888)) (node (node (lf 1319071) (lf 5460875831733246869512) (lf 1319071) (lf 1319071)) (node (lf 14966972615) (lf 1125997771565629490) (lf 14966972615) (lf 14966972615)) (lf 2056315) (lf 9371864816135868874792)) (node (node (lf 168228903354419) (lf 7748308128972945932302) (lf 168228903354419) (lf 168228903354419)) (lf 122609976631495) (lf 3277079) (lf 9371909869724328706120))) (node (node (node (lf 1946296331) (lf 801729254290505748) (lf 1946296331) (lf 1946296331)) (node (lf 12684992669) (lf 1125981278891212820) (lf 12684992669) (lf 12684992669)) (lf 1777825) (lf 3244411)) (node (node (lf 47832447000599) (lf 1157559256599134258) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729259987013) (lf 9224173768856100552742) (lf 57729259987013) (lf 57729259987013)) (lf 16577880275) (lf 9372080980121890029592)) (node (node (lf 12215189671) (lf 6124994647185017716744) (lf 12215189671) (lf 12215189671)) (node (lf 16174948497) (lf 909835983359918150) (lf 16174948497) (lf 16174948497)) (lf 114852675792889672658288700) (lf 8043699245025388494892)) (node (node (lf 103915996995733) (lf 9076545759876487626766) (lf 103915996995733) (lf 103915996995733)) (lf 8120901657) (lf 3309861) (lf 9298276018015710412876)))) (node (node (node (node (lf 303109) (lf 9298276037806919712880) (lf 303109) (lf 303109)) (node (lf 100617327796375) (lf 1125977980356329486) (lf 100617327796375) (lf 100617327796375)) (lf 16846119123) (lf 3375433)) (node (node (lf 81605370723237347941498886) (lf 945844442500841494) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 2105535) (lf 9002956946363166375958) (lf 2105535) (lf 2105535)) (lf 7584161833) (lf 6715317483540607893520)) (node (node (lf 7969822190145161576584) (lf 1157559257941311558) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1486237360156401674) (lf 9076707902657212792870) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 9298276040563618513076) (lf 9372080982320913285148)) (node (node (lf 1523886) (lf 7453286321284087955464) (lf 1523886) (lf 1523886)) (node (lf 121510330785989) (lf 1108019656671527016) (lf 121510330785989) (lf 121510330785989)) (lf 2105585) (lf 9150539922645040398388))) (node (node (node (lf 4764917767) (lf 891801246032773128) (lf 4764917767) (lf 4764917767)) (node (lf 16711622839) (lf 1125981278890655764) (lf 16711622839) (lf 16711622839)) (lf 6376087631) (lf 3391829)) (node (node (lf 936845490254913672) (lf 10805379108) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1459212463857270853) (lf 891820483057057828) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 139104396091565) (lf 8043744265628499492880)) (node (node (lf 990895282853224596) (lf 1157560358258262098) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8707854109071898132676) (lf 9224254840246463135794) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1144050111280234678) (lf 7379517376979811090472)) (node (node (lf 3288719377) (lf 5534689832924518449166) (lf 3288719377) (lf 3288719377)) (lf 48934106587159) (lf 3326217) (lf 9298059835337991585850))) (node (node (node (lf 92919001391241) (lf 801729253887852558) (lf 92919001391241) (lf 92919001391241)) (node (lf 1532083) (lf 7453367392674450538516) (lf 1532083) (lf 1532083)) (lf 106390194915959185433296928) (lf 3178869)) (node (node (lf 117110136348821) (lf 1098969579348983846) (lf 117110136348821) (lf 117110136348821)) (node (lf 5839069255) (lf 134148204068900) (lf 5839069255) (lf 5839069255)) (lf 17047339182) (lf 9371720692151699734552)) (node (node (lf 29140078370853) (lf 7453124191697502322696) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583965261) (lf 9076689904751377694788) (lf 7583965261) (lf 7583965261)) (lf 69827243499579) (lf 9371927866530652176424)) (node (node (lf 133603213615283) (lf 801718802353258510) (lf 133603213615283) (lf 133603213615283)) (lf 135804653068487) (lf 3424537) (lf 9372026963314640552008))) (node (node (node (lf 3020136465) (lf 1157536164841340948) (lf 3020136465) (lf 3020136465)) (node (lf 12819325111) (lf 945838390623109142) (lf 12819325111) (lf 12819325111)) (lf 1990885) (lf 3416479)) (node (node (lf 100615985504407) (lf 1157533969039278148) (lf 100615985504407) (lf 100615985504407)) (node (lf 99135754527527676485877828) (lf 882796793409601574) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16309182643) (lf 8855211860285916020764)) (node (node (lf 57727112241189) (lf 882780298319003656) (lf 57727112241189) (lf 57727112241189)) (node (lf 185823237144659) (lf 945864780378947654) (lf 185823237144659) (lf 185823237144659)) (lf 139105067180221) (lf 9371864818334892130348)) (node (node (lf 846777897163571348) (lf 7748434229762512535566) (lf 846777897163571348) (lf 846777897163571348)) (lf 14564384921) (lf 3309863) (lf 9371909876321398472788)))) (node (node (node (node (lf 4630814725) (lf 17247830049) (lf 4630814725) (lf 4630814725)) (node (lf 7010591510958326464662) (lf 7748308132271480815636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241755165) (lf 3162443)) (node (node (lf 113260302041231) (lf 1157554856673509398) (lf 113260302041231) (lf 113260302041231)) (node (lf 1515697) (lf 801731996492808228) (lf 1515697) (lf 1515697)) (lf 66528037642313) (lf 7895918111459421437968)) (node (node (lf 14698373277) (lf 141300801011786) (lf 14698373277) (lf 14698373277)) (node (lf 113263389532354) (lf 9076743931454231822374) (lf 113263389532354) (lf 113263389532354)) (lf 2023543) (lf 7527046288075924013086)) (node (node (lf 15906349229) (lf 882780300735184904) (lf 15906349229) (lf 15906349229)) (lf 117112149942421) (lf 3227907) (lf 9372080995515052818484))) (node (node (node (lf 22541129293831) (lf 945844441561317384) (lf 22541129293831) (lf 22541129293831)) (node (lf 16711622825) (lf 7453232284685629177876) (lf 16711622825) (lf 16711622825)) (lf 14967070927) (lf 3440993)) (node (node (lf 46731190542357) (lf 137449758998564) (lf 46731190542357) (lf 46731190542357)) (node (lf 1459212463857246212) (lf 1098986069003108388) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 130307497500845) (lf 7526974227183351070744)) (node (node (lf 10551960982613844549654) (lf 135250735710312) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1695823) (lf 7748542335944778924082) (lf 1695823) (lf 1695823)) (lf 113643749955258445950943320) (lf 7379535391378320605224)) (node (node (lf 11879702701) (lf 7748299121773691174926) (lf 11879702701) (lf 11879702701)) (lf 47834326425623) (lf 3326221) (lf 8855419042361449857082))) (node (node (node (lf 756688309946753156) (lf 945844441963970574) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8389107765) (lf 891794097059708948) (lf 8389107765) (lf 8389107765)) (lf 2105567) (lf 3252619)) (node (node (lf 954862087519273109) (lf 1157562554328760358) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12027664488512367419398) (lf 1126034055449444388) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 111225898279994892218925104) (lf 9371765728147973521432)) (node (node (lf 1315079681447600132) (lf 666607514057605128) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14027448525) (lf 9076707919149887209540) (lf 14027448525) (lf 14027448525)) (lf 138005018534075) (lf 9298275998224501112872)) (node (node (lf 133053390700723) (lf 6567788565847425204238) (lf 133053390700723) (lf 133053390700723)) (lf 8191327264458147414166) (lf 3490077) (lf 8855392030659290234956))) (node (node (node (lf 5167751197) (lf 141297177133076) (lf 5167751197) (lf 5167751197)) (node (lf 12819292319) (lf 7453232285785140805654) (lf 12819292319) (lf 12819292319)) (lf 16443613413) (lf 954875284275494988)) (node (node (lf 117658348617879) (lf 141300398358596) (lf 117658348617879) (lf 117658348617879)) (node (lf 119310502125765) (lf 9224254833649393369126) (lf 119310502125765) (lf 119310502125765)) (lf 68727597867061) (lf 8855247889082935050268)) (node (node (lf 89464347826477860678565896) (lf 1098953083654012936) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 133605361377491) (lf 1126008766681907270) (lf 133605361377491) (lf 133605361377491)) (lf 9445872510601273245884) (lf 9372026947921477763116)) (node (node (lf 1098981675520925844) (lf 9076680867865308987406) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 16711884953) (lf 3195187) (lf 9372026969911710318676))))))
set_option maxRecDepth 524288 in
private def p22366 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa9c1518777095624ec24f84a10f961d3c0c6805500111e862ca859308da119c28b851909d20eaa3c5c47105520a9c02d80b68ed31b7c3c581e10b26165c26481990b2216543f887f30fda11c423684670ed213f43f18c0d08ee12041d487a10a72127c3e583051752241461088bc8f4322e45fb88fe8ed3165c2c885950fe21da43f64795894224f23c5c5930b2e16442ca87f10fe61fb43ca86df09fe1da62c985970992066445d8c0d002e120449e8903093e128439ec2bb0e0719f40ad46df88fe3032357c3ef1849186e0c6816e8c3320e441a82ef108914762a282fb0cce194430d45198a3a11dc28c45fb89e214c22d8c023031914f615382a30309060e2d885fa816b16442cb87ad0b2a1ebc0c187a1093e02d42c987b10e861da4255893a8a7716542c982a3053a120c28e851505a613ac01281f688ab004c15d428d854e0a8c0c641838b2216543d785970f5a0a9c151828d09421cf40c685910b2e1eb42ca87af051a128439e805503050a362c885930f62165c3d6828d09561da405a8742851b24ec05ac5910b2a1ebc2c987b108da119c60e80b508ee120423f8531103e250449e853d09fa13fc29d87a70f160ecc06b80b901a21c0c36f842104c60a3417bc10d0c321752146c5910b261ec42ca87af016a307423f893d09fa1e9c27f878b090211b423383b301a21b7c23882a7054600ec5f940b5983a129c2c885950f5e165c3d685930f62162c236846708be130c05a828d08a611541f483eb07da0fbc3d587a70f421b7c16083a9075613ec06580d10e06145c13184e50ae20f8433a810f0b56308c32686af037a137a146c0b50b2e164c2618c1d0b2216543d787b108da119c61380b9051a13ec27e84ff0f4e1e2c1d480d101ae0ad416086df0e061e840a6842104c60bdc30cc5ab0bb604c217bc5910b2e1eb41ac85950f5e08bc0a6858b08da117c2ea86190cc2042417b854301ca0f1c28f83e10f550a3660e84a70b2216543d785970f5a164c3d8858b08e20aa41538c290e0610841318c250ae20a34116822f0cea1cf436f85ab0c9a137c1ac835d0f421abc02e80b69853309c05c8597183a129c2c885950f5e1eb42c58c290a8a198433186690b5616b42d786750c9e176461586df029a043401d8c230d5e30b60de835d09bd30ae2c985910f62162c06580c90f4e1e2c20e825f84be15c2614c22f04561b7c064878a984f02d42c8846705520a746138c29026e1c0a614cc1d094e16442ca87af0b2e1eb42c987b10b1611b415482a30842098c2b88c250cea0a34116822f0b561cf436f864d0232137c02e83590f41309e2c885950f5e164c3d8846d08ce13ec27e83ad0f4d309613184210a8a15c433bc6610cee19d2611c47105520a9c05b4bf7803e2fdc15f4c21856e007c5fbc6130b52057a33ec5ef0c2318ec30840b58b2e164c26285910b2a1ebc3d8867d0546307c23e84f717ee1e2c27f80b4983f13a423e4c1d8b2216543d7859709261eb25f9c30b031a1e84022873c816b1644151829d016a221445d81ff0f16079447781d984ae076205ac5910b2e1eb42c987b11042162c153829d017202d4381842104c604c42ef85af0cf215c425384ab03421da205ac59117e6031c05a86de97e716440c1c67d001102d62c8847105520a9c1518021109202dc05a86af00821cf40c181ad17e502d6432859108e20aa41538849016a02a43574c1b89ea096c0ef4c1980da0c5260bc37b0c63001c318864b0b4116ce33585b2982b121c49d4c1387a60ba25d0c1eb174130462018378981f127415e4c0d8b2e164c2614bfd8b2e2ff2605c45f08c20aaa604c2c108560ce2271c59709c5301e2ca83fb0a9930061b08c0108e9301615682d0980713942984c0185fe0d525ffc45b06a92ff61b584e2917f22fc46082aa97f7054c5f4846d05552fe6276847c97ef09ac0fc4bf584d607141554bf382e2062a436c86b10da0aaa362c14f02a61b125f8c2af00112fbe0d78be097b30ab45ec4bed959e121c5644beb890211f208bc15307fa045a5f4c153022d2f9e1bc831717cb188c31745c38cbe170a1ddc2b106450ede1dd83b708ad2f8e27a847c97c309640cb4bdf8b2e0da40e484e297bb160c29b42e3855e0b8a5edc58309a12f465e8861e97b30e7c1c24bd78cee1932337c62f0cbe19ba5eac4f108f90ba615782e897a70de431985090b4a196a321c66b0c852f462cd86430965173e32585ce8e8b11c4233800900460cf23a1c2a7053a068239fc5970b2a1d1439f849f0e852f3e5d983188b3f167c00345a3800e16942d145c18cda17025e6c0230011188e32f86228be3007c0af45a98b5217c25e5cbab0c552e8e0038ba302bd171e33585c6979303640044bc783a22efc1bc4bc58c7618ca5e1c64b0c612f061bd81d3177f18cc31d8602929325241c58904977b08140e94bbb8bfa179e33585e6976f16542c982a3053a145c5db81f69773079c0e845b98cd616e25dbc5950b260e8428a46018c9618025dac3171767001c311865f0b3d2ec600f815a975f2eb415d46278c76189a5d6c61f175719ac3054ba98b2a16441e8852e974f05745d2c0071747179c33585989743006c0af4b9f87a60e1a2fac66d0be92e762cb8591035e134a3ccc5970b2a129425187989737086429844dd86b206ec25184dc82d70a9c151816b0309) (ReplayFast.packedGroup 6 0xa9c2ea80570dd60fbc117810b007602dc35c80ab80821dda02bc5910b2e1a1423682a9054e0a8c14e829700ae1ebc08a40578cc216442ca85971032162c23882a9054e03e440383e901561ae405b88ef00ae1d7411688390a8502ae2c885950b2e206407c880707d218f42f18593103610840a5858b01560a2411480b501ee1ca421d8457015a0502055c6610b22165c055879b0b2a206407c880707d2162c0dc80d1107215020dcc5910b2e162c330859510320fa423682a905460a7408c87cd0fc607fc27d854481f316442cb86090b26206c131814b0b2a20642c5847105520a9c07c80fb0e5202d41148275051e0a2c08780b70d7206e43bbc28d0eb90a2e2c885970bc6052c238846d05520a9c151811905161ae4059808902750a2e2cb85910d0a06e43ae805180a20022055c6090bc617542c985910b2e206c131814b0b2a20642c5847105520a9c11587ad0dd61ddc22783e907d60fb440387ff0fae0a2c07c80fb0e5202d413a828f0282022405980ab0d710a2e2cb85910d0a11b415482a3022a033c00440ab8b2e164423682a3051606e4055875d0282017439480f917d123be02b80590d0d20e631e85e30b2616442cb881b0842052c2ca88190b1611c415482a70a4e02d407b87290876115c09e8089015a02cc35c47778b2216542cb88190456164c40d84ff0b1619842a285d50f5a1bac23682a905461ddc08c87cd0fc7014c02886868f9b16442cb87cb8d0a00223bbc5910b2e1a1415382a3053a0a5c3bb87af98522fea3bbc5910b2a165c40c81e1025a11c415482a70546043c05b86b900f21a043bb847108da0c2c01282c101c51eb6115814b07de02f408445fb8b2a164410c85fa8f57098c15c479d8b2a164460147958b2a164c1ce84e90a291e4633285d68e9722ec44281e511dd1ac62cb859109a51a0e3ff80d70f350bce238846d054e0a8c0c583090f5503462c985910b2e206c2ca881909fa13fc3ff80d10f350ae62c5847108ce19d42b884a70679032623684710d060c1c15c80c90b2e16542c882a9054e0bcc3eb87d90f9a1e5449e84ff0f2203443d7828d0e96107405b86b08f2b1a0c236859108e20c1c17985950fb20a9c1518777831a1a1a341c481004a0ab4238846d06120b3c199845f0c321a0c1aa474f8b2e16440da84d28d07165c2c881b309a518662cb859109a1097e27f825e857311c4236847f05720ab401283a706120b4215cc5950b2211c4236830705e60ae43ec42f38f5a186447b82f311fd0ae623f80c9054e0a8c0c6859108da11c418387cd074212b419284fb0b161a1c3a5891311fe2114497822d00260ae4305859b0c560ddc1f483bd184a250438384e50fc503262ca85930b2211c4236845f0712309c06484fd0d060c1c3a7847f0a2a1394274828d07ba1a1c48988ff108a250449782f1077a1f3a3a7c46d08e20c1c2cb8591054e0a8c4248903122e0bc43eb87950f951a0e06484fd07121a0c3bb8c288d77165c2c9847f09891a1e2cb85910d0e127c5f946878b2e164441c87d6883b12843a740c9984e032420e80210b2216543438008883b16442ca86ed08e211b415482a7060e1f6405b86bb00861862064c5950b221a1c06485030f3a032e0668008819316542c880cb0e2a098c064841d0172162c410c5710cf216bc2ef8130819716542c88687018f031c00440c98b2a16440a5814d0e2a1bb406580c91042140c3ce4c338cf61782613c2ad11db00940044633855a18ca341c917091224f2319c4810b4b009416944ad986a11fc256893b0b4a122448a45a5895a30d423f84770d061ddc2c985950a3207c42d2838317520f4c61844ad986a11fc25645a5986a11fc23b86830eee164c2ca851903e207842c8893311da24ec619852f0a620ed410081cf0c061694319837b080215846138946986b1a0c2c985950b2e145427284c3182a165c2c984c3095b12b434047778b2a164c23c847b0a291a0e34085970b261644236845f07120e843bb82af08f21a143448c21098612a448a893311da30d41ee8945077a1a0a61ac5950b261644272852f0a62145c1da820103c22efe1bb8bbf039d30ce24389449863227c47682a3052e088c4a282070169305660a8944985f16542c882a3052e087c11084e507b614ba482c10f02011dde3bb8c29120930ae36f8742985300840044777855a1dda3d6c61905ea1eb23e5c18d0e951e9e2cb85930b221e9c3e5881a984f100c1908920984316542c984eb03e2145a60ec0b70d71241634086df051a2414256c5930b22307425484ad0e861e0a60ec5970b26164440d87430f4d2416238846d0616165c2ca8591120a24ec40c87d717e712943ae40458ec6127c022490588e211b418585950b2224ec480884705ea20e43ec48bd920a0c9c494483989421d2a065c5950b26032c06485188f5f11c4236830b0b2e16542c886eb0dda1ebc370481f8dda149c37347f18b2616442ca881d0b2e206c238846d06161f6c24f804310891fb62ca85930b222074293880a8fc716542c9851701ae14523e5c4ad0f051e9e2cb85910f4d1ebe24f861911fe1eb617889128f57165c2ca859110321bac3ae87d7094a011602288448f4f12a4257877e8eef0e9c29d47698cfa0572340c769054e0a740d086808e9f010442246818ed2164434085950fe2164c3f985970fda)) (q (ReplayFast.packedGroup 6 0x16542c985910c9a193c2d585ad0bae042422983ef103a1eac38a41bd80ae164c2c8858b0d261b0c377835d037a108413184df17ae0ae21c9c22f0d5d0bde157846d08be0bdc1dd841505d20f84183c4e508f90bde22f82a9052e0d2c18d814702490bce1808064851f16542c8881e851b0b04173428b81de229213ac29d01a60abc2ca8593054630ac23e84eb03ee14640db87a084bf13ac23e41b785920022098c47108ce1aec23e8483067903e6241847c81a70a9c14e847f03410346157834b0645032615784e9173d031e2c985910ac902c61808062815f015c2ca85910f9212843a440ad80f61a6c03f86a480f701e403d86f881330c040304057853a119c15485910b2e015c3898137016202642c8859700ae1c4c14e8467055204dc3e580ab8b2a164c06980d50a31026605585910b2e11c415382a9016e1ae404c8467053a015c38981370d0a11b442480a910ca02b437580430fae1f340128339060e0d2c191811d013d02b62c8859700ae1c4c14e8467055204dc34280c6815716442cb8471054e0aa405b86b90132119c14e80570e2604dc34284ad10920a343ae8041018e1baa04cc29d08ce0aa42c8859700ae1c4c09b85931036165440c84fd09fe1a0a02bc5910b2e11c415482a7015a02dc35c805700f21a0202bc5910b2a165c40c82a7052e0a74151805701ca02b45fd86eb045e0fbc23882a9016e1ae404c85931036098c21080af015613f427f87ff0f3630243eb804301a202e40ff40ab815e11c42c88597054e0a5c14e82a300ae03940568bfb0dd60aa405b86b901562122057c4710132119c19c833b0902129c2c885950b2e20641538297053a0a8c02b80e5015a2fec375822f07de0aa405b86b90b26206c13184210296162c236845f09f61e542b886750b5618f433085410a3e0f8440383c1078a21040578456815b026402b80e50b2616442cb881b04c6108434285951032162c238846d08ce117c01d80ad0ffe032437583ef045e03e427d81310d02302419d8339094e0e742b886750b5619842a0851f07c2201c1e083c705ce243a098c5910b2e0a9c14e807f0efe068419286df01f3164c2c8859710361084131803b01921bac2ca881907de08bc06880bd0f3602e4151829d03fd03460a582f68193026402b80e50b2616442cb881b04c610840a5858b08e211b423382a9054e0a8c14e811501a202e409885df0b5e19e42b884a7034209d2056c5910b2a165c40c83eb0b26206c27e809900ae039413184210296162c238846d08ce0aa415180f90dd6045405c81310bba177c2d685af0c7219e41c98571056a0ce419686808133015c07285930b22165c40d82630842165440c846d05520a8c056803b01321ffc07c86eb0192045207cc3eb029608bc05f82f6819316442cb80ad01631a146144099815a165c2c88099102210542c9881b04c610840a5858b08e211b423380b107560ea405c84fb095a04c419e85df094e16bc33c85708163165c2c88685179902b62cb8591016202b43ff40b18b2216542cb8819054e0a5c14e82a300ae03945fd86eb045e0fbc23882a9016e1ae42c9881b04c610840a5846d09fa02fc07c81310b5617742ea85ad021a18e402183930fae0ad418540ad8b22165c3428009071216442cb82a7052e0a74151805701ca2fec3758471055202dc35c80991022105400580b10fae010c420807906f21a0431580ad0b3620d430582be816311c423682c70615026602b80e50b22165c342846d08be0aa415382a3053a0a5c200825f089e114421b8439086a1fd43948807028e022404c809b06961ae43c483df07ca06dc277851f00120e1406485fb01622fec17940b180ae03940a585910b2a165c40c858b08da119c15482a30076008401180b1022a0ecc2e286eb09f616b411786630a8103262cb859104be10d4403805701ca11b422f84370fea0a5c15484390e52051c1a583df0b26206c04d83e509de1a1420083850012119c0c98321051612fc1998bb707660084064425f880204b4094840104ae097a145c5970b221a14238846706420cf4056800884bf015c072812d0b2e16442c9881b0d0a117c15482a7053a0a5c1dd828b04be04940a3809b0696064c00480210342032625380c884bf015c07285970b2211b415482a3022a097c375428b80ae03942cb859108da0aa4151829d0172045437580bd03ee1e6a12fc5910b2a165c40c822f07de164c40d82630842052c2c5847105520a9c09885db0b56175431e810d08ae00ec0578c1c828319dc2a040ad8b2e16440128023058a0b243eb87ff015a050202bc5930b22165c40d82630842052c2ca88190b160a8c14e80570b56176c33a828b094e097c2b8879b09f607fc05c8130851716442cb829d054e06843bf847105161a1415480770d721d1405b428b8b2e1644153829d0d020a2c0d0807f0efd0a2e02b85ab0cea164c2c885971036098c21086850b2a20642c582a3053a129c36f825f0ae21e6c27e81ff17921ffa13ac33b0f4e1a020dcc14b026105062c8859708e20a9c15480b70d7211b41518119104e010c37540f98b22165c23882a7055202dc35c86750c6e164c40d82630842165440c858b08ce13f41f58571094e02b41c98079056a0cf434040ad8b2e164423682a9054602e405f81190dd5015e2c885970296165440c84710552) (q (ReplayFast.packedGroup 6 0x14e43cb40fb8a16144423e40f781aa09bc06540b3838e02ca070c11301c1033e1b3842508e9032e0a88136818330cc2e9405183ce07ac526404d89d20acc1d0838480770a74151846708da0aa42c885930076014406583b3009a201409b8717018207fc3cf40cb8b22164c065868918510136028803b009a2212065c47108da014418585910b260aa401d8595103a1a2402b846d05461f6c24f80f70dde0464065879f0012033c4028501127903de2c8859308e20a9c15480b70d7a01443f840d389da158a066c2cd05a2120419d40518b26164434480090046014205ac1ad032d01462c985910b2a20743448057054e0a8c0c68763094223b402840ad8602063203fc703057901ee0108bf080a300ec49e88b90b261644151829d00a101662778ba880a321fc0ff81eb0f3d013601d85930b22165440e846d08ce0a8c14e81ff07661e7c2808804808b0b14163853a807701ec1548467053a04dc2c8859300f6165440e8057055211c423682a70546016401d81190616011201dc0590b22164c2ca881d00ae11c4236803b093e02b43ed403b819a164c2c88595103a01441f7822f00761c5c0a584fb0b16151433486410bb2042c07286630cca18fc03d805900fe13a447f887f016a1e7c238846d08be0a8c14e804d060a244c09787db05da115c1e1853d10160f945cd81f6819b164c2c88595103a13ec028822f07de162c2a286630cca193c02c88ff00ae11c423684670ec606ec026830512261f6c17684df094e0cb419e87f280a30164238846d00a202b6026830480a316442c9803b09f6165440e80570b161f6c1ac849f07da01443b181bb045a151433186670cca194432785f909be05fc253874303361e0a028c5910b261bbc344805080ff164c2c8846d08ce0eac056880480b316442c98717029601ec27d8595103a015c2c582a908da0a8c15a81bd00b21f6c1ac849f07da24bc03f803b01a60bec1448229045e185c30e87b10dde19ec32081150bc219a407280fb01ee14fc405872b077204fa03fc0570b2616442ca881d093e0aa4238846d054e0a8c08c88450dde010c05b86bc80b316442c9871708e211b402c804d061101662c985910b2a207402c822d045e1d8c02e86ee80b30c0401d81bd00f613ec2c985910b2a207402b858b00b21bbc1f7807f09421d8c02d86bd0212150403c87f30582201405f887b019a21ca084c5930b22165440e83ef029619a432085d9021a01e405f87f30582201203fc5930b22165440e80590dde0fbc180803b037a052c03d84fb00ae162c236845f10fe24bc2a280bf0cc619a440286650c820b0431f85d90fe6042c1ab841f01ca0edc1ef880a80b30c040de807f0b2616442ca881d00ae016402e86bd0ec612844978913019a25042728515058201e43f940cd8b261644236845f0a3e0ef41ee880a816b164c2c8871700fe01ec27d8595103a015c2c582a908da0a8c0f0822b0f420ad405a86ef023200ec06980cd0fb5034e1ac849f07da1472066c07f00f61e8415482a308da04642c985950a32164438b82c100b21fcc03c86bc816b16542c9807b0b22207402b80bd092621fa03fc48300f6164c2c882a908ce0a740698227026e1e0c3f9807f0e2d01163ed86ef031a0112056c87f11fe0e34497407b8b26164434480090b26164405680cf00421bbc611807b0d7902b62ca85930a32164434480cb0dde01ec35e8c29184501ee2c985910d12002401280210fe1013615780cd009a12b44768226809b033415785970b261644238846705520a9c14e813700f602d434084c9015a02cc05b8143001216440568023009a0504068c3d301fd02d611385950b260a8c14e81b700120b240fb851880f7119c066829d055204dc068807b055e042405a82a3052e089c0db822309ca04c20dbc4830b2a164c27581b70a2901ee15482a308da045414e8467026e165c2c9859108e20a9c34084c90f4e220444f807b0282120c13a80b7108e041c3494275855e008c18082ce82831e9c49988810b2211b423383ab12020e34386807f0ef1034606685970b26117c1548297037a089c34084c90f4e24041948921082a0494068814682130334100879d021213a40de82270d021e9c0a0822788e2119c35d833c837b120c3ca41418b2e164c2648c3104ae077a084c2010f3a0aa4151846d022a0a742338137019a13ec02b85950b22117c1f08109037a09d425581410e2a089c38842758b2a16443c0877b044f149c145414184021e74236845f07c213ec066829d08ce0aa409b82a3022a04240de814d055e165c2ca85930b22162c0a083c5101202fc0778803113e0eac14684c8837b164c2c887ed0516202a0a0c3ef044e053402b85910b1611b423383c50842098c1c980bf0ae2128424f86750b5619842a085270ef61fdc3a887cf00ee01fc1d5878b05821ad2084c0570b2a164c2c8858b0dae1b0c37686ef0dce0a3c1308421045212ac1f481410ae1033606984fb055e11c4236846705520a9c14e8275017212b400480ab004200940d080b70672129c17b80e5019a0c2c02b85950b2204240de86ed093e1b82066c5950b26033c06685188213015c2ca85930b22162c0a683eb078a207435e81090fb50fae02b85950b22162c38a87070d360426117849f021230b21e2c42104c620821aec679057319042ef4109829a) (ReplayFast.packedGroup 6 0x165c2ca85930b2211c423386e7051e016438380c7099202b42a58339098611dc2978531076a05ac057892b118224e4484801f07160ca415d8bcb06ed152e05684fb09921b5c3738707018e0a3c15785970b2a164c2c88481098a11f40cc84f10dbe02bc49588f31182079c37c806b002e0c040af854b109a17bc10085bf0a6a0f6c45346df854e0a8c1bfcb9d030902b626486d70dce1c1c063828f055e11c423382a705461b7c19c848108fa13944a5837f015a02ba36fc6b10b2e16542c9859109861b7c23b894b0a6205ac05744c98b2e164c358818f098a1b5c264847108ce120419c4707851e0164233845f01a6106a381c48b11991be60e685970b2a0a8c14e81f91182079c3c7872f09421e32377c48712991bae00f8bae851311fc23e422b8dae11c42338339045504de2ca85930dbe0b0428c40af8dd602bc09b82888dd7165c2ca85930dd604dc2a887c50f8e12843a346eb8b2608b437584a10eaa154c3a046eb8b2a164c40985530f811b9e243848b173a23721bfc4810d62165c2c9837f098a063c373437f89020abc2a786d70d62165c2c9846708be11f4262818f0dd6106c1bf82e68dcf04dc2c985910dcd1bb623f854f0dae1ac42c9859108ce117c35d847d031e13a420d86eb026e1b9a375c5930b221ecc3e985530fa11b9e3dc85510f6d1b860b98bb08daf18641a4828e84571ac42cb85930b221324261818f08ee158a063c6b10b2e164c2c88561018e11dc11546c38c06074a35ec05908351ae602780b68d6b100c1bd46af84ba065a352c31b08351a6e497838b1279166603485988aaf01a42ab469384ae065a320c2b5003e1902344c3db0a691a1e343884502ee20ba343c17502f6234a342c0a5013e070405b4683805600d44b8467b91362264155463b864e0afc18b83890c7519de100816e8ceb00bc326467187a619be20b85de8cdb0acc004466b84d606fc1554669804e193231ec5690ac6109c31e451389ce144c2b3466787ba03fa2eec38b148d0ade15b860d0c460c5419f85dd05d119961b182e488ab0bd422a46638c460c5a302c48f0c0919861c4840106f10ade15b82eb05ce17761da85dc8cbf0ddc32cc2eb076a0b9a32bc01312e5194611985870445193e19382be8c9b167c2ec86230c11192e0e986458c020bda320c6410026003c513464192ee00744af441189e60e141c183c9082118fe1a285c88c7b09b41f4463b88020e1231cc41709e60e1231bc20703a518be18082e68c3b090c5de461788020e141c4860b8b6a0afa304c56f0629181e246848f16051046203841108e918162468487160917ee00d8a3a8bf3121c57b45e38bce162a2f0c39d0705177e27983868bbb0ddc317862b0c462eac18a856f056d176e17582e48bb316d415d45d78052003c17b45d586322f941bc45d3871e0dda2e8cbe5063116de10385b68b9f18c41bb45cd87120de22e5c023060230122e4c2fd05c9162e0ba858a8b8b00b44b745bf802215fa2decbad062916ee00f8011130916de0f381ce8b6b2eac00345af8a72141a2d6c027083d16ae083800f0052169e07a85cf05ed169601385a28b43168c30181ce8b3b050c04e4255849a09522cdc1e9039d095612a82aa88ab0c9c22a4599815202122c7c3630396138a2c6c17b0b1700440ad458986320ed419f82e88aff00a42d1457d978a17ba2bdc1b502d915e61a982e48ae3079400d854a8adf0bac19f82e48aaf009c054800d0b3e10ec042454d83ce152e0e785459776057a2a1c01702b5150615680f989ce03e229fc4f504b6077229ec487155114ee1bb851f97960afa281c50303a10e9e1d3848307d9033615680cc81c3008407042f380460bca058c0230161136e11c8bf4829b163c26d410b829a042a28ec58d0add1446320861c883f181c20f450b8c0e1812280c6070ba1137e30385cc89bb181c2df44bf8c0e16da256c63b0b95115e31d85bc88a7192c32c44518c961722227c65f0c8910ee32f85ba887319b42da44378cd6195a003c599000d107e2d3800682931674003413d829204f209dc149027502ce0aa80b2808b0ab402243ed855a169205bc155016d0b3e15682ce863f0ac418f4147829e051a166c2ad05990b4e15682d287070acc1c1438185660e021f5c58f09b90b2e15682ca85cf0abc17342e5855e0b921c2c2b307090e1e1598386863b0ac418e411982a6046208ac15302290c86158832087d3164c2bf43e58b2a15321e2c5950a950f0e2c885888773164c2be43b78b2615ea1c9c5930af10d66195831486af050c04f432386a60ba2184c2b10646048405242fb80460c2217bc5a1000d0bb60d6817085a3128c39f40d384ba164c2c880d2858f02a404b42a98802090c5e0428f973a0a3c464848911a50a3e248848b12250a2e2c9859109ea0a2a146c64b0ce10a2e12c8562851316542c88057102a12843ab422d8b2e164c02b880f0aa61efa115c18f098908a61d58514844f052c2cb8595027e154c39f87c3094a1ed209fc5970b2a164c09f414b8b2a164402b86870296128c3ec41b78ab619bc1bd417f828604aa0a5c5950b221a1c3b041418286029209fc8170eb612943ea41378aae155401d41318b261a043de85510f7504be1958946821b1f9c3f284ab0edd0426233846d07660a8c14e81ff0b2a21dc48f892911f622cc49281eb0722)))) (q (q (ReplayFast.packedGroup 6 0x4c40868597026e1c2c25582270de902ae15c8467053a02ac06540d58b26164406a8495023604742b2449581aa0ae42508131093200fc2cb82a7053a13f4012849503421c2c25586f489fb0a8c14e84fd03fe13fc29f874a89fb04c42cb82a3053a07fc37f84a90df50356086803b051e035402c81bd8a42253206ac10d129613fc27e845f057200fc23382a7053a106c2a986030b6204a406a85db034206f22edc467053a032a06ac46d08ce03541d645b1821a090c0e8825711e5154e0058131021a12642568611018a193c444802512110ae65f8828e8457039414b828f055e11b415382a3053a08ac5fd8c29022908ae2108131021a126401f859708e2119c153829d067608ac27e851d0cf20ae40dc80bf06561b8c25581a10da908ae115803f08e2119c19d84210262043414782af054e0a8c14e81a1095e147433c82b90372154c0f081f700120a2c00a849902620cac08688c10336057c36a85ef020e184442682bf004624222a9c10d018e16542c985530a2e139c272813e8aa71264098832b021a252c45d853f03361d2c3b244af8b2e0a8c14e84fb09fe07fc2a98767095e1e4a2a9c4a909561d92115c03f08e2119c19d8421025a043424c82a7053a02e40dc81a1057219e428e84fd09fe06f411580db0042009405b84950d4e01dc3b2422b851e0abc5e441bd807e11c4233833b02621264063859707da12540de876c844f00fc3a1403b807e11c4233803b0261052e2c98591082e096c2b24131807e3054086803f01a6251a086c28f021a0164373828f021a0164115410d88ce153c22f841b007e089c0a5803f08e2119c19d849906560434098818f0d61089e01f847108ce0cec24c85970b2a164c201892f12660cac113868082130c6419f810905d100ee01d833b0d01154619584988a971c6439d80eb0d9d14e606384ed029914461ed8220899316542c88688894300fc23884670675031e36b80c709332e74381891e86ff0f4c1c34137807e04dc4a3435b86b61fa20dec4ab0fbd04c62c986810fce154c09840c78b2211dc0de8593018d089e2a887eb09261fba086c5970b2604320dec1bd007e0cac0a5c93b007e2e740a541bd807e0a7415381a10dae11c4233833b0b22165c268833f0b2a164c1518297094206f44a388bf002e01ac0cd83150eea1dcc113861e837b00fc14e82a7034213245ce837f037a24ea1bfc6d7007e11c4233833b09320dfa264c6d7007e11c4233833b0b261dd42b6893b173a1262250c6d7007e11c4233833b0d020a7415381a10b2612844a1893b1172066c3ba85510ede1c1c115437f854e0a8c1bf822c894300fc14e82a70342164423b8595051e2e740ca825709161b9c46c8c2f0a61126601f856d02951256195803f065224021adc5950b261fbc2558772815b006c05642f9803e0aea168c601039d08b62cb85950b261fac3a684a10fdd089e27f85e702bd06f60cd88b880af113c258403b80ae12a401d416b882a0c82058c5970b2211c422f80b109a20d543a7848909162322058c0b102d6122c5ce88de82d7053427686e6829b0abc23e414b8916235209bc92b064e2422058c4950162126401f85970b2a11c4233833b0fd102c60588137092a00fc2cb8595095e12643a1877c826f12542cb85950b2604da058c4950b2e16542c980b1026f126440b40b1892a015c2a78551016104261da837a816300fc2cb859508ce117c2448487093224544a286bd101902be15382a30b6100fe2cb85930d621b5c01f82eb015e247c058892b021213140c786df029604dc113855305a1042605786d7016224ac48f803f0b2a164c2c8846d08ce120423f88fb124a042448e83a9071605340b5849f10021544401416b8b2e164c02b85510ff9053605786d7090223ec23f8925021224741c5846708da0ea4058845f0836247c01f85970b2a1fec24f87f882130a3c01f86d7015e247c24088fb05ea20f423f82af00b230a408440b18b26164405880c784ba158a058c6d7015e031c38389290516239c459891f007e1654151829d09ce24940fc853903ce1b7c3cc8734815f0a3c0578353067e0b5401f86d70d62068c25385970b2605ac2648863173a08ac383806d183222e44698059018e188430f8031125e250c2e085e71756100c04b80a706b602c40a686530a2206f415a848105f213140cc858a837b152c0de40b1854e0a8c0c288b90d62165c1168753031e1a1c35d80b10379132601f85970b2a126424a849d0dbe1d620b5c03f0d62165c2ca8591064a303423b848109921b9c24c8495093a14c40b587588993132447f41bd91fe22e434d8159803e0afa09fc6ef128504de17585950b2604fc251849f0ebd02be2ed803e815b07ac0ae403f815a02bc30c81bd125e1b5c48f8481055a0a3c60686bb0a8222e4192819912861bb4201806b002e0c0409b8317108a078430f86290b72179c20f8085007e056230cc0ad127a0a3c30c80ad117202bc2408c0d0dae247c03585970b2613140cc8325067e1be430f85e7174221fc386c02517e11be636b8315123d183e00f873c815f152c05680af1279152e36b85970b2611c4233847f0672130a057c0ad015e08aa264c6d70652247a115c941091e2e7446940af89f602b447f88b9003e1b5c48f828f00b224bc34d822b057a250c307840317860de2056c6d70d62) (ReplayFast.packedGroup 6 0x157a05bc1c7016d1c560d981968e270b9c1b082e88e2309ac0fb470b89ca0a22383c32106be0eea382c4e70ae6159a381c0230599119e00984668dff18a418c46fb8712038a37ccbc30dd1113622683c28b5f0e2c2d746f783ba08c40ef46f583ca1bce0af86ef83a21bb60cc85df8486065211bc35f09e604c427985df046e0e12374c38d06f11b9e1e882e88daf11442f6468783661aba155c68706e211a423082ab0836053c0a8825d0245150e0cd854285570aac1a686e685571ba4343840102a2053c0918243083a0aac0a986ed0dae080407e46d782a2053c0918243083a0aac0a986d68ddb01a416a837108de11841ef8851077e11d45e046e98dce0d24373834d0d351446150814f052a054c07e851101fd1b9e0aa814f013e1b9c03488608dcf0c7c245806908e60a9442a86e7035e138c25c81928dcf06bc26a46e5891e2232371c48d11251b7e1e08bc08db7097c11146d797821b461da80fe8d9b0ef41df88a28d830e341ad453b800614ea35ec56d17a51aee1c5888288eb05540a7815102a611d2358c14f02a61a7e10e80fc8d3701a442d44a1877e080c5e04475894201bc23a46878d0e1a6c353869e8d371a1c034869a8d3f1a1c34f84150d0e01a434d8155029e0cdc355c491119d028e0aa814f03660d3405146a782aa053c1a5809e8d3f1054486469b882a217a348c0030a8b15140e8468990aa122c4304687852e01ac034885c81a3053c0a980d08d032ef4451451d84c6147233cc179116d19ae0a78151024518660a786188ccb090c0914653829e054c38d80e90da118861c481e101bd18660a88124808305540a987370db60104355418585420a940c245f385ea0bbc41b45e3847208c40b745db824616c621480ca8167017c032836d016511d634f80e90d210f9e019834108ea167a1f1c3e708b60f8a2cbc031004e261a1fcc3f907e20b9a2cac37717960af22c9c34b063d16465fe866509c5163e17282e907e60f822afc30b05cd154e21383b88aa30d9405b453b87160d6a224c27d04ee065a140c44905020f0a0e1c4d70386138a29cc31f087b0eec17282e9019f10f4067452f86520aea292c4030ba9148e0d181928a4310cc065451789ba192227fc2f5057513f6054804889f310ac06944db87b6040225fc4bf0c25132619981a088cf0bc415d41ad820e012a05ac1ad08ce02d2257c19704ce064a255c1a5039605b2254c1af0325033e1f980ce89332f941bd424b833e092c0ca44938c1a11d63118c1888e3109419c41c582da07140cb446d86620bfc069446782da07160c982770466071413380b088bf0e4415e441d829e054412b8122882305540a7833686b70a9c15f4337835a027215cc297055701a442b42a797960de2151c49111c50a762f185f2852f06cc0aa814f01390a3e01280dc851705540a781530dca1a4404886cc84ab06bc0b8423787e208b622180d28457160c297422989a6135c2c7816c844f13d40ee407f803e01fa0fec23707c907ee1fa83c4837b0f54277838282971114140852d078504fe1ed82e8826f0ffc1f24131884a10ac1c2412f8736038c06e823b17d100ee01d866a822b00ec208410d80760952067c03b019d039601d84da81b300ec60040d3807611d2058c03b055502be0fe829903f502ae0ce819280b316a45d8403b8dae00ea022c57d06f100fe00f8769057900ee0a5810d128600ec453828f027e122c264821d11bd00ee0988551007604c401f85970b2a11c423382a7053a0cec0d0835a8077039401f847108da119c15382a30572011401d80250e86008c0578115067602dc1158059051604c4086819b118101662cb86d50d461dc420e872c8077011405882b9001600ec055828f00b213c42c885950a5e0ed429c810d1296242409b8939018f0e2c29d40b180760114086828b037902ae14780c7184213ac3d080d300b202c42544045857200ec072810d007e11c4236846708be0a8c14b84930156011419b80d309ca139c1f08223129a04dc27e40d3818e16542c9846d08ce145428b80d90755011614780c70b2a164c236845f05460a74012804503ee0b9c28b84e507c102ae14780c701a602ac0a640d38572124c0698131021a00fc2cb859308e211b4233894b127204bc19b83a9121204dc1c587e10fbe12ac113876c825f04c40868499007e11c423380250e8602bc4a1833b025e12bc11640ab89260ae405584f909fe08a4091855f024913fe14b82a301ca088c24980ab007604c401f847108ce0cdc27f8521117913fe233846d0752039422f83e109fa24dc4a487270fba03cc3d144fd8a4614943d24493807604341478059092613cc0de44a9821a06f2250c6f301d21b0224ac4f308f9124e063814d051d098620b812484571544098422988ce0a7401280ca815700fc055874301a902ae114828f055e23b401f847108ce0cec086888908da0a8c0728115051e08a44a180ab018e165c2c98275109a041c24986e8845311c4233803f066e02ac086814b026e04c40868593044e23040cd87748297089c06ac25d032902c606385950b2611b423382a3053a07fc0fb84e7029608a2055c131007e165c058826104c6035405584a10e861bd425486f681630a3c15780c704560ae425080d5015602c408dc4e708f902c60868499018e00fc08d8045128604bc05887048237)) (q (ReplayFast.packedGroup 6 0x10042b58bd28de7007c0f386f30fd718d430987ea91ab0ac400448d38ae6132a318c0390c6123362b581990995193e2478b72854f100c153864e908b1224594455989162dfa146c601051a074442285588dbf081c36f48c9833e09240ca48c1890e282245fc38b0ba922f601589549177121c5a048b9805e22ce03685a2914f121c58f48a583ca207c2d4850b0eb31d643da489f846608823bbc48b15b10f361e687769137081c1e08bbe913301b42c4453d8a7a2aba28fc38d003a0c7c1dd83250802147a444c5730a35147e28f86e8910b2c5c441c487162103d6014810701e92206017841e8edf0e44017876e8fef11bc23483a90fed15fe009857e90ff2e342458b1a90f7180c3e1c7c303a5205e194864c8e4f00d440b45d58baa1c9a43bc38b0f1121ce19482b68b13100c205c41f182e18a42c44335866a102c1904861871a21842eac403067e175235ec1eb0d791bce2d4850b0de50b4616887b49027204c5214865955e13945564863835e0712430c01d071a1c9a3f7c0190fdd213600e82f502f21d2c25f81ac9093122c5314847891e2e42218c431067906b601481ac83f7146c28a823d03f521162b581e10a35210601887ee907b07a456348398332035241ac327105f0e3415b482787b60c8a410c47707b614ca40fc01d071a1e2240ec2030b41206e2458ac89033122c52f48178406192a40ac48b15a12036009880c9027121c524481195d2203e2438aec901b0bd401485d880f301e437e480b89162e0a404c48b1419201e58e847f163520162458b448b7b284423f8a1285f316f417c4803864e1822400cb7908fe2dea3ffc48b16ed15ee00f857a8623122c5624003800618445e28311057d198e33182be8ffb04b406247fb88320c820c0c1a503011fe61c6857a8fef054c14d8151054207e406f476f8ede001a0c0c1ab03011fd657287f389162d023f8c48b16dd145e28b80868fdf0cb4034860a8fdb00d4305405780ae0afa3cec2710ac5190e5d582f90c86179c3ce457b86a61c9a02dc353036a15ec050805b05c919d603686748ea71d4c15f443d8d4e10f23c4c6350c261e223f4c7e915891fae0ac87538ea60de23f4c48b15451f9e1da8c168fcb0cb43f1c19b0aad164e1e58776887b164c1a5843c8fc30e3c1bc425384a6065a348c7150332090c34847df86820c623d7c7af090612045c947dd8e2a0fda3edcad508fe2b5a3ecca9908fe2a6a3ebcb2308fe2c923eacb8d08fe2e3a3e9ca6908fe29aa3e8cb8508fe2e1a3e7c48916210b761c582dc886f0e4421b47cd969211fc5a547cb83362e8a3d9c7b30109165600b8015144d0b7616e82d90b291f26137819486131c540d9834d06111f1e0e484e28f8b01a420f4655977607421f5ca4508fe291a0c1c583035e08a20bec3eb02fa060c32a47c3840209523e0c0690b451efe03485d88edb0e343b647bd8922122459247bb803e007451147b98752037a3dbc41907751ed600d81e502b91ece0b980a700c51ec6019803913c11ebe5b2847f16c51eb6248848915ed1bd600d86f48f5705c4119816c8f4f122457447a58716182a3d1c10501851e860b68171046606323cfc2f502f6183a030c06100be0bac0b9860e8f3b12c42518bb08f3708740b7407f871601fa3ccc1e901851b5e00d810703d60e3c0bd80c30dae02b23cac259032916661c785988f2712443c7c4891551015e02b860c80970e3400f817b0052041c17a874b097e012a0e1c58303862f6a331c6630c191e360588c0b08de0f7a304c6110c4e182417c478b8c222f143c4c65f05791d9624787648f070f4c173478182ee05d44ac427d88ee093c0ef827d032d1dfe122826b03291df617a817b007d17ae01b85a2886f007c21b444f82be12cc22785ea8ea30fdc3a889e28ef709f401d47798c8a074213cc2f10bb109de13b82788eeb11dc3ba477786060b9a3bac3c907f20e0a116c3bb0e0e08b213cc27902e106060c080b08423160c2b04181842206040b746c781e603bc36341478506051a3b9c15302a2036a252c15d05a30b442f644378bce2eac21b815d057a129428347718b0614c233bc67702b91dbe00f85e71756303c056467782e619dc0e742198432076a3b6c01d05af18d4309837705ae0af23b4c42308560c823b3c767091e121c4f4476793de1d962458a148a47066429147638846034a3b0c9e50ebf122c504475d8bce17f45dc475b93aa122c4ee431186220de23acc163039d0ec612b81dc875f0ec423183ae8b2f122c4fc43f78922165a08bcbe9022e0fdc171475787160e344e1475388021d4a3aac3490a711d4e19283208ea3122c50247478b2e278a2ccc63106f1165e24489e887cf01b41f3446d85fa11b20e2c1c502e114761af8746853f00342cc4189884214720c3c189053e061a176c0330b2d02d605a82ec8e9f13b45ee422b89da08aa226c1af09ad0a1e143844c826f090409b40f7885e03da3a6c2b108f91d2e00982f505791d262f181da8e8f11942358361059e0b3424183ac8e8b06a40b8474387b60b9a3a0c0190c1515a62c185688e7f0c140304565899e159239ec4ef07a20e1a39bc14f02a2049a397c03d0b451cb60d7816c8933126418b472b83320652394c1bf03411c9e17282e905d60ed42ca471b8e3628cc1c68abe8e370e2c1c78a268e2f09140ee455f8e26) (q (ReplayFast.packedGroup 6 0x544428803d111e0304414800f0a7e0494495840105561a9c1bc88930c6a00b420f40c180b20a840aa829b054a0a540a980bb81322454449403d80b211a424f84fb08de0dc41d68867071e0a840aa814f02a2054c0f486fd0e421aa436c80bb123200f41f28796807b0fbc11781e9071e04f431a850b083e166c0e8803d04e6042c060813a827b0fbc117837706f210d4200813d0e6e1794121879103a2042c3978602893f05440a98185804a036a0c1c7c1111903ae02c885100da2252048c059005600d4414406780b21c9c340404383d61c82020c04117de0abc02082e700860164150829500ce088c2968183035e23fc0c9406784aa0102021c05908de11845fc8630808305540a9818500ce0104416848b1085010602c82a1052a107414d82a500860104288888c80830614049805905420a5410f80410ca6199c02c82a1052a087c04982af08de0a6c23982a501222344454820711b60bd427688c508fa150424083e511ae07e427181e70e66127c39a404182aa054c020409182aa053c10180eb0e321a84048873880870a5c344404180821a8402186ce8cf3079445a466791d6122c4614631892a0f82075c059054205540a7829502a60734101821f0d9e1c6435080eb00861cec17080408a23122c33d435980d60d62264c20711b512e602c86cd124a225a1bac2b105661dea154c2590e290a8e44f804881a3005c4574059883a0aa402c88e3029e054c246849111e21a7c46140598a220d24154805911c2144418f82b100120b14172405985520344474851107760aac200805910621a9c42b8027029e054c00987e701fd0166151805909510a8e15482a280b30aa445585110552016447082b98046235202cc511055212e418f8321056230a4437801b057206640aa814f02a603fc1ba82e101a2019c4748173071a01643a9437582a6053c07f83b508020aa428882b1185221bc47184c911d2199c1c686b106ea18c446144c9882a144225cc4b909922382288c14f02a61b443bd442d871a182a151c8c30a220a8a049c093085a2342049c1750cf1023e04780930e49247600f815c8da31b4407f49118902132a368c2a901a20f5448e88e2855324dc15480d1029e054c36880fd043a2442368c2a9039a0a840a7829502a61b4407f49378552053c0a980ff07aa24da49cc1e10b4124de244848d127d0b460f282d09233053c0a8885385560492147c15102a60e7c14746d181fa0f5411046ab909e079442942a985521b4448c86b10d5524ce0088175174d246636882d50ccd0aa60a7815301fa03fc1da82010551199e2378461029e054c33346d1923208043684919829e054c07e46d19232053c0a986d10553053c0a8812305520492498c401024924be1a483ba9233246448646a385360a9445a88fd02aa11cc234893103420cf4196819b0d4524664978918925311840a7815108d20acc494492f829e054c1ed80fe9247239443a81e9124524ae230814f02a211a4494c41b024924961df83c71269248641d810710e9247e24688a2923b12344784919926a121c49649119232121c4884917861e305a48ac4890cf5227e21c81488f83124444942098406082447847b9855e2f8a3cac155029e0d4c04f458d804e2e942c6477b88c2053c0a88469024a048c12e841a89930a6c15284c88973053c0a884b902491da6018802f111919f65d083910cfa0562370c01f02aa054c2ec800705d6179c370806689731da418d829b054a068425c866b031e13522fec02b0bf91da615a85f388e611a419c421189da0842216c17b02f222a20ebc46f02a211a40a984eb03ae13dc3dc43a58be6210c178891084f300b413c406182aa054c0304109978a189c08443a387460e9406944078652198a1c9c39307d2101c2168768877306a40b681cb09a90e661c9855307320ee21e1c4d3069e0f0a123c70b09c5089e123822684ff09fc44f41d580621f0206bc1d50ed2035c094439987321d3a107c2310f2a1dec5f041ed841e07b40ed41b189d607720d3c1b1034d12ae25584d292272c4c1968af28ed313dc1c2422d8ed208b23e4c7c90245243e2ee8af515f60e3c51d45dd921e1774520490f87220e3458e43f387c60f841f982e48e9f13a41c240c3820e003c06141fd845607f43a7422d87e208b2067c0cf180924260358329062d033e16980cf0709240e21f80d289f3301416783f109f1170e2e182c6853b006414e47eb87161d4a14ec48b05390b8e1a587b6853b124414e803505c62b1214ec8d5006a0b8c10187eb053a268c0108a5e8fd707941c681cf0a161faa480c2b117f106b600781ac892b0acc24a45958032165204cc0230131178627485e08beb068c04b42e386920eec18f8401064a0b8c155875485c7305c2ec83b505d60b8a14ec1750bea074c1218197032a068c0cc829d02d108a609c81228307060c11441a7834e02c22c8c1cb0b2123fe25a84d28ca3139c23f814c845306bc12a816d0ca208a247dc32d0fc6269247bcb1711e7122c5c445618ae61582477c34905c913f617a817b09f923b658284871615239e2458b9891bf122c5be48dd83660d340c984d517be0c7a05ac41101691cae24689928de7090c3958ba28bff0e2c37945fd974a162a2fac1750bfe17f42fa85e702d2148e291858a903b00d440e47538c6a184c3a948d98ac6) (ReplayFast.packedGroup 6 0x74449a867910f230a43fb883f0e1602a43514075829e0544429807300ee08040aa814f00320ca403a8337007a01f4017864b00f101f60aa814f066e054442b81d30c06189c498831680ef05540a7807300320ca403a866b007a054403e80a301d21a743788077013a1c7a051c15502a2054c35f868d00ee1b5404ec18f02e101e601e807910ae2204314407580b20a8414a821f00ea00f44618079006a2eca03ec03d029e054c39186dd01ce167c3118079836a0c5a03ac03d029e054c03a81b5062e18a420f80ed01e21b2203ac03d029e054c0e987230dba180c07385a280e700f402c82a102aa054414a88e100f2087c4628203123219ac121872700ea1ab4039870080eb05540a8807d00ea1a5a03cc1af00f223e40aa814f066e216403689071252238402c8461054211a414a809d02e2080411180a3083623f439b84030486042436140a3807a00bc03683d10c320024174840100160cfc5e7409d807a05540a7833710b200bc03c88f900da24a447a83410c32100418c8629083e0246005800880f3238401e8321063e105420082ab11fa028c42c802f00f2068c0cb8243012223140cb824302e22354100800b0c95024601e84a1069223d203cc32108020c7c20a80a305560d2403c408f8b86167a03cc03d10b200bc47e833f00b20a8414d82a5052a1e3447a83bf182e0dec248862d118a17040d7809700ea1e1a030c0190087005c456403d80860c9402c803d11420a8403c8483052e2144047806105a60fb4445802310ce20a40548091083a223c38881e5017d024602c8079052e21440218325007a2284241806105a6008c41480a907da219c04782a1017a1074388406180b201e401e88a100c20e743bd408f80b201e401e88a109060ab4030889500860c94195889d099603ec047805900f200f4450848300860c94445829710a20b4c1f6802310ce20a405480bd017e079409e408f80b2018444a8043064a0cac44e803d114201e424184cb055a143423e407980b2018444a804306522242030c05900c200f4450808f00cf120c3a64061811e016403c82b1007a22841508155029e054414a84eb09ca13a44478223024a048c200824300c204ec004809110a1018602c889700c20a840aa82a502a6168c60b86030972019c449888d0132186a047c05900862244196889d056200f4450808f11261c2c48f408f80860c9402c889106920272030c2ab00860c9402c806b06422252021c05902aa053c047889500860aac03483bb10a20cdc1a58182808701640478895056200f445082a108e611a414a822f10a2010c44882730aae20a406086e10ed200cc0308893069223bc18f8055067a05bc23f870b0db509ce02c888b00b2023c44a82b1007a22840cd889d08fe0c1c1d68376808701640478895007a228424180c1008606640cd889d0666064c18f84cd098d010e02c8273111a08bc428805902aa054c2ab8043105109ce02c822f10a200f44508483011e2254158815502a60c1c45183ad0aae09ca1d6c19909510dde37288a284e720a404c86e280c30164013813b018220a40308890845f05540a7833700b2023c44a86a7030505ae19f85f481d70ab45f5408f861a01642308155029e0544239846902d608bc42880eb11260d541a0812306761acc384808f00ee1e140c7876a81d706d4157830d045e03ac02c816b007a228418b861f0c4a18041bb811b04e50dde02c889d007a2284150829b054a0a54241867b111622440cd864284e70c341578059007a228423082a108d20a5418388a308fa13ac274888f0446106c12a87370c3a2232117c79500b205540a78337030505ae0b5830d1252016401e88a108fe0c3460f877a82d7016401e88a108fe0a5c428816b18320d0444982af023505ae02c888b02d6224400f803d114215cc273847f0c3e179c5d581590712146c0f0883902bd05ae02c803d0a822282060c0591115027602c8329063e225201ec03d09f60a8414d841d03f1022e0cc8ba280f3016400b888a808702643e0403d80b200f4021808b064a11bc23484fb02a60544445807901be05ac1d4407980b2010c060803d09f611bc0a8846910ce0ecc0f580790179022e02c889106522252021c059013a2144060803d1122010c00c80690ee60afc01086130b5a20a2021c0c100b200f44488867003a0afc309805910ce030427d846f08d200f41d980bd1122007404e8851029e01a420f808b0086222a04ec0c1007a02720dac4010c31027602c889102aa053c04f809d067e06d4194834d112906d600c8059057e183431181b511261a9c44a806b062906d602c8491036a2232060c059007a22440a8815307120e4406f8866817715b4227403d80b200f444b80bb00d6042c44a40bb8cd6016424f8867002a02ec428803d112e1074060410b882a186205dc059093e219c05d8059021604f620e888e82170224085813b00b2127c433814f02a200542d186030cca074205fc15502a2054c34580bf0d2904ee02c815502a6009c01988290132224a085c05900d22142060c059111e07a412181d10c0605540a7866d0b4602460118091066e223205dc1eb111500f602c849f10ce13ec23782a102aa0a6c23482a5052a054c1b8838f075a00f405e80a9017620a205ec15502a2054c3548699017a1a3a01ec49f06e20164433838f029e))))) (q (q (q (ReplayFast.packedGroup 6 0xdc48c8061083e18a43ef407389de11f2037c04112321f7c4724059807a18642008041029e0544091824300860a3c20e891900c2215c2f586030d560742023c043007a05540a9803700dd010648c804100b203440238061083e18d4020805900f221c40398041008e016403c803d00c20734150814f0536054c03a4079808605440a98025051e24342e680dc80eb16840fb86c680e7079445740598086054c0aa8099054a01640d787a080b310741da805905420a9414a821f031602f403c4047808605540a9804701321e54073404780860ab45e6807280830104085804302a20554030803d02a6107403a8093013202fc03e80c1008e03cc08380ef004a24e406d40f380c2169c01e40c180c2305c47440478402010408580930d4e01d405f80c102a6010c0aa809900fa018401e8c170406233c054816f02e603cc083889f008d03ce0208093017e042c02182ad02a2054c077802501b62f2406e40bf855624ba049c04100ea1074085803d00b20a8414d82a5052a1e34079847505561a6c208821f0f5101d6021815502a604ec04c80be8083010c01e815502a60a5c020806f805e039c04c885a808301bc0a7807502a2098412e8737055603bc01e8061008605540a9814901e610e404c804100fa0bac2d581ad040205cc0b7809281e7018460b890c81df010c01e815502a621c4077809900522092077c061182e21e2074c3d10cdd01f60308c17107d01d6030803d08c211cc03a807d12160d5442d802f00da107c339891b00c200f420e866b11c6090c2ad87270b021134463407d807a010c3bd828f0c320aac079866b048610740a981550132039c03085a30c0601f4472863703a2249c49183d10bc101f602186190556054c0aa809901de188c20e81530086055404c80e700c20aac01e85a30c060c6419f807d106218dc373884a80fb0aac01e81070b560804074807d10ae230c14583d1041101f601e820300fa21541e8828a81e719ac121841d02a6010c0aa809901ce018401e886f0b461c9c30187c310d503a60a9804302aa026415082a50c3501d63bd8043051e00f40aa814f02a61864155807501d20264490809f067e0c6431180ef80c204ec2cf40e980860ab401e8871020e2f3441b40758c320aac030803d0f2a104403a88c70b4e080c068c41d11c503060308c1710bd02fe0aa803d029e00bc03a833710b501f601e8209099101e603e8079007902f60498843105605dc416407d807a053c0a9854a80f301e407980ef0d8901e601e814f02a61b4c074871c80ef100c18b4073807a00dc014883680df010c147877a80c3005c021815502a622dc006882b01321224068404388d211cc039833d00de053c0a88061024a042c33582b108de054c02181d708fa11fc1d480dd0016008403b404380860064234847300e60cf40378073029e0544030812506360aac08582b100860c9401e805908de118415081550536027c03c82e905ca0f84175870b09e217640ff8035005e086442a4079807a01e401b802f10b501e6037810b008601cc19285d90c1601e41c6892d05de030203cc87d05de21c203bc07300de0c6c0aa814f013e0aac021832508de11cc073830b0bb20b941d2406180e601bc30c831b055610040218325007a05440a9807700c223ac40680190a3e0d6c418886f071201e2030c07d00c202f203ec14f02a201bc09182430c32100401e86df08d211cc039833d0556042c1588043064a11bc1d5801900fa221c38586bb06b501de0a7815100de048c121810b00ee010a05ec04300de00f414e814f02a2048c12181250556100405f80bc831f11fc12f418388061b0209dc03d02aa053c01a802901ce0cdc41640e781ce00f2021c1b5008501be2f980728087010c47e807308e611a408583388087060c234847300e60ce41b8805908de11840aa814f00861a9c47a83df031e027c01e83bf02aa054418d813b0e1e01bc35b418f88d211cc03983390d4e11bc0aa8153001a1cfc419404380862164234847300e60ce40c78618830711a42398073067200f40a7815100160494155831b045e060c42c422f801611a42398073067200f4353813d11e9063e18d82ab007a060e0178c17076a0efc17488f481f7177c5dc407380e61fec07d413d877e04ee01b8c1681f701cc0a7815104c21dea078c3290c1503b623f88d281cf00a4017882280e7107403940c18216243203cc02101b901d601e8035006e231a039c14f02a21994039803d00ea186415580790216239406080e71196006439340e7807a0dd41558c29107615fc43d40c1807a23940aa814f10ea007439388cb066e217401785a30c0602760e881e5116101e603986190556100401e8155029e01e404e80c110de00743748635083e00d401788c3066e215a060c77b007a00640608035017d030601e846f182e0ed41df88e300f6157a04ec77b063e00f414e809d017e006405e40bf807a05540a78029005e2354010882d066e208a05ec15102a6107c2d186350c060de431081d0813b11bc23483ab00fa027443440a3883e1faa04ec03d02aa053c14a829b053a0a94150886d066e213c017801f182e0efc1a4887080fb00f40a78153003a1ba41c686350a16107c0e980ed01e21b2a03cc0730c3201de01e88e906ea0aac0aa814f00321c9c467833710be00bc2d186030c6e) (ReplayFast.packedGroup 6 0x122c56d445b902a2a9a179c01b0c5e0ed4179445188b600d4228445b88b62724015895088b700c4017845a85e70e3c0f585d308ba18ac0b985c70f460bca22ec0ad0afa174a111c1710f561e841498222826f0f6c41081370201116e013896e88a300bc0148952878f0f1c13b444f87a218ba210c069002a0bda1b4c3690b7e17ba202c369078f0f8c2f743c58ba21f821d9c48f1581030e2eb845101850ec6202809c87570cb43df427783ce0da20efc27703bd0b3e011862f06020e9416782e4874b14742e443a383e603821b4c17b00220572152c02709f909e603582a484c7004c13c406f88ba01ba0c2c26303090d161808344808b0e3c022436385620c1a182c3b304f50af600f82bc85df0694255426984d20eaa142c4ef060909ee21282ee84d7066c2c54265865601ac126c403176906360c68187046605c211ec36309ad03b600f83e680a303b459d8051156508262ba824c83132c2c2448b26830b0624210818483a307441048b0b077e2c7a104c3c1078e2c0a0fbc487150503b607681e503ce2982076c83d145100ee273803b051102fe0fb83bd041100ee1d280ed04d6139c23f85730a2a08f405f84c304ca09ec3578285007509ee15682b108e20e8a132c57308fe139c28a83a5047a03b413580bf09860d7c26884c306be11ac11e826500761352132c23d0b0a0f1205fc57309ce072404c8587017e158a076c44d055a0ac4076847f0ae613141b4847108fe15cc26284e70a2a0e9411e83a30e0a09ec13283b0889b11fc08d444982f2267c0bb8984888f0dfc209c413013909ce12b869304e60652222c2af17a90e6e204839b07010b7e20f86150c520b7c16b4443804219b221fc4170c7214fc12d8512870f13bc1c3437986f22334022c045174110d600f8a7088470c9c03e441d890e2a22208c25d029d0ffe54182af091229f2049c32901250fee3dd83ef8bf62a820bec4a302f90fb627883e584ae08821f1c0110b4903de15980f700110f862dc8bab010e0afc09686fa853f066c195829e877b05d40bd8a4287770eec5108a91071a2a5a1ddc3bb143e0e4454643bb871e0e2c50e43b388b6118c3524127825a049a126c24d0ac506e615982af03710ec6270809882f325dc55e8179154107de4b481f712bd0eb62458b84875715742a9432f865e02721d2c4e708fe22221d1c4e70ac10df61ce874e86e70d0c2e4427784ca09dc3a2837283df07bc113411f86fa047c06f437f870e0e141bdc3cf072e02721bcc38f03d62f4a1bbc3270dd60c5a1bac38f0d790dce2f1809886c32f4418b435d8ad62f0c30084ed0b0608442b184010486140c1bc4313857615bc189435588ee14cc28781da869f112c04d8146869711dc1c1434983ce16820d6c34f03590d16317810b05c90cf620f88768673008446a4337856611f218dc641002a00344b2431988d62ffa16fc2df06e60c62182c3d105f70e1c17cc38305d21c4c21f842307f20272177c43f06be0272167c44302190aae2938506854b0ca417c42a1803a117a110c1dd0442077a085c44302150a761968466844308c40cb8195089200ea0fcc23104420a440fc429b822a064a085c025059e30141af810a80cb17bc48e405f80ca017c1b68304852f100433140f78c72105c06a825d01ee04a214ac4bd0ac50a2e23b841505160e1a147c3a10c710a2e23b8415020e0e1203cc47700f20e1a139c1dd0dee00ea079c4f5183603cc1d841cb839608cc04c42618b06134a11bc30105c908d61cb825f0702119423182e1046a0e5c11b425f859608de23b8384846b0b4c17d82ca845f1ca4357422d89d20e841c1421f84820ffc5f442198f6e1abc20c825d0ac9083e1eb82e881fb050c07e4209944605e451741f782ee25820ebc443088a135a0e8ca7d15120ef454041c58bf22bf20dcc44701fa0f8a0dac48b169906b61a2809c834f0f3c04e418b8e362aec5698391145906161ae81b8830306040f281eb1695060653581e714a100f6012839f0079035e20b8c1b01ae14fa0aac43f05d1015610e83db00a9054e12487c880ab0abc17482e702e205bc00480550abe0fec2678534821f043c07f415182a225d44bf81e912bd05460a8899b03d6258a0a8c1e703ca25aa0a7c4ed0ad104ee22182cf06be043201ec03d070504961b0836b17b504660ef81db04ee099404c40cf88ee0dfc1e98078807b00f40674115807a069a086c03d09f1042e01e83a2820f00f411640f3807a083a077c03d10c5039e01e818081cb00f43aa40db807a08da06cc03d08d9034e01e853881a300f40e2403b807a00ea060c03d022902fe01e810c817b00f407240b1807a036204ec03d01a5026601e80b0812714ec1c5866280fb14ec1c58be680f300f4174843f0e260e0c3ba876280eb100c24c406f828a1a12030c03d08460eac1e8871312060ba202cc0ff046a0462023c3010f05010e156804189060c1a01ec29700b2053c0a8803d1262010201ec14f02a224c4023841d0086246401e88e9077e0302021c0611232107c31a804302a2054c03a837b00dd01d6021803d02a2054c1df806f80de078433c818510f101be48c8061007a168440e820104aa233a02cc41d12320184021803d029e0544085828f0c32048c2008243008200dc2d1841f052e180c314805900de01d404e887480eb00f430c84010082)) (q (ReplayFast.packedGroup 6 0x10ae2458b5a884b0a9425f84fe87830f040034413891e282a1b2c41f06c9103e0f2833087fb28a400e8ab6869312443ff4205840a0d22108c4bb04210f6e1c681e517ed08663fd86af01aa0e8410c418b94620e2401d818a87b30bd42ec43d789162cd21e7c6f514d90f0e2d1860303ce1bcc5dc43c1974607841f043b9891e27121d8c48f172d018e01080628757079c1a543a58eba057a1cec48f11bd0e5e4d18c2914bd0e4e2f786030de90e060f3838b0ef909560d98192844701ac00b8bce835f0e742e540ed835e03b20b6c0ed02da09520d7c1af090204ec111437d89ee03aa1b9c03306cf100c5e743658c52242210ac027041701b42054119878200a460b40ed8e5a09540d7859101da134a05ec215041606bc39680bd0231081e103802f0b410d7e15982c686ab1db41a6c5a90a161bd21a5c02b12650d0e0f3838b178d08ae1578306839f07940e7421b87b6086c1aa8444826f0f6c3a181370456084c60341a58716069219cc16502ce1292198c01f065f2e9c17cc1630b410bbe0f38ba68277008c317830102760b9204ec09d0bc106461218199032103261e980c8859f00c4459418d86521d020b6c481035e0b3c076816d05de0632032c38b003e079c3c58064821b008c18082e7074a0f5c08640d381a61112098c5b50e9502761e883cf0792120c1ce813106260272064c4e905f20322190c01102ea080c25241c38902070a0b5c16b11b90c7e00c83aa863b008c156800885ff0c84383843085c30f4c1c042dd83ca1de216bc28d05ed0b4e0f28a488257048c2d8812a859b05c457942cb8df20bda083c4ef070a041c1c34275862e2f94608405987a60162136c26d004609d411b830100c611dc1b282cb05990376012839f05ae0b34180802504da0e7c1e783d3059a0b4c17e82e108ee0dfc04e842901b90b5e012839f06960b4a081c26d02050b2e1cb844684db0e5417f87750595040e1b9831d04da0d1c16b405980b2040a160c2e704bf097c1b382c105fe104c1c0425f884a10ac1c041fb83f60f3c1e482dd06860b841bd826d04bd07ee2e483cf07920b740fd431d86e607ee136831c8263120c27481fb084e0df2066c02306020c7c2e582cd019a11dc098431385fa0c4c165431f85fa1c0c189c35f0b910b76198832e85af08d404e42c789d20a220e0c0090282027c0e086b8852f06f41ea8389052e0e1a0efc62903bd072e00885fc82f311240bc81cb02f62bda15ec48f13410a0624589c0822f005400b800d12bd038e24589fc81bb038c08b80dc84fb09f424588a684fb211c58c426d881e0ec211dcbc30fc1089e243898c842f005c0068976839705d40bc41b1891626a208bc23b022d06ae0ba891c835307c40d841a585ba107c16b405380a60ff4185417195fe100c57a40bd88ee091405e416f8cbe0af20aac3d902a902ae055809882d70d3405a415983ce01220abc4f50acd052e1c9826d044d03b60a580ec823302641dc81a902da072c1e140ed85020ba2069c21b026d033e1e88078816b06cc0c984b509a9012602487d10f5e0ca405a85bd00da1f6c00f80cf0fae00c4069864d1001034e02487d10f5e0ca407640cf80921f443d78329019e03b440040cf8f5e01243e880d306521f6c3d780cf0bde2ec40cc8603016a16f402487d1003e04640b881910402090c0e987cd042e19d43ec41198fb61ebc06785ef003e01243e880b50b7a01b423c815702321f343da87d3185219a42394157834a06ac3ed87af003e033c2f7815d03c211dc10081570f9a082c38b809882af1f6c3d780cf0bde2ec40cc80cf0c06177c0e940d380921f443d78329019e17bc06940ed80921f4405a85bd0fb603b43d740d380921f443d7832902e6033c301816f040201243e887af065202d42de87db08f209cc3e680090dea073c3e981570042155c23940cf80921f4405a85bd00da1f6c3d7801f08ee184431381590712033c400831308020e143ea838d07c61f4c03d8472819f01243e880b50b7a01b401980d2816b033c05a87d6819f01243e887af02d600ac23983290072200401a87d9019e1f543ed801f00f61f4c1c682bf0c2609cc2d4850b04f905ae248880100921f4403587af06521f6c00f864c81a71f6c3d7801f0b45012623580d308e611a402440d38f5e1f6c00f833905161f5421e87d3012f11e461440498f5e11b43ed801f0292170400385b306720a2c3ea843d0fa611e4004802108e602a404b880105e2098c0248325092205cc18f87d702d605b204bc7af0fb6007c19c828b0faa10f43e984790012008423980a908da05242e080070bce034c163833f0fae148c04b42c7816a16f4234846d01a6034419f81a3058d11be32a85f0887b0e343a94339867216f421e880108de0ce405a85bc8673142c2d487db0f5e007c2388027005e00c423987d90fae085c3e6867703ca0ce43e94473935a11fc4d544718fb61ebc00f87c4842f085c08c446f89221f5a236c06908d716f405a843d0fae12444004469804e00b42de843d100109f637a87cc84e711dc13e827288cf11dc00f84658b3e107c31181df8c2618ea063c3c1018d076e0ef81da874309c42608728817b064405e81dc83fb0e7c1d084848387120c0e1846b03f904663a284770e920462085c2e502160b9a167c345059d118617f83c905cd117e007897288bb) (q (ReplayFast.packedGroup 6 0x21344aa41db80da00c41e885e109d20abc144848b166a11945a441af835e036c0b0875b035e069c04e80db07a208b4064848b13a2270410182d100c21e020d7c09d034e0f442f0822d019213a406d82af051201b401881af09162af42328ad4835f122c036803101c6119419881e514d1027604e876501b5027606d848b055e069c274828901b602740368031091e2e542328b66834f0a140d3846d01b5069e06d8161061a069c02c8767035e06ee2478776835f0ec40f3806d0062123c245833116cd069e06d8765051e01b440e848f09162b640f38b96819f13bc06740bd83b60a1405e40db826a036a085c2e705ca0f240d640c188c204ec085802501ba0bf406680c0825f0e6c17482e7060606b2060c1a7058101e624a863f00f20dec06040cf819e11f206dc0ef01b503a619f82eb09260aea06dc12f01d21d9c0dd812f046a0bec09781bb046a036c0d7809d15c106be03684f3090e2bf40d78483132600f4169840481b704bc0dd8235101e01b42438b2f15fa079c2028993008e0c04544802f174e05cc172826d08c209ec06d423595522ba45938af7046a0274592423580da08d20ddc767058e06ec17dc487155d06ee0dd82c7025e0bec1e983b9079d0bee27982fa879f01b427982af08ca121c2268b2c837706ec5768487058d06ee163812f0cde0f4c0dd83b9805e10720ddc06d1166001c2f78487165e06ec13b83cf14910b1e036812f09e62aa45748b27058e19c4541802f08ca194459142c780da2c9411ac1e7040e19c4541412f850a08d416383e1155e27bc576806d01922cbc09781e715fa10140238992825f04bc55742c7846a107416382350772121c5998aaf15fa27bc576806d005e22e432d809d165e15b40f3850509362e9a1dcc2c7046a0c9c243867513dd0b1e11a841d058e08d41dc83e1155e2bf44f78aed090222e42f7809d02762cbc13b899287c3121c11a42c7846a107411a82af07720f841638487155e2cbc4f78a4900da1dba1f0c3e1046a11dc24389ef00da00bc0c243e1846a0534274880f090e2abc59789ef03ce01b420283cf80f6264a1dcc4871659033623180cc875b006421241bb83d610da0bec1bb02f90a9600c82a4872b0064420406189de01821bdc39506f506be24181ae873b12441ce437f8666244210bc019042d0de6157870a86d7004c27f41ed89e207b217bc01907c1097e1c78378846b04d411a825f061a09e6076805987a60ba402c82e681db0a14076425f846a04d44f4806d15d209e4023898d004e097a13cc06d15d22a0c017825f955202741e18b24846b08d41e982e905ce0cfc17580ef155209e457b423581de04d41598ae9155227a457b8a8300da00bc11a8b2509d20a2423e8467164508d617b86010b6e0a1459341ff954229ec57d802f078504d627b83e4817b02f423e40b18c7e111c204837e80b30f4c023846104be037402c844b016104be3c181ff1825033609a812e816302c42048234816f18bc23080cd0c7e0dea027c2af00120d4c2bc81b309aa02840c9836b009e02da1d4c4f508610e960078974830306045d343a183ca0e343be431983820fca043c687010d0a3e24584268463123c5b3421b8e8604fc0ffc2eb067e09e2069c21b01a507060a181c08007079419c8002837f022c0014185883e18a41948617121105de0f3833882cf079c1d24165871a15ea0a7c19b065a0f0207cc4910fe1038e547844f14b1021e00b848f0916035412e80e3010e059450a40e38922038c0368031010e053c16785ef0c06123c12e80d509160f0c0df80f902ce05961a2816482cf26bc03d83ce81f30ab407c8b7a81c7021c0a7821900d2038a0b2c5410295038e01885a30bde073424788f3068a0eb2045c16702ca0b42043c0870116038c248817701ee20220bbc14f01aa06640bb848b140a01ac03d81cb12b105de06a8199030a00d40bb81a186520f6a0bbc9bd138226dc19481770c1e0bac3a183b8830b122c4e08003871a079420780030bde180c3ac408b887a021e0a78031010e061403681e5011506160a78087043207940ea85ef085620e42f8408b81160352043c069034200c40a782190a9e107c31a81ff010e097406a848b037e0f0c0cc818516c62d94147803b0e0a19845b0418586520f043058021071226b401d89aa810f001c2dc841f0c920cac0cd84b31746021c0f3818483ff01a424581bf134a01ec2488b6e837f03540cc81ca8343086442480690062122c2488a59102e297a0a7c48b029e03cc12e86af01aa06fc23584ed0b06158c13881a0829f03cc0a7848b168a11ac074815789222ce20a7c48b03fe13b41b880f302ae086412e86af01aa160c0a780eb0ac6103459a8573074212dc25e832916962f6c5fc838b055e19fc18c83a883ff03cc236415784321fcc10c80d7092214fc0f0825b09ea129c2458b8316de1ee407587d116b60e2c2478b890b0623640a7414b89da160c3ce83e881af105c21f853f1836096c06b8157046207fc2bb814a847b160c11e8260889f079440e4061889e1cf41e8859300c20e0a213c48f1539094e08a825301310fa62c184ed029e158c21383e888db122c235c48f169911a624589ae8893123c479443d84321d7a1d6c0310a820eb40cd8543174605dc5c381e7168110c631e81dc8763122c1d8434589da03aa086c3450219) (ReplayFast.packedGroup 6 0x13c4ff4105803e01b433441018806009c20540ff800603bc05b804f0ece01b40308027102e0712073c04701ce2054073811c81f7009c45940ed8bee05a40d1819081cf011c07d804f141a01b407380ed005600440b085a3075609f42f78b8f06f209ac43f40fb8916039a076c047000606c2073c003008e042c077898b163200440bd804f13ce01b401380e700860bbc58e40e7808e000c4c58af506520eb2064c0c900ea03bc3fa40d98062108203ac0750192016c03580d907ae00640738403080e122c1c6807b14a1039e194801900d601ec073808704ba28941c6860b06b61fb4018840114e605fc4eb40e780d6039a02dc07500b5039e439838d14a5016e064806b00f6039c0778ae100b628e2073c0c9008e03bc57340c980ea032400180ff01ce2ae40d7807b1456123c567838d103e137c28580ed15960de4566859b0f320804101810509b629d2076c3950201039e00180c901fe039c03d848b114a298a073c00308560326064800300f603bc5798aa5030a28fa071c38d0f150326001804701de2c3a04bc031006a273a001c00300eb008c5f8405b871a21ca02ac01906c9000e07180970192015403d801900ea000c03583290c9a00c402d804f138d038e04b805500f6035c02380e3009e276a071c019009e011c03589bf0652079419c864c81af00c403680d18032205a064c055012e03240688087009e2772068c03100da035c023808700f6006420f864d0f120c9c06840d7808e03b2068c38d0315025e04b80550192034403d859501ae2af40358b6901c6100c09f8827067e27f40188bce81af011c5b040d1819208c402a40c98916015204bc0550916021c55e4055812e03bc02a82af019203445fc807b00d60ca402d882f14950346023806b065201ec5208aa70c1207942f786030dde17c2064c09701de015415780d101ae01ec004800b01ce290c594838d08060322073c0d50332290c0d08aa881af011c58c40d181ae01ec068806b00b6292c0c28ab081a3035c15780d5001206640058047055e046c2ee80b10f121e2c2d4865b02be2abc2d78aac812f03bc02a809700f628ec55082af17f2011c0b88af504562bec3f0834d0c69025e07781c480eb0ca4035805b056e0e3451b405d80d6016e201832900a6196403a405580ba025c02a804f00b601ac1958145056e0e34068807b1445034630485ef0c8e01ec0cd85430962125c521405b80b601ac07d405b855e01ac02389e115f21c2c04e81ff00f604fc09b890f067e149457f405580b6034402a80e6812f0174090805b012e071403581ad06560adc1c68812835b0ca415b838b071a0faa0c2c34d103d048602e80ef024214f40a2806b00f606120a2c1451541061640183931025051619589e1013a01ac0cd807b147607941c98ba308ae189c042808d06b1048603581c501f70ca415b838b071a01ec1f5405d808e0abc085805d012e0024005805b15ea2904553832900d6079430485ef0c06057c0cc819b01f6201a02ec04700d604844ed8abb154e0064194864d005e29dc02e87428243011c035812115ea279c00f83290c9a00bc10d8a808243048402e80d101cf039c0a98147069e083a02ec79b043a017426d412185ca1d0c06880e7069e054a04fc04706ae0ba404f814507e50476023811781de2a9a085c047020703bc13e4101809e276207fc047101503b6245808715a1037e00c852e81b3011c40240d7808e09f2067c1bb0a79024e00c809281930ca41ad40538032014a023c04f008d02c608581e5022d01e600c818480b30064203405386522ebc484404781ca014c14280470891014e02c805308c213dc058405980a6032402c804700f20a1458b827900a501660298059019307ec08182e705d20d1c06c405980a6011c03c805901da220a03cc07900a7039402940bd80322b0a029c04700a602f414288f6817b014c0238487091e2c42029c05301ae13dc15780bc80a7011c0728053050a2d0c07288ba80a7011c0728053050a282c07280471181014e029804701ca076a029c0cf050a032402380ef01ca06bc0298b17171600c403483c280a7033c02380ef035a0abc004828501920f4c38982e7008e03940d780530abe03fc08083f9040207e41708121023a065406f81990ae2153453241ad87a60b9c17580c9182603940d783cd035a1024170842f025201a412181d2819f081c077804701ca29fc157848f019e2a520e9c1d3040a2c545dc86030c220f8c150898900f628fa102c0310c8a2ef20e9cb5d15e600c410241918bde180c0ad819103a5081e072804717e20a145f6804701de0a140728207044e2c5a103c0e5091e002c0178af3046a081c51f4235801600844c48069029210e41528b10840f07940348206844f039422441db850a2fb20d7c019002e2ae20d3c011057904be097896300222892097c01b0749045e0f48aac8217288c0f38a46813b005c5504061844e264a023c285021602741e9804700c204bc2ca410b813a0c3402c821700c102de2dd80b681bb10d453d40db801a25ba066c48f11cd03064c0800f146902de32b8aa0813b0274030830d016e002c08b80dd01820334161810a813b027403080db002e2b0206dc061002e121c55e409d8032018609a80db034e13a404e83d1019208b42f081af03b6272c4f989f913760f441c180610712)))) (q (q (ReplayFast.packedGroup 6 0x5c60e6818b008e2a044b78651150e0e2c0f3877d1505036e1838002812729f406d8a7d00d6024c2408a7102e22a1206dc0dd14f622fc036804f1391024e20180db012629ea06dc06b0276036c09d8589009e1142160c0e514fd0af658182bb89122c6215bc033005e29f2155cb1500ba2cc2153c2af0081019e2728066854b011c0738b0e854713bc1c242a180d6014c16c8054852b2c2401d8b0c851f01a41f1428980d2278a142c96104be264213dca3d04be2c2213cc48d1611003e4bd800f145909b6183839c84d70e2c1304263806222f2130c06b10e5096e201809284b319044ce8641001e295a065c4590882032c11d423d84ae065211dc257025108de247849116ad08d601c8031140d08c601c86828457124440c422988061f82039c047056601cc59e4227808e0acc039839c822300c4015895c81fb044407e421d880601620f4c03103d2032450040d180d6034210bc32900d6100c00c8bb4840f01ac03c4205808e03e20c6c38b031907fe24780e516bd07be130823d0f8d07a6018802b12ad070e03681ca835f12443274185864a0e9a0b8c4030ada0cac0cd836082d303943a8415f891e28620abc4910ab1050e22480e5073904de2458156823b03945c1410d81ca2d02080c01703d103fe008858c81e30074216405980d6016206cc00d035d03060a180c0813b006404e405b861a016a067c047021901d618680748107020c077875a817b13ac241814c810703fc04180ef08b5020e10380ef017a033c078808315460394552817100da070a041caa301ca2a940368a230a822ab407980c912e6009c12e86af0346057c20f808301b103c607780bd040e2a8c06780e5154a01b451182af1562100c0788aa107f605c437482a7117e18d45558aad083e063c0c280c912e503c60728aa51562100c0368a2301e22ab43f083c50c6a0cfc11b897302be16b2078cab101ca2a9403680c312e6057c08040cf840e03bc05e8aa3026e02f407780cf01e204741038aa3061a01b403a8973004e309c55080b7083e07ba078c20701de02f45518137017a03bc55680cf040e2a8c186806d184e2a841c5816901e601d44b9802701e107be30986511556115455441c390e62a820a2c2570351033e07780bd040e2a8c09b80ef017a081c5518ab1061a033c03a8973004e003444c40cf87da033a09bc0e5154902f610380bd0621047612c81a8817b039440d80bd023a15040728137028a032410b414584b206a42ca413780da02f408e86510a8200c40dd841f0c52082418b848b0289047609b80e5017a054c064811d0386122c55e801312f9070e05e804303750476036811c828b2af41938ad4826f039440d411d8062162422e40c3890604ea05ec207062202f409b80bd0186086407980c9042e01b4157803104ba035408e84ed0b062fe414a814a823b0ecc08e848f15b9030e05e80c3026f086440d40c3828a01b405e81c30376086406482af17f204dc2458a2f15ae2ad453c897d071e030a0e1c1bb09ea03ac2c181fe828b02f403682af043200c40f780c9091606ec4be820517f208240a28c17067e0ed40e141ef89ea09640f780eb07d206ea0ffc25b075102f6103848b017a2b1206cc6350fc102f610e806d01b2122c01880bd08062af40498ad6817b2b7c56180bd023b0ca43d240d98916087418680d9043a122c036830d006206ec56d81ff07da0324102841f04ca18d4314811d15a903660ff8a2f15ae08ec06c421d89162b24072820f8916081c56240a38032028a104c401082103fe02380ef01fd081e0778792840b00344be41ff95b6100c564416f8716007c20f816e824f079409341fb868201b41b9402d805a0bc416f826305b6245a0a4c48309d20cda09cc1a30105049e03487ca812b0664121846e811f066412185448107100401380070b7205242e080a9011e02541878139024e020a0fcc06b0f950476608811d062d07de03683c283d3066c196808483b7168c5d186030ddd069e0348017034d05be31a861302dd06be0138069035d07560088069033616320e9c4e7041104c600c80270261070619987fa835f02a415141ad803e006c52a4105864e04120c5c0e50191020604a818b0101069e013889f0549053e00b814e8287006c008896c8247050c09141a1803600444b3419185621c2a0aac15502d9062e0968228818707a40614185804e00ac4ea408f804e023a0b8ca23071a2a820b6c429083505a600c8aa082bf117c5114107882a041a0a9c4eb07c90516035800d179d023e034808e8243050c0bf8c2702a6176a08ec389064a18ca085c3d5070d023e006808e8157045405540ff8f261fa2030c01503a9000e07f806101ce000c036848b009e2852001c08700060044015848b0b122e62001c00308d103fe2478060819b01b41e3406181fe01840778b27019a039c02789ef002201b410a84050806079c5998541165d03fe030800301de264a030c10b00c2004407380ff090e2ca420182150237013c3b340ff821603fc066410b81de04740f2848700c2004406680e7055e18fc085838f1136046c0fb87670af20d4c0e0411d81de121c0668c271485046e036802701f616842e7865b0555042e2a08b2480c3000c077806081ff011c0b640cd81fe039c085805d010e0332085c0ff091e021c0738003034e26845b68403042a) (q (ReplayFast.packedGroup 6 0xec1c480590802097438240ab8f1e024a04fc1bb013a024c23f805b08ee01ac3d681a5091204ec1508b190802042c03c80371505024e0dd80ab055e03bc087870b013a016c04f807b0226012c152806b016209ac55081e700d602bc06d8827012600a41b4833d15ed02c64c2838b016502be0358405004e063457b409f81560abc087804701de1c2c0dd80f305a20ebc05780b101ca012c06482a500d6061c43981790e6101be02382af013e01bc17282e906da0c62089c0e50155043e05580e5015603bc0dd82af089a012c02d81c5008e09ac13e40b390e62612055c0ef00bf2a8c02f80f71605017e02f82190095017e0dd8af106e2007c07980ab01aa1a1c0cc80db05120ca409f8557147a261c010811307820adc00480b300be08e4087823301c20fc40dc83dc837706ec1a280f301de20440f681bb01de070402581d5068a000c47641ed83760d14077853c83770d1404381ba83ab124407783450275060e194804a827f0ca40c1813f15c5060e06780f3161904fe00e8aa307b6060c0cc80d51619031e15a83fb1446011c5208327027e286c0ea8a490006031c51c81dd82a6016a0eaca23008e290403581d500ba0824525413f94460c9c09f8a39000603a4109413f9446011c520813f00d6075619384990cb20dda09fc0471482100c0798a4a81d304fc0748742830b08c40c2419784d206520c2c0370b8905ce0238165908a2c320aaca3d03ca2b8a09dc489091a2c9a093caf50096045c0938b0300f6262c09d814f833208f209dc3290f3e2c62093c2d50c0e0fb458f40cf803a060a053c193032a092408a407f904e024a02dc0a702762cc45568127019e012c03f80db02aa264402d8b0900660d041118209029d0556556801702762cc4067804b00fe036c03680270b3e10ec14f8b2b029e13b410480eb00aa2bea0a7c12715d6033c0258b2f000609e209dcaad024e033c025807f01b6100c09d8b0900ea264400882148277033c025840300fe036c0198341044501fe027807e824f033c0798257024e2c24023814f150e04ec06d817f02aa048a09dc12716120abc004800b01e62cc40238b1d019e012c201827302762bec02382ab163904ee0238b1d027608544c8414f824e2c240238b1d01e62cc4067804b08060abc004800b00d6102c014899100460aac57d4127891a0fb45974101880609d2053c0a7163903c6034814e819f039403f40a7808e01fe3de8b088097012c078406384aa06cc0e3404b954a018c5888489160203244c48487162e2b940258b1504ee17bc14782128097012c0218af280c7012c0678af280972a94588804b15ca04044c48381162a0e8451f8489090e2c0458b82af024d012e5888489090e2c0458b84f101a629fc025807f014e2622025c2af031e012c589806302ca30a451f41278e16061203fc7cf1602034c53f84f1162a0e2c58886d705ea05ec3be8a3f00fe07840f6819903ba091414d404b8f9e2c040a28047161e262451f804b16210406064825a812b02540cb40f1847e2c3a031c0db005e018a053c3e50191018e00f8047161e01a42cf843b0b4617bc15a84a712260c7c080854301e20bac053817300c628fa067c885024e09cc067825a824f096c55284f1055a11f42408b13162226240ea8212802b0054093418584b6013c06d898916261f943f1818515e508fe588804709122c02109c04f01b5075e298853707ea075c1ef405f88f6084c02f8770821f241413f810e80bf0ab4157823f0482152402f425b8f9e2c02017c02f006a036e0a689df05b6036c4f0816913ca1d4415782df01061c2c001414d85b6096c23f84eb029a1d4212dc16913ca03cc4f880db13c2096c16e42db85c2277c16d89e702d2279406d89e113d60bbc16e842308060b9a177c2e113be036c4f089eb02d2279416d89e70ea20bbc0a2883513710bbe0b4806b13c90b864f581cd01b627840b489e5064e27a404184890336278c3cf80c912a5036e04182e109060ab40b489e505de036c3a842ef85c2277c05e875085c3309c16e82db13ce26e417083f713c60bcc04142e18ece0b6c4f3838f02d227943a882e112a627a406989c90dae020a173c0f313e10b8603a89df12a627a416d89e70ece020c0f382770bde17b45e28453182214241ae89f085bf0b7416d826b13cd096e16d825b13cd0b7650980ef091627b202ac06b00a90b6e023874685b3021c04142d38d220952168c3890076243a163caf1009e27820e3c2c7038e1672040c0690bd217bc2e0845701010b1e0a085510b39093e127819e83d3006c16e419f832a065c0cf8114807300e40f440dd81ca0ac44f180dd14790a4e00c8afe84a7066c583424b8f620f0a055c24b01560a4c129408f83ce023a160c2c10587021c10742c1810e09420afc255012a1c52088c04f0062039408880c9006a274c069815e84a3013c04140fd8366095438a859d095e09440e38099042603f2047c715011e0952127c245049e02aa0b8cac5010e2dfa06ecaf1160a2a8c0d380cd9852261a049ca7d058229c453e80931506073402d800312de013c02189c9019a2a1a049ca7d14e20b0c0498a8b14e229ec0b88a8501ca29fc19382c312de0374163409394f6037453e804715020ffc4b780e514fe024c0018a870e162a1419382c7809e27242288a8300da0f62161c1cd0315) (ReplayFast.packedGroup 6 0x4b414b80fe816302c405cc047006e023451e8af1072202e2058c35f00b5023601b80470162100457880b907120a8c04640b98032001c0258329006e011c15f8bad00ad02c6023803715e2001c02580a301b60acc61482ed00a9028e023803715e200dc02382b306e2001c02582550332027c1948b050f3e261c6148135008e00dc5718371013e05540af404d81ee016201bc0a3026a122402382b3000e012c01b80ff15d213bc23e80b100b601241af83270f260f9c06d87dd04aa06cc0af826703de07840f28399148607f422180fd045a013428c821f023d02c6244813515d2028c05880db011e1e4a058c0370146001c025832907cd00de01b87ac814700dc00c87ac806f04d402380ff0146052402d8489000e012c27780eb15d2290c591839f037a2a0c01b879303ce05ea051c48915d2052402d800700961e4c00d808f021e036a046c04701fd001e00380ef011a039415e408d8516011c077874d00cf13bc07f400781de001c12b8007044213c407280fe800f001c0728ae30f4e001e0e682b101c2039418480db0162001c01982ed015e30a408340078612036c03480e10162001c04681cd020d001e07080b10172019c003830901b9001e07080b1013a168c2f780a303322ec40ed81e30786016c0038bab0c8e0c2406d80e505621224066804901e30c1c07f40cd853a0c7c196817d0961019e07080b1013a0f0c02d80e500ce2bc2058c30901b603940588069002e0f0c02d80ef008603fa058c2b905d902be0578af080cf1234244808d00ce2c9a051c23d04aa036c0ca82490326045405184a7056a17fc02d8107019a07cc058848d0066042c3f280f10042264a085c5470a320e243f74107803e039408581071479042e24483551485033604180db056203943f280cc820f0e343a980e5069a2b8a07fc6050311028e05180ff008e041c47640ff81460654124823d04aa03945818b0715c60cd406a86051616064402d83b706fe042c04640a381aa065412480ff0912095406d8033163204e45918191066a016c1db806906fe028c3d6410b8bfe020a07fc1070271030e00c87b3176101660b98ab102ca0164061870d1495030e02c8b21009e036c07f899505e6030c02d405982ca2bfc590805914960e3408982610095016657f8059108a044c58680c90216265202ccb210226012c0358059028a016a02cc371056a0a4c0d2805882f7005c0fc400f8342003a0bbc1ff046d05a60d683fc82b700ec117414d82d21d8209dc00102ed04e6248813a82630b540c2412d80620ada044c2d9046900b604480828027004c016412580020ce202ccb0d00b22c8207fc113009601b400d8b2901f605ec07f85ef0f6a066411e8aee822703940b2410f806607da085cab11652069c10940b1832e0bfa057c0e5005f012c02382d5005e29ec03580af0192261405b80b1059a1abc12e8139058d02c616a804715ea02c44c240af81a60712017c0af0216013c017410b82160fbc025806b008e2bd4079810e82170abc0858c291309042e025806b008e2bd4014800d0b3e10ec08582a9021f0b34205410b95420034025804715ea053414f8af900760b3410a40af819226140238af515c2012c0578aa0820b006c045858881d3100c2cc40e18612020a059caf915420c341b880f304ae2bfc16680b314760dd40ee40b395f206a4195805b00d6066c03b856d17a101fe5508af915c202cc03f8af081670dc41868aa115c202cc166809d016a01ac06fc1b3091a2bf409e8a7b01fa050451d833f069a1bfa059c687016a02cc57840b581b6123457e87b1068202740368367179e082457f40b381e62be4550807f15c102c616380b7042902363d680e515e101fe18681cd019216ec04680af064e01ac03f40af80060c340e680c90b76011c16a82c7042a0824166407f80060b54082864d01b600a403f408d80060c340e680c90b76129c4c2804f064e0b6c03680e908a21932042c04701ce2b9a02fc21d00bd01e600c83290c3e2eac15f838901be18945e185e700be2c14302836b093a2c2c4c380791606100c374838b147a2c2427283a308fe067c1278243051a2b8a03cc38900320d7c02d8aa3072224740ad8a3d03c2066407080a680bf2c3402f830d00ae187c5d580df0bce2c1c582849d0a862a8a02bc04b00d60ca402b8079160601dc58684ed11d901e602b84ef11d9015e0258079160e015c0cd8aa280f3012c1948019015e01ac18b847d0c0a2c2c03c8b0300ee0824586407980d60ca418a833f016a278c00c8297056e01e202bc329003201ac18b8401062a0cfc58380b116060e140ef838909ba015c04284d909aa06cc4f1808d083d02c618b840100ee2c3406a825d0ace09c411740af80d60c5c200847b05662c0c03b8b0d00be035412e8b070332159c094856b025a145c25940ab803e0c9c126409f822e011c55140938032069202cc0e504d6012a01dc2c1007603cc02c82e301920b5407781bb01262ba42438aed064615e41e581250615016601d8047055e0b5407781bb01e60b6404980db15ce2b84574844d0316039402d898300960e2c0368130807703bc01d82c300bd00ee16180ef01e61e9c16180ef00761fec20c813b0422240201dc04b00d606ec04e8093013e02ac01d805b00b206942448495163101660358687049500ee04981bb0f5a))) (q (ReplayFast.packedGroup 6 0x9540438021042e281a010c48b092201b40b8841f0c6a139427d84030156304402483890bbe0b5a00ec001091612446138b530002122c24880131672006400e85ff06120c341588001091612440a18b7b029a30a41b189a30fca012200ec0190002122c2488b6f00d6021c0ab8403091612440e589a300420ca448480530c3e0bac2dc85e70185006600483490001005615482d880270fb4006c39d01fd0026006800900021244247847709ee01ca006c0010012122c248804707ca2ce2004c009000205840238751044e05ac12a871501f20664121806b008e122c2488ac50566072c1cb81e5024a07a2004c00109161244023802d006200340368013039a089c0048b530662119c0ac40098922011c613814900a208ac00d8009174d004e000848b0922123c0238b7d09de0f940008047026d0036006820500010036000828b044d002e1c685d480130be409b400181de0002003c06900d627d2000c007009601ac009800d00160024003804b00020cfc1a080db063a1a1c0d98255013a135405080590282029426b81c906de100c1438247027a0ffa000c01d013a00040068009000e012c20f83670c52016418a8687065202d2009c001001a002c00480070096005406d808300da0d04011872b00220d9c02c80130076150400c4023801a0024003804b002a036c1a0806d0002002c02180b706ce2f3c1048058802b0094006800b09f6002416a8015000e012c0118a9f0d0e1c540d9805900c6090c2018a71077e1b7c0db8bc1155e21942c0820103ad008e000800d0016002416a8015000e012c03186870e2a06cc02c82430806009c4b783ff002201ac0118c170e160742013c403077e06dc2c084d7067e088a000c0090066036c000806302610006004803301b600140008025001a0054003804b063a009c5708aa10d0e0b3406f4027800e012c004803301b60034343805908060a82012c15300150076004800b09060ab416a80f0801b002400a82ba8017005400582bb0011002e00e800b0019008e003804b00d600243438059080604f41328a84801b001c025806b0012020c18e8687036609544b98059038e0034201813d14e1007602d8007009601ac00480930f5a0022005c0170016007434380da803b002c079825d01aa00ec02d8009000e012c246814b021e2bb200cc0b300fd002e003804b00b200240fd80db00b61224047871504ae2ba2004c01904a200641578009000e002c012802f003a035401b401d800e012c00c82af00160024012802f06520074013807d00b6008c014803780b2007400c800700ba012a014c199000e012c19480190192056c0e980290b06000a014c9830f3e2ba2013c01d000e012c200840300b2035412e815b026604a2005c0230052016406a825d0016100401b81288017001c0258019003a013c06d806d01920abc004800b004d00a6003804b0032007402780db00da032415780090016100c013c2150212260c1c9896080470064003804b01e6095c02c8023005e0ca4003804b003a100c00c82af019e01f402d818f0352031c522402384e603cc00c82af001200540038c2700460b1416482e506260c1411d85210866232419d402380320abc0048023184e03cc02c800b003a001c025806b004e00a403b861f0bce00f452280bf0a8500f600e8029000e012c079805900d601dc3128bc304520772014c019055e00240118c27000e012c00e80f300b2100c005801500d60cac013898f0816085401480db150a034c01e4027800e012c035801d01e60164201825704e6006415788c9031e111411e8693050a04ac02d8199033a068c141825f0132292408c8a1b0242083406d81d9004e02a40f08081077a057200ec019002a001c0258085003a01341958b1b0902111413e404d802a0074003804b00320214157804d01b6015c5e6898a80af053c2ab404d809e006201ec25700de05fc091835102d9007600a8019022e001c0258085000e00bc00a8127148200740a9814f0cfa016a00ec0070305006600a800700962c0c00e8019147a00f4057804d00b2010c0a98b0b15c62a8c201834d0c6a19cc35a852b0a5215c4376855a809b00f40578541003900f600c8a3d002a2c0c003813f009500666138af1000e012c19480190042261c0268bab06d62c1200cc03d184e2bc400c800700960ca4035801d09f600545818aa3009a2eac17b82bf04a60e2414a807900ed0136003861f00ad00f66138af1003a07840f981f103ea2b8c55180a7022a025200ec0151606001c025805b003a02bc01e832506562c1c240803b154601642018c2704f500f6003804b002a2c0c02d801d015e00f41c78c27147900f6003804b00d60054581803d0202016201ec0151606001c025806b01aa097401b812908022f9a01bc26f02b500761c5805e802b00dc0238015002e2a8a00ac01509ee007401b8047009a28f4139803c809b001c0258047006e0234583832b06e2027c00e814900b607ac033804c811b00741be801480cf066c05d4015808e019c023803715c600740a4805b06e2005406d808f013d005600e8047006e2b8c003804b00d60dc4046841f0c52028c583832b062e10045ec8a3d002a027a051c0eb00390236023801d063a0bb200ec037008e001c0258af10146036c036808d147a00740588b07064e02e402d84e9040e) (q (ReplayFast.packedGroup 6 0xc0048007000a0f5c0004009802600040b08003055a00440208009003e0004003800b184e0394064899902ea2cfc527800f168e02b42f7804f01f627da005c00101ca001c064801f010e013c00a800d04c6005c00c806d0036309c0728007019204bc0058a5101d22d2a00cc0070b2e000200bc2a70021005600080e502c2000c00080070fe50046003800d002e06d4000400b969e001e0028001039a0054009800b009e0084003848f07da054c00c801102ee27fc52d8b6b080600c4036859880230abc048400b80260abc5e6801300420004245848f009e02f461380e507da08f4060819914da0004247808300160b744d981c31715002e0f5838f174201142f78401095a1ff411d40058022008c0048001002a009c002803100260074003848f004a09440278111141e002c4e240258002001c0098031006a034c0148025009e26da014c009009e273a012c0010026001400a801f0016044200ec001004e004c0188035003a00944e680d30825009e00f801d004e004c01480d10056034c000848f005a054c0b78b8a805b0004247804f00d2282a015c3ed0002058403d802b05220a643bf822503b100ae004869304ae04ac06581470136163a014c0130012000424580d11705009e013800903620002013c001002a0094003848f00260abc0138273005211144ad89b500da2182014cbd512d9009e009827301ca004c1578001091e2f544d34025809e004a011c0110002058400180090026013c072818b0106265c01289988023004c128800102c2000c245801100460094008810d0025009600081610006122c003801314a200040438b4f009e002c03689f880230004009816107da046c000802d02ea0fb4003848f091608f40cc8bb10bde050c016801114d9008e004800102c200842458003168900861f680090205007e12880128037122c000400b8036002a00ec0e50025005e2478000802700041ce800d00020fb409b401180360b3a006c0ef0007003400380010916000c52f8001001a000c24581710042197400f8bc5095a00440f28013001a000c0008017003a0c240af81af16e2010c5a84021869a004200fc39300210076008800300020e4c0308750802f007400881e5002e006c1c787e1018a14242aa807102cd0076004800100060d22009c009002200340038003002629740f2801700da0b4c5014013800e0034001801310320002009c1cd001a000c003801300a201ac00bc01100360004092832e802700040068003091605c42018013000e0004001800d02d20044245822b16a6022c0f282cb02be01b43a840138002000c24182ad04d90046006800306220002001c0010916001c0088003145e020c00381cd002e01d432087f901cd000e0008011002e039c0df8001010e001c2458a6f00120004008801701ce001c0e680750c82007c00e8003056a0abc245804f08a2004c010815107761d5c0ba8203116603b2010c70b14d2270403680aa803f0004008801701ce15ec00f4013866201b4009401f8002004400b8087000e073403a864101ce122c00f806d0baa29ba00fc0070501007600b821b0005005e01081cd002e03940648007056a0964247801f14ce269c0f2801c803f008c072848b000e1d0c1758a630042073400b80e50192001c15a825903ca0e34071803f0c06007a011c021039a0394064848b00462a4c0f2848b06422692011c48b000e298a010c1cd002e0394064848f000e25e40418a2b159e0c8c413881f076a29d4280820301e9007e0b181ce803b06ac07185ee802f0394004880a80230024000848b0022039c08e4011802203940008143091607340038ac914c603240f289a502ea0c845498743104e0bac06c814c8027001c4db8321129d00460008251010e073403a848b000e00444d88a6f03ca01ac1a54011802600041288003039a01d42458007002e25a405f802b0022013c4e082a700da060200bc06b020a0942009c00104a2073403a848b000e0c6c52c8179009e022c0f28ba700da27f2006c4910001001e0778009001a309c000848b000e2d84072800104a2122c613804f003a005c009401d800200c44fe40138002122c613801316b500665b683ed166d004e0008251010e122c613801308062da2009c20b009e00042458c2713f9001e004800d000e09f400480e50002122c5c180090002122c0738b45009e000406980d10012025a003c00d04a2000424580e5009e004c0648019003a007c00383ab1681007e01c8997003e255a003c17500ca001a00ec00d0002122c0728b87001a0abc000848b01ca013c504825102860c1c47d804880330034027800104a2021c245801900ba285a00cc0d70001004e00680e50002122c24783ed02a62e241358b96801b00041078001091612440098b39003a066412a800d0002021c00c8491184e00845ac8b81140e02240f385ff066201b45ba4021803a066412a800d0032000424584910026309c011802116a617fc5bd40238806008c01282dd00620152012c5df0685008e2488c2716aa27ec09d81e700da005c19740218922309c5a88b710072280400fc1e700d20cc2006c00109161244613800d003e2d4a006c00d0002122c2488013167200740cc82550002008401887508043000400c801d0332008407c84fb09160d8c0cd80488043309c248848b16a6) (ReplayFast.packedGroup 0 0x102c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22366 : (runProg 6 (evenMask 217) (s22366,get4 s22366 0) p22366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h57 h67 h70 h73 h77 h82 h85 h116 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u85 (R u77 (R u65 Z237 65) 77) 85)
  have u13 := (R u77 Z618 77)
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
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s22366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5850,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1360,Z7137,Z1360,Z1360⟩,Z2295,Z3559⟩,⟨⟨(R u6 Z268 6),Z6216,(R u6 Z268 6),(R u6 Z268 6)⟩,⟨(R u96 Z1605 96),Z7325,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2554 113),Z4620⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6552,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1848,Z7597,Z1848,Z1848⟩,Z2962,Z5129⟩,⟨⟨Z1023,(R Z6804 u82 82),Z1023,Z1023⟩,⟨(R Z2131 u73 73),Z7795,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3211,Z5507⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5942,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1408,Z7185,Z1408,Z1408⟩,(R u48 Z2364 48),Z3663⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z6282,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1653 96),(R Z7491 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2646,Z4787⟩,⟨⟨(R u77 Z660 77),Z6612,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R (R Z1922 u69 69) u117 117),Z7617,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u51 Z3004 51),Z5240⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z6846,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,Z2172,Z3323,Z5671⟩⟩,⟨⟨⟨Z158,Z6004,Z158,Z158⟩,⟨(R u96 Z1458 96),Z7220,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2431 112),Z3763⟩,⟨⟨Z478,(R Z6400 u82 82),Z478,Z478⟩,⟨Z1749,(R Z7529 u82 82),Z1749,Z1749⟩,Z2780,Z4915⟩,⟨⟨Z749,(R Z6668 u116 116),Z749,Z749⟩,⟨Z1990,(R Z7706 u116 116),Z1990,Z1990⟩,Z3075,Z5368⟩,⟨⟨(R u96 Z1235 96),(R Z7047 u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2205,Z3384,Z5744⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6146 u116 116),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1534 32),Z7262,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2476 112),Z3859⟩,⟨⟨(R Z509 u73 73),Z6494,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1796,Z7578,Z1796,Z1796⟩,(R u119 Z2870 119),Z5020⟩,⟨⟨Z936,Z6751,Z936,Z936⟩,⟨(R u112 Z2061 112),(R Z7748 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3152 u117 117),Z5416⟩,⟨⟨Z1307,Z7097,Z1307,Z1307⟩,Z2238,Z3460,Z5800⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z5861,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨Z1380,(R Z7146 u116 116),Z1380,Z1380⟩,(R u77 Z2328 77),Z3615⟩,⟨⟨Z300,Z6232,Z300,Z300⟩,⟨(R u32 Z1628 32),Z7330,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u51 (R u49 Z2578 49) 51),Z4732⟩,⟨⟨Z588,Z6568,Z588,Z588⟩,⟨(R Z1869 u116 116),Z7602,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z2971 u50 50) u57 57),Z5157⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z6810,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2136,(R Z7806 u116 116),Z2136,Z2136⟩,Z3260,Z5583⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5966,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1420 32),(R Z7206 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2378 112),Z3670⟩,⟨⟨(R u6 Z354 6),(R Z6350 u82 82),(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u96 Z1657 96),(R (R Z7495 u82 82) u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2748,Z4831⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z6624,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u6 Z1931 6),(R Z7622 u116 116),(R u6 Z1931 6),(R u6 Z1931 6)⟩,(R u51 Z3016 51),Z5309⟩,⟨⟨(R u119 Z1181 119),(R Z6863 u116 116),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2183,Z3328,Z5693⟩⟩,⟨⟨⟨Z164,Z6020,Z164,Z164⟩,⟨(R u85 (R u77 Z1500 77) 85),Z7225,(R u85 (R u77 Z1500 77) 85),(R u85 (R u77 Z1500 77) 85)⟩,(R u112 Z2435 112),Z3817⟩,⟨⟨Z497,Z6416,Z497,Z497⟩,⟨Z1756,(R (R Z7540 u82 82) u116 116),Z1756,Z1756⟩,(R Z2784 u117 117),Z4928⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6704,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u119 Z2015 119),(R Z7718 u116 116),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3088,Z5372⟩,⟨⟨(R u96 Z1242 96),Z7055,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2217,Z3417,Z5751⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),(R Z6178 u82 82),(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨(R u96 Z1549 96),(R Z7278 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2480 112),Z3863⟩,⟨⟨Z518,Z6506,Z518,Z518⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7582 u116 116),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u113 Z2927 113),Z5052⟩,⟨⟨(R Z957 u17 17),(R Z6758 u116 116),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u112 Z2070 112),(R Z7758 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3157 u117 117),Z5453⟩,⟨⟨Z1317,(R Z7101 u116 116),Z1317,Z1317⟩,(R u48 Z2248 48),Z3489,Z5811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5865,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1395,(R Z7158 u116 116),Z1395,Z1395⟩,Z2333,Z3639⟩,⟨⟨Z309,Z6254,Z309,Z309⟩,⟨(R u96 Z1643 96),Z7359,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u51 (R u49 Z2591 49) 51),Z4745⟩,⟨⟨Z594,(R Z6578 u116 116),Z594,Z594⟩,⟨Z1880,(R Z7606 u116 116),Z1880,Z1880⟩,Z2989,Z5182⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z6815,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2156,(R Z7821 u116 116),Z2156,Z2156⟩,(R u112 (R u96 Z3300 96) 112),Z5616⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5986,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1440 96),(R Z7210 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2388 112),Z3703⟩,⟨⟨Z378,(R Z6370 u82 82),Z378,Z378⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7500 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2757 u50 50) u53 53),Z4867⟩,⟨⟨(R Z694 u13 13),Z6634,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1955,Z7631,Z1955,Z1955⟩,(R Z3047 u115 115),Z5345⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R Z6873 u116 116),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,Z2187,Z3339,Z5707⟩⟩,⟨⟨⟨Z181,Z6106,Z181,Z181⟩,⟨(R u85 (R u77 Z1506 77) 85),(R Z7242 u116 116),(R u85 (R u77 Z1506 77) 85),(R u85 (R u77 Z1506 77) 85)⟩,(R u48 Z2458 48),Z3830⟩,⟨⟨Z501,(R Z6426 u116 116),Z501,Z501⟩,⟨Z1762,(R (R Z7546 u82 82) u116 116),Z1762,Z1762⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z4942⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6732,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2021,Z7733,Z2021,Z2021⟩,Z3108,Z5407⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7062 u116 116),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2229,Z3430,Z5781⟩⟩,⟨⟨⟨(R u6 Z255 6),Z6198,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u96 Z1560 96),(R Z7307 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2484 112),Z3870⟩,⟨⟨Z529,Z6526,Z529,Z529⟩,⟨Z1822,Z7588,Z1822,Z1822⟩,(R u113 Z2934 113),Z5064⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6770,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2083,Z7773,Z2083,Z2083⟩,Z3184,Z5477⟩,⟨⟨Z1343,Z7106,Z1343,Z1343⟩,(R u112 Z2269 112),Z3496,Z5815⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z5870,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1401,Z7172,Z1401,Z1401⟩,(R u77 Z2341 77),Z3653⟩,⟨⟨Z335,(R Z6270 u116 116),Z335,Z335⟩,⟨(R u96 Z1648 96),(R Z7383 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u51 Z2636 51),Z4761⟩,⟨⟨Z617,Z6594,Z617,Z617⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7612 u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2995,Z5196⟩,⟨⟨Z1095,Z6832,Z1095,Z1095⟩,⟨Z2168,(R Z7842 u116 116),Z2168,Z2168⟩,Z3317,Z5647⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5996,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1450 96),Z7216,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2405 48),Z3710⟩,⟨⟨Z459,(R (R Z6380 u82 82) u116 116),Z459,Z459⟩,⟨(R Z1734 u33 33),(R Z7523 u82 82),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2776,Z4900⟩,⟨⟨Z724,Z6652,Z724,Z724⟩,⟨(R Z1972 u70 70),(R Z7699 u116 116),(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z3054,Z5355⟩,⟨⟨(R u32 Z1218 32),Z7040,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2201,Z3372,Z5716⟩⟩,⟨⟨⟨Z185,Z6130,Z185,Z185⟩,⟨(R u85 Z1510 85),(R Z7251 u116 116),(R u85 Z1510 85),(R u85 Z1510 85)⟩,(R u112 Z2472 112),Z3847⟩,⟨⟨Z505,Z6440,Z505,Z505⟩,⟨(R u51 Z1775 51),(R (R Z7555 u82 82) u116 116),(R u51 Z1775 51),(R u51 Z1775 51)⟩,Z2840,Z4984⟩,⟨⟨(R Z904 u17 17),(R Z6742 u116 116),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u48 Z2047 48),Z7740,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3130 u53 53) u57 57),Z5412⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z7087 u82 82),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2233,Z3437,Z5787⟩⟩,⟨⟨⟨(R u6 Z262 6),Z6206,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u96 Z1600 96),(R (R Z7314 u82 82) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2509 113),Z3878⟩,⟨⟨Z545,Z6538,Z545,Z545⟩,⟨Z1841,Z7592,Z1841,Z1841⟩,Z2942,Z5101⟩,⟨⟨Z999,(R Z6798 u82 82),Z999,Z999⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7782 u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3206,Z5493⟩,⟨⟨(R Z1355 u82 82),(R Z7122 u116 116),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u112 Z2279 112),Z3512,Z5843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5851,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1374,Z7138,Z1374,Z1374⟩,Z2312,Z3560⟩,⟨⟨(R u6 Z269 6),Z6222,(R u6 Z269 6),(R u6 Z269 6)⟩,⟨(R u96 Z1606 96),(R Z7326 u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2556 113),Z4692⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6560,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1853,Z7598,Z1853,Z1853⟩,Z2965,Z5137⟩,⟨⟨(R Z1036 u82 82),Z6807,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z2133 u73 73),(R Z7797 u116 116),(R Z2133 u73 73),(R Z2133 u73 73)⟩,(R u119 Z3248 119),Z5508⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5958,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1409,(R Z7202 u82 82),Z1409,Z1409⟩,(R u112 Z2375 112),Z3665⟩,⟨⟨(R Z351 u67 67),Z6286,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1654 96),(R Z7492 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2647,Z4804⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z6618,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7618 u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3005,Z5249⟩,⟨⟨Z1148,(R Z6850 u116 116),Z1148,Z1148⟩,Z2177,Z3325,Z5673⟩⟩,⟨⟨⟨Z159,(R Z6006 u116 116),Z159,Z159⟩,⟨Z1466,(R Z7221 u116 116),Z1466,Z1466⟩,(R u112 Z2432 112),Z3810⟩,⟨⟨(R Z483 u9 9),Z6406,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1750,(R Z7530 u82 82),Z1750,Z1750⟩,(R Z2781 u117 117),Z4920⟩,⟨⟨(R u77 Z761 77),(R Z6672 u116 116),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z2004,Z7710,Z2004,Z2004⟩,Z3077,Z5369⟩,⟨⟨(R u96 Z1236 96),Z7050,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2207,Z3385,Z5747⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6148 u116 116),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1535 32),(R Z7266 u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2477 112),Z3860⟩,⟨⟨(R Z510 u73 73),Z6498,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R Z1812 u115 115),Z7579,(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R Z2892 u116 116),Z5025⟩,⟨⟨(R u51 Z945 51),Z6753,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u112 Z2064 112),(R Z7754 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3153 u117 117),Z5417⟩,⟨⟨Z1309,Z7098,Z1309,Z1309⟩,Z2239,Z3462,Z5801⟩⟩⟩,⟨⟨⟨⟨Z35,Z5862,Z35,Z35⟩,⟨Z1388,Z7150,Z1388,Z1388⟩,(R u77 Z2330 77),Z3632⟩,⟨⟨Z305,(R Z6238 u82 82),Z305,Z305⟩,⟨(R u32 Z1629 32),Z7331,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u51 (R u49 Z2579 49) 51),Z4738⟩,⟨⟨Z590,Z6570,Z590,Z590⟩,⟨(R Z1870 u116 116),Z7603,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2978,Z5161⟩,⟨⟨(R Z1040 u116 116),Z6811,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2144,Z7815,Z2144,Z2144⟩,Z3264,Z5597⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5974 u82 82),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1426 32),(R Z7207 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2385 112),Z3697⟩,⟨⟨(R u6 Z356 6),(R Z6358 u82 82),(R u6 Z356 6),(R u6 Z356 6)⟩,⟨(R u96 Z1658 96),(R Z7496 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2749,Z4839⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z6628,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u6 Z1934 6),Z7624,(R u6 Z1934 6),(R u6 Z1934 6)⟩,(R u51 Z3019 51),Z5312⟩,⟨⟨(R u85 Z1185 85),(R Z6869 u116 116),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2184,Z3331,Z5697⟩⟩,⟨⟨⟨Z165,Z6022,Z165,Z165⟩,⟨(R u85 Z1501 85),Z7226,(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2436 112),Z3823⟩,⟨⟨Z498,Z6418,Z498,Z498⟩,⟨Z1759,(R Z7541 u82 82),Z1759,Z1759⟩,(R Z2785 u117 117),Z4930⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6708,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2016,(R Z7720 u116 116),Z2016,Z2016⟩,(R Z3103 u116 116),Z5381⟩,⟨⟨(R u96 Z1245 96),Z7057,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2223,Z3418,Z5760⟩⟩,⟨⟨⟨(R u6 (R u1 Z201 1) 6),Z6182,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨(R u96 Z1556 96),(R Z7280 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2481 112),Z3866⟩,⟨⟨Z519,(R Z6510 u116 116),Z519,Z519⟩,⟨Z1818,Z7585,Z1818,Z1818⟩,(R u113 Z2928 113),Z5053⟩,⟨⟨Z967,Z6761,Z967,Z967⟩,⟨(R u112 Z2073 112),Z7766,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3158,Z5473⟩,⟨⟨Z1327,Z7102,Z1327,Z1327⟩,(R u48 Z2254 48),Z3491,Z5812⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1396,(R Z7160 u116 116),Z1396,Z1396⟩,(R u77 Z2334 77),Z3641⟩,⟨⟨Z310,Z6258,Z310,Z310⟩,⟨(R u96 Z1645 96),(R Z7371 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u51 Z2633 51),Z4750⟩,⟨⟨Z605,(R Z6580 u116 116),Z605,Z605⟩,⟨(R Z1893 u33 33),Z7607,(R Z1893 u33 33),(R Z1893 u33 33)⟩,Z2991,Z5189⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6816,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2162,(R Z7834 u116 116),Z2162,Z2162⟩,(R u112 (R u96 Z3306 96) 112),Z5621⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5990,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1444 96),(R Z7212 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2389 112),Z3704⟩,⟨⟨(R Z403 u70 70),(R Z6372 u82 82),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7513 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2759 u50 50) u53 53),Z4868⟩,⟨⟨(R u77 Z703 77),Z6636,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1956,Z7632,Z1956,Z1956⟩,(R Z3049 u115 115),Z5348⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),Z6881,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,Z2188,Z3351,Z5712⟩⟩,⟨⟨⟨Z182,(R Z6114 u82 82),Z182,Z182⟩,⟨(R u85 Z1507 85),Z7247,(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u48 Z2461 48),Z3831⟩,⟨⟨Z502,(R Z6428 u116 116),Z502,Z502⟩,⟨Z1763,(R Z7549 u82 82),Z1763,Z1763⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z4946⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6735,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u119 Z2022 119),(R Z7735 u116 116),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3109,Z5408⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7067,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2230,Z3432,Z5782⟩⟩,⟨⟨⟨(R u6 Z258 6),Z6200,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u32 Z1573 32),(R Z7309 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2485 112),Z3872⟩,⟨⟨Z531,Z6532,Z531,Z531⟩,⟨Z1828,Z7589,Z1828,Z1828⟩,(R u113 Z2936 113),Z5067⟩,⟨⟨Z989,(R Z6793 u82 82),Z989,Z989⟩,⟨Z2084,Z7774,Z2084,Z2084⟩,Z3189,Z5478⟩,⟨⟨Z1349,Z7118,Z1349,Z1349⟩,(R u112 Z2273 112),Z3498,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5871,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1402,Z7175,Z1402,Z1402⟩,Z2342,Z3656⟩,⟨⟨Z346,(R Z6272 u116 116),Z346,Z346⟩,⟨(R u96 Z1650 96),(R Z7385 u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u51 Z2637 51),Z4767⟩,⟨⟨(R u77 Z647 77),Z6598,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1899,Z7613,Z1899,Z1899⟩,Z2997,Z5198⟩,⟨⟨(R u6 Z1114 6),Z6836,(R u6 Z1114 6),(R u6 Z1114 6)⟩,Z2169,Z3318,Z5649⟩⟩,⟨⟨⟨Z141,Z5998,Z141,Z141⟩,⟨(R u96 Z1451 96),Z7217,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2408 48),Z3756⟩,⟨⟨Z470,(R Z6392 u82 82),Z470,Z470⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7524 u82 82),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2777,Z4902⟩,⟨⟨(R Z745 u13 13),(R Z6656 u116 116),(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R Z1974 u70 70),Z7702,(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z3055,Z5357⟩,⟨⟨(R u32 Z1219 32),Z7042,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2202,Z3375,Z5720⟩⟩,⟨⟨⟨Z186,Z6134,Z186,Z186⟩,⟨(R u77 Z1511 77),Z7255,(R u77 Z1511 77),(R u77 Z1511 77)⟩,(R u112 Z2473 112),Z3848⟩,⟨⟨(R Z506 u73 73),Z6442,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u51 Z1782 51),(R (R Z7556 u82 82) u116 116),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R Z2861 u55 55),Z4992⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6746,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u48 Z2048 48),(R Z7742 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3131 u53 53) u57 57),Z5413⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z7088 u82 82),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2235,Z3452,Z5788⟩⟩,⟨⟨⟨(R u6 Z263 6),Z6208,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u96 Z1602 96),Z7322,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2518 113),Z3881⟩,⟨⟨Z548,Z6540,Z548,Z548⟩,⟨Z1844,Z7594,Z1844,Z1844⟩,Z2946,Z5118⟩,⟨⟨Z1005,(R Z6799 u82 82),Z1005,Z1005⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7784 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3207,Z5498⟩,⟨⟨(R Z1357 u82 82),Z7128,(R Z1357 u82 82),(R Z1357 u82 82)⟩,(R u112 Z2285 112),Z3515,Z5844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5852,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1375,(R Z7139 u116 116),Z1375,Z1375⟩,Z2326,Z3561⟩,⟨⟨(R u6 Z270 6),Z6224,(R u6 Z270 6),(R u6 Z270 6)⟩,⟨(R u96 Z1607 96),Z7327,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2574 u82 82) u116 116),Z4720⟩,⟨⟨Z565,Z6564,Z565,Z565⟩,⟨(R Z1865 u116 116),(R Z7599 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R Z2968 u50 50) u57 57),Z5148⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z6808,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z2134 u73 73),(R Z7803 u116 116),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3250,Z5551⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5962,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1411,(R Z7204 u82 82),Z1411,Z1411⟩,(R u112 Z2376 112),Z3666⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z6288,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1655 96),(R Z7493 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2648,Z4812⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z6620,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z1924,(R Z7620 u116 116),Z1924,Z1924⟩,Z3006,Z5277⟩,⟨⟨(R u85 Z1175 85),(R Z6857 u116 116),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2180,Z3326,Z5674⟩⟩,⟨⟨⟨Z161,(R Z6008 u116 116),Z161,Z161⟩,⟨(R u85 Z1497 85),Z7222,(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u112 Z2433 112),Z3813⟩,⟨⟨(R Z484 u9 9),Z6410,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1751,(R (R Z7533 u82 82) u116 116),Z1751,Z1751⟩,(R Z2782 u117 117),Z4921⟩,⟨⟨(R u77 Z765 77),Z6684,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u119 Z2009 119),(R Z7712 u116 116),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3078,Z5370⟩,⟨⟨(R u96 Z1238 96),Z7051,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2208,Z3394,Z5748⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6160,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1546 96),Z7269,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2478 112),Z3861⟩,⟨⟨Z512,Z6502,Z512,Z512⟩,⟨(R (R Z1814 u67 67) u115 115),Z7580,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u113 Z2921 113),Z5030⟩,⟨⟨(R u51 Z946 51),Z6754,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u112 Z2065 112),(R Z7756 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3155 u117 117),Z5434⟩,⟨⟨Z1315,Z7099,Z1315,Z1315⟩,Z2240,Z3463,Z5807⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z5863,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1389,(R Z7152 u116 116),Z1389,Z1389⟩,(R u77 Z2331 77),Z3635⟩,⟨⟨Z307,Z6242,Z307,Z307⟩,⟨(R u32 Z1636 32),Z7355,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u51 (R u49 Z2589 49) 51),Z4742⟩,⟨⟨Z591,Z6574,Z591,Z591⟩,⟨Z1871,Z7604,Z1871,Z1871⟩,Z2979,Z5177⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z6812 u116 116),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z2145,(R Z7818 u116 116),Z2145,Z2145⟩,(R u48 (R u32 Z3280 32) 48),Z5613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5978,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1431 32),(R Z7208 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2386 112),Z3699⟩,⟨⟨(R u6 Z357 6),(R Z6362 u82 82),(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7498 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2750,Z4840⟩,⟨⟨Z671,(R Z6630 u116 116),Z671,Z671⟩,⟨(R u6 Z1943 6),Z7625,(R u6 Z1943 6),(R u6 Z1943 6)⟩,Z3044,Z5318⟩,⟨⟨(R u85 Z1186 85),(R Z6871 u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2185,Z3333,Z5704⟩⟩,⟨⟨⟨Z178,Z6028,Z178,Z178⟩,⟨(R u77 Z1502 77),Z7239,(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u112 Z2437 112),Z3827⟩,⟨⟨Z499,Z6420,Z499,Z499⟩,⟨Z1760,(R Z7543 u82 82),Z1760,Z1760⟩,(R u119 Z2823 119),Z4931⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6712,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u119 Z2019 119),(R Z7721 u116 116),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3104 u116 116),Z5388⟩,⟨⟨Z1254,Z7060,Z1254,Z1254⟩,Z2224,Z3420,Z5773⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6184,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1558 96),(R Z7281 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2482 112),Z3868⟩,⟨⟨Z520,Z6516,Z520,Z520⟩,⟨Z1819,Z7586,Z1819,Z1819⟩,(R u113 Z2930 113),Z5055⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6762,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2074 112),Z7768,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3163,Z5474⟩,⟨⟨Z1336,Z7104,Z1336,Z1336⟩,(R u48 Z2259 48),Z3493,Z5813⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z5867,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1397,(R Z7161 u116 116),Z1397,Z1397⟩,(R u77 Z2339 77),Z3651⟩,⟨⟨Z321,Z6262,Z321,Z321⟩,⟨(R u96 Z1646 96),Z7375,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u51 Z2634 51),Z4755⟩,⟨⟨Z614,Z6584,Z614,Z614⟩,⟨(R (R Z1894 u33 33) u53 53),Z7609,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2993,Z5191⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6817,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2164,(R Z7835 u116 116),Z2164,Z2164⟩,(R u112 (R u96 Z3309 96) 112),Z5624⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5992,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1445 96),(R Z7213 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2402 48),Z3706⟩,⟨⟨Z404,(R Z6374 u82 82),Z404,Z404⟩,⟨Z1712,(R (R Z7516 u82 82) u116 116),Z1712,Z1712⟩,Z2773,Z4875⟩,⟨⟨(R u77 Z704 77),Z6646,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1958,(R Z7691 u116 116),Z1958,Z1958⟩,(R Z3050 u115 115),Z5349⟩,⟨⟨(R u119 Z1193 119),Z6883,(R u119 Z1193 119),(R u119 Z1193 119)⟩,Z2189,Z3352,Z5713⟩⟩,⟨⟨⟨Z183,Z6118,Z183,Z183⟩,⟨(R u77 Z1508 77),Z7248,(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u48 Z2465 48),Z3832⟩,⟨⟨Z503,Z6432,Z503,Z503⟩,⟨Z1765,(R (R Z7552 u82 82) u116 116),Z1765,Z1765⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z4957⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6737,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2025,Z7738,Z2025,Z2025⟩,Z3115,Z5410⟩,⟨⟨Z1281,(R Z7082 u82 82),Z1281,Z1281⟩,Z2231,Z3433,Z5784⟩⟩,⟨⟨⟨(R u6 Z260 6),Z6202,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u32 Z1578 32),(R Z7312 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2487 112),Z3874⟩,⟨⟨(R Z536 u9 9),Z6534,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1834,Z7590,Z1834,Z1834⟩,(R u113 Z2937 113),Z5093⟩,⟨⟨Z992,(R Z6795 u82 82),Z992,Z992⟩,⟨(R (R Z2105 u9 9) u33 33),Z7775,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3191,Z5479⟩,⟨⟨Z1352,Z7120,Z1352,Z1352⟩,(R u112 Z2274 112),Z3500,Z5834⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5872,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1406,Z7178,Z1406,Z1406⟩,(R u48 Z2360 48),Z3658⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z6274,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1651 96),(R Z7386 u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u51 Z2638 51),Z4775⟩,⟨⟨(R u77 Z648 77),Z6604,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R Z1918 u117 117),Z7615,(R Z1918 u117 117),(R Z1918 u117 117)⟩,Z2998,Z5202⟩,⟨⟨(R u85 Z1125 85),Z6840,(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2170,Z3319,Z5651⟩⟩,⟨⟨⟨Z146,Z6000,Z146,Z146⟩,⟨(R u96 Z1452 96),Z7218,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2428 112),Z3759⟩,⟨⟨Z471,(R Z6396 u82 82),Z471,Z471⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7525 u82 82) u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2778,Z4903⟩,⟨⟨(R Z746 u13 13),(R Z6664 u116 116),(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R Z1976 u70 70),Z7703,(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z3056,Z5362⟩,⟨⟨(R u32 Z1221 32),Z7044,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2203,Z3378,Z5723⟩⟩,⟨⟨⟨Z187,Z6138,Z187,Z187⟩,⟨(R u85 (R u77 Z1512 77) 85),Z7258,(R u85 (R u77 Z1512 77) 85),(R u85 (R u77 Z1512 77) 85)⟩,(R u112 Z2474 112),Z3849⟩,⟨⟨(R Z507 u73 73),Z6444,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u51 Z1785 51),(R Z7564 u82 82),(R u51 Z1785 51),(R u51 Z1785 51)⟩,(R Z2865 u55 55),Z4993⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6747,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u48 Z2050 48),Z7745,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3141,Z5414⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z7089 u82 82) u116 116),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2236,Z3454,Z5796⟩⟩,⟨⟨⟨(R u6 Z265 6),(R Z6210 u116 116),(R u6 Z265 6),(R u6 Z265 6)⟩,⟨(R u96 Z1603 96),Z7323,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z4512⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6542,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1845,Z7595,Z1845,Z1845⟩,Z2958,Z5120⟩,⟨⟨Z1014,(R (R Z6800 u82 82) u116 116),Z1014,Z1014⟩,⟨Z2110,(R Z7785 u116 116),Z2110,Z2110⟩,Z3208,Z5503⟩,⟨⟨(R Z1358 u82 82),(R Z7131 u116 116),(R Z1358 u82 82),(R Z1358 u82 82)⟩,(R u112 Z2286 112),Z3553,Z5848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5859,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1376,Z7144,Z1376,Z1376⟩,Z2327,Z3613⟩,⟨⟨(R u6 Z272 6),Z6226,(R u6 Z272 6),(R u6 Z272 6)⟩,⟨(R u96 Z1608 96),Z7329,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u51 (R u49 Z2577 49) 51),Z4728⟩,⟨⟨Z567,Z6566,Z567,Z567⟩,⟨Z1866,Z7600,Z1866,Z1866⟩,(R (R Z2970 u50 50) u57 57),Z5156⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z6809,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z2135 u73 73),(R Z7805 u116 116),(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R u119 Z3252 119),Z5553⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5964,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1419 32),(R Z7205 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2377 112),Z3668⟩,⟨⟨Z353,Z6292,Z353,Z353⟩,⟨(R u96 Z1656 96),(R Z7494 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2734,Z4829⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z6622,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1930,(R Z7621 u116 116),Z1930,Z1930⟩,Z3009,Z5278⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z6861,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,Z2182,Z3327,Z5692⟩⟩,⟨⟨⟨Z162,Z6012,Z162,Z162⟩,⟨Z1499,Z7224,Z1499,Z1499⟩,(R u112 Z2434 112),Z3816⟩,⟨⟨Z496,Z6414,Z496,Z496⟩,⟨Z1753,(R Z7536 u82 82),Z1753,Z1753⟩,(R Z2783 u117 117),Z4924⟩,⟨⟨Z775,Z6688,Z775,Z775⟩,⟨Z2014,Z7715,Z2014,Z2014⟩,Z3082,Z5371⟩,⟨⟨(R u96 Z1241 96),Z7052,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2209,Z3412,Z5750⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6170,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1547 96),Z7270,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2479 112),Z3862⟩,⟨⟨Z517,Z6504,Z517,Z517⟩,⟨(R (R Z1815 u67 67) u115 115),Z7581,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u113 Z2924 113),Z5046⟩,⟨⟨(R u51 Z956 51),Z6757,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u112 Z2067 112),(R Z7757 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3156 u117 117),Z5439⟩,⟨⟨Z1316,Z7100,Z1316,Z1316⟩,Z2241,Z3488,Z5809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1390,Z7156,Z1390,Z1390⟩,Z2332,Z3637⟩,⟨⟨Z308,Z6250,Z308,Z308⟩,⟨(R u32 Z1642 32),(R Z7356 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u51 (R u49 Z2590 49) 51),Z4744⟩,⟨⟨Z593,Z6576,Z593,Z593⟩,⟨Z1873,Z7605,Z1873,Z1873⟩,Z2987,Z5178⟩,⟨⟨(R u85 Z1070 85),Z6813,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2146,(R Z7820 u116 116),Z2146,Z2146⟩,(R u48 (R u32 Z3284 32) 48),Z5614⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5980,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1432 32),(R (R Z7209 u82 82) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2387 112),Z3701⟩,⟨⟨(R u6 Z366 6),(R Z6366 u82 82),(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7499 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2754,Z4848⟩,⟨⟨(R u6 Z689 6),(R Z6632 u116 116),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1951,Z7630,Z1951,Z1951⟩,(R Z3046 u115 115),Z5342⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),(R Z6872 u116 116),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,Z2186,Z3337,Z5706⟩⟩,⟨⟨⟨Z180,Z6102,Z180,Z180⟩,⟨(R u85 Z1503 85),Z7241,(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u48 Z2457 48),Z3828⟩,⟨⟨Z500,Z6422,Z500,Z500⟩,⟨Z1761,(R Z7544 u82 82),Z1761,Z1761⟩,(R u119 Z2833 119),Z4940⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6731,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u119 Z2020 119),(R Z7722 u116 116),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3105,Z5389⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7061,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2226,Z3427,Z5778⟩⟩,⟨⟨⟨(R u6 Z249 6),Z6190,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨(R u96 Z1559 96),(R Z7282 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2483 112),Z3869⟩,⟨⟨Z522,Z6524,Z522,Z522⟩,⟨Z1821,Z7587,Z1821,Z1821⟩,(R u113 Z2933 113),Z5056⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6766,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2076 112),(R Z7770 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3181,Z5476⟩,⟨⟨Z1339,Z7105,Z1339,Z1339⟩,(R u48 Z2261 48),Z3495,Z5814⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z5869,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1400,(R Z7162 u116 116),Z1400,Z1400⟩,(R u77 Z2340 77),Z3652⟩,⟨⟨Z323,Z6266,Z323,Z323⟩,⟨(R u96 Z1647 96),Z7380,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u51 Z2635 51),Z4756⟩,⟨⟨Z616,Z6592,Z616,Z616⟩,⟨(R (R Z1896 u33 33) u53 53),Z7610,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2994,Z5192⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6831,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2167,(R Z7840 u116 116),Z2167,Z2167⟩,(R u112 (R u96 Z3310 96) 112),Z5635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5994,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1446 96),(R Z7214 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2403 48),Z3708⟩,⟨⟨(R Z405 u70 70),(R (R Z6378 u82 82) u116 116),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7522 u82 82),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2775,Z4889⟩,⟨⟨(R Z723 u70 70),Z6648,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1971,Z7696,Z1971,Z1971⟩,(R Z3051 u115 115),Z5353⟩,⟨⟨(R u32 Z1209 32),Z7037,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2193,Z3359,Z5715⟩⟩,⟨⟨⟨Z184,Z6126,Z184,Z184⟩,⟨(R u85 (R u77 Z1509 77) 85),Z7249,(R u85 (R u77 Z1509 77) 85),(R u85 (R u77 Z1509 77) 85)⟩,(R u48 Z2471 48),Z3842⟩,⟨⟨Z504,Z6438,Z504,Z504⟩,⟨(R u51 Z1773 51),(R (R Z7554 u82 82) u116 116),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z4965⟩,⟨⟨Z894,Z6740,Z894,Z894⟩,⟨(R u48 Z2044 48),Z7739,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3121,Z5411⟩,⟨⟨Z1287,(R Z7084 u82 82),Z1287,Z1287⟩,Z2232,Z3434,Z5785⟩⟩,⟨⟨⟨(R u6 Z261 6),Z6204,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u96 Z1599 96),(R Z7313 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2508 113),Z3875⟩,⟨⟨Z544,Z6536,Z544,Z544⟩,⟨Z1839,(R Z7591 u116 116),Z1839,Z1839⟩,(R u113 Z2939 113),Z5098⟩,⟨⟨Z993,(R Z6796 u82 82),Z993,Z993⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7776 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3193,Z5480⟩,⟨⟨(R Z1354 u82 82),Z7121,(R Z1354 u82 82),(R Z1354 u82 82)⟩,(R u112 Z2275 112),Z3505,Z5842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5930 u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1407,Z7181,Z1407,Z1407⟩,(R u48 Z2363 48),Z3661⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z6276,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1652 96),(R Z7490 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2645,Z4778⟩,⟨⟨(R u77 Z654 77),(R Z6608 u116 116),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R (R Z1920 u69 69) u117 117),Z7616,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2999,Z5213⟩,⟨⟨(R u85 Z1130 85),(R Z6842 u116 116),(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2171,Z3321,Z5652⟩⟩,⟨⟨⟨Z147,Z6002,Z147,Z147⟩,⟨(R u96 Z1457 96),Z7219,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2429 112),Z3760⟩,⟨⟨Z472,(R Z6398 u82 82),Z472,Z472⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7528 u82 82),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2779,Z4912⟩,⟨⟨(R Z747 u13 13),(R Z6666 u116 116),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1977,Z7705,Z1977,Z1977⟩,Z3073,Z5363⟩,⟨⟨(R u96 Z1229 96),Z7046,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2204,Z3380,Z5743⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6142,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1532 32),(R Z7259 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2475 112),Z3854⟩,⟨⟨(R Z508 u73 73),Z6448,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R Z1787 u33 33),(R Z7565 u82 82),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2866,Z5001⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6750 u82 82),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u112 Z2058 112),Z7746,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3150,Z5415⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z7096,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2237,Z3456,Z5798⟩⟩,⟨⟨⟨(R u6 Z267 6),(R Z6212 u116 116),(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u96 Z1604 96),Z7324,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2553 113),Z4596⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6548 u116 116),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1846,Z7596,Z1846,Z1846⟩,Z2959,Z5123⟩,⟨⟨Z1015,(R Z6803 u82 82),Z1015,Z1015⟩,⟨Z2121,(R Z7786 u116 116),Z2121,Z2121⟩,Z3210,Z5505⟩,⟨⟨(R Z1359 u82 82),Z7135,(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R u112 Z2287 112),Z3555,Z5849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22366 ok22366)
