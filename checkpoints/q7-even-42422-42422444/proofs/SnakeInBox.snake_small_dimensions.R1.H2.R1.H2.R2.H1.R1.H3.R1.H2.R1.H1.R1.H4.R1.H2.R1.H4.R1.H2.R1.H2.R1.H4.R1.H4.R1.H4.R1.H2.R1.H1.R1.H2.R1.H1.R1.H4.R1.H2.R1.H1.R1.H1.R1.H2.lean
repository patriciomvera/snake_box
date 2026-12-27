import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s23419 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822257242551085383708) (lf 90117) (lf 90117)) (node (lf 133602945179827) (lf 1157562555134066738) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 84670315085850) (lf 1744981) (lf 1744981)) (lf 16712114361)) (node (node (lf 783713206245908618) (lf 7527109346167288709164) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015911276699) (lf 675614718278418440) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003542139091) (lf 1098986069137719364) (lf 138003542139091) (lf 138003542139091)) (lf 3482023)) (node (node (lf 50029859659787) (lf 9371927876426256826426) (lf 50029859659787) (lf 50029859659787)) (node (lf 1614019) (lf 108862657576996) (lf 1614019) (lf 1614019)) (lf 1810641) (lf 3178821)) (node (node (lf 1026919682631049348) (lf 17248239642) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8634058123378647646346) (lf 8707745986390446866446) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8855504637150434525356) (lf 3539325))) (node (node (node (lf 1006706695) (lf 6862945487022662680606) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460787) (lf 108862456643654) (lf 134702859460787) (lf 134702859460787)) (node (lf 14832804037) (lf 909817292064899108) (lf 14832804037) (lf 14832804037)) (lf 9372081034555501134010)) (node (node (lf 12147990681) (lf 9298086849239174463532) (lf 12147990681) (lf 12147990681)) (node (lf 4094009373) (lf 801715507845021704) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 1126008766682021958) (lf 6241869909) (lf 6241869909)) (lf 3473689)) (node (node (lf 10478164998020239958042) (lf 9372026965513663807564) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 125908377182341) (lf 111063828348996) (lf 125908377182341) (lf 125908377182341)) (lf 1941733) (lf 3195219)) (node (node (lf 1384585) (lf 2105454) (lf 1384585) (lf 1384585)) (node (lf 990906280989769924) (lf 693636813906198550) (lf 990906280989769924) (lf 990906280989769924)) (lf 13577380161132323012656) (lf 8043483056850111528976))) (node (node (node (lf 110511187435657) (lf 7896044219945569435678) (lf 110511187435657) (lf 110511187435657)) (node (lf 12282388631) (lf 141303082762348) (lf 12282388631) (lf 12282388631)) (node (lf 999917878962176198) (lf 882803391418892338) (lf 999917878962176198) (lf 999917878962176198)) (lf 9445872513900345000124)) (node (node (lf 47830836387863) (lf 8855274920576303972398) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 909801899438981128) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 134148338385006) (lf 14832803997) (lf 14832803997)) (lf 3178789)) (node (node (lf 87421577519247) (lf 9298276037806919712880) (lf 87421577519247) (lf 87421577519247)) (node (lf 40136939708425) (lf 137452510462026) (lf 40136939708425) (lf 40136939708425)) (lf 16712081577) (lf 3490145)) (node (node (lf 1062952877965025444) (lf 1157559254720086038) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 999913480378728646) (lf 7453376400973216923670) (lf 999913480378728646) (lf 999913480378728646)) (lf 66528305913909) (lf 9371765728147973521432))) (node (node (node (lf 13624270987) (lf 9372026940224896368670) (lf 13624270987) (lf 13624270987)) (node (lf 12416622745) (lf 107761266884616) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 1125997771565744178) (lf 16711885015) (lf 16711885015)) (lf 2105599)) (node (node (lf 1253401) (lf 9371927874227233570870) (lf 1253401) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 90170020102166) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 17114587343) (lf 3227955)) (node (node (lf 1319057) (lf 909801896485855240) (lf 1319057) (lf 1319057)) (node (lf 7969930299079227113608) (lf 7231799294908138962958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129722466349) (lf 3424633)) (node (node (lf 11879702701) (lf 1157532867380150308) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 7453223280784909303834) (lf 14027432137) (lf 14027432137)) (lf 9150688575524852891828) (lf 9371657643955939688476)))) (node (node (node (node (lf 1597579) (lf 9297996768450533867548) (lf 1597579) (lf 1597579)) (node (lf 133053122248883) (lf 141300398407748) (lf 133053122248883) (lf 133053122248883)) (node (lf 12544308438262711230532) (lf 8707664933691781955620) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 69827377979451)) (node (node (lf 927837191354310794) (lf 8043618180232095678508) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 855787295844221082) (lf 7305604282303086018568) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003676356819) (lf 909835983762571334) (lf 138003676356819) (lf 138003676356819)) (lf 3211535)) (node (node (lf 10404368998033204142090) (lf 9298276008120105762874) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1613893) (lf 11006754852) (lf 1613893) (lf 1613893)) (lf 2105561) (lf 3342663)) (node (node (lf 1491112) (lf 17248436274) (lf 1491112) (lf 1491112)) (node (lf 59928820162635) (lf 891790798927478798) (lf 59928820162635) (lf 59928820162635)) (lf 8523751535) (lf 878304192388087836))) (node (node (node (lf 4764852231) (lf 8043555122140730982430) (lf 4764852231) (lf 4764852231)) (node (lf 16443220149) (lf 1157554860163170378) (lf 16443220149) (lf 16443220149)) (node (lf 48934106587159) (lf 945846089620799524) (lf 48934106587159) (lf 48934106587159)) (lf 9372076526007534436538)) (node (node (lf 14295670937) (lf 9298113870836938735660) (lf 14295670937) (lf 14295670937)) (node (lf 12685107373) (lf 8707745983091911983112) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 1062960570653573194) (lf 6241820749) (lf 6241820749)) (lf 3277083)) (node (node (lf 14832607389) (lf 9372026966613175435342) (lf 14832607389) (lf 14832607389)) (node (lf 8412670170696942895236) (lf 137452107808836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443613413) (lf 3342675)) (node (node (lf 163830319906826) (lf 16778535034) (lf 163830319906826) (lf 163830319906826)) (node (lf 61028331806735) (lf 738672809643114518) (lf 61028331806735) (lf 61028331806735)) (lf 16174948529) (lf 9371765723749927010320))) (node (node (node (lf 900803498022609028) (lf 9297996769550045495326) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3825655833) (lf 1157562559026380908) (lf 3825655833) (lf 3825655833)) (node (lf 999917328870719638) (lf 9224263847445717893170) (lf 999917328870719638) (lf 999917328870719638)) (lf 69826975227999)) (node (node (lf 47832447049751) (lf 9372080992216517935150) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325087) (lf 1125974681821495304) (lf 12819325087) (lf 12819325087)) (lf 8523604059) (lf 3326245)) (node (node (lf 8191075032088930599054) (lf 1319041) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455614661) (lf 14093828178) (lf 114912455614661) (lf 114912455614661)) (lf 136355549839528) (lf 3309933)) (node (node (lf 7449468943) (lf 1157515274522755098) (lf 7449468943) (lf 7449468943)) (node (lf 999913480378695822) (lf 909809595483504662) (lf 999913480378695822) (lf 999913480378695822)) (lf 1675405039931916340) (lf 6198817663272125448220))) (node (node (node (lf 25840603766799) (lf 9372026945722454507560) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 9127706632) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 9224263857341322543172) (lf 14564270233) (lf 14564270233)) (lf 3162371)) (node (node (lf 10268893321) (lf 9372080996614564446262) (lf 10268893321) (lf 10268893321)) (node (lf 2105535) (lf 10067230742) (lf 2105535) (lf 2105535)) (lf 761937) (lf 3391797)) (node (node (lf 1315079681447624741) (lf 88519813742600) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1486237360290619402) (lf 693632415322816526) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 132507057873101) (lf 3539321)) (node (node (lf 11879686313) (lf 90170758905892) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 9224110711864247484442) (lf 16174948497) (lf 16174948497)) (lf 69827109511255) (lf 8043555121041219354652)))) (node (node (node (node (lf 4630585349) (lf 8043735265026314502172) (lf 4630585349) (lf 4630585349)) (node (lf 31339638579237) (lf 1157536168196784198) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206611) (lf 7453367401470543560740) (lf 134705007206611) (lf 134705007206611)) (lf 1702428837122097210)) (node (node (lf 82209907429036952849072136) (lf 9371783753541599313964) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1126003273486450842) (lf 7453223270889304653832) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003407855771) (lf 945864781318471750) (lf 138003407855771) (lf 138003407855771)) (lf 3457297)) (node (node (lf 120407060603019) (lf 9372081006510169096264) (lf 120407060603019) (lf 120407060603019)) (node (lf 1459212463588810756) (lf 107764085456946) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 9445732885817342951584) (lf 3244363)) (node (node (lf 10920724719606218129416) (lf 13288611910) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12249124504285802504260) (lf 1062927585304739854) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 62129856700463) (lf 963877534184423468))) (node (node (node (lf 13745036271621) (lf 8043564129339985739806) (lf 13745036271621) (lf 13745036271621)) (node (lf 34638307680279) (lf 141300801126474) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426781003799) (lf 1098968476817408036) (lf 65426781003799) (lf 65426781003799)) (lf 68727329366077)) (node (node (lf 14295670917) (lf 9371927868729675431980) (lf 14295670917) (lf 14295670917)) (node (lf 16980091061) (lf 7748524298456525225992) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1098989367672602698) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 34636696870935) (lf 9372081013107238862932) (lf 34636696870935) (lf 34636696870935)) (node (lf 5839118407) (lf 13288456262) (lf 5839118407) (lf 5839118407)) (lf 16443547813) (lf 3359063)) (node (node (lf 3288703013) (lf 1157559254183215118) (lf 3288703013) (lf 3288703013)) (node (lf 61029271330831) (lf 801723204426416150) (lf 61029271330831) (lf 61029271330831)) (lf 16443662515) (lf 9372080975723843518480))) (node (node (node (lf 1138699) (lf 8043708244528061857822) (lf 1138699) (lf 1138699)) (node (lf 3825541145) (lf 141303619698804) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 9224281861844227407922) (lf 5973401625) (lf 5973401625)) (lf 140754603163870)) (node (node (lf 100615985504407) (lf 9372026952319524274228) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325175) (lf 90169483231246) (lf 17114325175) (lf 17114325175)) (lf 6375989279) (lf 3195179)) (node (node (lf 1318945) (lf 137449759055994) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 137454792163436) (lf 14027399367) (lf 14027399367)) (lf 1117024664285675688) (lf 3457393)) (node (node (lf 3288719405) (lf 1157554856941944858) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 9224434968838395494422) (lf 5436448785) (lf 5436448785)) (lf 139104933028053) (lf 6715326497336932417564))) (node (node (node (lf 81604190059559036492267526) (lf 8855220876281263800364) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4228341787) (lf 8707502788712033533960) (lf 4228341787) (lf 4228341787)) (node (lf 52232909905995) (lf 945863681269973060) (lf 52232909905995) (lf 52232909905995)) (lf 3252619)) (node (node (lf 1269787) (lf 9298077849736501100602) (lf 1269787) (lf 1269787)) (node (lf 2105533) (lf 107762474844186) (lf 2105533) (lf 2105533)) (lf 1056849) (lf 3350935)) (node (node (lf 99517413531813) (lf 88519813808136) (lf 99517413531813) (lf 99517413531813)) (node (lf 129207314784459) (lf 738668411596603406) (lf 129207314784459) (lf 129207314784459)) (lf 139104396091597) (lf 3277179)) (node (node (lf 16174686353) (lf 90170758971428) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 882790196742488090) (lf 185823505580115) (lf 185823505580115)) (lf 8523800631) (lf 8043564128240474112028)))) (node (node (node (node (lf 13221568645) (lf 9298140883638609985564) (lf 13221568645) (lf 13221568645)) (node (lf 11363716799950966136868) (lf 108862456578118) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443416787) (lf 891802893555384356) (lf 16443416787) (lf 16443416787)) (lf 139105067229371)) (node (node (lf 936845490254913678) (lf 9150503889449974857772) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4094124061) (lf 738665113598590984) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 1098987168515080262) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277079)) (node (node (lf 981886983818403978) (lf 8855419052257054507084) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 117111478853765) (lf 11946278962) (lf 117111478853765) (lf 117111478853765)) (lf 1990891) (lf 3391821)) (node (node (lf 11879653513) (lf 17248698450) (lf 11879653513) (lf 11879653513)) (node (lf 130305886871749) (lf 1125977980356378638) (lf 130305886871749) (lf 130305886871749)) (lf 69826438094895) (lf 1144046259834699888))) (node (node (node (lf 110510650499205) (lf 8043600158137004769310) (lf 110510650499205) (lf 110510650499205)) (node (lf 11437512784544570728470) (lf 115459526410322) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 119311441649815) (lf 1125990074984349732) (lf 119311441649815) (lf 119311441649815)) (lf 114852675792889672121417788)) (node (node (lf 116560313417860) (lf 9298276000423524368428) (lf 116560313417860) (lf 116560313417860)) (node (lf 4228341815) (lf 9224263824355973709832) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 1126015363751788626) (lf 16980353243) (lf 16980353243)) (lf 3359007)) (node (node (lf 52231030431771) (lf 9372081014206750490710) (lf 52231030431771) (lf 52231030431771)) (node (lf 113263121064130) (lf 129755928952906) (lf 113263121064130) (lf 113263121064130)) (lf 974919) (lf 3375457)) (node (node (lf 130304812884133) (lf 1157540563022135318) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439695047) (lf 8707745990788493377558) (lf 122609439695047) (lf 122609439695047)) (lf 1126034063570387122) (lf 6862900447727854010392))) (node (node (node (lf 221195) (lf 9150566932148176764958) (lf 221195) (lf 221195)) (node (lf 12416639145) (lf 78074452492296) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 9224434984231558283314) (lf 5973286937) (lf 5973286937)) (lf 1056895)) (node (node (lf 100066162573463) (lf 9371846809433940754486) (lf 100066162573463) (lf 100066162573463)) (node (lf 499769) (lf 111060204470286) (lf 499769) (lf 499769)) (lf 17114587355) (lf 3326251)) (node (node (lf 270353) (lf 1157507576733286408) (lf 270353) (lf 270353)) (node (lf 14027399365) (lf 16375529588) (lf 14027399365) (lf 14027399365)) (lf 137454793089226) (lf 3178869)) (node (node (lf 7583703085) (lf 141297579900954) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 1098960780370280470) (lf 14027448525) (lf 14027448525)) (lf 139104664330421) (lf 8043492070646436053020))) (node (node (node (lf 96217938927759) (lf 9150395803058917769260) (lf 96217938927759) (lf 96217938927759)) (node (lf 8254873627) (lf 9224011622776840503304) (lf 8254873627) (lf 8254873627)) (node (lf 67626072629275) (lf 1062957272118689860) (lf 67626072629275) (lf 67626072629275)) (lf 3326211)) (node (node (lf 32437539397643) (lf 8043735281518988918842) (lf 32437539397643) (lf 32437539397643)) (node (lf 1450145) (lf 10335731738) (lf 1450145) (lf 1450145)) (lf 1827025) (lf 3473729)) (node (node (lf 125905692565637) (lf 17248141326) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416439435) (lf 7453286324582622838798) (lf 120410416439435) (lf 120410416439435)) (lf 130307497500845) (lf 3416479)) (node (node (lf 168228903354419) (lf 1157554858552557618) (lf 168228903354419) (lf 168228903354419)) (node (lf 981902380739748034) (lf 909811795043631130) (lf 981902380739748034) (lf 981902380739748034)) (lf 113643749955258445950812216) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 90119) (lf 8043618171436002656284) (lf 90119) (lf 90119)) (node (lf 133603213615283) (lf 945863684692525124) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135158341) (lf 1125984577426145306) (lf 64327135158341) (lf 64327135158341)) (lf 1153058410180837560)) (node (node (lf 927828394321764490) (lf 7600896322462261133356) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 138001528610995) (lf 675614718815289352) (lf 138001528610995) (lf 138001528610995)) (node (lf 121510733439131) (lf 9224471022924181962820) (lf 121510733439131) (lf 121510733439131)) (lf 3514795)) (node (node (lf 50031738740763) (lf 9150666026733141884986) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630403) (lf 111061680865316) (lf 1630403) (lf 1630403)) (lf 2105565) (lf 3227973)) (node (node (lf 12282355881) (lf 11007172644) (lf 12282355881) (lf 12282355881)) (node (lf 8634058124478159274122) (lf 882783599672721422) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9298240007368015970476) (lf 3359103))) (node (node (node (lf 1543577607) (lf 8043537107742221467678) (lf 1543577607) (lf 1543577607)) (node (lf 12148170917) (lf 141300532691014) (lf 12148170917) (lf 12148170917)) (node (lf 16443416773) (lf 909817292601770020) (lf 16443416773) (lf 16443416773)) (lf 9372081034555501002938)) (node (node (lf 14295474329) (lf 9371873825534146887724) (lf 14295474329) (lf 14295474329)) (node (lf 8389107757) (lf 801715508381892616) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 945866979804856394) (lf 6241869901) (lf 6241869901)) (lf 3490073)) (node (node (lf 1279072875734892573) (lf 9298276018015710412876) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 8412670172896167502018) (lf 129755526299716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2007269) (lf 3227987)) (node (node (lf 11342749833) (lf 16375881844) (lf 11342749833) (lf 11342749833)) (node (lf 1062970472298815690) (lf 7231862349700968775702) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 13577380161132188794928) (lf 6862900443329807499280))) (node (node (node (lf 110512261177481) (lf 8043618172535514284062) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819292311) (lf 1157559260491448428) (lf 12819292311) (lf 12819292311)) (node (lf 999917878962176150) (lf 9224254840246463135794) (lf 999917878962176150) (lf 999917878962176150)) (lf 9445872513899808129212)) (node (node (lf 47832447000599) (lf 9371783754641110941742) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341855) (lf 1062924286769856520) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 1126034055449444462) (lf 16980353229) (lf 16980353229)) (lf 3227941)) (node (node (lf 122606218076311) (lf 9372063014101892137072) (lf 122606218076311) (lf 122606218076311)) (node (lf 12101460473106039095364) (lf 129756465823826) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16174882985) (lf 3514795)) (node (node (lf 1433647) (lf 88520753332246) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 8707754997987748134934) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727329169461) (lf 8043618169236979400728))) (node (node (node (lf 13624369291) (lf 9372080983420424912926) (lf 13624369291) (lf 13624369291)) (node (lf 16711622837) (lf 108860778528776) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 8707755023276515573828) (lf 14564384921) (lf 14564384921)) (lf 2105597)) (node (node (lf 10330573028833030774806) (lf 9372026953419035902006) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564861) (lf 97866601611286) (lf 1564861) (lf 1564861)) (lf 14966972575) (lf 3277107)) (node (node (lf 1351717) (lf 909815644542287880) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8707538820807587446798) (lf 1663051) (lf 1663051)) (lf 68726792233005) (lf 3449251)) (node (node (lf 11879702697) (lf 1157533966891794468) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 7748371185964799000602) (lf 16174948557) (lf 16174948557)) (lf 9298262528114529304756) (lf 6862945485923151052828)))) (node (node (node (node (lf 13020250244) (lf 9371783744745506291740) (lf 13020250244) (lf 13020250244)) (node (lf 133053390684339) (lf 141300398473284) (lf 133053390684339) (lf 133053390684339)) (node (lf 119311307530437) (lf 801730901007810596) (lf 119311307530437) (lf 119311307530437)) (lf 68727731871803)) (node (node (lf 26939175854089) (lf 8855274919476792344620) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126004373065261234) (lf 6567779555349635563528) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245066907) (lf 909835984299442246) (lf 122610245066907) (lf 122610245066907)) (lf 3244303)) (node (node (lf 10404369013426366930954) (lf 9372062984415078187066) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 46734412161093) (lf 134151425392676) (lf 46734412161093) (lf 46734412161093)) (lf 1777825) (lf 3408201)) (node (node (lf 1491118) (lf 13154656324) (lf 1491118) (lf 1491118)) (node (lf 51132458688581) (lf 891790799464349710) (lf 51132458688581) (lf 51132458688581)) (lf 7584210991) (lf 981891931620196380))) (node (node (node (lf 4764917767) (lf 9297933719155262193694) (lf 4764917767) (lf 4764917767)) (node (lf 16443154597) (lf 141300801060938) (lf 16443154597) (lf 16443154597)) (node (lf 52232641470487) (lf 9224317882944665042980) (lf 52232641470487) (lf 52232641470487)) (lf 2072701)) (node (node (lf 12147990661) (lf 9371900847131911159852) (lf 12147990661) (lf 12147990661)) (node (lf 12685107357) (lf 882780301137838088) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 1098989367538335818) (lf 8389369941) (lf 8389369941)) (lf 3293467)) (node (node (lf 990895282853224602) (lf 9372081009808703979598) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8412670172895966150788) (lf 111063962566726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676933) (lf 3391829)) (node (node (lf 163831125213194) (lf 1157509776159227918) (lf 163831125213194) (lf 163831125213194)) (node (lf 61028197556295) (lf 738672810179985430) (lf 61028197556295) (lf 61028197556295)) (lf 1153054011597390000) (lf 8043618164838932889616))) (node (node (node (lf 900812294115631236) (lf 9371783745845017919518) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8120639543) (lf 141303619682414) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 8707773027779420438578) (lf 5973401685) (lf 5973401685)) (lf 115457138711704186634616894)) (node (node (lf 10256632915856673923078) (lf 9371765743541136310324) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 17114325179) (lf 1098953083788886024) (lf 17114325179) (lf 17114325179)) (lf 6376087583) (lf 3424553)) (node (node (lf 8191210140627843104918) (lf 141301337702433) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119310502125765) (lf 15838593132) (lf 119310502125765) (lf 119310502125765)) (lf 131956697792680) (lf 3285391)) (node (node (lf 11879702671) (lf 1157522971104264218) (lf 11879702671) (lf 11879702671)) (node (lf 999912930287337614) (lf 909809596020375574) (lf 999912930287337614) (lf 999912930287337614)) (lf 1675407238955171892) (lf 6346391615862070296604))) (node (node (node (lf 43432789811215) (lf 9372080988917983051816) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124059) (lf 9127772168) (lf 4094124059) (lf 4094124059)) (node (lf 1794139) (lf 8707773037675025088580) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 14563877015) (lf 8043681238323460374586) (lf 14563877015) (lf 14563877015)) (node (lf 1548473) (lf 10067296278) (lf 1548473) (lf 1548473)) (lf 729169) (lf 3424565)) (node (node (lf 1315075283132653572) (lf 141296371875848) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 120410416455883) (lf 7231862345302922264590) (lf 120410416455883) (lf 120410416455883)) (lf 139104127639757) (lf 3187075)) (node (node (lf 16174686381) (lf 141298250924068) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 7231925402294775332890) (lf 1728595) (lf 1728595)) (lf 8121147479) (lf 9297933718055750565916)))) (node (node (node (node (lf 4630814725) (lf 8043744272225569259548) (lf 4630814725) (lf 4630814725)) (node (lf 33538661834789) (lf 1157540566243360838) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832804051) (lf 882795694300626980) (lf 14832804051) (lf 14832804051)) (lf 1702429936633724986)) (node (node (lf 10035389090458612408328) (lf 7600977387255553949740) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1126004372998078618) (lf 7748371176069194350600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003407790235) (lf 1062958371093446726) (lf 138003407790235) (lf 138003407790235)) (lf 3490065)) (node (node (lf 837756402579759242) (lf 8855365009061525962828) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1459212463857246212) (lf 108863597101106) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1925349) (lf 3260747)) (node (node (lf 12416524453) (lf 17248600134) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082885) (lf 9224434964440348983310) (lf 114912724082885) (lf 114912724082885)) (lf 8523735119) (lf 963877534721294388))) (node (node (node (lf 22541666230281) (lf 6862999530218191224862) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633258007) (lf 1157554860700041298) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 90167873224740) (lf 65426780905495) (lf 65426780905495)) (lf 114852675792889672658419804)) (node (node (lf 98966516727940) (lf 9150666019036560490540) (lf 98966516727940) (lf 98966516727940)) (node (lf 12684992669) (lf 891787500392595464) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1126010965705277514) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 52228882915351) (lf 9298239994716249522262) (lf 52228882915351) (lf 52228882915351)) (node (lf 12027664488512367419398) (lf 134153707094086) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 15369543845) (lf 3359067)) (node (node (lf 7315234853) (lf 141296774594574) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300615) (lf 801723204963287062) (lf 114912858300615) (lf 114912858300615)) (lf 16846315731) (lf 5829873772398985314328))) (node (node (node (lf 1812062219) (lf 8043735266125826129950) (lf 1812062219) (lf 1812062219)) (node (lf 8120639529) (lf 1157562559563251828) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 945853785665323058) (lf 8120901717) (lf 8120901717)) (lf 1153061709118423230)) (node (node (lf 118208171548823) (lf 9372080995515052818484) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226783) (lf 97866064740366) (lf 12819226783) (lf 12819226783)) (lf 8523603999) (lf 3244331)) (node (node (lf 270367) (lf 10805641224) (lf 270367) (lf 270367)) (node (lf 114912455614601) (lf 16375513198) (lf 114912455614601) (lf 114912455614601)) (lf 16846266603) (lf 3482023)) (node (node (lf 3288719377) (lf 88521021702170) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 1098960780236013590) (lf 7583965257) (lf 7583965257)) (lf 139104933028021) (lf 6862900449926877265948))) (node (node (node (lf 81605370723245044522893318) (lf 9297942734051098345516) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3959840795) (lf 639585921259388936) (lf 3959840795) (lf 3959840795)) (node (lf 67626072694859) (lf 945863681806843972) (lf 67626072694859) (lf 67626072694859)) (lf 3260675)) (node (node (lf 17044376608779) (lf 8043708259921224646714) (lf 17044376608779) (lf 17044376608779)) (node (lf 1515697) (lf 108861986488346) (lf 1515697) (lf 1515697)) (lf 106390194915959185433296928) (lf 3375425)) (node (node (lf 95119098552453) (lf 141296371941384) (lf 95119098552453) (lf 95119098552453)) (node (lf 120410282221707) (lf 738668412133474318) (lf 120410282221707) (lf 120410282221707)) (lf 139104396091565) (lf 3309947)) (node (node (lf 1466419) (lf 141298250989604) (lf 1466419) (lf 1466419)) (node (lf 185823505596499) (lf 9224254827052323602458) (lf 185823505596499) (lf 185823505596499)) (lf 7986667575) (lf 6862999529118679597084)))) (node (node (node (node (lf 1351813) (lf 9371927859933582409756) (lf 1351813) (lf 1351813)) (node (lf 101716973740197) (lf 141300532625478) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 9002902910864219226148) (lf 134704738771141) (lf 134704738771141)) (lf 138005018534075)) (node (node (lf 7674638256168252850312) (lf 9298077842039919706156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107771) (lf 9224110701968642834440) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 108859570896966) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375385)) (node (node (lf 981886983952621706) (lf 9298140910026889052236) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 125908377247941) (lf 11946344498) (lf 125908377247941) (lf 125908377247941)) (lf 1925315) (lf 3457357)) (node (node (lf 1450153) (lf 15839010924) (lf 1450153) (lf 1450153)) (node (lf 130306960629963) (lf 1098956382323769358) (lf 130306960629963) (lf 130306960629963)) (lf 1974385) (lf 1144052856904466556))) (node (node (node (lf 110511187370117) (lf 7379535385880762466334) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416639155) (lf 141301337997394) (lf 12416639155) (lf 12416639155)) (node (lf 122609976631495) (lf 7305793456577180106802) (lf 122609976631495) (lf 122609976631495)) (lf 114852675792886373586534460)) (node (node (lf 1237015) (lf 9372062976718496792620) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 7748542312855034740744) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 129750291824748) (lf 14832853149) (lf 14832853149)) (lf 3408159)) (node (node (lf 86441664234464075638292494) (lf 9298239996915272777818) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117661167575234) (lf 13556891722) (lf 117661167575234) (lf 117661167575234)) (lf 16175112393) (lf 3408225)) (node (node (lf 103365905588388) (lf 1157554856673509398) (lf 103365905588388) (lf 103365905588388)) (node (lf 113813078204559) (lf 882787997719232534) (lf 113813078204559) (lf 113813078204559)) (lf 2007157) (lf 8043492068447412797464))) (node (node (node (lf 5033385995) (lf 9298140884738121613342) (lf 5033385995) (lf 5033385995)) (node (lf 12416639129) (lf 82472499068936) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 1098976173398802482) (lf 8120901657) (lf 8120901657)) (lf 1056893)) (node (node (lf 117658348617879) (lf 9371864823832450269238) (lf 117658348617879) (lf 117658348617879)) (node (lf 499761) (lf 115458251046926) (lf 499761) (lf 499761)) (lf 14967038159) (lf 3506477)) (node (node (lf 1319071) (lf 1157532865501102088) (lf 1319071) (lf 1319071)) (node (lf 14564270277) (lf 137455329034356) (lf 14564270277) (lf 14564270277)) (lf 1941613) (lf 3342709)) (node (node (lf 3288670225) (lf 1125988427864424474) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 1125982378402955286) (lf 14027448521) (lf 14027448521)) (lf 9298276040563618513108) (lf 8855148809891132719132))) (node (node (node (lf 113811198713999) (lf 9297969755648862617644) (lf 113811198713999) (lf 113811198713999)) (node (lf 103916399648923) (lf 6051207670890045292552) (lf 103916399648923) (lf 103916399648923)) (node (lf 104575551798932480008470554) (lf 1098986069003452484) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3350935)) (node (node (lf 50029725442059) (lf 8855419042361449857082) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105521) (lf 137449289236506) (lf 2105521) (lf 2105521)) (lf 2105567) (lf 3506497)) (node (node (lf 1026919682631073957) (lf 10805755926) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8634058124478226456770) (lf 8707664921597154050062) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 139104127393965) (lf 3441021)) (node (node (lf 168229171789875) (lf 141299190448178) (lf 168229171789875) (lf 168229171789875)) (node (lf 1089988771796639938) (lf 1062934181837635610) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 13872528070710259286072) (lf 9371765730346996776988))))) (node (node (node (node (node (lf 141837671120900) (lf 8855274910680699322396) (lf 141837671120900) (lf 141837671120900)) (node (lf 133603213631667) (lf 1157554859760517188) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200349672429731908) (lf 1098962979393536026) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2056315)) (node (node (lf 927837190414786698) (lf 7822257251347178405932) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 138001528610971) (lf 9224047651573859532808) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733373595) (lf 1126007667170394180) (lf 121510733373595) (lf 121510733373595)) (lf 3547567)) (node (node (lf 50031738707979) (lf 9298239979323086733370) (lf 50031738707979) (lf 50031738707979)) (node (lf 1663171) (lf 115459727441956) (lf 1663171) (lf 1663171)) (lf 1810593) (lf 3293509)) (node (node (lf 12215238824) (lf 17248321572) (lf 12215238824) (lf 12215238824)) (node (lf 1679437) (lf 882783600209592334) (lf 1679437) (lf 1679437)) (lf 9298226494919463764140) (lf 3383707))) (node (node (node (lf 4764803079) (lf 6862963501421172195358) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573477) (lf 1157562556476244038) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 9224281854147646013476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9372081034554964132026)) (node (node (lf 12147957893) (lf 8855392013067104190508) (lf 12147957893) (lf 12147957893)) (node (lf 8389107741) (lf 7305793433487435923464) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 945866980341727306) (lf 8389369947) (lf 8389369947)) (lf 3522841)) (node (node (lf 12684861595) (lf 9372081008709192351820) (lf 12684861595) (lf 12684861595)) (node (lf 7822338331541218279556) (lf 13154238532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1876165) (lf 3277139)) (node (node (lf 3959808045) (lf 17248977012) (lf 3959808045) (lf 3959808045)) (node (lf 1062970472298815684) (lf 7453223278585886048278) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16175177937) (lf 8043492064049366286352))) (node (node (node (lf 110512261243017) (lf 8855274911780210950174) (lf 110512261243017) (lf 110512261243017)) (node (lf 855785096552530070) (lf 141303082827884) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 972895731106496662) (lf 891810590136778802) (lf 972895731106496662) (lf 972895731106496662)) (lf 9445872510601273245884)) (node (node (lf 30238650327047) (lf 8855419035764380090414) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819325111) (lf 1098953083654619144) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 137447141720174) (lf 6376087639) (lf 6376087639)) (lf 3260709)) (node (node (lf 105014032031887) (lf 9372081028500401651824) (lf 105014032031887) (lf 105014032031887)) (node (lf 12101460473106039095304) (lf 14093762642) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16711753897) (lf 3539297)) (node (node (lf 3288719375) (lf 141297311465494) (lf 3288719375) (lf 3288719375)) (node (lf 936862535504150670) (lf 891795196973989910) (lf 936862535504150670) (lf 936862535504150670)) (lf 1675407239156768852) (lf 9372026936926361485336))) (node (node (node (lf 111061010333835) (lf 9371765736944066543656) (lf 111061010333835) (lf 111061010333835)) (node (lf 12416524441) (lf 111059801817096) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 891820485741428804) (lf 14564368585) (lf 14564368585)) (lf 2105593)) (node (node (lf 84628054252200188107210760) (lf 9298276005921082507318) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564849) (lf 107762206408726) (lf 1564849) (lf 1564849)) (lf 778329) (lf 3309875)) (node (node (lf 29140078370853) (lf 1157540562082611208) (lf 29140078370853) (lf 29140078370853)) (node (lf 1486230763086635018) (lf 675618016813301774) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1639371844329504812) (lf 3473785)) (node (node (lf 11879702673) (lf 1157536165915082788) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 738675008666370074) (lf 14027432081) (lf 14027432081)) (lf 9298276040562678857908) (lf 8043537106642709839900)))) (node (node (node (node (lf 1089541) (lf 8043681221830785957916) (lf 1089541) (lf 1089541)) (node (lf 133053390700723) (lf 1126007669787672644) (lf 133053390700723) (lf 133053390700723)) (node (lf 14564368595) (lf 801730901544681508) (lf 14564368595) (lf 14564368595)) (lf 69827243499579)) (node (node (lf 44531361898505) (lf 9150422824656682041388) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224227824150620029082) (lf 7231862342004387381256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 9224281872839343685702) (lf 138003407855819) (lf 138003407855819)) (lf 3408145)) (node (node (lf 10404369013426501148682) (lf 9372080998813587701818) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11953868503918762827780) (lf 11006820388) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 2105553) (lf 3457353)) (node (node (lf 1384489) (lf 17248583748) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 909805197436993550) (lf 59928551710789) (lf 59928551710789)) (lf 69826572574799) (lf 981891931754414110))) (node (node (node (lf 1122313) (lf 9371720695450234617886) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 111058593857569) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003847) (lf 1062939679395774500) (lf 65426781003847) (lf 65426781003847)) (lf 68727732084845)) (node (node (lf 14295474309) (lf 8855419034664868462636) (lf 14295474309) (lf 14295474309)) (node (lf 16980091067) (lf 882780301674709000) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 111058594152522) (lf 6241820701) (lf 6241820701)) (lf 3326235)) (node (node (lf 1302559) (lf 9298239993616737894484) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 115462009143366) (lf 1630279) (lf 1630279)) (lf 15906676901) (lf 3424597)) (node (node (lf 163831125229578) (lf 1157554856136638478) (lf 163831125229578) (lf 163831125229578)) (node (lf 43435743043599) (lf 9224110709665224228886) (lf 43435743043599) (lf 43435743043599)) (lf 16846332147) (lf 8043681215233716191248))) (node (node (node (lf 900812294652502148) (lf 8043681222930297585694) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825639449) (lf 17247944814) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 909824988646293554) (lf 5973401673) (lf 5973401673)) (lf 115457138711704186097745982)) (node (node (lf 10256777031044749778950) (lf 8043618184630142189620) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819292335) (lf 1125974681821560840) (lf 12819292335) (lf 12819292335)) (lf 8523604055) (lf 3506473)) (node (node (lf 8191210140627843104910) (lf 141303082745889) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512069) (lf 134156257230956) (lf 13490512069) (lf 13490512069)) (lf 136354744303784) (lf 3408241)) (node (node (lf 12819226767) (lf 1157533966220705818) (lf 12819226767) (lf 12819226767)) (node (lf 5436465229) (lf 1062931982814380054) (lf 5436465229) (lf 5436465229)) (lf 139104664576213) (lf 6420178592157042720796))) (node (node (node (lf 43433863553039) (lf 6862972516317008347180) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624059232283) (lf 6051171642093026263048) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398278171) (lf 909834884250943556) (lf 51133398278171) (lf 51133398278171)) (lf 3195139)) (node (node (lf 12416393353) (lf 8043699252721969889338) (lf 12416393353) (lf 12416393353)) (node (lf 1548465) (lf 90170288537626) (lf 1548465) (lf 1548465)) (lf 1056857) (lf 3359031)) (node (node (lf 1315079681179164676) (lf 1098966828892192776) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 129206509478091) (lf 7453223274187839537166) (lf 129206509478091) (lf 129206509478091)) (lf 139104127639725) (lf 3219847)) (node (node (lf 11879653521) (lf 1098968479837356068) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 801725403986542618) (lf 50033618231379) (lf 50033618231379)) (lf 66528440148023) (lf 9371720694350722990108)))) (node (node (node (node (lf 1122437) (lf 8855419025868775440412) (lf 1122437) (lf 1122437)) (node (lf 64324987412517) (lf 1062958372368515142) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 882795694837497892) (lf 134704470319301) (lf 134704470319301)) (lf 140204713140467)) (node (node (lf 114908697059465) (lf 8043699245025388494892) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094124085) (lf 8707601867903835865096) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 9003074066341757288518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522833)) (node (node (lf 981871590655615114) (lf 9298086866831360507980) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111747322053) (lf 111062620389426) (lf 117111747322053) (lf 117111747322053)) (lf 1990885) (lf 3293515)) (node (node (lf 11342749833) (lf 13557309514) (lf 11342749833) (lf 11342749833)) (node (lf 130306155323595) (lf 1098956382189502478) (lf 130306155323595) (lf 130306155323595)) (lf 8523735087) (lf 1144021519950659638))) (node (node (node (lf 40133852274697) (lf 8043591150937750011934) (lf 40133852274697) (lf 40133852274697)) (node (lf 11437260579666835947542) (lf 115459526344786) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 103366625961301253300994070) (lf 1125990074984284196) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 114852675792889672658419772)) (node (node (lf 116558702772356) (lf 9298239971626505338924) (lf 116558702772356) (lf 116558702772356)) (node (lf 16980091053) (lf 9002902895471056437256) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 115456640663634) (lf 14832853205) (lf 14832853205)) (lf 3473693)) (node (node (lf 34636696870927) (lf 9372026971011221946454) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 13288521798) (lf 118211393167559) (lf 118211393167559)) (lf 974959) (lf 3539291)) (node (node (lf 11068532865974057410596) (lf 1157562552718147598) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 114912858300559) (lf 7305793441184017317910) (lf 114912858300559) (lf 114912858300559)) (lf 16846315699) (lf 6862891440528599253016))) (node (node (node (lf 122891) (lf 8043744273325080887326) (lf 122891) (lf 122891)) (node (lf 8120639513) (lf 137449758998646) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 945853786202193970) (lf 5973385241) (lf 5973385241)) (lf 140754602934462)) (node (node (lf 118209782161559) (lf 8043618185729653817398) (lf 118209782161559) (lf 118209782161559)) (node (lf 516157) (lf 107761669537806) (lf 516157) (lf 516157)) (lf 14967070935) (lf 3260715)) (node (node (lf 270365) (lf 17248092168) (lf 270365) (lf 270365)) (node (lf 14564270279) (lf 966766) (lf 14564270279) (lf 14564270279)) (lf 15906726091) (lf 3506545)) (node (node (lf 7583703087) (lf 141297579835418) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 82471291830294) (lf 5436416017) (lf 5436416017)) (lf 136905641074869) (lf 7526983236581629083676))) (node (node (node (lf 96216999387275) (lf 9371729710346070769708) (lf 96216999387275) (lf 96216999387275)) (node (lf 8254873651) (lf 9002650693891923230728) (lf 8254873651) (lf 8254873651)) (node (lf 50033349713947) (lf 1062957271581818948) (lf 50033349713947) (lf 50033349713947)) (lf 3293443)) (node (node (lf 32437673631771) (lf 8855364999165921312826) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515681) (lf 111061009776666) (lf 1515681) (lf 1515681)) (lf 1827037) (lf 3408193)) (node (node (lf 125906229469349) (lf 1125988426656464904) (lf 125906229469349) (lf 125906229469349)) (node (lf 129206375243915) (lf 9224110705267177717774) (lf 129206375243915) (lf 129206375243915)) (lf 132507057627309) (lf 3342715)) (node (node (lf 32439284441139) (lf 1125990077601628196) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 891797395997245466) (lf 120410953392339) (lf 120410953392339)) (lf 2039929) (lf 8043591149838238384156)))) (node (node (node (node (lf 1613957) (lf 9372026939125384740892) (lf 1613957) (lf 1613957)) (node (lf 103915996995749) (lf 1157559257941311558) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564368581) (lf 891802894092255268) (lf 14564368581) (lf 14564368581)) (lf 138004481663163)) (node (node (lf 936845490254913672) (lf 9371864818334892130348) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4094074909) (lf 7231925392399170682888) (lf 4094074909) (lf 4094074909)) (node (lf 9224362949183415074970) (lf 1126008766681956422) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408153)) (node (node (lf 1286173) (lf 9150666036628746534988) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 137450899849266) (lf 117111747289221) (lf 117111747289221)) (lf 1990851) (lf 3490125)) (node (node (lf 12416524425) (lf 17248911468) (lf 12416524425) (lf 12416524425)) (node (lf 130306960629957) (lf 1125977980356444174) (lf 130306960629957) (lf 130306960629957)) (lf 62129856946257) (lf 5829873768000938803216))) (node (node (node (lf 110512261111941) (lf 7527109338470707314718) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416639127) (lf 1126015366369067090) (lf 12416639127) (lf 12416639127)) (node (lf 118211661586583) (lf 7453367409167124955186) (lf 118211661586583) (lf 118211661586583)) (lf 139105067245805)) (node (node (lf 17044108140551) (lf 9372080991117006307372) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228341791) (lf 909801898902110216) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1099008059370274924) (lf 14832804045) (lf 14832804045)) (lf 3490079)) (node (node (lf 86441664369572614550798358) (lf 9372026973210245202010) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117661570228418) (lf 134153975529546) (lf 117661570228418) (lf 117661570228418)) (lf 15369576617) (lf 3440993)) (node (node (lf 1062952877965025444) (lf 88520753266710) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122609439694991) (lf 882787998256103446) (lf 122609439694991) (lf 122609439694991)) (lf 68727597867093) (lf 6862963498122637312024))) (node (node (node (lf 614411) (lf 9371927861033094037534) (lf 614411) (lf 614411)) (node (lf 16711622839) (lf 90169080578056) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 97864454619186) (lf 14564384981) (lf 14564384981)) (lf 1056889)) (node (node (lf 117659959230615) (lf 9371900852629469298742) (lf 117659959230615) (lf 117659959230615)) (node (lf 466993) (lf 9530359822) (lf 466993) (lf 466993)) (lf 17114587351) (lf 3162419)) (node (node (lf 1319069) (lf 891801246032773128) (lf 1319069) (lf 1319069)) (node (lf 13490495625) (lf 16778215542) (lf 13490495625) (lf 13490495625)) (lf 68727060930637) (lf 3252619)) (node (node (lf 7583703081) (lf 1157562553523453978) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 6567779565245240213530) (lf 16174948559) (lf 16174948559)) (lf 9298276040563618513076) (lf 9150296715071022415900))) (node (node (node (lf 96217938911371) (lf 9371765739143089799212) (lf 96217938911371) (lf 96217938911371)) (node (lf 138001394393267) (lf 7231799291609604079624) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357961242) (lf 107760059269188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3416479)) (node (node (lf 50031738724379) (lf 9150566947541339553850) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105505) (lf 97867541135396) (lf 2105505) (lf 2105505)) (lf 1826977) (lf 3522881)) (node (node (lf 1026915284316102788) (lf 17248206870) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8043708269824413548682) (lf 801718806379905038) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9298240007368016167116) (lf 3473789)) (node (node (lf 168229171806259) (lf 1157559256599134258) (lf 168229171806259) (lf 168229171806259)) (node (lf 1089990970819895490) (lf 1062934182374506522) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 13872528070710125068344) (lf 7379535384781250838556))))) (node (node (node (node (node (lf 1138821) (lf 9150422815860589019164) (lf 1138821) (lf 1138821)) (node (lf 102266796671155) (lf 107762944950340) (lf 102266796671155) (lf 102266796671155)) (node (lf 12544308438262711230546) (lf 7231925407792333471780) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 69827377979483)) (node (node (lf 927837191354318991) (lf 7896044227642150830124) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001260109979) (lf 6051225685288554807304) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245066955) (lf 8707773038774536716358) (lf 122610245066955) (lf 122610245066955)) (lf 3383707)) (node (node (lf 10404224882845128286218) (lf 9372026955618059157562) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1728707) (lf 129753378816036) (lf 1728707) (lf 1728707)) (lf 1777873) (lf 3342661)) (node (node (lf 1425576) (lf 11946696754) (lf 1425576) (lf 1425576)) (node (lf 44535388921925) (lf 9224254820455253835790) (lf 44535388921925) (lf 44535388921925)) (lf 9298240007367613317292) (lf 3539327))) (node (node (node (lf 1543626759) (lf 7527046288075924013086) (lf 1543626759) (lf 1543626759)) (node (lf 16443154611) (lf 1157540566511796298) (lf 16443154611) (lf 16443154611)) (node (lf 1761367) (lf 945846089083928612) (lf 1761367) (lf 1761367)) (lf 9298289549712696230074)) (node (node (lf 14295441541) (lf 9150539918246993887276) (lf 14295441541) (lf 14295441541)) (node (lf 12685107381) (lf 7453367386077380771848) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 1062960570116702282) (lf 6241869853) (lf 6241869853)) (lf 3244315)) (node (node (lf 14832345243) (lf 9298239990318203011150) (lf 14832345243) (lf 14832345243)) (node (lf 8412634141899923931268) (lf 13154304068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1876133) (lf 3293523)) (node (node (lf 163831125229612) (lf 2105462) (lf 163831125229612) (lf 163831125229612)) (node (lf 1695823) (lf 8707601875600417259542) (lf 1695823) (lf 1695823)) (lf 16175177905) (lf 6862963493724590800912))) (node (node (node (lf 756688309946753156) (lf 9150422816960100646942) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3825655861) (lf 1126029660020228204) (lf 3825655861) (lf 3825655861)) (node (lf 999917878962077846) (lf 891810590673649714) (lf 999917878962077846) (lf 999917878962077846)) (lf 69827243729007)) (node (node (lf 47830836371463) (lf 9298239972726016966702) (lf 47830836371463) (lf 47830836371463)) (node (lf 12819325103) (lf 74774710435848) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 1126034055449460852) (lf 6376087631) (lf 6376087631)) (lf 3309861)) (node (node (lf 122606218076303) (lf 9372081032898448162936) (lf 122606218076303) (lf 122606218076303)) (node (lf 12101460473106039078920) (lf 134154512400466) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 136355549839560) (lf 3178861)) (node (node (lf 4228243471) (lf 1157562553255018518) (lf 4228243471) (lf 4228243471)) (node (lf 999913480378728590) (lf 891795197510860822) (lf 999913480378728590) (lf 999913480378728590)) (lf 1675407239156768820) (lf 9372080980121890029592))) (node (node (node (lf 1171471) (lf 8043618178033072422952) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 115457848393736) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 891820486278299716) (lf 16711885001) (lf 16711885001)) (lf 2105585)) (node (node (lf 10330573028833030774792) (lf 9372062982216054931510) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564833) (lf 129752439291926) (lf 1564833) (lf 1564833)) (lf 761945) (lf 3326259)) (node (node (lf 10773132750418941878276) (lf 1157554855733985288) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1486237360156401674) (lf 675618017350172686) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1639378441399271468) (lf 3506553)) (node (node (lf 16174686383) (lf 1157554857613033508) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 738675009203240986) (lf 14027399313) (lf 14027399313)) (lf 8523817079) (lf 6862963500321660567580)))) (node (node (node (node (lf 2483101701) (lf 8043699236229295472668) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 1157562556342026308) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 9224173767756588924964) (lf 121510330785989) (lf 121510330785989)) (lf 1702429936701104186)) (node (node (lf 10035389090458612408334) (lf 9297996777246626889772) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1126004373065261210) (lf 7305649318299359805448) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 120410684874907) (lf 945864780781600838) (lf 120410684874907) (lf 120410684874907)) (lf 3440913)) (node (node (lf 102815008792731) (lf 9372026963314640552008) (lf 102815008792731) (lf 102815008792731)) (node (lf 1459208065542299652) (lf 137449960325156) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1712289) (lf 3162443)) (node (node (lf 1333096279248805896) (lf 13288874054) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 12249124504285802504266) (lf 1062927584767868942) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 69826572574767) (lf 963877533915988008))) (node (node (node (lf 13745036271623) (lf 6862972508620426952734) (lf 13745036271623) (lf 13745036271623)) (node (lf 1499191) (lf 111059332415562) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1062939679932645412) (lf 47834326425623) (lf 47834326425623)) (lf 68727329366109)) (node (node (lf 14295670941) (lf 9298140892434703007788) (lf 14295670941) (lf 14295670941)) (node (lf 12685058221) (lf 7453376393276635529224) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1126010965705211978) (lf 8389369933) (lf 8389369933)) (lf 3375389)) (node (node (lf 17044242358287) (lf 9372026969911710318676) (lf 17044242358287) (lf 17044242358287)) (node (lf 5839069255) (lf 129755660517446) (lf 5839069255) (lf 5839069255)) (lf 16443547845) (lf 3539285)) (node (node (lf 1417261) (lf 141296774529038) (lf 1417261) (lf 1417261)) (node (lf 61028197556239) (lf 7231925400095752077334) (lf 61028197556239) (lf 61028197556239)) (lf 16443662547) (lf 9372026932528314974224))) (node (node (node (lf 900812294652559497) (lf 8043699237328807100446) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639541) (lf 141304022384750) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 909824989183164466) (lf 8120901719) (lf 8120901719)) (lf 115457138711701987074490430)) (node (node (lf 10256777044239291965446) (lf 9371783757939645825076) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819292319) (lf 82472901722126) (lf 12819292319) (lf 12819292319)) (lf 6376054815) (lf 3162411)) (node (node (lf 8191210140627843072142) (lf 134151224172660) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 15838658668) (lf 110514274869385) (lf 110514274869385)) (lf 136355549610152) (lf 3441009)) (node (node (lf 104465417232526) (lf 909815645750247450) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965261) (lf 1062931983351250966) (lf 7583965261) (lf 7583965261)) (lf 139104664576181) (lf 6641539521041959993372))) (node (node (node (lf 25840603750407) (lf 7600842279266732589100) (lf 25840603750407) (lf 25840603750407)) (node (lf 4228341811) (lf 7231763262812585050120) (lf 4228341811) (lf 4228341811)) (node (lf 67626206978075) (lf 909834884787814468) (lf 67626206978075) (lf 67626206978075)) (lf 3227907)) (node (node (lf 7969822190145161576584) (lf 8855355991966666555450) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548449) (lf 97866870046746) (lf 1548449) (lf 1548449)) (lf 729121) (lf 3506487)) (node (node (lf 1315079681447600132) (lf 1157559253780561928) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 113813212455051) (lf 8707601871202370748430) (lf 113813212455051) (lf 113813212455051)) (lf 130307900154029) (lf 3244411)) (node (node (lf 16174686377) (lf 1157559255659610148) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 9224173762259030786074) (lf 185823237144659) (lf 185823237144659)) (lf 8523800663) (lf 6862972507520915324956)))) (node (node (node (node (lf 11074084997) (lf 9150566931048665137180) (lf 11074084997) (lf 11074084997)) (node (lf 11363716799950966136882) (lf 1157554859894734918) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916741) (lf 8707755005684329529380) (lf 14295916741) (lf 14295916741)) (lf 140204713140459)) (node (node (lf 936836693155233928) (lf 8855355984270085161004) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4094124077) (lf 738665113061720072) (lf 4094124077) (lf 4094124077)) (node (lf 8191345281055680184474) (lf 1062958371630317638) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3211543)) (node (node (lf 981886983952629915) (lf 8855401037858544992332) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125907840344261) (lf 129754318340146) (lf 125907840344261) (lf 125907840344261)) (lf 1876163) (lf 3342667)) (node (node (lf 1384613) (lf 14094180434) (lf 1384613) (lf 1384613)) (node (lf 121509793849541) (lf 78073245319182) (lf 121509793849541) (lf 121509793849541)) (lf 7449731119) (lf 981891933633462330))) (node (node (node (lf 40134926082057) (lf 6863008537417445982238) (lf 40134926082057) (lf 40134926082057)) (node (lf 11437512784544570728498) (lf 141301337931858) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 119311441748167) (lf 1098968476951674916) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672658288700)) (node (node (lf 116560313417880) (lf 9372026947921477763116) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564735) (lf 891787500929466376) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1126015363751723090) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 52228882915343) (lf 9298276023513268551766) (lf 52228882915343) (lf 52228882915343)) (node (lf 963883583378350274) (lf 137452242026566) (lf 963883583378350274) (lf 963883583378350274)) (lf 909383) (lf 3318163)) (node (node (lf 130304007577765) (lf 1157533965952270358) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 7453367393773962166294) (lf 114912858267791) (lf 114912858267791)) (lf 16309182643) (lf 8043483061248158040088))) (node (node (node (lf 5033287691) (lf 8855419026968287068190) (lf 5033287691) (lf 5033287691)) (node (lf 12416639157) (lf 141304022384758) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 1062947375977168946) (lf 8120901705) (lf 8120901705)) (lf 2105473)) (node (node (lf 118209782210711) (lf 9371783759039157452854) (lf 118209782210711) (lf 118209782210711)) (node (lf 516153) (lf 108861181181966) (lf 516153) (lf 516153)) (lf 14967070927) (lf 3309867)) (node (node (lf 270361) (lf 725157614459142152) (lf 270361) (lf 270361)) (node (lf 13490512009) (lf 16778215534) (lf 13490512009) (lf 13490512009)) (lf 16846250187) (lf 3539313)) (node (node (lf 3288702993) (lf 1157559254988521498) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 1125982378402889750) (lf 7583965201) (lf 7583965201)) (lf 139104664461525) (lf 7822131141761518780444))) (node (node (node (lf 113809185431691) (lf 6862999537914772619308) (lf 113809185431691) (lf 113809185431691)) (node (lf 67623924949019) (lf 639585921796259848) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694811) (lf 9003074065242245660740) (lf 67626072694811) (lf 67626072694811)) (lf 3318163)) (node (node (lf 50029859676187) (lf 9371873833230728282170) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105529) (lf 10335666202) (lf 2105529) (lf 2105529)) (lf 1827033) (lf 3440961)) (node (node (lf 125906229502117) (lf 10805690382) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314800843) (lf 7231925395697705566222) (lf 129207314800843) (lf 129207314800843)) (lf 139104127590573) (lf 3391869)) (node (node (lf 1378133375436881971) (lf 1157562554194542628) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133605361377491) (lf 909811794506760218) (lf 133605361377491) (lf 133605361377491)) (lf 66528440393785) (lf 6863008536317934354460)))) (node (node (node (node (lf 13221798021) (lf 9372080982320913285148) (lf 13221798021) (lf 13221798021)) (node (lf 12685058227) (lf 108859570569249) (lf 12685058227) (lf 12685058227)) (node (lf 134705007206597) (lf 7748542328248197529636) (lf 134705007206597) (lf 134705007206597)) (lf 9372081034555501134042)) (node (node (lf 10537345157) (lf 8855364991469339918380) (lf 10537345157) (lf 10537345157)) (node (lf 8389107765) (lf 7453286321284087955464) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956382669815962) (lf 1098987168649347142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424537)) (node (node (lf 1279055281669775386) (lf 9298239989218691383372) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 125907840311429) (lf 108864805060676) (lf 125907840311429) (lf 125907840311429)) (lf 133056612303042) (lf 3162451)) (node (node (lf 1515689) (lf 1319022) (lf 1515689) (lf 1515689)) (node (lf 8707854109071898132676) (lf 693636813369327638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 111225898279995991998988336) (lf 6862891436130552741904))) (node (node (node (lf 92919001391241) (lf 7822257243650597011486) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819292339) (lf 1157562557281550418) (lf 12819292339) (lf 12819292339)) (node (lf 122609976533143) (lf 882803390882021426) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513900345131196)) (node (node (lf 30238650343447) (lf 7600896323561772761134) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341883) (lf 9002920909869565952008) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 1126029657402949740) (lf 16980353237) (lf 16980353237)) (lf 3522847)) (node (node (lf 86441664369572614550765582) (lf 9372081016405773746266) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 13556957258) (lf 1646665) (lf 1646665)) (lf 16712081609) (lf 3473761)) (node (node (lf 129754989985965) (lf 141297311399958) (lf 129754989985965) (lf 129754989985965)) (node (lf 122609439662223) (lf 9224254824853300346902) (lf 122609439662223) (lf 122609439662223)) (lf 68727597867061) (lf 7527046284777389129752))) (node (node (node (lf 10403045515) (lf 9298239963929923944478) (lf 10403045515) (lf 10403045515)) (node (lf 12416622761) (lf 97865662087176) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 1125997771565678642) (lf 14564384969) (lf 14564384969)) (lf 1056881)) (node (node (lf 117659959279767) (lf 9371909859828724056118) (lf 117659959279767) (lf 117659959279767)) (node (lf 1056825) (lf 9530425358) (lf 1056825) (lf 1056825)) (lf 14967038111) (lf 3195187)) (node (node (lf 1319065) (lf 1157533965012746248) (lf 1319065) (lf 1319065)) (node (lf 14027399305) (lf 6051207674188580175886) (lf 14027399305) (lf 14027399305)) (lf 68727060930605) (lf 3408249)) (node (node (lf 7583703057) (lf 882795697723179044) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 7231862351899992031258) (lf 14027448465) (lf 14027448465)) (lf 9298276040563618382004) (lf 9297870667660967264284))) (node (node (node (lf 113811198828687) (lf 7379535393577343860780) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001394393243) (lf 8707538817509052563464) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439179) (lf 1126007667170328644) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 32437673615371) (lf 9298140900131284402234) (lf 32437673615371) (lf 32437673615371)) (node (lf 9445588753034933305504) (lf 107763145932836) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1810649) (lf 3547567)) (node (node (lf 1026919682362613892) (lf 10805788698) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8634004080183119200394) (lf 801718806916775950) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9298240007368016167084) (lf 3506557)) (node (node (lf 102816619602099) (lf 141299190513714) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113218) (lf 1098962979259269146) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16712114393) (lf 7527109337371195686940))))))
set_option maxRecDepth 524288 in
private def p23419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2418a88dd0b7a114c25585fd0ebe19f43958408929b198433388e30cc623a42ae834313391d3609584eb80c6002a1e7c3430cc2199c471866311d2143428183cf0aba236c3a684eb07492386330866711c6198c474855f10fa0d0c33288e705f60bc4129824f10ca232c3fdc17103811d36330866511ce237433188e90b7a199c47183cf0abe21f41a182fb05e21d344b785230bca1d866c081c08e9b198433188e90cce238c1e7855d11b60d0c28685030e170d741d243cf8686198433288e70cce238c33188e90cae259c1ae874d079e1d3c33f87610ff61c2c46e85bd11af114c2fe470b8cc21994473834312ce1fec1ae866711c61d341e7874f0cfe1b2c385845b0f8201140c788648ff7094c12a8865008a1f02385c34312ce0d74330866711c61d341e7874f0cfe1d8434f894d0cca239c33188e90cae17f42fd85bf0e16232c07280a90f810f3e1a186610cce238c32b850d0a06168c1e78777874a236a3a6c1dd03be219402187a88e1702ec1a186610a1213ec1ab8a17088e10cc46f44eb8686198433388e30cc623a418a88db0aba0d744b343438a42235c2ad86610cca239c33388e30cc623a432b85090a0613ec2be89fd0686139c275844f08a6115c22d88df11ba23643e08315084a16ec05187fb054a18ec221877701d219f46bf874d0f52077c2d1434393fa199c33188d70afa156c330866511ce23a432b85090a0613ec6c385bb0b7a16fc46e88cb084a02a4057830907320c543e087fb11b2055c25982a5068619f43588777024218e4078849711c211dc23c8a268687198433388e307a61994473825502ae195c28484fb0d3a1c2c3af80e3068617ec05d84330886237a6c3c55b0cc21994473866711c6198c47486570a1a0bf417d8d870ff612cc1528d850c760b7412982550eee21943e0867d0e9a168c1e983d711b21ea4022809c9b0f199c2ad86610cca239c47186571b0e17f43af87610ece19f433f86830eee1d3c3518d890f82055c073802d1afe1ea46c5c1df07ae168a6c4c6630cc223a432b80a30142237446584ab053e18ea6c3c255049e1f0405088ca9b0b0a9425985fd0c761d7c6c1c7790eed35fe28682fd05f602724fec9fd1afb199433385489af71b1c6bbc7370e0927f6333866311ae15fc330866511ce23a43ca82f705e20ba46bb851f0b6e16cc69e88cb0b7e27f46bd4d778b5e147a352c6850d49235e289855b0cc21994473866311d2195c6bb81630036235c46581810b7e0a7c127856f0432236c37584af0cfe1dec31d48d79aee35f42a985550a26198433288e70cce198c474850d05e20ba4111828b11ae27f42de88dd1afe35542c38d8182e215226bfc6650cce151a6bec5190a261994331822b0bb935ee14588d69aef144c6bb49fd94a609d44fe4d7994a214d45254d778cc21994473866311d2199c286850305f60bc40dd857f0b0e14642aa854707420c542ed88dd0b7a26926bac5b5050e08326b9c515041935c602b83649adf28941d58a4e9adb09d467c4d6b80be046a6b4c3f30e4b0014392874b0ce5359e14381129acb050408a4d63887a0cf26b0c05f00151fae13a81fa822312ec088812a85470a8c14d82970fd50a8e3f382a31011357e3a086f68e3b1c740914d5d89f60f226adc2e909f60532374c6e9043135466a884969ab3149c0bf4d5783c206fa6aac315097a0e826a9c6f505c135461fc83fb0b66126a6a7c3010651353613a81fc8f071a143a247418cfe1d8238ec4f30d621de439d44058942131422583ed09e6101439d86db8ef21caa1c8c6830e8213ca0dac2a3095e158c0da83910db61d0c38e476d8f0a1e0a34bc76d0d2d30ae61584751849352e3bc86e893c30fc43aec10d0e461a9e3ae86a693bf27844ef82fe9a9314941944d478aa61612141c283047e35162da820c9a8726144c182fe93ef07a41578171037527d64fa89f705fd35060af8d230a120bfa69fc5450bb534f60b882af045934ee2a985210a3d34e616282889a6f0c0c0054d358a3a002a388c3f30e221a5a699c74b0da934c66118535184134be1c283649a5b088c0594d2b8a56147a694c23f05fd349e2da851e9a4b057c23480ee9a47057c0774d21801a002a68fc6d30e45347639b87729a330a9468c4d1b8eba1a2a19bc303066d193e32c864e9a33196c25982e102461bd468bc7790d61345617087510ea61be23b7c7230eba1dba19ec30306791d1e3b587469a27149c11581808d331d2c34c4d118cce198c330892b0b1e249a687c50d05fa0bec04c4ce999d20da2337c66f0009337e02e836919be06b2686cce70d4d19ee33d86d89a171b5c33ac0050cee19d2684c36919be3332344c76d0d11341e21e80de9a0b006c00547118eda1c82369c75d0e2119c6369816b0ce21b0a364c67b0d91340e67886ce9a03335c38f4ccf800a333c0b74cff8162002a393c7370e4d33f63a5872499f70d342a34cf987e607f467bc7270e6e1b9267aca510806282a679c6dd19e31dac3604cef842a07ea676c6650cc610642ed4ceb8e961b8a674c0050e22339e3ae866e99cb01741b34ce3802605aa670ccd9061d337e36b8cdd8e6e1c5266dc38d06cd33663878cd78ed61c0266ac315073d334e0b68cd1800a333e360876b0cd1333602c81ac99971d74369451b8a361464664c43d07fd24ee2b085631275) (ReplayFast.packedGroup 6 0xbc41748557051d092e15284b30cae140c27d85bb0a5e35b447342198a660ca209dc3a30cee0d1a046c5bf049e086201fc03f0cfa011633086670d62198c4a282a5096601060aa8122807f198433381550cca250c34e803f0f8a116c12a80e2807f198433382c111a21d7c332894305f60bdc17882e9007e35044b380a9138224bc22988d704a621a4022894c807f198433286670a1a0bf417d808d0f5e027401f80410a9d023633086650cce250c2728935089e1cec35d8663128a12cc0aa865702760b5c12581d901a203a443084cf09e6023409f413b8ebe198433382c111a219944a184e5126a113c4be873b0dea1aec3318945054a12cc0aa865705e20ba4170896701d217e42f681d901a2218426782bd09e6241c0ff828901e204ec046c08d12a925f616e88d78cc2199433389430cae259c2fe44e58cc2199c16088d10ebe19944a1865701aa076412589670152235c49742c18d761a7433186610cce25140aa86651286143417e82fb0b7e35ec3e28d7f09ca113c2298935125e360406980d510c20764160813f00ce02644be87ae9b03199c33087991382029c33588e38846238a4bec6610cce19944a18d7f08ae243c227893509ca1a746bd87c5049e1bd435d8663128a0a940aa865712fa034c06a886103b20b04170813f03b6022c434804512a935fe33086670cca250c1278663128a16fc3af86570bf9238e471800a9af7093c0aa845b01c51f060ab87c09adb199433184150b5e176a6afc7630d3d1bde37b82e099db19f43af85fc946714942a34a299abe0b82513c15701ce024c502c69f0ec61a3a4f3c92f015e23424d5c935018607624c4c50d0a0619ac67685290a5e0e7a4b3c6630cc2199c4a28665128616f42df892f01522342490c7850dd9239e24c86050c6d238e33386610a1a140c17e82fb05e20e841b9806100c60dbc49e80990256356c49487af103a218403580f7135523862ad83a48d471d0c35148df80c2002a43ec0d51a45219615281228fd7199c33286630a52176c28c857e8d731ae439c474d8a060bf4178874d01691cd627986918d3e1d8c39e46818d021a42342c6850e691ae63c286b88f83039c2f281228e03148c2ee466b8e0219ac29186948e570fbc67b81f88e0b143417e82fb0672012403b80988e030c04395466b8cd61b02374ca17146610b452246c18a1214341b0894c8cd70d1c33386650606148c2a48547067e1ba4470866b0b0e1b0450246778cce198c33087c110fa2512335c523068e1994331866b0bba08ac360899c8cd706341a385ad0cee083c115866b0d830bec17881c10f822192335c9671492279c008816d0d8219ac36e87ea8cef16bc2d685190a46063433286630686100433b89671466292400883110e0219ac38f83f108d611dc23989d11452018c1c04677868e199c331866111c6004c18887050cee1b1c46f816a91c70bec1788985003606fc0c048e193121e5633286630f29237e2b0856312891ba617d86670cc60bc42c186e911bb08ac0dd48db88e635b246cc4771ad9059e00981671af60c42465c5190bb522de505838d146102863328663014602841a1489d8cca198c33089470bda24e243ec5611179219633186610cce251417d82f1038222f42b0899c8f83199c330855d0ac622da3d4c6670cca143428483610a8d1cae211872a8f2b16c411385dc8eef0d741934765862635ec0b646958cce19940d085488aa31a1434a434785f6161c33085510cc62494333892105e207041a3889c8b0f149c3338665032e15222a8c5870cc6199c2c186650aa205c40bb85488b0f161c2a8852d0ea3065c0bf45518cc6199c2a885828e9f35ec0b546e98cce199433185290bba14642be45e58d621de434e45df8d021d422c3c6630cce177c2c1c5870a26160a2efc01b0aa30bec17881ba879f0bec17881bc868f157c4ce43438bca14542ef41d98cce199433186610cae23a447188e7079e23641e984570dd21f040ab8255068621f40ec855f0b461d3c33f869f0eee039a1a1c6610cca239c1e783430cc623a417d82f1068e16fc46581bd0cce19940bb81710aa10d1e330866511ce1ba43e082550f2a199c47183cf11b2115c1e983430cc623a432b850d0a06290c2fe855d0eca236c340870d0eee237c1a347778cc21ba43e083cf11b200b401a8d7f0f511ba63bb86610cca239c1e788d908ae0d0c33188e90cae0bec17888dd10ca02a4465829f049e17f43af81c10cfa058c37448658eee198433288e70cc6219447448dd8f2a1ddc330866711c6199447383430cc623a443e855f148621962df80a911951e563338665079e23823bbc661079e1e543bb801d1a911dde331866111d2237433388e3079e23641a1850d0a0621943bb494d8cce1994470c5230a8d21962ae830b14091cae297801d06550f3e33083cf129a236a1e7c3430a1a140c4fe86610cca239c1e7886504a60d0c33188e90cae143428188dd0b7a114c25585fd0ebe19f4395840911bf0c241d243cf91c20d0c5138a43070a1434281853d13fa0f3c19f83430cc21994331850909f617942ed820f0b5e16c45228a3313f207e436e866b0e023604502834d142e110421688de9b0300441874a278686198433288e70cc623a428685030b7a23744fec315074923861a1850d0a060e94330866311d2238433288e70cae)) (q (ReplayFast.packedGroup 6 0x259421284031261010e17d82e90cc2198c28682fd0086026c3d884fb0792073c03640438686010c0ee86610cc6343c3d88159005a094c3a186930125094e33086630686010c0168665128e1b340d0886b04a6063a202c4ad0f8107763318661007e0bf428682fb07ae02643d84043807e198c33081dd03be21ac02187b08687199433381a10a9d01b6331866100d90c663a186928497077c1eb808e808b148c18c866b0496011400a86630cc21e6c211835d0651011618c80450cc2198c335879b007e199432b85090a0613ec36083090d62108c00e89310fd6176c2d6844112721ba41a1893f07da252c202859d146d0d0e24a837300150c66263866b0f2a1434281834308460e841d2856f0632011437a43198cc6198417e850309f60bc4174806106e6018c144814d025624343128319103d0d0e332866305f60bc446e83428e03029400546f58cc619843cd800b003a005436046eb8a46147a357c6630cc21e6c005468789662194343863a808b0c0c02286af0cd61aec12546b7887a036a125c50d0a060e841d2855504951ac62978d6c8cff198c330889d0cfe24e2357c04506060bec1788d0503751a1e3bf86838e861ada33fc0c3138919f62d8851e8cef0c741d244e58a5e147a09dc13b1036202c08187e0827704ec42580f71201131e17d82f10a6214a40e044538606147a113c5b1044e082a203c3030b5e3322046c08d04f209cc50043758206277218cc661027602364ee82751395011604680610089092e33386630631023604686670cc60bec17480a100ca17b41b9836f06ea073c125899d063314a42bf424b8a060bc417e812b007e198c330824b103e157c3f6424b85fa356c28682fb013200fc33186610496157c3d8806d919224ac0368978849700fc33088a310ea20b4458859101ee27520eccd150b4504ee07e80f510b9028617d82f10b0e06ea046c063008b1994331850d0a060bec178866b07460e84211834311ba1faa01fc045134a02343308667007e207433187990cca04ec05088e3068502863308667007e207417885030276028404687990a1a0bec057822b0e9a0e8c0dd87ea8277199433180ab015a0d0a046c319008b1984333803f103a198c4a28665128616f42df89e6807f198c3308667128a19944a1850d05fa0bec17b82f105d200fc05d808d013a35043d787c5008a0d1c4aa803310d219ac4d285bf11a227dc27240458cc21994333894305f60ba417882f7007e02ec0468d410f8a095422d850d05fa02743d780450cc6251415284b303b216f449784531aaa243c01a813a83b3143402285030746156c33086650cce250c17d82e905e20bdc01f80bb011a35043e2825508b6198c4a286571b0902363308667005a101c497808d0f8a198c4a284b3054a114c332894308b6092a09dc15503b1023622980450cc619843338945054a12cc0aa86651286195c286850305f60bc44b380a911a2048435986b70cfe1a0c375877f011a18ec0b1855b038204ea229c045007e02ec33386610a0613ec17e82e901e2052c43080f501ee241c49e849b092e186c46b87c512ce26244d24407808a00fc05d86630cc2199c4a282a5096619944a186570a0613ec17e82e90b7a114c26380f10296218407b893d0936125c30283eb0c6e1dec33f8406898f198433286671286114c33189450b7a011415284b302aa143428181210d6619fc396840906120e8418cc66b1349092e0aa825503b3039c2f28120808b1984333804503b2018c3cc80b1802a002a022c6670cc207640788045125e02c4332894305f60ba417882f7007e02ec6a087c504aa116c125893d091e124c3318945054a12cc0aa86570a1213ec09086b10cfa1d7c2fe85bb0b7e23442dc8443040226aa022c6610cca199c4a182fb05d20bc417b803f017635043e2825508b6198c4a286570b7a33b402240b18cc2199c0ec80630f32002c330866705f60ba417882f7007e02ec6a087c50a1a0bf404e87af03b2092c49e848f0162243c01a89548163199433185090a060c6421280b10e01092e01f80bb0cc2199c28484fb05fa0ba412584c7099613144948861126a053c1dd844688f706ec2bf424b88d6076403180f106c6198c3308667128a0a9425981550f32143428181210d5e1adc34386830e661dfc23d83eb0496002c00d801d074a19da35dc01d0015092e0ec80630cc619843338945054a12cc3cc86651286195c28485030ab6155431d83810b7616f41cc8425125d076601f80bb0cce198427d82fd05d2052c43081d9127a03dc4c041d98cc619843338945054a12cc0aa86570a1a140c35d81d90f8a259c09089d70d6e19ac341877f0c76092c47041d98d76198433382e909f600fc05d82fd0296218433189450cca250c28480c1017e24d40ec88e70dea24ba473c6650cc60bdc17484010b7a275c1a182270489101e39684068d77198433382e909f600fc05d82fd0296218417880f5120e239c49786bb0c0a0a3a473c6610cce0ba427d803f01760bf40a5886111ae1f140978967014e239c03083730cd626c2473c6610cce1e6400548d78cc2199c17484fb007e02ec17e814b10c2142406089350deb0fd422146bb8cc619843338945054a12cc0aa86651286195c2de86370efe1a0c35b88648cef0bc417d81bb0bdb199c331834709cb160c33b899c8583) (q (ReplayFast.packedGroup 6 0x55c077468782aa1a1a39bc65b1b09101622a84048de3055468c46d980c61b6223ec45508f90d0e32d83428bfb19742fe45fb8cba17ea090c1550241192e32c864a8c9b196432645f98cba17e231ac65b0c69024e0ac8092811f056404745a38cbe168a073c15701cd038e0ab80e281cb055c07246378cb618da31dc65b0c7518ce32d86328c73196c31c459f8cbe167a35ec7430d7919e637886788dcf1bc437346ad8de21ab2355c7370d551c6e3a9871a8e331de438c46a98e961aa239ec76b0eb113ce3a284f28e771cfc27947398e7a13ca37dc73b09e51be639c84f285c31bec17046698df20b82002c669000919e633c80048cdb19b4002409182b2024209fc153027d113e330844e879f05841e74219803e086217ec30105f91e161548d5684a70c0412947838036344a125c15904951dde32f8d8a82230574088477187c235523b1c3011a911d7e12f8d3c8e9f1664688409d82c2027204bc161012d026e0b0809a864f0c04193409982c202621bfc30506fd053e0ad814e8297056c0a545ab8cce16aa192c30106490cae180832a87f70c1c1fd43f9860e0fe2191c30106450cee181833a86730c0c19c43fd860e0ff21ffc30707fd0dee182837a87070c141c1437d860a0df21c0c3050701191633186448cab198432a46038cca180a0a4c15b029105360ad814c8ca7198432946518cc21942321c6630c85190633186408c7f198c31f432986020ca2365c7630d951d360fe86e303551bf617084f30f061bf2399c40107dd1bce37982e08dff0b8437f86fc8e6307f40d686e39a661b8a396c141010517de0a08d6a8797017c2fb43c5879613e41e244c580a6131238ac6950f511abe29085230d5e285a386c22f03f91c163098d1d0e2919ce33980048deb14dc52746ed822a1ba604f80d88db3123c1c146c18cc61984246861e8d7f1d2c3b846b98016029c06d46b18926187a357c62d14391a863338663007e181c49346778a1a140c33b469f8aba0d1a348c05b08f20da2219c4330d3e288a219c4330d211a7e5098431136d10ce216843313711a6e12080de8d2701746844691947610bc4e2468b8c261dbc1f946858282037a33fc5990cce198447a858f11ed19ae36c86130de21dd232bc8c10c12231a2fbc141011117b6306860b0059175e52083ab142d1736438858d10dd16864448609115d16662cc8591007d16764ea8279149d136648d89190abe2252263c3470cce198c489858d1126157c48a44c5825e009c039800519ce1a2a23ec15504a2039a23dc03503ae289a22bc5cd0bae147a227c4d90ca910d61f084b70a21108e32f85a0879f0f9c04c43458cc6098c2e9860286870a9431c4329803214943bb42fd8a560c9a129c52b065508d622f84db07b614420eec4f30d7204fa09ec13d08fa1a1435f412b80363562091c1590962048a08fc1550542048a083c0051a1a041a087c5af060e10641fe40ef84aa116c279869101c500b608780150a061434077811f074200b403086ae823f0bec178811f037e17b208fc663021e199c17d82f10b0606ec29681a31af9043e17d82f1021e17b40df86610cc6143417d82fd013a1ec40ac802d00ce00fc32b811e821f143417d80ef0cc6199c28182f107420e942aa85210b0e11ea077c6610cc6140c016801d0d5e017c17882fd0256207c28682fb0cca199c03080ef013a1ec401f815500ce195c087811f8ab6362c3aa87430d26092a087c50d0a060bec17881bf074617b2077c52506ba151a068c325065214ac1d1406d8cce19941a68a32808b1d3c188404383760e842c1402d92f2010c331866105fa142417b802d06ae01b4077804501a60344474889d134d0116331866110c600b4021850d05f60bf41ab809b0f6201ac49583351272133c3328947089e161c1a682f70a1201b407780df00d2232401f83d702b201143cd86570a060bc41208183045a21ac6be88d30a2a148408780a701461094005881f07fe0a741bc871d073e12c4492410f8b0e198433180450cca251c49885c113de05941e788bc80db1984331850d05f60bf4021802d06ae026c3d8834d0a1213ec17487c704a601b4019886b021e053c22188630cfe01a447481831191043e2c382f705f6010c01683570cc2198c3e3850d05fa026c3d8834d04a6011417885030a1210940ee822d03e619944a3845b04aa056427d82e90176090407188e901b21a6c34f814d0f0a1d8c07886ed0d6608d416a82b9023e2434087881e84a7198c3308665128e1f1c22d8255008600b41ab850d05f60bf404d87b102b20cb427d82e907d6094c05d843d1ac6038c49c80db0d3605343c28731086a131449f848f078d094e33086630a1a0bec17e8043005a0d5c04d87b109f60ba40a7886300d201ac464892b066a24e4060867f12b223a4019818310d50776330866311a601143328947126217044d2402d805a199433380430cc619842a7803f12220f4c4a38457065a0d1438687530d42011417e850909f60bdc17481dd029e218c0a981a112de03bc4b987c70bee039a0eec6650cce010c2a385250cc619843cd833b087a01b400a80e90e0a002a016c6630cc2244402180450cca1e6c33382fd0a1a142428182fb05ee00b404d87b1006a1f1c077833b0a8e10f42928425126226344d28403133101b64ad804512de198c33085090a06) (ReplayFast.packedGroup 6 0x28760cb818892df16cc02e8a1d12de08740d64a1d802233f4550421b93a60d6410d8564843b070c4f3421b84d2149c2d98b19133e2684105821b041a065c4f38a1d0439344e29381a306ae284c0be833903d6251a46ec52711b9274e1ac89d300ba34460cb89e71a1f0624686c1c3045e1cc24e9c27306b2149c2b288dd8ea2065c2c389e702fa062416682af03c2095c0e782ff1332274a3a8c5270ea10e8e2938a09032e05f446e817e8433149c1838625069a0864193840f07b20e8a4bec527070a0e340cb858702fa05fc4be88dc99fb088c1054a1d83c205f210ec21d1a51281e24889588327064c11d818893330c1c6b041098ce61aa408445658aca2d12494c2af03c20bfa3a3c999132e0bfa2b2ca1d0a720d6400d8cfd032e24a4293805d1afa05f40bf81af03521b3c3a388dd071a15944b7859b0022284c53448dd855e281c4f3818903c22372494c05d003e24a4684c53919fb149c50c8a1b032e279c0be817f0312078415788dd84ae2372679cd0b035133b620185ca91a3110406d421d8b6a08744684cd7800a335c4c44ce783d616aa668c0d908c61102664c7410bf9259e1ee833892530c0c00f891112ce0d3421387131252086250ec1c313ce0d62509c52703460d5c2a549e987de0cfc213833a93cf065c0c349c587b20f1a49fc93f0e2d1c36386818a8e6709cc39843598a6a0d643998539183227ac4f4855b00ba279c609838d138a28742898a13152e0d5c0d08339030e2d862a58a3383ce251a509c40113d227ac4978a131751287602e89e913d6279c4e28401125e2ea460985b3060e156c3758a1d152e0d5c0d083390676061c0c484db07ea0b3432a86290c3e0ab425f8644943b0e3402e8a138046004447449c593d227ac4978ba9182610344e283510e2e1b4c19c83b707be272c5b88a97004e068433c800d009524be21e8d6306760f6c49749e78a4a24441a684370672284c207841513ce0f742a58547033e180a509c40d07b20c8a4e5c011004619ba4c4c38d062524be19d895906aa12223d4c0230f3719bc4a686d310151c3e0fe870399d619ca206c5b307fa0fec21b848886b31ccc29c81b30b660174206835918ca0e3400987a919ca11ac1fe84010e060c4a1acc539082e286c50c805d0e1e1ea429285b306b22622387c00d001e1d8c1ae8ab2881b06cc2d9805d0e1e272c200892f10c210340d9805d071a0c4c4b7879b0e0d10365038a090832104c20689b913ce0d4419c833b07ba0edc21e854f17062eec0c68027140333440b549e78912144421d895893ab0b340e749cb8366017449787a9138b16cc1fd83fd086e11ac1b38369071a0e9c5038a0906720d44244470f836601742928911069a10dc19c83a70e1e0e1420b832285a3189c31082d1089d2706314861f055a19123f6c00f0fd926e612e8602936f0d4419c49ab846607f2399c7331689259e292834d12ce0ce24d2cccb035526360d586e303f50d661fe83fb08be0d64244498987fa0c8c235838519c926062d9835106aa12244ac83fd08761044288413d899604f24bec34d064d23a6474831292f312441fe497388260ff24b7c6d71aee3374187880b90160d92244c48109121442387c52506ca1c3c67887470ace1594315859b0a96151c0c6826702d2180c10784150bc5259e1d38d2f064d2596313864505c619524adc41507f525662d983fe92ab004452e494d91d20c3a4a5c19f047a0622399c5350e650f8e1f185aa928f0f742d5494586d2250e68f83f091c70bcc1224733961214d429c8733166121ae0cd81868e671ccc0d9805d11c624bc3d48365074e0ce419f886b164924be0098b2491c71ccc47148e780422d82375c5ad0dd51cce3998943036614e4598852500ba0d3419c83a706ca1c4c3d48cfd001a239a399c9430a721ccc59848658e4a0fba399c3850a4a06cc02e834d125e0c8c00788650e65250e213842d12222cc249fc67b035124e600c834f1a9d24d61a483388c4b0d3419c46238c4a14643114931803a0c92497c385065229a2495c1c9035124a62008cfd07dd2496007886292371a5c06749198d7a0b82488c34d0675243e2a5854704ce24362308602920f09a408948f78602149428f48f581d2005402648e999ae0012473c7331a9d238e1c68b2491c31b5c0d448dd859a0bfa46bc0210ce9234e33a86e503f1234613e820a850b0964122427f84fe0a1417f48c9801e05aa45ec22f031522761b48893884e21c61d3833c90df11d419c833b074e109c1b48d1f0e7d21ae18787038e061c1c665879b8d921e6a1e5c05f02820f2c434c083039602723a1c66f000a332c67881ab02de09a43a148658e461c7c6658cf10f35218e011867490c3062c0c487ed838606343f6481f8fd605bc11786c30316332c0e181a8903b017423a873f04e61c8c67c8ccb045e06b440dc1c30315202e19f83a706711fb633881a88fd707e43f0ccf302dd1f1e120818a8f8b16d4120820c8f6309046ba474580ba1d123d7c2730e991ea6387871719e219ec3cdc16b0f3306a43bcc18d0386061a272c3010b5a13923b5c27303f606ac10781af03011d6620183ee8ea716d4143820a8e970fbc68083128e8b11d4139836903fa1b9c38b4743841e082a39fc47507e51c762ef873a827b054c09e447b82aa1c720abc3d508f5034618080d081df)))) (q (q (ReplayFast.packedGroup 6 0x199c33085090a06294c2128403115616244524111822211ac0ba807d0a2a144c33186610a0613ec24c86211a7209a429a89d900b2148c52885250a4e282c4f98403036626941f84111822234ba0bbc061011105d602187bc8223145428986630cc21ac2046c6470d1501f628980430cc213ec17882e90d8201f408889a1011a26ec524867f02960a3c4e8827902ea0eec52287a70c8e04bc4254175808602340ea89a0811b144c28a80430a1a140c046848f0b3a1b62046c9a10642162428986c10642023417482f1051e010c33082fb005a157c0df8890811b144c36082e905e20a3c0bb89a1022201f428a80430cc6198417d808d04160dd41dd81cf0f4e061c0e48175037a170443a88730c12271c09789dc86eb268437a8656864305dc4d081110a261b0417882e90cfe0a3c1ba837906d60c8428b86770deb09e429b89cc8cef19fc088837506f2145c32bc5130d821bd228bc5130d820ba4178828f007e268408883a700fa145c17d83bb039e1e9c0e4800b0cae003469443218086199c33182fb05e2241447785630642222a1bac6770a261b0417482f10cfe0a3c01f89a10222199c17d83bb039e1e9c0e4865711820dd446246778a2a0ffc03e850909f6111a0bbc1770a261b04021866305f60bc433b867f13ba148c29389d7037a272431681b3105519de03e85150a26010c27d82e9029e052c24786d9133219dc1fe417780fa144c36085150086198427d82fb05e20ba4078814b051e20bc01f802d1096157c046882d02ee082a417c5130d820ba417880f1051e01f427d814b1342199c331882f0b12217c42286090a6e28920bbc177037920be28986c105d20bc4078828f00fa13ec0a589a102220bec1dd81cf0f4e072441782791a5d1ef629a8a448cff144c33f86d88f4f010c4d689b51366191c016862d0a4626c236cc063091e0e0233fc50d0a06010c28a811106d616761fe831b0749030e420883701861ee2299c60710950fd602182fb05e20c8629381bc8223144c360851705e20ba436c828f00fa13ec17485130a2e1b640a586c10086143417d82f1022214cc0e08985003a002c03081cf01320c842e6859c8223044428986c10a2e1b641fa859c8b83010c4fa827913a206cc4e443f585d2144c021850d0a060bec17883a5037e0dfc03081cf0b9a0f4e293898482230ba428980430a1a140c17d81110cfe0f4c0e74111949a149c0218a4113d606cc02186650cc20bec17881bd1122179c446407d8a261b0428b82fb05e20ba403e86d9051e04441fa808d0b82073c4d0867f8cfe22fa2e0c5130086143428183d287eb01f46c243d380c20e941bf4321904a173443687a700d226ba088c5130d82145c03e86d9008614cc29789851b0a0bc417d8043037a0ba414786670cca198c33082f7011a08b444188911116223444788770b1a345203ec5170a1a01f421e8111001601846ae411180fa144c0888043000e0c841fa867707010c8617882e90a261b0414585150086199c332866305f60bdc1fe848f06d602342918527045a06f4190888510ee222c4468881111e17042ae8a428643010c4c241d58a6e285a053c5610abe23c203ec5170a2a0ffc1fd837900160c8428b851507fe0de4332800b06d6123c1fd85130d82010c333850d0a1213ec17d82f105d233fc35c801b002a029c0a6807d0382027406e83bb06c209041478985011a21dc44387bd111622343d3887f10da093c22681d507a600d451341118a2e145468e8d73022202a46c387009a3b144c360851505e20ba41058209051e035c0318d1c9b0f0de41fe4d738a261b04021850d0a060bc417482411ae60a3c2478063074a0e026c2c5130d82145c17882e90db20a3c1208d728223145c28a82f1003a105c00583fd022202d2437c05b10dd27d602182fb05ee0bc41748a49036627d24c2c99d036626126c0c0171ab535fe3238a4a9afb109c1f94d7b80260c4a6b6c6630cc2187c310846b04d2337a6adc19502f9356629c853514351bd637a8a2499c328c429a8a2a86cb01741b2493f802633821b2c93f06c9342e68581ac8d8316cc3604d29938e277426289b49a3b0c14247811507fa02b4005466b8cd606b2527c2450311264e6978a4e8087148402185551a3a114c4c940439a52161c0214d578a5a147a32bc6670cc6195a6aac0390139352612084429a83360c37d4d3d88e60fca2cac05d06c9162e2ca858b007d26964d287229a5301b44c948c38a6a294245fc8bf0cce198469488c29a7314d451d4d339476191c51f4d2f8a6a295a694c58d1181347628a86630cce1464050857e9327268429b8992942314dc50845cd8cce19842e64d19832a061a021c6670cc6143428182fb05e2010a2e6c8a30b9a21d2451c5990cce198444f858f114534562df8a4a9a27077c1eb85a38eaa168a684c4b5093501f64b7807f00fa0dfa67ec51306aa0cec230854693a7067c0c4497d83ce16aa4bcc1cf03c606224b7c2d3029923762d9897890d321a404447a9838622f23a8c2cd048905160a281cd0111159629a801e843718dc6c18d5284330e341898367080211ac1fe401f86b2086400f8017001a159429c821b16610e8e117818884370174592838d133e2684534892f0f522ba210cc21b13a615941ac8d090ab60d8c10c8d1312fa0e8c3a8896f054e237407882231a72) (q (ReplayFast.packedGroup 6 0x13ec17d82e9068e0b041b885c11266073c22383bb0b261a82160c58b132606d42f6846b06e2264c05083050cce198c17d82f105d2170448281cf05820a2c0308d610282090437643478b16264c0da85ed08d60284333866305f60bc4174842706e2170448281cf05820a2c1a382410d090d1e21383ff068e0cf421943718b1200b21a3c4271326028417d82e90b82073c1dd83ff086506d64c983d300fa0284182851f068e191c02182fb05e2161c0de8567036a0dc4316879514a10dc633184c711410d1e05080430cc20bec178803f005a0d1c2af83711162140e2c381bc87a7264c1bb862d005a191c17882e905160f4c13a89fe87a718b401686670cc61624482437780fa199433188c30bb61774200820f063f01f433386650a6e14d451185490a8e01b42c3818d067e282c4f9856702cd06d6050836d06ee0c7a050c3170086199c332866305f60bc42e680a107a606d44a043d38cca173433380a1062e157417d82f10086158c0df88b2836b15840df88b8834f28dc2188a4c814306d4286850300860f4c33285cd062e199c48e80a1034d1a5633386650cc624242af89028cff100c3a545cd8b9a179c4d34677901e213c07a88ec8caf124408a40a7814e23ba2ebc7cb105203f441245cd836a14342818043062e0d1c1e9c06d073d0e260e1870c86eb191c522434786ea0d1a18fc6670cc60c7c44a88af0aba22b218fc1af0cce198c49d831e86370da41d38d7d0679075613c81ac836b143427d83c1036907460078860836b0bc417d80430b0e06f403e86950cce19942a48ce100ba06d42eb81d106360eac0d9895f0fda17320e8c1b5008633842eb807d0cce199434a858700ba15240c68a1b12d627ac01281b3001e28020dac07d0cce199434a858719c20bc417d8043037a15240c68663036a25ac52089eb0366003c44f88a102d615741e941b599c2010c0ea807d0e2a0c242c386950cca199c2a4818d036a1b0c29b895f13c606cc46441b580ba0bc417d8043037a198c3308ccb0da616541b4838908d606d413485ed0c4627d445181a8836b06b40d581d10e9e06cc0da45678086159a2f4c05f0e5917063338663007e231c30388c48b3b23fc07a88188b3309d4398458d83661d0a28bc43d07fd136623c82790d250c7e333866309b1044612080d880fb01f46708111031a01f4021850d0a0614942918527073e0c5c18f82f105f6010c0de86650cc6292c4f58a09071a06cc44d851711310c7e18b831f0b190f4e2ca8cdd0d8d0c7e1c6852705e20bec02181bd0a1a01f42818525073e0c7c02183d28b1b149c17882fb008606f418b850d00fa140c292839f05ee0ba44ef81b30b820c7a28bc0130b7e16f43b2431f868e199c2c48896862f010c4ce41a78cca198c491855f11310446088831f005a16243318667063e0c5c49381a70b3a199c3318517123e149433186650cce2504016807d116e153c2f4833512650c7e18b81a70b3a044403e80430cce199428685030a4a0e7c2c685230a9e166401f85c1123a244c19a89170bd22944316831f14ad170603e8535116d1666286807d0a06010c1cf855d0b120d1a2c6c11100fa14d4518436580b60da218fc5130a2a162c6b643178a4a0c5a187c013061d0c5e286807d0a06010c1cf859d02220d9418f831686cb164c016431f8b1a1a7a18bc593007d069e2ce852700fa044428a85130cc619841b2861f0c4211ac13483170b320c6c0d981a70dae33745088ce50b260dd218dc9e50756278a18bc52705e20bec02181bd00fa143427d83c10b3a199c3318503063622844938561062e245218dc52705e20bec02181bd00fa143427d83c10b3a0444281831f0a4e0bc417d8043037a01f428684fb0782167408886670a06227c2ae831a86cb01f408883651421131e3338663098d0d9629382f105f6010c0de859d0222199c3318365075635bc4f181b30d5e131e016858d11690d9629382f105f6010c0de807d0a1a13ec1e0859d0222140c1b288a30e9e0c7e2b1831b898e0c5e1cf831f062e0c6c3b143658a4e0bc417d8043037a01f428684fb0782167433386630b8227d4450889f0aba0d922e0c07d0a1a13ec1e0859d0a4e044417882fb008606f429b89e30cc614dc35781b31141167602187bd02210fd62018310864333ac0fc41118a4a199c332850d00fa140c021839f14562904504838d068e149c33182fb05e229342f38923123a157c0de889880fb0fd42ce85c10642044403e86650a12140c2928523141210945258403114d167619081110b3a170403e86630a12140c29285230a4e28242128a4b13d6100c00983ef11521c7c2df8cf102dd170602181110b8229022cec043022229042ce85c18366149c4f5459d822229342f581110cc2199452685ef1175159e52281b313e50446088832180fa05d617d82f705e20ba43a3411182220c840ba85230a4e159c31681b313dd159e28185230a1201f429284250222199c331802d0c8e162467a892c8a2f010c28685030a4a0e92190c11102ea01f4302832106ea34cc32386670cc61424281852314a218b42928a0b084a100c2c4892c86eb00fc2ae802c864314d451d83210a462942190c62d0ace1d246bb85250a4e282c4f9801308060c4a088c04305f60bc42c38525037a198433185150a26044430f807d0b0e27d42918a0f147e) (ReplayFast.packedGroup 6 0x1bf43b4862f0bf9221628782f90b5521fe31585a110f6188c43f48838baa204243fc423148e05740b087a102b621fc40a855d0abe19dc3f4870b12ea00d4019880d0a8a1f92385c50f0a0a1c2c0b082ef05f2057c02781a3038121fe0ae81610f42057c2a0853f0fca013c019897490f713f41738654884713f417386050ca6108a403c16102b61e8c0ef88448f77056c0ae884701ee201a160c15b02ba0b023dac15b02ba057c3da80f70f711d5e40b80f510b1193e07a84b310b516860ad815d02be1eec07a87b68847141417786050c8605840ad815d0a1e04ec43b88750f5621ec21181d703be168467388fa88470574401850505de181432188ff09660a940ad884309a60b0c0af87c302c21eac32c815108461bfc3c3864f0eae23ec2f388fd0a7e23ac1ea84590df91d5e0a886ff0eae058435887aa8847056c42184d302be1f0c0b087ab0cb20544128825510ce23f42a088fb07ae151421188eb0eaa11641c8487b82b6057409d850505de1814321887710ea143c17c85ab0b1223ea43cc0bf0492246409f487782b605743068609062d21d60ad815d0c0e0b06160884890e7199c03e486d86720cf419f84270cc1217e13d820a81af035c26f814a883f014c33c441b8836107c03e484b87320e02396c1b30e5a06aa420c0590cf120be19d83db067920b6681816e856b0ad40f081ba8ebb1bb423b875c90570e041ec83829053017466b48258aa616b431e86269013006419247ed80420ebc67447e1800e35921b8c3d90b6609fc2d9895906e20ff23b7c3f10ede184237ac6f50e291f2e1a685250a951bd637a87bd8a6e267a37ac6f500a21d3c4c747a7886202323cac22d016d1d96287850511ee147c29083a48e9f05840ad87498776020a396c0010fc207ea35bc15b02be1ada38fc05d00b2273a38ac05d13290b5e6af86f685270b5416b829300811c3615286368deb01544bb419d833a16f4027458b87be162a12fc25f04ae0622376c47707e51b0e1ab833889f700a41d684fb0cdd1b06026804708be0f9c03e46b183be0f5c211444984aa116c0728a050121111622484f708891abe1c3838b0e711a8612a85f88d3f11dc1f8469583160624104820d058e078c12f822100d9199e232845d0675199624e849b09ae198e21d833c837313d428083c6836f06e40db806c8cc30fbc68083108c7f01841dd837e8bdb090c0c545e5885e0fba2e6c195002e149c4f3817f1b0217060c482cd04ae00b22dec25b0311165631f864509ea12e432a86288b17079403d80988b0f188c31485ad0c89059e19c833d09aa059a2b3cd410c6d158e25e807c8ac3099406c450388e6140a288c48d12b114360d0818682cf117c0b34509875e0da2281c3691a3e0fca27dc6d31ae113be1cb834b00f9131e16780d709be053a1e2c2cf09c60f141e3814f07b6035c19d44c383d20aa4036448982c2057c00b84888223056c0af8110891306540234447803605740af8d2c886b015433c44338516044a206c01d01690f4e0b0815f002a011a1bbc4c30c810dd626f814886e311741a3c4db00f90c7e246838085ff16d410542fb871a1652022c01300890bde2da820885d70abc15482eb05c6082c122421b89ce13b42778609057e086a090c4b31b06345c31c827902410bc629e851e85d31bac32242938bca038a148c48d0b660ff213fc4b7097a0ff211ac413017202d41308d22840b009c344869700e6224c067402d805a24a20e8c02d130106f6016892e836b00b420641a7805a12220bac02d04fd059e0168434814300b411a407d805a1442036c02d05fd010e14882e3052500b6021802d0a6a01b4520402d805a069c0da85ad0086199433182fb05ee0bc45268a5113fe161c0de822d0ace27cc10a831f10f216f443d406d80fa199c332802d034e151c19f8549031a02840da85ad0a6a35644fd8a4b00da161c50489eb080606cc0b340a1814200b42ab86c102e9059e10a8166836b069c050802d0aae198c33082f105d2187c31084930511069e050802d0aae0c1403e8d26807f06cc0e8402d836a264c021866105f60bc417481a7007e00b410285b105160dc4520834713f50dc617882e9036a08142d8828b034e00b401f89930086198417d8535148a27fc1a3c55f04ea161c0de8890840b264c0d3802d040a230c4c981a7005a0814021862d0f79081602183771481069e1b88a4d0bce069c1b88043148206d433282fb05e20ba41028a4b0b620a2c34a8503111908160d38371149a010c520834707d6264c0da86650cc616ec31685b9121208141ba41a793260dc452686650cc6182413a89fb0bce069c1bac5f111c9069e1a383eb0cca198c1ba8937034e09044df43758a1213ec6a443719326191c4d34347836a264c02183d3068e16bc219837106ea2902219cd7f14a10dc61e981b5068e264c2db837104ea18b4219437186e227ea219c58705e20ba40da83470b6e0a2c1e989930086198c17d81bd111e06cc2b3864713d50d1e1a383d382ea00b40da89930086199433082f705e20ba42d785b705160f4c4fc8a4304ea161c485822d0b7e233a1e9c1b50b5e00b44c9862d1af10dde3168a4a86e3191c4ff43479a6628da18bc59d10b50b0607b8808836b0c5c4d080a1060a01f428f8993036a18b41bb41b58b16264c01681b508d6028433386630a12))) (q (ReplayFast.packedGroup 6 0x5743d9850b02a21bf412482550fa226e43ee421b8382057407c80fb020605840ad80fd0f3a22143ed83d703be197c0af87b3084605442dd82bb0fbe129414d86370efe0e4422a845b0fae1f742ea887b0f9e04ec126821a857716ec0e0815d01f203ec081816102b603f43ce88850fb60f5c32f815f0f66054415d85d30bb21f743eb825508b612846648738857707040ae80f901f6040c0b0815b01fa1e7444287db03be197c0af87b30846054417c82e70f9e0a54126887b02760afc17086ff06321e1c326858f0f9a073c033824a838303e40ae815b05d1064632a813a81f705840ad850f05f20aec3d180fb07ae16ac42240fb8a1e0be42d580f90f6a03ec3dd845b02a2056c0ae82bb0fa6129c0e0887b027613241c8875502c21e8c42285890d61063e35280e681f707040ad82bb01f205740c8818f01f60ba6264853c8383056c0ae86590a79063e0ad82bb01f21ed422c883b0a7e201c0ad819102c21e8c2a2882100660944049868f0d96063a0c8c15b02c21e8c0b1c3d707aa211429f883a81f703e40ad815d05761f4c25381610f461ed40a883910df613cc3bf86cd1a2e1b6c35280fb108a150429f8821107609443b040fb81f2056c0ae82bb0fa603ec25381610f461ed421182ef0a1e14142cd81df05d216ec32282c1068615742af883d0bae058c41f8191106609343b089fd10750646177850f0a0a0be40e083a50a4e05c418a854a82c7056c0b087a305de0be42e188330382058c0b88821006609440c842e982b605843d1815d0fa60bbc282870d109219142e885d3107e20cc126829d0ec2102215dc0f902ba0bbc282815f0576191417488170f750ba60ae80f901ee2214265815b10f604ec32c850505de0aec32285bb0c86161c2ab87b504aa116c28985f502c205743cf880507ae054428785050a8e17f43b38391094612843ff8cd510010aee0b0815d01f203dc3cf8885100a0f5c0ef815b10f604ec32c82bb09961ed421181510582188c2528a470abe15743f387ff05d21eec12a845b0dfa0e4431887670bf90ba60b0815d0f3e1c2c4ba803500661ff42a287e2857705740ad878c81f303e428782f9057616ac47d42bb82be03e43e182bb11fa116c12a82e902ba200c0b087ab02b6210c0a882ef05f2077c1eb8819073e0a7415088cd1112289c01987fb10cd0e7e0ef82e106321a8c125812f01c504e60ef845b04aa0a941cf813902660b8435180e2873f0a9425983d703be116c12a86fd026203ba15dc2e901f2057c3e1815d02c21eac0ad88430846142c17a82bb073e09441268867119a150443d88fb02760f5c269860302be1f0c0ae880302b6210c0a885bb0baa174c47c859d095a11542b342e981f21e5c0ad88430846057417785050cb2196c4a8813b0b3a185c174439f81f2206415d839f02be1f0c0ae880302c21eac0ad884308460544177850505f20b846a986f70d4619246c186cb11d61cbc433803308fa23e431786450b3a14fc2598343032223ec0b1855f03822222397c0f910320aec1cf872e9033056c421815d0f1b0b0c29e42bb82ba03e4401815b10860bbc282829d054a233415d859c8e5f057c3e181610f56054417086490a8a23aa324c6a308b21d82317c5bb0ba216742598636873f05843d581db03be219c2a088fa81f3108c0b0815b02a2168431780f505321e9407c84ed09ce115422c845b10a6213442c839f061a16fc37f81db03be208c2a188568b7f056c128854510450c3628582f502b61e0430185bb0ba20c321cfc15b02ba0afc29e40f982b618bc07a815d01f2208c1cf853d90f604ea16bc25105ad0e7e2d0825102c2056c07a87a50532054432c82bf05ad03e60ad862f01ea1684211853d01f2092412a824d1072216441a85410572215a15dc5d30c890ae60ad815d01ea21ec09d81610f4a0f5c14c850b02a20d144dc864f10b6188c2dd8a550c6e1df43bf85df0722192435840f98c5e03d40ad80f905760ae44188183107103e631780f502c2056c3d2850f05f203e40ef839e81f318bc07a853d02c2056c3d282990b42054437b8d5f0ec2213407c854510b10c3631b885a81f318bc07a815b061a20d42d081610f4a054429e82990dee357c1708761109a150c42b86830dfe1cbc3c080f905de14142df86450b76176442984ad08110c360a8862f01ea14f414c86f71abe168418680e68813039c0918409005e00c44a645bf8c5e0a6407a842302b6057417782f90c9e216c1a186370b7e157c41a87fb0bad1d8601a80e68a7b056c32f865d10ae150442c430d82b618bc07a850f05f20c3432f839f8b56215a186c62f02b603d42d081610f4a00bc07c80310cf21c1c01a884d041e1e3414c84230a1605440ae850f0a0a0b8434181230cee1d84429830d062a28341cf853d0aae147c37585b308491d860ae815f080202da317c15d05de14140af862f103219143b088178ba6174405b42d78066076c16b80e68ec3057431788190b42205c12a845b0ec1192e2f3864a8ec3057440b865d0a0a0bbc32285bb02b61f6415e81610f42054428782f90a4617f42d58769102a077c37f8297052a1fa43b087f48c5f056c0ae87d9057a168414d887f102e095422d862f0c5621ec311462f82ba056c21184fd05ce291c329813b02b605743ec84d30cb605843d08151110a20540ef83d70dfe) (q (ReplayFast.packedGroup 6 0x21ec09d84d307221154441860281c7057401b880302b61f6415e815f0f6e05843d081c101f2156c0a884f109d20f441eb86770ace15d42b883170546038c31c87810dfe094412a87e501e715042ae40e3838213f40ad815d05ce1814047c6090083194c09d403783820104047894904e200da047c4fd05ce19540b0815b0382010407a87a503be159c07c815d03ae175c2ba884f0ae6193c18b82990ab6086c1a1877f0d06048a01bc15b0382010407a82990b4205440ae82ef0a0a00dc273845508b61164429855d109a21ec2df813b0dfe0c3430288770ba2190201bc15b0382010407a85a102ba023c1248255049a20e42ae883510f604ec049862310ee00dc15c85668127142c1a2408f82c2056c0e0804101ea1e9414c85a101f2156c0a8815d0cd2354c17085df0c92024c16b808f01c61bf432784b10cee15c40ec856681c7070402080f502b6208c42680f90ab6038c2cf85430acd038e033815b0382010407a84fd02ba143c17383b110a20f2419a8855099a0642047c15100820a646a9809302c2056c0e080f5011e1e92049c16102b6070402080f50f4a0a6407c855b02ba0f441eb86770ace15c409083168083070407c816102b605440ae815f10861f0c3d580930082038c079855d0cba116c0998825057604ec161839f023e23ea047c6690d02023a099c15f0f8603cc2ae845b0cba038c04981610f56056c4218797038203e40a8815d05de141409988fb0272077c1eb839f11fe0b0c09a81310c8204ec22485530c2a00cc01a886705e223aa099c15b1086070427e815d05ce04cc16181908267057c3e180f30aba116c0718041012605843d580f902a2047e32e855b0e6e17f447f87690ae61bfc0eb888881e7038c020809302c21eac0af87c3038203e42ad8151103203cc4a781d911f6150429f8867009e00cc4b640f3838220640718041012605843d5815f0f86056c42180f90ab605440ae8825057604ec32c80f311f6077c1cf86ff09ce11543c088f90c76174447f40f382b605740e080f9104a0aec2c4813a81c70104049815f0f8603e42ad82df04aa09342ae88cd01c6174c343831681c7057c3e182550aba092429e850b137101060af87c30a1616ec020824904aa14f44dc855c80d716cc28f404182c21eac020888903ae024c0e0815100d613b4273811f0d062064170406b81f20bbc28285bb00d623fc320855302c21eac020888903ae057c3e187970382142c0ad815d02ae23ac07184e9096212b4513867711f200cc18a8867084a16cc17840e382c21eac0af87c3008222240ab88eb03ae024c0ad88430382054408f87c10d661a0c0198d5f10ce038c2a281310aba1974170406b82c21eac020888903ae057c3e1815b10860704259806b0aba116c12a86f102620a4a035c1610f56010444481d702e223ec32d809302be1f0c0e081511032150429f886711d6094432482e08083024c0b087ab02be1f0c0ad8843038203e40b483170cb612cc03582dd03b6077c43388fb0a8215d42ae88ed08b60f44020847b0d6604cc6af80e280d705a418b84b302c21eac0ad884301f2156c27e850f02e223ec2ba88ed07a2092c340871b011e0e3c033806b01e5092e0b087ab01f205a418b817111f615d447680930d6a048a0b8c4b30cb605843d5815f0f86056c42181c101f2156c0a8815d02720f5c2ae87770eaa177c18c858f10ce151443d88eb02761164269873a82d3024c07c85730af623ec47684b102d21ad4020416982c21eac1eb81df01f2156c27e850f0d021c6c2ef824b071e167c03383af01e70d8c1e388f2812707040ad884301e605843d5815f0f861e5c07c82ef0a0a0b6c150829d054a222446688ff0ae615b447d8093006600d40b4886711d616ec3af86410b6a0bc2049c1610f560f5c07c855b01260c642d14169911203e42b688cd02c21eac0af87c30f2e00cc01a8031005e219c475867502e21b1c0b482f10b9e27b22fac63b07a235020ecc1df07ae07622ecc15d02c21e8440181c101f2075c0ef87e90ae6159a2eac57110e9170e1eb871d0eed16761e886fb0e320e3a2c3c1c10b3a03e441285bb0ab6056c0ae815f057604ec40b815d02c21e7c3da815f058221d425286330efa177c3bb88050a8214fc2c387e28b3b03e441285bb0382156c0b0815b02ba057c07e81030f3a1ecc15d813b0c1a166c3ef829b0c6a1df42ef87770fb6150429f85870f91166e0af815d102d085e0ad815d038203e441282bb02761f6415e85a10b760544136887704ee174c3fa824d1aa6352c10b456782b6057440a80f510ad00de0ad815d038213f41738653027616840b0815f0a8214fc027859b0ace00cc01b87ac8b37056c0ae87e501ea208a2c7c033012516260b087ab02be1f0c2a0853f10ce161e02780330acf25d44b8864712d115760e0855d11f90c5e0e0815b02ba0c5a2afc0f50fe915760ad815d0ead14f60e0815b02ba235441b80f70fed14ce0ad815f01b511f60138ce888470c1c28f4409860a355a07dc06102c2056c07d42bb89fa0b9c329421b8436182c304885c843714cc42140f981f207060ad815d022e25fa07dc1c3010103e60e0815d01f203ec081816102b603f43ce88850fb60f5c0ef865f02be1ecc28582f505de141410d86450fbe129414d887b02760afc15d845b0c061f7215dc15b02be) (ReplayFast.packedGroup 6 0x197401b81c101f205840ad815102ba1ed422d82550082209401780f7094e1e8c15d813b0992038c01b815b02ba070407c8041104a00bc07b82bb027613240b087a3094e16ec04787b508b619740a8803107a20e443b380c2806300dc0e0802f01ee056c0ae80f90082209415d813b0992129c04787b504aa116c32e855b107a00c4079815b02c21e8c0a8884507ae02fa018c15b107605843d1845b0cba00cc0498820805f03e40208825038200dc3da816102b605743cf87d3020201a401a8031005e1ff404884a3094211bc3ff894d02662002048c0370382056c0ae87d302c21e7c3da80f90082209415d813b0586132c2dd808f04aa116c32e8151012203943b3876907221bfc1e883d70ffe20142ba85710545039622d80c38bce1a82048c15d02c21e7c0e080370f6a01a401a87fd00661f8c0ef8543100901a60ad815d038203e40208825057604ec01b87d3099605843cf85bb011e1ed412a845b0cba156c0a880690122201406182db03ae1f9c2ba85730ffe17d416040c382ba05443da81610f3e056c3e984cb0122201416180f507a203bc2ea87fe8123077c1eb80f480d3070407c8041104a00dc237846d021e28f2020c16102ba00dc0e080c301ee1e7c08087b501f20bbc28280e5094a128c250846d05821ffc40086410ad6010401980e70fc5010607c81c1006e030c07b815d02c21e7c02088050ab60244033806901821fba073c15d0ffe1e240b0879f006a00c401787fd129a0bc418a85b3140502460b0815d0f3e0f5c0ef80910632344a072c16102ba00dc0e080c301ee1e7c02088050996023c3da845b0cba03e42ad81510b8501060ae80370382030c07b84cb011e1ed422d865d01f2054409080410fc6047c27986a502c205743cf87b504aa116c073803501c9047e01b81c1018603dc0ae80410fc605843cf83d501cb150c3fe404181f2070401b80f7024205840ae879f0996023c3da825508b6197427e815b02a20b9c08f83d10ffe15c416080e50c0a181c02040e581ee05740b0879f02a21ed42658121023e0f443ff8571058215d4151803303b6156c077863902621dec6af80e48243057425284a3058215c43ff411f8066076c07ac0f509e6154404840ef82c205743cf855b02a213a41e887ff0aea15c415182c10dfe1e0431c40c3811e070401b87b504aa116c07c816102b605743d187d3094e03bc410803310f6030c1e883d7107a2114079c5750bae0a843e040ef806e056c0ae87d3094e05843d1808f03821ed412a845b0cba03e42ad815110f604ec26480e3012620ea061c1c1006e056c0ae813b01e613243e984a7011e1ed422d865d01f2156c28584fd05ea0544177850505ce057c1c8877f06860b0432085530c5216d42d980ef0176091422180c281e70bbc28286050c8221d2049c15b02c21e8c0a885430125038e01a83d5017f063c27940938b862112047c037038203e42ad816102b605440ae815f011e03dc25380fd0f461ee442380930a8a150441d8163108a116432f87770eaa0ba41c84093806e070404780f702b603f4423815f0f7205843d180f902ba20840198093104a0aec2cd813b10ea0f4c4ba4093838200dc04780fd02b603dc423850b05ea180a047c0370382023c0ad815d0f76040c3ee408f806e142c17a85870c0500de0e0816102ba00dc40187a10126076c0ef87e50ace03cc01b80930382057440181610f42077c2b380e303b61f940e987f105ba056c3ec815f0f6e116c04780e5017e060c3fc408f806e024c2ec831702ba05843d081d70fd203e40e0880303be159c2ba880f095e0b6c2ad869d1b06023c31c40f5825e04dc39a80e481c705740b087a103b61f940af87b7006a150c406409382b6057401b811f0125030617c82e7039d024e07a815d006e200c0e0815b0fb20af40af87b702a20bbc28280930c0a09b432085bb057604ec32c82170aba116c12a8cc90ded024e0ae803710060704135815f02ba00dc3db80f502c21e8404980330fca00d440685450aba095432e880302b61f6415e878b01f2054417086f70d7a1d04060855301c6185417840e381f2154c0ae80371006056c3ec82bd02be1edc0e082f502a20b9c09d862909a616d409f8879017609143fc40c182be057401b87b70fca20342a2855d04aa116c17785050c8216ec2fe409381ea038c0ae80371006056c3ec82bd02c21e8407c850b05ea05440488319018215743018093068a20943fa8951052a0b82060c15d02c200dc3d080e301220c6407a880302b61f6415e815f0f6e03e428584fd05ea0544173865d04aa112417080bb017e030414b82950ff2204c3f487f5048a110c2b685770402108a049c15f02ba00dc3db824d01261fd207ac0e302ba00dc40181c102b61f6407f81610f420c5c07a84af095619dc408808f10f6188c09081350246024209ac15f02ba1edc0b087a1006a00c4017880d129a04ce18a8a0c8247023c0ae803710060c5c14d865b02b61f6415e815f0f6e03e42ad850b05ea054434683191b060b8431a82550b76180c2ae412182b6057401b811f8fb205843d082f905ce019c03481cf0fe103d618b80f5011f181427e82e702b605740e08317006e023c40140f582ba00dc401829b0cb6038c0ad87d9057a057c3db81c101f2156c28582f502a218e43bf87810dfe0954126855d0fea))))) (q (q (q (ReplayFast.packedGroup 6 0x1a060fe822f0c8919fe0e181d48cef14d46494669988a198e29a8c468cbf2f1c29a8bc48cab2eac29a8ba88947128c5f246539632193e29a8b1a8c9b14d4605464b8c96154c2aa8c508c9731642ab8c4a8b9f100c2e7458b830e162c025409b83da026a324c4dd0ca117d62aa85f48c8b206c0ea46138c8e19aa190c3210c25190e013864180ae19d231fc05d124918ee6148535184d18de30486e48c6718cc6174103886208cc3398d690d3233ac0678103135518d629a8c388c6714d4616463184ea009c317c1c900aa342a2f3c02700ae179a316c275004e0154314c70313550e2602c83888c4716b469d42178026100c10b84a48abf18f42af88248c4318f42f1461d87720cf2102c12f0409186613a89aa8c2f32a429a8ca68c2b125c017460d848a2872305cbcd0a6a2f3a304c01110c5181e097810c868701641a143898dca1b5c1c445fd84ee11dc02c80c98046272c3398d690d4e33ac06445cf8b9e21b22fcc403094917d61d983b900fa0e6c24283808bcf11cc2f2c6791ad21c5c44e42df88060b7a2efc05d04ea1c3a2ecc47304ea337a2ebc05d06d104e6173850505de0a3409c45d588e6174e02b87ec8b9f11cc1d389448b9b28a42fc41d580b207522e1cc4d0b8314d462745bf8a6a314a2ddc3bb0679168e0298027025e166e2cd86728b4306cc02c87ae8b3f17bc30942e180ba0b82255c053004e04bc25586728b3b25f42a4459b8d32033a2cac53516e5163e66581af0689048e36b8122818303044f345898a0213e41f0849906f9161e2188d68857f10c415f89aa8aef14d465845738a6a308a091c6e5024515c623c83668adb0d442d5456b8aae349a2b3c9e7032e05fc2e0817c8ac314d45f640c5821a03140fe455f8c3e0b2e165865480d7155c035455d875e13ba2a8c535154114f65bf853516f9147e29a8bb289f709cc23a881d084e0cf41d387450f521a4a279c15f0a0a0bbc0ae82f50a1610943ca438984e60e22170c2e1074506a60d981a885f70bec66c8988842f1b24373821689e314d465244ef83921312170c38d05c113b60e481ac89d30efc1db807c857b11d415e44e788ea016c33c82bd8e521c5c39f84270579134e33c84a48963124c1c0424b82ae148c12544a78806129a070c20f023a0fb405b80e101990f461e8818a824312c4090439f83660e7a266c02314d9132e0d984c9804e072467944af8496055a064c10d019207f2255c6a9021904c60988312826702fc09944a7886a1296394870705bd128e29a8be6826304c41f844a1804e107a24fc1b30689127609480b688df009c21a41338c7e0eec099446d80b611d466d420b80b6082a22dc42f0cfd0cc639f833106d111661b881fc889f06cc13983450dc633ba224c27503590d1602c83448847138c0a5404183da01021ebc21503bd065668c81951a1d0f5621280b687a7124c1c143d1838633321c4c38903590e8e0d986c70dae0e7e3cc8ce2871f2fcc1398c4286e3246c36f434784f21d721a2c27303550d0e139832f83420624686818681ff1c8467c869701fe033a190c6e70ee90646015842f03210c7e27a850107810c66169814a862f00ac39285e4861b165416842e989ae3422170cd7719ba202c187424b8d8606840c381890122092a16fc9e906210b7623a894319c90b6e21e833a85af06cc02c8cce8587047408542c18c5a184215fccf707dd0af6438836485771c0c0fd42b9889e1882152c05904e606cc151c861045e1d32150c2e505e6066c527429d8772198a142c18b050a061a14dc1a103110a56162829481fb145414d40f781ee0a743e780fd10690a76081855e81ef1fcc46680f710650a6e21b866707f50a661c1882b068d0a5e11e856103110a56163818a8527061c16688e3039d09c60af815d0165092e19a824b066a251c2a7426d886e0d5419d425596e614d45b8424d82da0c84362424b83ce153a124c1cf030d086e36486e703b1085e10a81d8841711d41b341df8d8e076e37281d982da06341d181f883af1ca438383ef065e0c420e9c35508720cea0e0c4b5097a0e020c8c1910e521cfa0c8c05b0cf1063e23a836482e317ac2e440e3891a038c1b8838282d312d403e41679aee35ea0b1ccf10dba33ba0abc357067504fe13a813e82a30164139870319dd04fe0d9882d0e5904ee1c28d7a8273126401741379a4634942318336826311ac098413586fe04ce0b3838282630e141c0412380b21daa090c1590b39047e02b84fa81f30d2427740f5854a1a1a079c5af12b500c6154803081df155442540e78b6e0ffa072c0610e91038e2ab831e81af12cc1a140c3859e035a05fc0610e9d024e24485cc812311844dc408f8b6e0832034c5b7041501061ef8098806f127c27a849c806b0ab430c864080631874145402f89fa056c0ae82e70382064404781c1006e00bc07e815b02be057408187b304aa116c0b0879d0cba03e42ad81510c1a132415f80310fbe129414d86390efe1e041c886ff07a20f5c0eb87d50fb615d42eb4031805e0afc01b808f038203f40ad815f02ba040c3d9825502c21e7432e80f90ab6054401884a30faa15c42bd87db0bae0a5c0ec403181f2070401b802f01fa040c01882bf09921834047815b02be05743d9845b0cba054437c876d0c9500c60ae816102b61e741e883d70faa15c43ed402f811e) (ReplayFast.packedGroup 6 0xf540058113022a05e40188420818303042b74615850e1244017457b893610cc2ba449b89fa0bbc28282e7093515e6223856e8aeb13f4177850505ce0a2c24a802e87ab13f4177850505ce0f52219c15b02ba0bbc17386570865126e147849b005d06fe17782f91a7606fa2b7c2f905de06ea204c1a1008d0f56144861486df142c27e815b02be0c0c18388d08407142c0ae850502be16c410185b707a905ce184815b02ba0bbc287850505f20b9c0df83a10af205cc1b5836f0dc600ba1b9c98712f625fc13984aa82e70bbc17c81bf0af615bc282850f06120e840dd84fd02b60574173817306e6001c1c184090b5e16c42d6828b0dbd0dce18282ef05ce002c1598373005e0a3c2d6887b0c3d0afe00d822b04e105ce15f82f905de06ec0b981bf0aea15e428582f50c06152215fc5050a1e0c241d0830505f20bbc0df857905ce002c1598373057e00ba371c115057f0a3c15f82888dbf044c24c461b8a160574282815f04e202d41158424878313f40b0815b0a1e0f0404144218c36142c27e815b02ba0bbc173815f08a60444144865711a10c6e3938cdd0635107620e842100f91b6e26d84428d971b140c582d300d91b160c481e303151af62a982d083330664358c1cb030d1a9e0f6809c8d4709e413a8bdc89d7149c6ad44c788ba12fc03e40dd859e03740a4427d84fa0bfa159c30509d507c615981ba83d307a40dd40e787d207c2057c1ff01ce17f405781170232017c263469d8822177212dc25b10f91a562d88694836f06dc3c2460780a6181a34cc69917d22f8c2398be08d3330ac23c8477183d0f161e284e312de062a33ecc3517ca11e4610465990e60f222fec5b707f916260e085888a6312dc1b5849a82f70894298817a819f1c4406745f5888a110c22f83388847020421180848bc316dc10441f183e202622eec5af07f9079e16681e700d9162622e82988ad712d422e84d500f9159e4fb854a8ac7095c12e85dc89cf353c193845d0ac512861a889670a8d1166291867c868b018c5764131880604c21a1c3db0b110c5e03185f480d70c1403542bf860a15aa071c55701c503d632d80f4820b018c082410180c604020c8c53514ed05f6039846b04d204b408d412b8b5a154c07fc52908a5032631e861e81270d5c2a64003800610bc07f800d0026004409580ff0022004c0068003005610bc049817d0a4e065c064417d8a722a62095c3430256065c29381890ace279c117896303861a8a095c81d1521024e3308093053608bc5688273025e116207fc00301fe064459f800302561b3402c80ff005610bc6b484770a6e3312095c0030686016407f802b085e19e418b8d690e12100c23584771596331c1a08557129a0e1419983a706f5040e23b8d68819305fc0be820f035e01ee13981fb0dc2332c1a2400381760fac001800d0026004403d80c914ba254c07040c98206148c06440e18a4e159a03dc0030022004c006807b01c2148c35880930cb1038636580930d4e306a03dcc1d01262ada001c0bb07d6000c03d80e10a46040c09586c509f60a9629a8abc82570fac05d8523020610c411988d90b460c24366812b0d8a29e2070c07b000602ec1f583090192038409586c50d4e13ec55f40e1886208cc2d186c50d4e29d2064c4af0a42040a03dc003060602ec1f5807b0a46038408185e1004603242d68d3b09ce32a402c8273054a344461141038d86055c1ab81a109b61534230844281c301ec05d81f300060a841f583090d9a040c09580e1173a17f453b407b800601ec070c053004e04bc25086750ce612943728699080209cc255810701c207ea03dc003017607cc15f869d00461784049807b16e6085c5cd469d89f621042fc8cb08193016413984fb019211dc65945e189f62b0203dc6c306ae06840c3829b00f60b340ce8244857f02ec0f9800305420fac184810302562e6c53b80590806008c269412b826616ec03083bb0aaa0ce41a88355088613d426a83a506f9040e36181a1030e0a6c1dd89d4800704ac218823311b2000c35e80230d3a040c2d682bf103a2aba15fc523017607cc0d0818705360b34122825f0c02178420082be820720746464003825610c411988d90db61b3402c81030046000c55c46cd860a1b32001c0030342061c0e187328db71a7409546cb8d4e2ad234ec69d0d4f100c15f412b80b209cc0958c8b08ea03243538ab6825704ac1398059060a1b2c33a86e503fa08bc14d8ab7019211dc65086cd8aae1baa095cc9f0256008c3658ab70d4e322a095c27300b219d40a886e5183a07ec0cb812a8d97009c0118b8b156e005433046c580461af602c81028d6b2d5c29a8acc8d670c0c05846b192ba159c54746a783421a960c38189038608bc351c05b0e650876011805904e619bc665821d199904c63948707026104ee00981f90fd61b940d78d77027616122c5c6c306ae068400a858a8cc30c1446f412b841e04aa099c061026512c631e8d4687a7322c29a8c8886e3004c33041058aae12c2080c55707a503fe015842f0466040c07f810502020dc44d540ff805610bc07f83f2857f09cc15f46a1993e1a7629a8c988be717cc62446938cea0e8a347c1a100951a3629c853718b91a1e60e86598a6a3062307c6590cb6183a341c54d03de16aa2f9c53718bd17be216808c864317cc2f7832103f9)) (q (ReplayFast.packedGroup 6 0x139a0dbc02f083906d601784c6834f00bc0f341a5805e16220bcc02f053105d6017856a82e700bc0db4169805e19620b0c02f0d95038601780e082bf00bc18b4135805e04d20aec02f09d1038e01780e282b700bc20d4123805e1b02090c02f098503e601780f8805b00bc0164109805e0742062c02f0379030601781b4817f00bc0d340bd805e05d2050c02f014101f6017807c80db00bc03640b3805e0cf426b882f07f603f40b44031873214ac018404f80be051c43440338dca26aa018c34d064500be0df84fd0182142c0188443122200ba018c31d005f056c0ae8033005e018c02785331ace048c05983050062080c3b240b3806600c428785050aaa0e92027c033086600be019830500620bbc173804f018a15540598765017a16cc2db828d005e0dac1fb8336817b02cc02780c10a1613f4221833a816700cc0188109009e02fc05e898b070a0cfc1ab80b31299044626287a90b450316018850f0a0a0e92027c98f006215e405e898b02e605840af802b021219e438380c50812044419f81a1009d04464c58031070a0c3c0f940c5817a04244c580c5068205e2084c031131605cc00680130022260c2758952818b15e4015898b081a00c205ec05912fd02ce1b78578806700c42878505074100c64c58033001a004c00880b31306254c01884ea816700cc1ea80c507de00cc00989830066003430d4087885e00ac6b44033818a021c1608105018202cc2358033045a0dca059c02f04d20afa019c97f00b215e4013866d0d2e1a240028cf1025e25241b180c105ea0bbc17c82e708d612340198373021212ac3a385b504d209ac17f820d041e08bc16b816d199e168c0658251034a10a4215840500e20484474403392fe01642bc80270cda1a5c344800519e204bc060846b06e612ac2da826905fe0834107822f02da333c06581a5006601c2043c08712fe03142bc815d02be00c438a8995017a001c02f80b3016a25dc1078401004e044430a8491130e00bc13482ba8223031408884471052266a05ec15d018a0bd40ad82ef05f20b9c32b8113022209a43c184471a86266c1c681b301790446285815b02ba14140af8425084202d40038d66810f0f042bc80f1018a0bd417782f905ce044438f89950512350c043848912ed021e078871f0cde332c4ca81ab0366266c0438475132e115e1838456888f14a4258428981e20bbc173849712ee021c235802f088e0a2224bc579091315744cf4111878209a401786f50cf21c5c06284fd0a0a03c424b811108d62654672838d1336115e2d98d3a8813005c27543c188ae15e4011840907821acc4a944098af2008c4a9800702c2057c20444578af2009c4bb436f8046009c4ab42c192ee02fc0dfc7bd131d03ee23c84aa818b03144c5408782c2056c33c8d0b0e2e070c1b483a7010d02f62bc815b02be06ac3df8827017a1b5a062c1bf018a15e41ea82c112ee0dbc4c7802b08ae03ec37a8d0a88af0dbc24d805f07810dbe0b0815b017e126c4ca805f06de020c040846b074e070c66f43d5802608b2160c1bf057f01542bc80270cea1b5c0d681c9133d09c60e48d0a837f03140df822d888e260a0dfc269005e048c0df8575131614cc37a846b002626544bb857908de1c5c1b483af133d06fe4bf827913510426013812f0211048e01784fd02b605742828499037e125205ec0bd0ce903164c382bf05de0b9c14582f502b605740628113000e09c4116898b13521bc42448952818b261c1ea8307057e0bbc173828b0936268c4d4897f04ea00bc23580c5199a070c30386e50ee633bc16089831336006c2968122857f0f5430684570dea15e44bb8987131626a401386e300260afc4c146e384ea19d437146f184ea15e437a86090dc71b5c37281ad0dbf1ea46a6460d85de0b9c145849b130e18344bf89a9060e00bc0628ccd0386181c37286b7917a3532303c46b0af205840ad86ab0c0e25dc0308080818b15e401786f508d61b5c36a86ab19d6181c06289770cea0184690460d84e609d44ed4579818226f406085788af7154c1808d2a8af314d44e1443382b605740318433022914ce0ad815d0a6515d60ad815d00be044a299c48f00c60452088c4fd0a0a0c1418384968207014c08140c1818204444c3436f82b605741b744f3802605b2219c48f09260f52206c38512990fbe17782e7091a00bc14483ef086503063de80c10d6e1034510445780be10ca206c53514310fbe17782e700c60a2218ec15d02be105c20642fd87320bf20fcc31d07f907ce29c89f0827333bc0078702818315e427981f302b605740af85330606036406d822f084e07e4200857507de083c39482710dce001c0fe82690226030409c85570b5a115c16841f983e6056c0ae82ef05ce057c05a80b7000e083c0fc86e50e4e0fcc235802f022a0a22299c50b09fa1104299457989e607cc0ae815f0842007405a82710802083c2bac15b02be036406d822f084e1caa2b7c34d0ec513ce51c8535146910862858505084a05740af80b5003613ca1eac13902b6057417782e70aea0a2c0dfc063022504e627e81388183001c27e815b02ba14140178113092d00c606081bf093600c42b7801b133106fe01885b3060e06fa018c0c10ade0bd4173857907aa017c018860c86df017c08a41798a7225c2018c36f0af615bc0ad815d05ce) (q (ReplayFast.packedGroup 6 0xf6449a4393938207bc4b242c3869a149415740b9858602e20fcc34d03f10e061cb839282f314c42aa838107320dfa0afc06302f21554031815f06fd05e62aa839b072a11740bc4399876611fa17ec5210b4a243a0bac55500620e6425a817501de0dec003833505f9143e1a0807c887310e403e4137905e143c19d40b5817204dc05a448780aa166223fc48708fd14c61cd839500f90e3e1c7827904ea2faa130caff001e298209bc261026d14b6585840315fd143e1aa807c864311cc13a832104ea11cc46d85f10d15142e58581b31699142659385351649137657c853515ed12765ae853516ad10fe29a8b30880b18ac67643cf804e0c2a199c9e909b90a3621f828c849b09345a742e58a420b92185c40308622192172c405049b14d45a541e5843e104c24e4075841e0932026c007009a011c03a81e5079d02ae00382870ea6124c055811885b3087c42f429f80c6038a09fc215027d093e17283870d5e1bec3a08d83053e17ec16c824f0c72172a14fc5c90b8a0a7c31c42e58cb619742e241d786660c2c0eb4219848206fa106c66f0cf21b4c38382188297083410440d389be034c0a5408980be02220f6c2e503d9097e1d781c919bd06fe3628515037e097c10442f78392106c10286d084fb09f417b8423847601b21c0c82b07020e6c03e43bd877a01f2210c34b086e0cea18dc47306361b5c37286df08910dd602c8af283db07b4211414986ea0524271833c84cb09942de41db8042076a09fc1b3084204fa0edc0050cea33c40ed424b8a42092a282cc7f0a6a321227ecc750a6a31e227ccc730a6a31c227ac535170913b6640853518f5132629a8c1488930174224447f88fe01f2106c4990419119e02a84c88793119c1e4433180b60cc2116c0590459013e27c804e89d7016c2b841a980ba06a20adc52502b505ce163817286c3148c1b044e987c23552272c05512551376009831088cb135c29842f588ca0bd2262c05d19d10f9e13981f686c3067c300854885a30c0435d42cb87b621a2157c6830a8d025e1398d0a8093025c024428187ba0f1a091c45f07ce01f204cccef042a139436e409780fa118c04c809703da048a115c1b3160902fe05f895883d707ac31141ef89ba0b2a0f5c4c503de0abc14081eb037608ac26242818c7a154c294857d0b5a176c2ff8301060a07bc262828105a2152c1af83a109ea12dc2af42d183de27dc26242818aa615f42b3830106060f841b041ef8b5a14a431e85db0aa615fc262826305020b4415382c5034e07bc0c3445d896e135403e42818aa614a431e857f0b5a176c2a0818881af196c06b40c981920b2c412427b8962079e245807c830b120c20983f881b3090402f8141052e036413d80a5050201b40c281cb03da0202052c207014a079a13dc12504f6044a199c6790e121c5c19981d6840b014c10243ff9aee1c9c16f4391891e018c36c837d0a320ee41d983fd07fe053c22e84c100f90c9e02a81a8836f0ee41d9801d036e0c9c07c832a837b0d340de40e981d20e4218cc08306320212273c00f11ad0e460038048846f0e4437e86ef042608da272c73d0b8d131e59c81b31605023e2db8241011e08221c9c39300f913162d685290c4103262d685530191130e2f0808f8932023a25ac3b31269126615382950d8a1262259c21f04f912c61ff83fd093710ec207807c86cf0e3449f83668933097c03643db87b60f9c0414497845e168a0dec525067606f419c448986761b6c19c42018a4a08020fcc52f082a16bc19181f91a9d11f628a83fa88c319e42fc4433801a0384215c01312a910a654c8535152d0cc623a8cdd0e4e0cc2212c1cd0bd9108600082751319107602e805915e9012e0d0804a86d3015c284433386660fb41b443c187fe0d761fd8181867a20bc26b84b50cce01f20bfc54d0ada1522090c2c5030205fc12c81208653155c272404b830e0c041ae80190652012c1f2800b00ea0f020c2c1cb0309106e02a84ec84032444312834d09b60c9a0ffc1ff04020b42193c01d064e353c1ec81b68833020416b8088881b17b4204c24305a603620a7c115029e0462202c521169d069628a848f034a0ffa1f7cbcb087a322a1eac41911b9069628a8513091e018c0d283fc83df07bc12c806c8793141c230833b07910b8e17182ed039d0f060f2809882b70d34312891103a6136c1d9815b00fa0e5c191437389ae0f1a1b7c3af00ae11f21a0c40f06d60fe419a834106560ff4003851906dd0ad62be82b50b010d06207834086df0e0418f436b86460d0628a83fc863b0dec1be8513000e0caa133c52519f61f2c133890d12210c5e22f807c81af05542598d4101ad060e0c1854a85ff10f41fc42c98a26232a0a7c2c9029d00ee01d8d2485f31f846b042f5897a0f8403e42ef96020ba60d98b2e85cf090401742d787be1a9a160c82b087a0eec1dc83f9038205a215fca9715420854562414d97662eac10a8bd881bb03740a642bb842a2d3214cc299163a09cc57d429984f209d457740af892235d40578752851b135c19e42898282036a135c11505560a2a128c0e901b508b613c866a837b136c19383d90379080e1fd82e907fd06ae33881aa83e70d5c02541e79a6a0832053c38d014e22020e8c557026506fe1068209052a0a9c03640b38a2a145c21e80b2805f00bc34a41bd805e) (ReplayFast.packedGroup 6 0x87c0348269035606cc17240a386c6130c11f823b040610ec21b85b7060e0ce4361835104b601f413f80a30a46116434e84110ab212e42f182c91a7e14fc016c187005a160a051c5b7041216dc261823f0476104c4b981e509760c5c05b8187041e070c0d381a905ca152204bc0a3098608fc11d8203087610dc2db8363066a0f1c1ee80a9047e08ec04b40a98412153c16c83168147080c21d8437011e0ce436183510469025e291854b062e088442f403580ba0d8c3298097087a0cf41d3803509ba010c13980b301462dd40ab8a9b004209c461a40a3887a2444139835d06760cfc417833d078a0dcc68380db05fe08bc05480a3080207f407b86e5042a35dc1888c8281671a4426c8713008b070c67586b6806b01141b1843d06760cf405a83c10a320e9c1ae882f016606e41b983c705fe050c2008d0701b6090c05183a1022e00d414582a90b0a032e14882fb0c6502d621e81e70169011621e83c10a320d7419e833b067e20bc0598363122206e41b983c705fe050c2008d0701b6090c0518771022e00d414582e30552061c2c2818d008a2ca41708b50808b0114276813f09f901160fb8045042a142a04bc6530322137404b80cb175a2d7c1de86a50042068453d40cb81962dd41de86a50046068453640cb84e60d8c255855d0cf9025e0a48363012e11f4567805d01962efc1708bd10a4203ec0108a8506ae068414d850d0a9a09743a840fb84e609c45eb40cb84e611e41da86a504be0684540409780860d8c04b847d00ba03ec5c382e117261484065802314f20d5c0d0829b0a1a152c2a6825d05c6069a065c2730cea1b944d58b9c812f09cc02e80270c8204bc33680970dca041c34b81c3038e07144d58155030e062c11785a307ce032c213845104220cec1928545108d03ee07d83c30d4a068452c41918ca606440d7848d09c21314266c0270999138629a8baa898b0ef458741af835e2ea40138b70835f0ef461a41918ca60d8c23e84e1091a06bc0c8853509632a0c0108b668323009c0118190835f06bc1de84838a6a2f6a11ac07d090608d400384b0896f180c4dc89d2835f09b402e83630cea0ef436386e5096e148c1c085af095e15641e0843b00fa0d4425085a50672152c1d389c5031a131423585dd0ba2160c0d7846719c62e1a270c4bd09c213ca281c8e714f913ce2468b6515020ed45eb44e1804e008c264c48d14e512f61de8b56896f076410a8b5a846b049c11a44b1824e053a257c4830d3912663268c0c81f709e407d448d85420a6c4ea850c88fb2444050c625087606e44e283c707ba0284133446583d630c21dbc3b712690d3e1a78c3e83f310ec0fc445d80be0b421a7c535188104261a7810902b9058e10a8162882b2ee42b28bbc81d3080459040418d661b0c1ab80e9008223d2127c38b049d06a60d481b3105905ee1d5818e817f115c2d98525069a05ec20a840b04ce02fc2d489470c490e562d98394854b0a9456043238a560c8a224c01d017110e618186ea87db0c0c1ec42638aae0c14375845704c502ae03180aa837b00340de40ab860a02ac00542918992304a0dbc05315a102e620083ed017105be29281b70c49058e0b1816e84c70a4428885b3091a155c21d8393097e07be31381ef0c3d082630189b904c608221dac275076905ae36386d702d61de40d443c384ea003c1e144238a6a2e7a207c1cb10d5101e01080570bc90ed6010800f0769076e10a800f03b50fee0d0850d095e0d5c361852316c10dbe239836e87b316d469d43c380460ed21dec275076b01742ef87a91a150d2e2da824106961f121cac48112e507de0098275072a08bc0fb86dd0dc233c4665816d0ef211221cac189031606340e184f31a061122049c1a101250e062d7838086d708cc01388d2844b015c010820c84471c142eb41f980fa0d440ae41f3800e06f2068c41701a106fe05a8301087a0dac6b140fd91ee0d3429285690b4a03f405f832283470d34292841503f21894232832282f70e540604173887a0d720aec15d0675039e0df8d2680ef005c0d186c3142607cc03b80e68243065c0c9822502f601a40b989e68037006c1118120873708fc211435d8b5e0d74203415d82ba0ce21ccc43d06ba145a1cbc01b01c10dee1bd8bf88243178409080688703148c229437b8a6a2fda1a7c4810d390d2e24c82088693017400685e4862f066c036426b89aa0c5a08dc26b02350cde02e850282bb10dc0ae432b89c21942192c65d042a084c2e642f589b610e41e140f385ea0ce206ec0dd01b50286297841501e602841914319876a0ef205ac01d082e0c64192834f003a03f420b843b087a0c941958349066a1454258807d097602d218cc01d082e11f4195431581fa0c5213dc063091e1b641be851b0631080e2db83c0817f103c24d80bf04f6080c19b40fd88160d2c07e8322862b0c5425a837b08fe0ee42874315863a14641fd840b081e0cec1a4861d00f9079e1c083e1062a0d2c0f383f886d70dac20b84b709ae35421c0c4b7097a0fe21b5c41707f10c7618e843b086e0e041d98335093611fc1b5431d926a10ec21b8381093611fc18e437b896a11fc1bd422b84562d0a1c8c06108fe01f413f837c86330eec1c8412380c20c64091833881a300641a7839712720c94068851504fd0e561a4839506450e5e1a48809072b)))) (q (q (ReplayFast.packedGroup 6 0x5e4246813f09622f640f685af01162e8206ec00b015a033400380e3007a120a066c007087a0e6441782db1ac614641dc81ab091e037423f40ad807a002c003800106060cb429a8bcb07de01961cc882f1ac601941e382ff09c61ae201ec00b007a07e400686308147028c045c1a504f6123c1e0845307fa10ec1b680f280e314d4659406587ee0cf44178372807b02ec00380010b66038c1e08427087600f426e88dd092202b40a7403d804e0034029812f083e04442d1866d0e0e0e9c1d883a9045e08cc11886890d2e0ce40c4818b18de28bc51680cd067e063401e81c306220c3c6698ac100e212a422a808b0285002e005865280a3158400dc2791a15002e0058add005a002e00d81e9060601440328ba9087a20bc6b1800b07720de417f841302d1014600d80650606002c0288ae9087a05cc0ab8b5303b629a2032c01b03d2019408741798a6a2f3c136855502f20ee409a410f86060acc00581f90a6a2be4028827703921cc4117818b12f20b4c6838aea8037006c56e801b005b14d456f401b83d20194016810f16120c0c005834504ee006c586410f80ca07a401681ff164a004c01383030566002c02880050ce633c467581d9042a043c30c8c00821f09dc25589ab08d6043c66041ff83d207fc00982b30a6a2be401381ec83ff01940f483030566002c1c7805103921cc41198b2683db09cc317402d86060acc005805103da30d461c802d17d107b60fc8c7f198a300c009827303d907e629a8b5c83db009c31441e98002079e59f81e38a6a2cea0eec2750c5d0536658853519550286636853518dd01961318303001616cc1e080a100c9029e29a8bc881430f541ca8491087616cc22b814d014d00b6139801b84660bda000c0a1000200b42c581488003006c00040b583ba2ab2008cc1300222a5a000c001016a0d8c05f40b5816a00041ca85b3005a00341e08437087601f41a9833907be1a3a05ac39703c500061cb80b5000210f40ab40b580020d8c05a81e3829200b2068c0d10026004454540d1980e003c54e4001872e078c000836301a10006016800115a2004c56a41e3800200b400681e3082e15ba0f1c1e314da004c53741e3801e00445b541e1988200445514001872e00020eec53515550006016800115c2004c0078ae506c6034452d400180021264016800103ba0d8c00781e101a22a8a0f0c363005a00040ee800f01a215420eec49900260d3a000c02d00020d8c23e400183ba2c3c0008b0d046609d439881c91611077e29a8c7e83bb004c28441bf845e04b468340b585b602d40df40a1814224420c8c23b047e064403682b103fd071e1708baa81bb11a406e41c598fa083465d414d8a260e4a09ec023077903165d5814d03ed02be61c83d7198d00b61cb802c80ef09d412f401b8a4e006a039ca1d032e0a4a00bc303002e01dc005402d80e600b2053c45707f609b406283d5046a12dc250407388ae0fec1b180bf018a16cc03980a7038a02bc5af813d14f502be1b18073014e071422b83fb017e16cc266805d041a2dac0578c06838b115c0628b6f174e02bc60440a780e6115c1fd8363017e03142d980a7038a017417081b3175e140c3a141c588ae031430540a788ae0fec1b180bf038e029a057c0af038a1372053c457014e01cc22b81dd09ba15740e28c5683bb02bc58b41c58406130c213849680e7115c1fd8363017e03142d981c500e62d7c53d8ba7027b08945d14073838a115c1fd8363017e03141f5805d00e60b840b585030ce901ce02e83fb0c0a29fc5dc8b63004219bc3cd8d1b07162f3431781c9075e174c139826f027a01ca0e2c45707f60714266805d06c602fc2d981dd041a0d6460a41dd838a115c58341c580ba115c1fd8363017e071c0e284dd04e6077422b83fb14e2249437289ab1721077622b855d1695071e02e82e102d619d4492802714dd05ae0d9816a838b017422b83fb06c602fc0e28b811552076c1ea8c76838b017422b83fb07aa0aec0e28b911586076c65e41c58466077c4698609004e29c2050c31d014106d612c831681cf0c0c07341af83c607b20d5c2c11ac506a6205849a83230a0c13e415589ee0f220a4c42b04c1050e1238236822f054c0ee410780aa132a07ec5af095e03ee1e080f7886e07e206dc2810c49032e13382c3128e0bcc30140a9987214d461a40a384da028a053cb8f0a6a2e42051c5150b5e12dc2508093060e002c11a843b09160cf427183f9015a045204bc4f51705023e5dd80358a6a2ef2016c02d006901a60d188f704ce03f42ac402d812e1374034808f0406109c261822f01ee00b41018335074e130c11f823b0876023c2db8363060e11f41e381b9138a0f7433285fd080202a417e80ca805b130c11f823b040610ec21b808f0b6e0ce4312835100fa09fc051843b086e0d4403e8307014e148406d89b90a7e1514208802d0bc503de5ba85a31759029e053829081b7036c2a185a70491036e29085830a920bac0f440a784f211e41b1855908a60bc429d818703860b8c0e781e103aa0a3c36b80a719ba30b41b48b6e80d3025c03440a3897206d42fe4069898608fc11d82030876023c2db805d06c60c1c0518335078e06e44e283dd0cca17f403480a98a461164250854b0ab2174418b82eb0b0501a6261823f0476080c21b85b7041212842a7818d062e) (q (ReplayFast.packedGroup 6 0x97428681a1033a15342a780950a4225f2091c05915d904860a08cd10d09044613c8222808b1b5c13a81ad008a19ca087c52f0a0e0d6c2ff82ae821314dc29c8c3281fb30e413c8be681f708bc01740f98aaa018418c853106fd03de5398027150103ce14a828a819b0804064c0c9015e03340798b5706422d52079c0af0b1614d402e84fb09ba2d7413a847307860ed45758adf0282017c05981c30bb2164c33540f188e6101a066c58b14d614d453440c98a1202bc10b80c90a6a0b8403940c985c22d2c0958b52817717dc0a0828d0175031605e806d01830494089408d88e6191c0468893044502fe01086408177125425d8112816710640c340af8002028a056c05d06d20ebc0e4817d0835028e5a285351691020e2d0822f007d012600085be80830054000815706ae1b0c02084db0912141c024407396b204ac5a7406980be00042f4833d0106051c2fa404988c613fc0244017860634ec1fd4001802e10f400085bb03ce005c21e82030ca6005c21e8001067a0efc09b818509ba016c03983a70406104c17f846b06ca1c4c14c86a919d604340df81fc802f162c00b80010b6e0f0407b826d0296019411f81e5029608ec0da86b100d901460e581af030d00d61f283a480671924195833c802f000400b805108420edc05f8068802f005c58c801715d200d4000826d002e02b425b8093006603c44cc80a3001a02bc59d8001133200340598023097902ce02e8ac904ea344415f81f7152d02be6368aab027a31fa019c26d096e024c01a80af086600cc6568c0119822b1c02e8273004634440a88c32806709b425b8093006a02cc1bd8abd04e601643048032816709b425b80bb0127092c04940ad806a005c00085af01e602bc056843301662b1c656802300ba0ef40e28457198902ce0798233016602ec1bd8caf157a016431b8d4c8177017426e827313561b943048a68815b148c049850d0536180405640b382120002057cc6d18fa2fc402e82730d4a34444d581a118261b944928aaa815b07341224017800202cc00b805108420edc034c34d12221894034815d035203cc498839d0195022e15a83770afd005e0458035002e147a01ac26d0176000200bc08b0166005c000830309ba017c0798d05006a14d45e580c517b5022e32780b30192000402f8303015a09b429080f3096e024c682808b0002266400680c10a6a0334057827501f22b04658802301c204e207cc1f70786085456540af819a32cc566863f015d030604580011332003429a80c081e703f400040e180ba2cfa060cc8518de04f455640ad8192022c0598559070209b415083fb096e030404580011332003429a80cd01c202b410a80f303ee04fc65440f399660b8465f40e1990a31e409f8c80811700040998519011503762aa81328193005c26e40bb877604cc01e829d0a320e42059c017014716cc000845704da0a8426e805f140e124446e810901ee12dc26084bf023207bc05e8513033e05fa00dc0a31531005e00d80bb002e147c29a8bcb17b602cc23c85930b2e08b205dc01b017e006c00b80ba8183149c0cb817e817716cc000845704da0a841e0810901ee12dc2808481018212fc0f7851302fe065c29a8bcb177a071c5e7401b81e200041dd81330b76146421b843b024614041c8401781e2005c00d8069800210840d184b70a4a0d34488862500d212840ae82af07ee0e741a0401b817e005e03980bb00b214d40648c61002e078400d8aa28193016413980dd032a10cc07080c91582006e4f380230386006a070c05904e60654219821d1599037663780c9832e1a9205dc0730a6a2c6c05d858b08660324066cc39153204f461140c996ba2cfc1e18a6a8177321460a8c6f07861a940d08aac815b32c461b82e11979028e1708ac280e716cc000839501f5000600080730406130c0c98527032e279c09082e3034e24342a4407383d2000403980cd01c101961328d2280030004028847d0001014618e831506760cf41dc80f8800300040f485b7040609b421d803d00fa11fc4b9403d876626da005c53518d9000601e853d007a002c000805100ca31340668bb080cb0194028803d0016033428f4051807a2c6401380bb007a002c003800d00ca038c0288c0f01462f7402981c9003501460058065007a001c05d80010146001c07180ad004e003402a81c900a102b60138007001a310c5f78053000a19d467886d709de0e7c1d3864b0269019600085c1007b002c000803d00ca2e3405680cd16c902b6005803d00ca02ec0038001171a038c5c180a3172e02ec5cc8b6904ee26ac37280590c121322032c03d0016001c006800100ca308461980ad019a2ea2056c0011842038c3168c3480cb002c01e80ad000e019406480cd014600345cf805301ba008400a8a8081bb09dc339867519d61b5c34040c9800e038c0668bd680cb00040328bc8815b00f45aa800b001a18b40058007015a038c05d803d001a03240518c02819308cc02985a306d6109c10a83c10b5e330a056c00b007a00046568c6d001a02b43168cae815b32b41198027001a16cc1e08427087601542d1836b0cea137410a83a3092232ac0648ca6807b00b4005803d01ba02b429a80cd1755037600380ad001a009c0ee80e30c6902b6000857280cb10f41818064807b002c00380ad007a003406680dd0a6a) (ReplayFast.packedGroup 6 0x2c7c01b80350c461a8201ac661001a00d40be827315e500de10a821b026100d63308015001a01842ab830509260404082882b074a13fc0e08127022a0be403f8065030e062c05b818d045e01d2019c01d0cc100960128035007200ec26e803300b200dc0218087168a04445a44043832632da01dc039006a0094330806101ba0eec2dd800d002a0ce41a1840f013a03940618b0509ba01640234039807200d6012803501e6014426e8043002601a402c849d08ee079c2e7886f057a0cfc35686c90cf60d9c038847704f207541e8810b038608ec08e80f5030e1dbc308818d08021dcc0b68727041e1bb405b803b017101c633f87c680d300d4021802501e6014401b84dd00d2016401981e7019a2c640888b1a80d30c2458e80c900e1010e0798051004a137401b8059006602a40218b0d02222c22021c02501e6014403c804280a303cc01a80250cc201841dd80510b76005419c8427067e0d0c1aa840f013a0394042812d0186137c0e6818900fa034c0cf806d025201a404684dd00b20d1a046cb1d042e0dc420080b704520612034cafd161e01a42514035804a00d4079814709ba08042828b2104f22c9c0468b2480f304cc6104035804a00d403c80b104022c42058c4dd09f603a203cc66100c20eec2dd801d002a0ce4213838f0686103c04e80e5025a141457880590eb900d601280790162137401a841d07121c9c376869f089609e423b86ab021612b408684cf19ba019c059817f0d2213ac1e68b3513222cc423d87a705aa045a059cb2b085a2cfa058c02500f213742f9838919ba2d5c5a0817b166d01e63308061001a007400a8079071e2bc4058847702d230ec2f78c408163016423b83890d561c9c33a810d0dda04b4063842701622ef42168bb4816302cc68680de80f303e46344043806e1a6402184dd024601e435180790066240405884fb181a044460540b19846191c6104079981e13ec61240258146009405880d901e6053c1d3814700be34dc24e811b02422cfc03c8a6a824310c419b81e682372bac08cc53515d102c602f80b10a3a06640a582d9073503e629c8c8481e702ec075c1371661033e5598535156d02ee29c80898a6e2d52040c15d18c9013e0848686804b009405780250071011e1158860807305cc0ba402580be00943598d37009e00e40238b1d15c62c5423983490046297a03cc02308e60d22023c039009e017c16880250d66053c01583a7077e070c0e6807f023611ac24a8047024e241a01cc0390049013e02f82d1004a1acc0a080f3016604d4235828d038602ec24a82690a020f2c1d3804719be170a023c0470192079a023c0470bb234c2023ccdf18490096012803582d214dc3314025804a017c0588199060a05dc027844500f2011c235813f028a00d203ccc9b178a327464484310466236a01ac10905360684117824504ae2ba401a842f03e21e4c3c881650f1d013e02f80b1060a050407c403595d210bc0678cf9025a241a012c177166200940bb803508d6013c574823316a9013e574842f07e61ca429c86e71a9a331201ac04f024203ac121823d028211ac02f8485006a09a40898125081e01b2015c07902820202012c05f05a203cc0bb807902f2070c0e681cb00fe04b404480251912306464e8bc507862aca012c14902122ba40158233004a32b2015cae9085e00ac2cd853901c10226168838306fa144c28c8555070a0f8c044811905160a9c1568b3102922c94574845b085e1d2c20085390bc6330209fc31f027d013e26b804e80f3062c14282cf0101011e00a805f0536068428681cd0236091403c8265008d05e602f811b039a02020bbc537026f14d459a4089824e04941d2806d07c2067c2a5408180be022404082d7030d03e6079813704a103ae24a8501063e0f2a01ac14100be0b441178cf9084e0a2407580f9063201f401a81770bd20f6c1f48513030505a60b48c44822311e413c86470222184c1d3859103860ce40bc893c832714d465c4185998e14d4661407180e232ba0a3c14700a101a637688d90e4608bc665864480730eec19c866100d200e40a7813587760ce409a85ba83031c8c66583d082ff0cc41c440f38282017c07985f6810f13c46514025845e06240c6805d004a01740bf8d0b03ea334a012c4730bb20ef404383ab004a2a020bfc02500562a120bec37505d20a8a041c059010505e62a1818682eb324429a8c8e82e714dc29c8cb482d314e462e415d8a6a319a04ac29b0342143404a825d06be167201ac0610bd200d41bf40cf805610bc06740f3822a0aac079415b88d635aa0abc5b50295036e1a688f71222189424484db01b633f20a7c33d009e17d2099c051184a308c26e869904f2191c11687a703861f1c5d240518cc204cc2dd83bb00c2146419c814b08be0904061844300a2039426a84e906f9051e1818d61026616ec1dd8519067201a40a5845f007209040278442812730741ac8c168123024c0ab86cd01220a6a0a1c6750cf212941c48bde81df124c03180ef05dd04fe26b8494819712d448880cb0c4900c60ba80ef030200c2065c15b03a605d40654135860a017c0a0813507b61214135413d80ae2b4209cc1b715d904de26a849509fe1102087c8f7021e16e209acd61028217dc17c82ab05160b1437441118c8e11e4088412f8802100c23240958536))) (q (ReplayFast.packedGroup 6 0xd463f403b84ea01540fe86e509ce29a201bc03d008200dc009849d007309d420d86d50d7e183c675853500aa07ec0fe81dd0422084c1178027031606244bc886101360adc14a82d3036208e449086f302a605643d14037806e09d420d86d7008201542738035016900de1008b28806b00f400081f3069a032c01882a1091216ac67e810e80370334553400980122bf400d80090cd1006e004801b025600d45bd803716ee0b843668b78806f04ac5bd832916f20d645bf4035803616b4095800904021b3400b80d1006a2c5c00b80d102d60b8405f8a9c806b01546258a9f187a0084349401b80122b4c00080090036012462a401b8012080400d402586760ce40dc82f48037162c068834f0c9e2a8462d8021094d002600d86870036002400e401586b201540b584e7156d002600a801b00122cb4595845700762cba004c055002a006c0128037006a16b4595803b165e18f4023862309ba002401f8a63053600e4197403f80aa008427384350cde1b5c38b8d1b015a2cc201dc359166900e613486bc806b00dc02a8b33163e0854201881f03660bbc1728553006a298c14d821b045e1d6c202813a806b01540ed4025803600942d6830100aa2cc40258d3b14c60ba427386d709c9009600d80551666012c0ed8a62802b006c56b801b16021b3400a801b007200940d0829b0a1a0b3459680e30a22013407680d504890096012803508ae2cb201ac05505d200d401d8b3300420854667403b95620a7c5444039802a006c292806b16590056366801b002900de0098b1e806b09cc01a8163192900d602a844f093e2ad427386d6802b015401a832f04e62bcc00a82b2806b155c01b8025019e008401a84350072319464c8bf500c604c201cc0550a6a076c64f4037819e00d4598805509ce1b5c27280ef15e500d6010800f03da054464c402380aa2a9c6368c6b09ce07240d988e08037006c0118ad1019a2b62011c01b0046000456d40238036095400d816f0d9a008c56a82170a6a2e6a011cb83042e2e5200dc0af040200dc2c58023006a04ac00d8b03004201540a48aff0f360e34583401b951a2a4454a8359003500d62c58035004201540a4867915fe14b425240358b162972011c201006e162c01a8023025601540a48a6909ce2cec0b58b4a8047162c02a802303b62d4a011c0cd004500d601c812b0076033401a403b819a299201cc0550072085c0ed8a608073033459e4037806e00e40008b04807300dc04886cd0072015400081db14cd00e60008b46806f00dc04880550d9a00e402a8149161600ec01f8105070a2bfc20188e9004214d454c403f80aa2a1c5ef80210806050a01dc27303da106c01086d707fe2a3201ccc13002230c454b84030042134a01bc09100aa00dc0ed86cd16a6015427386d703920c9c29a8072806f1b3401b821714c100de5628535159500d602a84e70dae131c272402b80a61182012c013001e2a92011c001154e2aec10b8abe803b2e2429a8b8a800702ec00180011662000c0008136800f00040274003800602bc012800700060fb40128003000e0074011802b019a194a015c1d10256170c10b814c8047008c001801d019a00dc1a74023806e000c01281d10141007624c80250006074400e858b086634c427d84dd0056070c0e681cb0072053c03f8655006a008c214403580ba342c2f2826902b5007624c8003006a13ec26e805f1a6e0074148403980be050414b80c4806b009400181d104023042003c24d000600ec01b80070192009402e835905c231042da834b177a162c0a48aad00461632003c0250006074430b80030b160094001800703a20a92003c025000e009400181d10b86009401b800303a200ec04184dd007200d4015814f039a28cc59d803f0a6a038201fc1b3007e207c122821506c215da01dc633004a000c0e88d3106b22c3201bc201000500ce0078a6280332f045e383591785000e0018025000f0a0c2da840f029608ec259806c8007000c0ba81730007000c334868d0007009401b84dd0066000c05d868700b611d42ad860504e60e2402386ab19ba1c9c085810d0416063c39f83f1025a0e141d384d1079a100422580d7000e006429a85eb0132326200cc03b18cd001e1298323000e0064165404788ea07ac20082dd07e20e14391858f088d00ce019804381760f4a01bc0250176000c01983d30d0e156c302803708ba0204009803b0a6a326410a840304361ca43ad81710eb100ee0098a1f193e0854201821b0e521c1c3ad875907e20fd41898471089a093a001c0bb006600ec01284dd07a6011c02d847500ce09cc1c480430d563374393800302160434105846d0e7e0fc425684cf070e2854225811705aa11ea023c2ef00b611d4139838900f61aac393820f0e7e11241f8403b806602ec01d83d300ba0094049845d0086011c64b8c9f07460e3420181668077009401980bb00be0f4c02e8093081e148c22e804300a20a6c286832f012a0734134806d00760912028c01300ba009401c8047192e2f1c55b860902d5011e2b286768087318c1ac8c66807705040604039881e017c0a0894b084a031201bc63d0b5a154c2078037031606240e6819f017a0ae441240378c7a14a42d68563017a1af201ac013001e2a9a019c03302ea05cc019c04f0066009405d8b130cc200340308557060a) (q (ReplayFast.packedGroup 6 0x30cc6098c210022008402b80350f62007c5d48c2d086204bc432400f800214d4586400d8012002c002800100c6003c006863a801f0c0c0118008801b2c24159800d0a6a305454c8bab08de008439487070c5e0b7c1348227186d002e00280010012002c12087c7069600bc4bc82d30d36109c5828149002614d45f28a97001e30d2009cc1518722f9c00c8c36801f0084081400b800a0004004800b17ca2ea46198c27182600440298431079e168c07d8c30801700140008009029204e427081c9004e19b46858269001614d407e400b839235141178535040a2f9a002c0010212080434340018176002c0028001087d002e00280011669001600580051691002e00b8005800a2b7c00a80058016004c00780290009003e0078b350016003c002801d004a004c004801b0b62052c1208bdb17aa17542c58a828037015c00980090056100c2e7801b17b60084120829b0d6900ae0048bd9198e330412085d505362b2a012c013004a32841b78c9a804b004c2f38b5c803b0024005800f000a00740128bc719361f143d8826909ba11d412f4025803a0b841a583ed179d00762da80570026009c2c68b3508de1c1c39482df00e500160078005167d003e29c800e8037004c33c8036801f002c002800f003610fc002800b0012007417081190482086429a81d30f8e06240a586c505ce252c30182e30a3206ec5a584a10116150c012401d800a078a00dc0550026009c2c3801b166e11cc021401b802614d459d85e70939003e002800b0012003c00d87b10cbe0024002801d06b21ec41f68ae6803b1ec4053401b801e137400e80130696162c00d400f8b6a01540098027061614d42c6800f050e089c5a9401b814e11d429a84071501001600280a2802f14d45a240058176001401640158a6a2b72002c015166a005c00a80090016001429a8c9d178a006c1738c9880370024120801917ea018c00482410d8a062c0e78409058e029200cc40304f2060434f40158012002c002801500aa00642d8814b003609045e783a30b16139c541401980aa004c004802b00321f1c12082e310c2252c0e9816103661a6c57c815f169d00665ec8403002600dc00c84348057004c2c58b5914d6008401540198b1612c200ac0090016005c0028055002a16c40a5801b048214d45e683a30b16139c54040158012005429a8b5300321f1c1208979052a102457b8063014900662018013006e006421a401580aa004c29a80150056100c1ff80210dae00c413c847703aa01bc4f040318b162b2200ac05500122f4c6618241002a0a6c0108ac480471f1c1208979052a10243808206800b001459a8055004e0c1400983cf0a6a32642d884590b1a15546494005804e004c02a866f19960014678846f073e008c01885b100362d3a018c70700261ca416f8b588047009c00980550cde332c0028cf1073e11bc383872905be14d45a985b11696006e2aa80fe802f002c00480ab002e006c018802306962e82018c34b178d008e009834b0b161b34258802b17b1006e055801b0696108a00dc01b003b0d2c32f401b8aae10e41a580130a6a2f4c01580198042162c07b40178aae02ac2da83050026009c02a846f0b1a1ca4383800f00320b7c00b8bfd0256301200cc3d9192d005e01380550cda00ac073822f040a072465d812b1981003e02a83cf086214d40ab822f0b462fd45ff812b17f5002e00580890a72002e005800f0102012c019400f802e002c007858b0169005e0de800b801600740058201012d005613c84770cea35a43b9859e801703ac10084f9002a005c2c582010032002c0ef84730a6a101c555401998fa31bc64285d51559005e284803d0a4a07cc312834d019600c42448155055d005600d8009002a2c7c2da801707da0d2c00c8415176d0066011864302d62c8a00ac0090b6a012c2bd803b0696006401c803f002a324a01fc2e908cd00ee004834b0b6a036a01ccc89020e321a00dc55700120c142da83d911ee0d2c00d8c6318ca041c5da401b80120a0c18283d90aae16d447b8459069602ac04880e703220bb40cd830d030e09a40e1801b035a1b5c0478925016900a602b83ad005219e40eb811e8037014c57840098176006c343801b15fa0104004801b007200ec057803f008a2c2201fc03f16d90116581847300ed00fe09e831a80772c242ca82b3001a00ec01081dc80770acc0068063039218c42438a7b045e062c4bc82c705a6103404f81128073006c568801b1612006c004813900720084100814903b900e60008a9314da2a5c543827308ee07243098a988013006c0048b0e806b30d45b880f1152d006e00d8b1300362b5c01c8035053608bc28681c3090d00d601c801b006a298a01cc01b00122cda00dc01b0ca500de39487070665006e00d802d805a2b7201ac021001e015401d401b801200d400d803700aa00e400780210077139c0224039806a006c066858b157900de0668cae803700d42c58037015e09d420d86d50d7e183c67586cf19e21b5c39381c900aa07ec39884e70422084c117818b031225e40c682b70402006c0098ce30a6a00e431881b1047220bc49084270de634f44b04037801207e201ac009006e010401a801316ae09d402a803b045e062c0e18d0b004229a201ac03504ea010402a803b045e062c0e181ad0dae139c1008aaa806b) (ReplayFast.packedGroup 1 0xe5c00180050002001a002c00104aa000408486870b160004084868700022c14006800b000a0004004800f152e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23419 : (runProg 6 (evenMask 217) (s23419,get4 s23419 0) p23419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h83 h85 h116 h119 h123
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s23419 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5141,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1284,Z6532,Z1284,Z1284⟩,⟨Z2136,(R (R Z7484 u119 119) u123 123),Z2136,Z2136⟩,(R u116 Z3093 116)⟩,⟨⟨(R Z347 u67 67),Z5455,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1504,(R Z6775 u119 119),Z1504,Z1504⟩,⟨Z2327,(R Z7766 u123 123),Z2327,Z2327⟩,Z3335⟩,⟨⟨Z633,Z5746,Z633,Z633⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6950 u6 6) u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2478 112),Z3632⟩,⟨⟨(R Z934 u81 81),(R (R Z6044 u6 6) u70 70),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1922,Z7132,Z1922,Z1922⟩,Z2783,Z3879⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5197,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1340,(R Z6594 u123 123),Z1340,Z1340⟩,⟨(R u74 Z2180 74),(R Z7542 u119 119),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3153⟩,⟨⟨(R u74 Z497 74),Z5486,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1533 32),(R Z6835 u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),(R Z7796 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3436⟩,⟨⟨(R Z694 u10 10),Z5813,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1758,(R (R Z6993 u6 6) u70 70),Z1758,Z1758⟩,(R u116 (R u113 Z2549 113) 116),Z3699⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),(R (R (R Z6088 u6 6) u70 70) u119 119),(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨(R Z1972 u70 70),(R Z7305 u123 123),(R Z1972 u70 70),(R Z1972 u70 70)⟩,(R Z2865 u52 52),Z4763⟩⟩,⟨⟨⟨Z185,Z5262,Z185,Z185⟩,⟨(R u83 Z1400 83),(R Z6676 u119 119),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R Z2236 u123 123),(R Z7695 u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3207⟩,⟨⟨Z519,Z5538,Z519,Z519⟩,⟨(R u32 Z1578 32),(R Z6861 u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),(R (R Z7849 u119 119) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3488⟩,⟨⟨Z761,Z5869,Z761,Z761⟩,⟨Z1822,(R (R Z7015 u6 6) u70 70),Z1822,Z1822⟩,(R u116 Z2672 116),Z3762⟩,⟨⟨(R Z1147 u70 70),Z6284,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z2024 u119 119),Z7362,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2962,Z5001⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5309,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1451 96),(R (R Z6721 u6 6) u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R Z7732 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z565,Z5701,Z565,Z565⟩,⟨(R u32 Z1642 32),(R (R Z6918 u6 6) u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2435 112),Z3557⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5997,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1866,Z7058,Z1866,Z1866⟩,Z2750,Z3860⟩,⟨⟨(R u96 Z1229 96),Z6364,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z7403,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2996,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5146,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1304 u73 73) u81 81),(R Z6556 u119 119),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2162 u10 10),Z7517,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3109⟩,⟨⟨(R Z352 u67 67),Z5459,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1513 u85 85),Z6784,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2333,(R Z7772 u119 119),Z2333,Z2333⟩,Z3384⟩,⟨⟨(R Z640 u9 9),Z5750,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1712,(R (R (R Z6955 u6 6) u70 70) u119 119),Z1712,Z1712⟩,(R u112 Z2482 112),Z3651⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R Z6060 u6 6) u70 70),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1927,(R Z7141 u119 119),Z1927,Z1927⟩,(R u51 Z2792 51),Z4148⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5217,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u74 Z1352 74),Z6612,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2193,(R Z7550 u123 123),Z2193,Z2193⟩,Z3157⟩,⟨⟨(R u74 Z501 74),Z5492,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1547 96),Z6843,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),(R Z7810 u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3446⟩,⟨⟨(R u74 Z716 74),Z5834,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1762,(R (R Z7000 u6 6) u70 70),Z1762,Z1762⟩,(R u113 Z2553 113),Z3706⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R Z6098 u6 6) u70 70),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1987,(R Z7316 u119 119),Z1987,Z1987⟩,(R u116 Z2885 116),Z4848⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5266,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1419 32),Z6688,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2241 u123 123),Z7704,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3228⟩,⟨⟨Z531,Z5586,Z531,Z531⟩,⟨(R u96 Z1601 96),(R Z6880 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2404 48),Z3496⟩,⟨⟨Z772,(R (R Z5879 u6 6) u70 70),Z772,Z772⟩,⟨Z1845,(R (R (R Z7020 u6 6) u70 70) u123 123),Z1845,Z1845⟩,(R u116 (R Z2676 u115 115) 116),Z3816⟩,⟨⟨(R u21 Z1164 21),Z6296,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2028 u119 119),(R Z7373 u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R (R Z2970 u50 50) u57 57),Z5057⟩⟩,⟨⟨⟨Z308,Z5414,Z308,Z308⟩,⟨Z1466,(R (R (R Z6727 u6 6) u70 70) u119 119),Z1466,Z1466⟩,⟨(R u112 Z2286 112),Z7740,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3317⟩,⟨⟨(R u74 Z593 74),Z5707,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1647 96),(R (R (R Z6928 u6 6) u70 70) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2462 48),Z3564⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6014 u119 119),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7078 u119 119),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2763,Z3864⟩,⟨⟨(R u96 Z1238 96),(R Z6386 u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z7410,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3005,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5173,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1309,Z6572,Z1309,Z1309⟩,⟨Z2168,Z7523,Z2168,Z2168⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z378,Z5463,Z378,Z378⟩,⟨(R Z1517 u85 85),Z6798,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2340,(R Z7780 u123 123),Z2340,Z2340⟩,Z3395⟩,⟨⟨Z653,Z5788,Z653,Z653⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6982 u6 6) u70 70),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u112 Z2487 112),Z3665⟩,⟨⟨(R Z1015 u52 52),(R (R Z6067 u6 6) u70 70),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1950 u6 6),(R Z7165 u123 123),(R Z1950 u6 6),(R Z1950 u6 6)⟩,Z2797,Z4348⟩⟩,⟨⟨⟨Z152,Z5230,Z152,Z152⟩,⟨Z1372,(R Z6624 u123 123),Z1372,Z1372⟩,⟨Z2205,(R Z7561 u119 119),Z2205,Z2205⟩,Z3176⟩,⟨⟨(R u74 Z505 74),Z5502,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1558 96),Z6849,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R Z7815 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3452⟩,⟨⟨Z736,Z5852,Z736,Z736⟩,⟨(R u51 Z1782 51),(R (R (R Z7005 u6 6) u70 70) u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u113 Z2557 113),Z3716⟩,⟨⟨(R u21 Z1096 21),Z6160,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1997,(R Z7349 u119 119),Z1997,Z1997⟩,(R u113 Z2928 113),Z4903⟩⟩,⟨⟨⟨Z194,Z5287,Z194,Z194⟩,⟨(R u32 Z1430 32),(R Z6704 u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z7711,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R (R Z3258 u119 119) u123 123)⟩,⟨⟨Z544,Z5649,Z544,Z544⟩,⟨(R u96 Z1605 96),(R (R Z6887 u6 6) u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2410 48),Z3519⟩,⟨⟨Z777,Z5951,Z777,Z777⟩,⟨(R u116 Z1850 116),(R (R Z7030 u6 6) u70 70),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2680 116),Z3829⟩,⟨⟨(R u32 Z1203 32),Z6332,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),Z7391,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2984,Z5061⟩⟩,⟨⟨⟨Z321,Z5427,Z321,Z321⟩,⟨(R u21 Z1480 21),Z6743,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2306,(R Z7750 u119 119),Z2306,Z2306⟩,Z3322⟩,⟨⟨Z618,Z5723,Z618,Z618⟩,⟨(R u96 Z1651 96),(R (R Z6936 u6 6) u70 70),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2468 48),Z3613⟩,⟨⟨Z920,(R Z6022 u123 123),Z920,Z920⟩,⟨Z1905,(R Z7091 u119 119),Z1905,Z1905⟩,Z2774,Z3870⟩,⟨⟨(R u96 Z1247 96),(R Z6394 u123 123),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7449 u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u51 Z3017 51),Z5110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5185,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1333 u10 10),(R Z6586 u119 119),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2172 74),(R Z7535 u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3138⟩,⟨⟨(R Z403 u70 70),Z5478,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1522 32),(R Z6804 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2344,(R Z7791 u119 119),Z2344,Z2344⟩,Z3427⟩,⟨⟨(R Z669 u73 73),Z5807,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1753,(R (R (R Z6988 u6 6) u70 70) u119 119),Z1753,Z1753⟩,(R u113 Z2515 113),Z3672⟩,⟨⟨(R u83 Z1021 83),(R (R Z6076 u6 6) u70 70),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1956,(R Z7169 u119 119),Z1956,Z1956⟩,Z2807,Z4720⟩⟩,⟨⟨⟨Z180,Z5253,Z180,Z180⟩,⟨(R Z1385 u19 19),(R Z6646 u123 123),(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2224,(R Z7566 u123 123),Z2224,Z2224⟩,Z3182⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5506,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1573 32),Z6855,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),(R Z7832 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3460⟩,⟨⟨Z740,Z5862,Z740,Z740⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7011 u6 6) u70 70),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u51 (R u49 Z2589 49) 51),Z3758⟩,⟨⟨Z1139,Z6268,Z1139,Z1139⟩,⟨Z2014,Z7357,Z2014,Z2014⟩,(R Z2942 u123 123),Z4926⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5304,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1444 96),(R (R Z6713 u6 6) u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),Z7726,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5671,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1632 32),(R (R Z6893 u6 6) u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2430 112),Z3525⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5968,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1856 116),(R (R (R Z7034 u6 6) u70 70) u123 123),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R Z2731 u85 85) u119 119),Z3842⟩,⟨⟨(R u32 Z1216 32),(R Z6344 u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R Z7395 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2991,Z5068⟩⟩,⟨⟨⟨Z334,Z5440,Z334,Z334⟩,⟨(R u21 Z1486 21),Z6747,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2315,(R Z7761 u123 123),Z2315,Z2315⟩,Z3327⟩,⟨⟨Z626,Z5733,Z626,Z626⟩,⟨(R u96 Z1655 96),(R (R (R Z6944 u6 6) u70 70) u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2474 112),Z3617⟩,⟨⟨Z928,(R (R Z6032 u6 6) u70 70),Z928,Z928⟩,⟨Z1912,Z7120,Z1912,Z1912⟩,Z2779,Z3875⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6516,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2131 u73 73),(R Z7466 u123 123),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3075,Z5133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5143,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1287,Z6542,Z1287,Z1287⟩,⟨Z2144,(R Z7485 u119 119),Z2144,Z2144⟩,(R Z3101 u123 123)⟩,⟨⟨(R Z348 u67 67),Z5456,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1505,(R Z6777 u123 123),Z1505,Z1505⟩,⟨Z2328,Z7767,Z2328,Z2328⟩,Z3337⟩,⟨⟨Z634,Z5747,Z634,Z634⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6951 u6 6) u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2479 112),Z3635⟩,⟨⟨(R u83 Z967 83),(R (R Z6046 u6 6) u70 70),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1923,(R Z7133 u119 119),Z1923,Z1923⟩,Z2784,Z3880⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5203,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u74 Z1341 74),(R Z6596 u123 123),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2182 74),(R Z7544 u123 123),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3154⟩,⟨⟨(R u74 Z498 74),Z5487,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1534 32),(R Z6837 u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),(R Z7799 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3437⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5814,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨Z1759,(R (R Z6996 u6 6) u70 70),Z1759,Z1759⟩,(R u116 (R u113 Z2550 113) 116),Z3701⟩,⟨⟨(R u116 Z1031 116),(R (R Z6090 u6 6) u70 70),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1974 u70 70),Z7310,(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R Z2866 u52 52),Z4773⟩⟩,⟨⟨⟨Z186,Z5263,Z186,Z186⟩,⟨(R u83 Z1403 83),Z6680,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R Z2238 u123 123),Z7696,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3208⟩,⟨⟨Z522,Z5541,Z522,Z522⟩,⟨(R u32 Z1582 32),(R Z6876 u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),(R Z7850 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3491⟩,⟨⟨Z763,Z5870,Z763,Z763⟩,⟨(R Z1839 u52 52),(R (R Z7017 u6 6) u70 70),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u116 Z2673 116),Z3763⟩,⟨⟨Z1148,(R Z6286 u123 123),Z1148,Z1148⟩,⟨Z2025,Z7365,Z2025,Z2025⟩,Z2965,Z5007⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5312,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1452 96),(R (R Z6722 u6 6) u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),Z7736,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z588 u10 10),Z5704,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1643 96),(R (R Z6921 u6 6) u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2436 112),Z3559⟩,⟨⟨Z883,Z5998,Z883,Z883⟩,⟨Z1871,Z7063,Z1871,Z1871⟩,Z2754,Z3861⟩,⟨⟨(R u96 Z1232 96),Z6368,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z7404,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2997,Z5077⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z5147,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R Z1305 u73 73) u81 81),(R Z6564 u123 123),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2164,(R Z7518 u119 119),Z2164,Z2164⟩,Z3115⟩,⟨⟨Z359,Z5460,Z359,Z359⟩,⟨(R Z1514 u85 85),Z6795,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2334,(R Z7774 u123 123),Z2334,Z2334⟩,Z3385⟩,⟨⟨(R Z643 u9 9),Z5751,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1723,(R (R Z6956 u6 6) u70 70),Z1723,Z1723⟩,(R u112 Z2483 112),Z3653⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R Z6062 u6 6) u70 70),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1929,(R Z7143 u123 123),Z1929,Z1929⟩,(R u51 Z2794 51),Z4172⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5220,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u74 Z1353 74),(R Z6616 u119 119),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2202,Z7551,Z2202,Z2202⟩,Z3158⟩,⟨⟨(R u74 Z502 74),Z5493,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1548 96),(R Z6844 u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R Z7812 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3447⟩,⟨⟨(R Z721 u70 70),Z5837,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1763,(R (R Z7001 u6 6) u70 70),Z1763,Z1763⟩,(R u113 Z2554 113),Z3708⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z6112,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1989,(R Z7318 u123 123),Z1989,Z1989⟩,(R Z2890 u119 119),Z4854⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5267,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1420 32),(R Z6692 u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),Z7707,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3234⟩,⟨⟨(R Z533 u9 9),Z5597,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1602 96),(R Z6881 u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2405 48),Z3510⟩,⟨⟨Z773,Z5926,Z773,Z773⟩,⟨Z1846,(R (R (R Z7027 u6 6) u70 70) u119 119),Z1846,Z1846⟩,(R u116 (R Z2677 u115 115) 116),Z3823⟩,⟨⟨(R u83 Z1180 83),Z6308,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R Z2029 u119 119),(R Z7375 u123 123),(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R (R Z2971 u50 50) u57 57),Z5058⟩⟩,⟨⟨⟨Z309,Z5417,Z309,Z309⟩,⟨(R u21 Z1474 21),(R (R (R Z6729 u6 6) u70 70) u123 123),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2295,Z7743,Z2295,Z2295⟩,Z3318⟩,⟨⟨(R u74 Z595 74),Z5712,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1648 96),(R (R (R Z6930 u6 6) u70 70) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2465 48),Z3566⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6016 u119 119),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1899,Z7085,Z1899,Z1899⟩,Z2768,Z3866⟩,⟨⟨(R u96 Z1242 96),(R Z6388 u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,Z7434,Z2083,Z2083⟩,(R u51 Z3007 51),Z5100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5178,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1312,Z6576,Z1312,Z1312⟩,⟨(R u74 Z2169 74),(R Z7527 u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R Z379 u6 6),Z5473,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R Z1518 u85 85),Z6799,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2341,(R Z7787 u119 119),Z2341,Z2341⟩,Z3397⟩,⟨⟨(R Z665 u73 73),Z5792,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6983 u6 6) u70 70),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u113 Z2507 113),Z3666⟩,⟨⟨(R u83 Z1017 83),(R (R Z6068 u6 6) u70 70),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1951,Z7166,Z1951,Z1951⟩,(R u51 Z2804 51),Z4448⟩⟩,⟨⟨⟨Z158,Z5236,Z158,Z158⟩,⟨Z1376,Z6636,Z1376,Z1376⟩,⟨Z2209,(R (R Z7562 u119 119) u123 123),Z2209,Z2209⟩,Z3179⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5503,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1559 96),(R Z6852 u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R Z7817 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3454⟩,⟨⟨Z737,Z5858,Z737,Z737⟩,⟨(R Z1787 u33 33),(R (R Z7006 u6 6) u70 70),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u113 Z2558 113),Z3733⟩,⟨⟨(R u21 Z1102 21),(R Z6164 u123 123),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2004,(R Z7351 u123 123),Z2004,Z2004⟩,(R u113 Z2936 113),Z4904⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5293,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1431 32),Z6708,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),(R Z7714 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3260 u123 123)⟩,⟨⟨Z545,Z5652,Z545,Z545⟩,⟨(R u96 Z1606 96),(R (R Z6890 u6 6) u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2411 48),Z3521⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z5954 u6 6) u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1851,(R (R (R Z7031 u6 6) u70 70) u119 119),Z1851,Z1851⟩,(R u113 Z2712 113),Z3830⟩,⟨⟨(R u32 Z1209 32),(R Z6334 u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),(R Z7392 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2985,Z5062⟩⟩,⟨⟨⟨Z326,Z5429,Z326,Z326⟩,⟨(R u21 Z1483 21),(R Z6744 u119 119),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2312,(R Z7752 u123 123),Z2312,Z2312⟩,Z3323⟩,⟨⟨Z620,Z5727,Z620,Z620⟩,⟨(R u96 Z1652 96),(R (R Z6937 u6 6) u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2471 48),Z3614⟩,⟨⟨Z921,(R Z6024 u123 123),Z921,Z921⟩,⟨Z1906,(R Z7093 u123 123),Z1906,Z1906⟩,Z2775,Z3871⟩,⟨⟨Z1254,(R Z6396 u123 123),Z1254,Z1254⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7452,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u51 Z3019 51),Z5116⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5186,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1335,(R Z6588 u119 119),Z1335,Z1335⟩,⟨Z2176,Z7536,Z2176,Z2176⟩,Z3150⟩,⟨⟨Z404,Z5479,Z404,Z404⟩,⟨(R u32 Z1523 32),Z6805,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2345,(R (R Z7792 u119 119) u123 123),Z2345,Z2345⟩,Z3432⟩,⟨⟨(R Z670 u73 73),Z5809,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1755,(R (R (R Z6990 u6 6) u70 70) u123 123),Z1755,Z1755⟩,(R u113 Z2516 113),Z3675⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),(R (R Z6082 u6 6) u70 70),(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1958,(R Z7170 u123 123),Z1958,Z1958⟩,Z2840,Z4732⟩⟩,⟨⟨⟨Z182,Z5258,Z182,Z182⟩,⟨(R u83 Z1388 83),(R Z6648 u123 123),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2226,Z7688,Z2226,Z2226⟩,Z3184⟩,⟨⟨Z512,Z5507,Z512,Z512⟩,⟨(R u32 Z1574 32),Z6856,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),(R (R Z7844 u119 119) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3462⟩,⟨⟨Z746,Z5864,Z746,Z746⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z7012 u6 6) u70 70) u119 119),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u116 Z2666 116),Z3759⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z6276,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z2016,(R Z7358 u119 119),Z2016,Z2016⟩,Z2946,Z4932⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5305,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1445 96),(R (R Z6715 u6 6) u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R Z7727 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5679,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1633 32),(R (R Z6894 u6 6) u70 70),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2432 112),Z3533⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5992,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1858 116),(R (R Z7035 u6 6) u70 70),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2734,Z3849⟩,⟨⟨(R u32 Z1218 32),Z6346,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R Z7397 u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2993,Z5069⟩⟩,⟨⟨⟨Z336,Z5441,Z336,Z336⟩,⟨Z1498,Z6765,Z1498,Z1498⟩,⟨Z2317,(R Z7763 u119 119),Z2317,Z2317⟩,Z3328⟩,⟨⟨Z627,Z5743,Z627,Z627⟩,⟨(R u96 Z1656 96),(R (R Z6945 u6 6) u70 70),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2475 112),Z3618⟩,⟨⟨(R Z931 u81 81),(R (R Z6038 u6 6) u70 70),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1918,Z7123,Z1918,Z1918⟩,Z2780,Z3876⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6520 u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2133 u73 73),(R Z7479 u119 119),(R Z2133 u73 73),(R Z2133 u73 73)⟩,(R Z3077 u52 52),Z5137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5144,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1293,Z6552,Z1293,Z1293⟩,⟨(R Z2158 u10 10),(R Z7486 u123 123),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3105⟩,⟨⟨(R Z349 u67 67),Z5457,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1508,Z6778,Z1508,Z1508⟩,⟨Z2330,(R Z7768 u123 123),Z2330,Z2330⟩,Z3339⟩,⟨⟨Z638,Z5748,Z638,Z638⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6952 u6 6) u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2480 112),Z3639⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R Z6048 u6 6) u70 70),(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1924,(R Z7135 u123 123),Z1924,Z1924⟩,Z2785,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5211,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1342,Z6600,Z1342,Z1342⟩,⟨Z2183,Z7545,Z2183,Z2183⟩,Z3155⟩,⟨⟨(R u74 Z499 74),Z5490,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1535 32),Z6839,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),(R Z7801 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3439⟩,⟨⟨(R u74 Z703 74),Z5816,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1760,(R (R (R Z6997 u6 6) u70 70) u119 119),Z1760,Z1760⟩,(R u116 (R u113 Z2551 113) 116),Z3703⟩,⟨⟨(R u21 Z1044 21),(R (R Z6092 u6 6) u70 70),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1976 u70 70),Z7312,(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R u116 Z2878 116),Z4779⟩⟩,⟨⟨⟨Z187,Z5264,Z187,Z187⟩,⟨(R Z1409 u123 123),(R Z6684 u123 123),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R Z2239 u123 123),(R Z7701 u119 119),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3210⟩,⟨⟨Z529,Z5577,Z529,Z529⟩,⟨(R u96 Z1599 96),(R Z6878 u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),(R (R Z7851 u119 119) u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3493⟩,⟨⟨Z764,Z5871,Z764,Z764⟩,⟨(R Z1843 u52 52),(R (R (R Z7018 u6 6) u70 70) u119 119),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 Z2674 116),Z3764⟩,⟨⟨(R u21 Z1151 21),(R Z6288 u123 123),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2026 u119 119),(R Z7366 u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R (R Z2967 u50 50) u57 57),Z5053⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z5362,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u96 Z1456 96),(R (R Z6723 u6 6) u70 70),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),(R Z7737 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z590,Z5705,Z590,Z590⟩,⟨(R u96 Z1645 96),(R (R Z6922 u6 6) u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2457 48),Z3560⟩,⟨⟨Z894,Z6004,Z894,Z894⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7064 u119 119),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R (R Z2757 u50 50) u53 53),Z3862⟩,⟨⟨(R u96 Z1235 96),Z6372,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R Z7407 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2998,Z5083⟩⟩⟩,⟨⟨⟨⟨Z35,Z5152,Z35,Z35⟩,⟨(R (R Z1306 u73 73) u81 81),Z6566,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u74 Z2166 74),(R Z7520 u123 123),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3121⟩,⟨⟨Z360,Z5461,Z360,Z360⟩,⟨Z1515,Z6796,Z1515,Z1515⟩,⟨Z2338,Z7775,Z2338,Z2338⟩,Z3393⟩,⟨⟨(R Z644 u9 9),Z5752,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R Z1734 u33 33),(R (R (R Z6957 u6 6) u70 70) u123 123),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u112 Z2484 112),Z3656⟩,⟨⟨Z989,(R (R Z6064 u6 6) u70 70),Z989,Z989⟩,⟨Z1930,(R Z7148 u119 119),Z1930,Z1930⟩,Z2795,Z4236⟩⟩,⟨⟨⟨Z141,Z5221,Z141,Z141⟩,⟨Z1355,(R Z6621 u123 123),Z1355,Z1355⟩,⟨Z2203,(R Z7557 u119 119),Z2203,Z2203⟩,Z3163⟩,⟨⟨(R u74 Z503 74),Z5499,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1549 96),(R Z6846 u123 123),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R (R Z7813 u119 119) u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3449⟩,⟨⟨Z724,Z5848,Z724,Z724⟩,⟨Z1765,(R (R Z7002 u6 6) u70 70),Z1765,Z1765⟩,(R u113 Z2555 113),Z3710⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z6152,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1990,Z7319,Z1990,Z1990⟩,(R u113 Z2924 113),Z4863⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5272,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1425 32),(R (R Z6696 u119 119) u123 123),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R Z7708 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3235⟩,⟨⟨(R Z534 u9 9),Z5603,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1603 96),(R Z6883 u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2407 48),Z3514⟩,⟨⟨Z774,Z5934,Z774,Z774⟩,⟨(R u116 Z1847 116),(R (R Z7028 u6 6) u70 70),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 (R Z2678 u115 115) 116),Z3827⟩,⟨⟨(R u83 Z1191 83),Z6316,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u48 Z2032 48),(R Z7388 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2978,Z5059⟩⟩,⟨⟨⟨Z310,Z5420,Z310,Z310⟩,⟨Z1476,Z6734,Z1476,Z1476⟩,⟨Z2302,(R Z7744 u119 119),Z2302,Z2302⟩,Z3319⟩,⟨⟨(R u74 Z605 74),Z5720,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1649 96),(R (R Z6932 u6 6) u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2466 48),Z3572⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6018,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1900,Z7087,Z1900,Z1900⟩,Z2769,Z3868⟩,⟨⟨(R u96 Z1244 96),Z6390,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,(R Z7442 u123 123),Z2084,Z2084⟩,Z3009,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5183,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1316,Z6583,Z1316,Z1316⟩,⟨Z2170,(R Z7529 u123 123),Z2170,Z2170⟩,Z3132⟩,⟨⟨Z386,Z5476,Z386,Z386⟩,⟨(R u32 Z1520 32),Z6801,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2342,Z7788,Z2342,Z2342⟩,Z3399⟩,⟨⟨(R Z666 u73 73),Z5794,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1749,(R (R Z6984 u6 6) u70 70),Z1749,Z1749⟩,(R u113 Z2508 113),Z3668⟩,⟨⟨(R u83 Z1018 83),(R (R Z6070 u6 6) u70 70),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1953,(R Z7167 u119 119),Z1953,Z1953⟩,(R u51 Z2805 51),Z4512⟩⟩,⟨⟨⟨Z159,Z5242,Z159,Z159⟩,⟨(R Z1381 u19 19),(R Z6638 u119 119),(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2211,(R Z7563 u119 119),Z2211,Z2211⟩,Z3180⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5504,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1560 96),Z6853,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R (R Z7828 u119 119) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3455⟩,⟨⟨Z738,Z5859,Z738,Z738⟩,⟨Z1796,(R (R (R Z7007 u6 6) u70 70) u123 123),Z1796,Z1796⟩,(R u51 (R u49 Z2586 49) 51),Z3741⟩,⟨⟨(R Z1121 u6 6),Z6168,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2007,Z7353,Z2007,Z2007⟩,(R u113 Z2937 113),Z4910⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5298,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1432 32),(R Z6710 u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R Z7716 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R (R Z3262 u119 119) u123 123)⟩,⟨⟨Z548,Z5658,Z548,Z548⟩,⟨(R u32 Z1627 32),(R (R Z6891 u6 6) u70 70),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2428 112),Z3522⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z5956 u6 6) u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1852 116),(R (R (R (R Z7032 u6 6) u70 70) u119 119) u123 123),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u113 Z2713 113),Z3831⟩,⟨⟨(R u32 Z1210 32),(R Z6336 u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),(R (R Z7393 u119 119) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2988,Z5064⟩⟩,⟨⟨⟨Z329,Z5430,Z329,Z329⟩,⟨(R u21 Z1484 21),Z6745,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2313,(R Z7759 u119 119),Z2313,Z2313⟩,Z3325⟩,⟨⟨Z621,Z5728,Z621,Z621⟩,⟨(R u96 Z1653 96),(R (R Z6938 u6 6) u70 70),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2472 112),Z3615⟩,⟨⟨Z924,Z6026,Z924,Z924⟩,⟨Z1907,Z7094,Z1907,Z1907⟩,Z2776,Z3872⟩,⟨⟨Z1255,Z6398,Z1255,Z1255⟩,⟨Z2110,(R Z7457 u119 119),Z2110,Z2110⟩,Z3052,Z5122⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5189,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1338,Z6592,Z1338,Z1338⟩,⟨(R u74 Z2177 74),(R Z7537 u123 123),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3151⟩,⟨⟨(R Z405 u70 70),Z5480,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1531 32),Z6829,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2346,(R Z7793 u119 119),Z2346,Z2346⟩,Z3433⟩,⟨⟨Z671,Z5811,Z671,Z671⟩,⟨Z1756,(R (R Z6991 u6 6) u70 70),Z1756,Z1756⟩,(R u113 Z2518 113),Z3677⟩,⟨⟨(R u83 Z1023 83),(R (R Z6084 u6 6) u70 70),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1967,(R Z7172 u123 123),Z1967,Z1967⟩,Z2843,Z4751⟩⟩,⟨⟨⟨Z183,Z5259,Z183,Z183⟩,⟨(R u83 Z1394 83),Z6650,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2230,Z7689,Z2230,Z2230⟩,Z3189⟩,⟨⟨Z517,Z5508,Z517,Z517⟩,⟨(R u32 Z1575 32),(R Z6859 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),(R Z7846 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3465⟩,⟨⟨Z747,Z5865,Z747,Z747⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7013 u6 6) u70 70),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u116 Z2670 116),Z3760⟩,⟨⟨(R Z1143 u85 85),(R Z6278 u119 119),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2018,(R Z7360 u123 123),Z2018,Z2018⟩,Z2958,Z4955⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5306,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1446 96),(R (R Z6717 u6 6) u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R (R Z7728 u119 119) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5692,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1636 32),(R (R (R Z6897 u6 6) u70 70) u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2433 112),Z3553⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5994,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1860 116),(R (R (R Z7036 u6 6) u70 70) u123 123),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2748,Z3854⟩,⟨⟨(R u32 Z1219 32),Z6348,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z7400,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2994,Z5070⟩⟩,⟨⟨⟨Z340,Z5453,Z340,Z340⟩,⟨Z1499,Z6769,Z1499,Z1499⟩,⟨Z2318,(R (R Z7764 u119 119) u123 123),Z2318,Z2318⟩,Z3331⟩,⟨⟨Z628,Z5744,Z628,Z628⟩,⟨(R u96 Z1657 96),(R (R Z6948 u6 6) u70 70),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2476 112),Z3619⟩,⟨⟨(R Z932 u81 81),(R (R Z6040 u6 6) u70 70),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1919,(R Z7124 u119 119),Z1919,Z1919⟩,Z2781,Z3877⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6524,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2134 u73 73),(R Z7481 u123 123),(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R Z3078 u52 52),Z5138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5145,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z6554 u119 119),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2159 u10 10),Z7512,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3108⟩,⟨⟨(R Z351 u67 67),Z5458,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1511,Z6779,Z1511,Z1511⟩,⟨Z2332,Z7771,Z2332,Z2332⟩,Z3341⟩,⟨⟨(R Z639 u9 9),Z5749,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6954 u6 6) u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2481 112),Z3641⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R Z6058 u6 6) u70 70),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1925,Z7136,Z1925,Z1925⟩,Z2786,Z3886⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5213,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u74 Z1343 74),Z6604,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2189,(R Z7548 u119 119),Z2189,Z2189⟩,Z3156⟩,⟨⟨(R u74 Z500 74),Z5491,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1546 96),Z6840,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),(R Z7808 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3445⟩,⟨⟨(R u74 Z704 74),Z5833,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1761,(R (R (R Z6999 u6 6) u70 70) u123 123),Z1761,Z1761⟩,(R u116 (R u113 Z2552 113) 116),Z3704⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R (R Z6096 u6 6) u70 70) u123 123),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1977,Z7315,Z1977,Z1977⟩,(R u116 Z2879 116),Z4802⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5265,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1414 32),Z6686,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2240 u123 123),(R Z7703 u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3222⟩,⟨⟨Z530,Z5582,Z530,Z530⟩,⟨(R u96 Z1600 96),(R (R Z6879 u119 119) u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),(R Z7852 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3495⟩,⟨⟨Z765,Z5872,Z765,Z765⟩,⟨(R Z1844 u52 52),(R (R Z7019 u6 6) u70 70),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 (R Z2675 u115 115) 116),Z3810⟩,⟨⟨(R u21 Z1162 21),Z6292,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2027 u119 119),(R Z7368 u123 123),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R (R Z2968 u50 50) u57 57),Z5056⟩⟩,⟨⟨⟨Z300,Z5368,Z300,Z300⟩,⟨(R u96 Z1457 96),(R (R Z6724 u6 6) u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),(R Z7739 u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z591 u10 10),Z5706,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1646 96),(R (R Z6927 u6 6) u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2461 48),Z3561⟩,⟨⟨(R Z904 u17 17),Z6012,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7066 u123 123),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R (R Z2759 u50 50) u53 53),Z3863⟩,⟨⟨(R u96 Z1236 96),Z6384,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R Z7409 u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u51 Z3004 51),Z5091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5160,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,Z6568,Z1307,Z1307⟩,⟨Z2167,Z7521,Z2167,Z2167⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨(R Z377 u6 6),Z5462,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R Z1516 u85 85),Z6797,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2339,(R Z7778 u119 119),Z2339,Z2339⟩,Z3394⟩,⟨⟨Z647,Z5785,Z647,Z647⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6958 u6 6) u70 70),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u112 Z2485 112),Z3661⟩,⟨⟨(R (R Z1014 u19 19) u52 52),(R (R Z6066 u6 6) u70 70),(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R Z1948 u6 6),(R Z7163 u119 119),(R Z1948 u6 6),(R Z1948 u6 6)⟩,Z2796,Z4292⟩⟩,⟨⟨⟨Z146,Z5224,Z146,Z146⟩,⟨Z1360,(R Z6623 u123 123),Z1360,Z1360⟩,⟨Z2204,(R Z7559 u123 123),Z2204,Z2204⟩,Z3175⟩,⟨⟨(R u74 Z504 74),Z5501,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1556 96),Z6848,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R Z7814 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3451⟩,⟨⟨Z735,Z5849,Z735,Z735⟩,⟨(R u51 Z1773 51),(R (R Z7004 u6 6) u70 70),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u113 Z2556 113),Z3715⟩,⟨⟨Z1095,(R Z6156 u119 119),Z1095,Z1095⟩,⟨Z1993,Z7343,Z1993,Z1993⟩,(R u113 Z2927 113),Z4900⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5280,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1426 32),(R Z6700 u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z7710 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3236⟩,⟨⟨(R Z538 u9 9),Z5607,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1604 96),(R (R Z6885 u6 6) u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2408 48),Z3517⟩,⟨⟨Z775,Z5943,Z775,Z775⟩,⟨Z1848,(R (R (R Z7029 u6 6) u70 70) u123 123),Z1848,Z1848⟩,(R u116 (R Z2679 u115 115) 116),Z3828⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6318,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2044 48),(R Z7390 u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2979,Z5060⟩⟩,⟨⟨⟨Z317,Z5423,Z317,Z317⟩,⟨(R u21 Z1477 21),Z6738,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2305,(R Z7746 u123 123),Z2305,Z2305⟩,Z3321⟩,⟨⟨Z616,Z5721,Z616,Z616⟩,⟨(R u96 Z1650 96),(R (R Z6935 u6 6) u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2467 48),Z3578⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6020,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1901,Z7090,Z1901,Z1901⟩,Z2770,Z3869⟩,⟨⟨(R u96 Z1245 96),Z6392,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7443,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u51 Z3016 51),Z5104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5184,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1330 u10 10),Z6584,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2171 74),Z7534,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3133⟩,⟨⟨(R Z401 u70 70),Z5477,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u32 Z1521 32),(R Z6802 u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2343,(R Z7789 u123 123),Z2343,Z2343⟩,Z3424⟩,⟨⟨(R Z667 u73 73),Z5803,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1750,(R (R Z6987 u6 6) u70 70),Z1750,Z1750⟩,(R u113 Z2509 113),Z3670⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),(R (R Z6074 u6 6) u70 70),(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z1955,(R (R Z7168 u119 119) u123 123),Z1955,Z1955⟩,(R u51 Z2806 51),Z4536⟩⟩,⟨⟨⟨Z161,Z5247,Z161,Z161⟩,⟨(R Z1382 u19 19),(R Z6640 u119 119),(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2217,(R Z7564 u123 123),Z2217,Z2217⟩,Z3181⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5505,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1572,(R Z6854 u123 123),Z1572,Z1572⟩,⟨(R u112 Z2376 112),(R Z7829 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3456⟩,⟨⟨Z739,Z5860,Z739,Z739⟩,⟨(R Z1812 u115 115),(R (R Z7008 u6 6) u70 70),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u51 (R u49 Z2587 49) 51),Z3756⟩,⟨⟨Z1134,Z6260,Z1134,Z1134⟩,⟨Z2010,Z7354,Z2010,Z2010⟩,(R u113 Z2939 113),Z4916⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5303,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1440 96),(R Z6712 u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R Z7723 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3264⟩,⟨⟨Z557,Z5662,Z557,Z557⟩,⟨(R u32 Z1628 32),(R (R Z6892 u6 6) u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2429 112),Z3524⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5958,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1854 116),(R (R (R Z7033 u6 6) u70 70) u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u113 Z2724 113),Z3832⟩,⟨⟨(R u32 Z1215 32),Z6340,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R Z7394 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2989,Z5066⟩⟩,⟨⟨⟨Z330,Z5432,Z330,Z330⟩,⟨Z1485,(R Z6746 u123 123),Z1485,Z1485⟩,⟨Z2314,Z7760,Z2314,Z2314⟩,Z3326⟩,⟨⟨Z622,Z5731,Z622,Z622⟩,⟨(R u96 Z1654 96),(R (R (R Z6942 u6 6) u70 70) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2473 112),Z3616⟩,⟨⟨Z927,(R (R Z6030 u6 6) u70 70),Z927,Z927⟩,⟨Z1911,Z7118,Z1911,Z1911⟩,Z2778,Z3874⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z6400,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2121,(R Z7464 u119 119),Z2121,Z2121⟩,Z3056,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5192,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u74 Z1339 74),(R Z6593 u123 123),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2179,Z7539,Z2179,Z2179⟩,Z3152⟩,⟨⟨(R u74 Z496 74),Z5484,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1532 32),Z6831,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2347,(R Z7794 u123 123),Z2347,Z2347⟩,Z3434⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z5812,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨Z1757,(R (R Z6992 u6 6) u70 70),Z1757,Z1757⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3697⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),(R (R (R Z6086 u6 6) u70 70) u119 119),(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1971,(R Z7303 u119 119),Z1971,Z1971⟩,Z2864,Z4757⟩⟩,⟨⟨⟨Z184,Z5261,Z184,Z184⟩,⟨(R u83 Z1397 83),Z6652,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2233,(R Z7693 u119 119),Z2233,Z2233⟩,Z3206⟩,⟨⟨Z518,Z5534,Z518,Z518⟩,⟨(R u32 Z1576 32),Z6860,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),(R Z7848 u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3467⟩,⟨⟨Z749,Z5868,Z749,Z749⟩,⟨Z1818,(R (R (R Z7014 u6 6) u70 70) u123 123),Z1818,Z1818⟩,(R u116 Z2671 116),Z3761⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z6280 u119 119),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2021,Z7361,Z2021,Z2021⟩,Z2959,Z4957⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5308,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1450 96),(R (R Z6720 u6 6) u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),(R Z7729 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5697,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1638 32),(R (R (R Z6899 u6 6) u70 70) u123 123),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2434 112),Z3555⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5996,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1863 116),Z7054,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2749,Z3859⟩,⟨⟨(R u32 Z1221 32),Z6362,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z7401,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2995,Z5071⟩⟩,⟨⟨⟨Z346,Z5454,Z346,Z346⟩,⟨Z1502,Z6774,Z1502,Z1502⟩,⟨Z2326,(R Z7765 u119 119),Z2326,Z2326⟩,Z3333⟩,⟨⟨Z632,Z5745,Z632,Z632⟩,⟨(R u96 Z1658 96),(R (R Z6949 u6 6) u70 70),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2477 112),Z3620⟩,⟨⟨(R Z933 u81 81),(R (R Z6042 u6 6) u70 70),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1920,(R Z7126 u123 123),Z1920,Z1920⟩,Z2782,Z3878⟩,⟨⟨Z1281,(R Z6528 u123 123),Z1281,Z1281⟩,⟨(R Z2135 u73 73),(R Z7483 u119 119),(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R u116 Z3092 116),Z5139⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23419 ok23419)
