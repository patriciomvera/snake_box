import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s16034 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 891787497708011528) (lf 2113540) (lf 2113540)) (node (lf 855787295844221082) (lf 115459727441994) (lf 855787295844221082) (lf 855787295844221082)) (lf 1693423836756377656) (lf 7600977379558972555294)) (node (node (lf 10182836931263069331460) (lf 7305712370893166362636) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 14362984647) (lf 134152364867634) (lf 14362984647) (lf 14362984647)) (lf 3408153) (lf 9372081008709192351820)) (node (node (lf 99517413531813) (lf 82471559544852) (lf 99517413531813) (lf 99517413531813)) (lf 134155184308437) (lf 3318163) (lf 90170759233558)) (node (node (lf 16174686381) (lf 801723202010497046) (lf 16174686381) (lf 16174686381)) (lf 8523604055) (lf 7600977371862391160848) (lf 141300532625478))) (node (node (node (lf 110512261243017) (lf 74774173270024) (lf 110512261243017) (lf 110512261243017)) (node (lf 16980091067) (lf 801732000519438374) (lf 16980091067) (lf 16980091067)) (lf 16980549821) (lf 7600977387255553949740)) (node (node (lf 1253401) (lf 90169483100174) (lf 1253401) (lf 1253401)) (node (lf 1679437) (lf 134154512449618) (lf 1679437) (lf 1679437)) (lf 3326247) (lf 141296371138568)) (node (node (lf 1333096279248805896) (lf 801731996492808212) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 5973401673) (lf 3506545) (lf 141298385584166)) (node (node (lf 134702322573477) (lf 134151425703962) (lf 134702322573477) (lf 134702322573477)) (lf 2105567) (lf 9371927857734559154200) (lf 630578717441228808))) (node (node (node (lf 9887797121270329483268) (lf 76970780164108) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 516145) (lf 134151559659558) (lf 516145) (lf 516145)) (lf 3195139) (lf 8855419035764380090414)) (node (node (lf 14698143899) (lf 90169483542542) (lf 14698143899) (lf 14698143899)) (lf 122059751022790) (lf 3375425) (lf 945832893064945676)) (node (node (lf 26941055131661) (lf 97863917256724) (lf 26941055131661) (lf 26941055131661)) (lf 67626206978123) (lf 3506557) (lf 91270270238758)) (node (node (lf 12282388647) (lf 1098987171064889370) (lf 12282388647) (lf 12282388647)) (lf 136355549610152) (lf 7527055294175667142684) (lf 801715503818244104))) (node (node (node (lf 927837191354318991) (lf 945846091097194508) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 696393) (lf 134154512121898) (lf 696393) (lf 696393)) (lf 3211529) (lf 8043708259921224646714)) (node (node (lf 86441664369572614550798358) (lf 134149948391438) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 50033618231379) (lf 3260747) (lf 891801246435426318)) (node (node (lf 61026049777679) (lf 747687708163620886) (lf 61026049777679) (lf 61026049777679)) (lf 6241869901) (lf 8043492064049366286352) (lf 115457378631722)) (node (node (lf 16711622839) (lf 108862657577002) (lf 16711622839) (lf 16711622839)) (lf 1648379043718479918) (lf 9150566931048665137180) (lf 693629114372014088)))) (node (node (node (node (lf 1409392645) (lf 134149545738248) (lf 1409392645) (lf 1409392645)) (node (lf 103366643826842) (lf 115459727671378) (lf 103366643826842) (lf 103366643826842)) (lf 2039993) (lf 9150566932148176764958)) (node (node (lf 1237015) (lf 801717707673583628) (lf 1237015) (lf 1237015)) (node (lf 5436416009) (lf 945864780781600838) (lf 5436416009) (lf 5436416009)) (lf 3293467) (lf 9372081013107238862932)) (node (node (lf 12081004709) (lf 801725399422943252) (lf 12081004709) (lf 12081004709)) (lf 47834326425623) (lf 3473761) (lf 90170759266330)) (node (node (lf 168229171789875) (lf 134150485524502) (lf 168229171789875) (lf 168229171789875)) (lf 14967070927) (lf 9298140877041540218896) (lf 17248976970))) (node (node (node (lf 109962438312073) (lf 1098993766926794760) (lf 109962438312073) (lf 109962438312073)) (node (lf 4228341791) (lf 891803993067012134) (lf 4228341791) (lf 4228341791)) (lf 14093889002892771967038) (lf 9372026947921477763116)) (node (node (lf 84628054252200188107194376) (lf 78073513017358) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12249052440094493458444) (lf 3260715) (lf 141303619846152)) (node (node (lf 12416524455) (lf 134151558971412) (lf 12416524455) (lf 12416524455)) (lf 14564384981) (lf 3449251) (lf 97867541782578)) (node (node (lf 1098981675520925860) (lf 1098969578878582810) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 2105565) (lf 6862900449926877265948) (lf 7748263089678137262088))) (node (node (node (lf 112711552868493) (lf 6124994649384040972300) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564833) (lf 97863917256746) (lf 1564833) (lf 1564833)) (lf 3260675) (lf 9372080992216517935150)) (node (node (lf 51129237069845) (lf 90169483935758) (lf 51129237069845) (lf 51129237069845)) (lf 5436465229) (lf 3506497) (lf 134151224262668)) (node (node (lf 97318390243469) (lf 108859839004692) (lf 97318390243469) (lf 97318390243469)) (lf 67626072694859) (lf 6862873421732043227152) (lf 141298385141798)) (node (node (lf 12282290327) (lf 134150753959962) (lf 12282290327) (lf 12282290327)) (lf 2072781) (lf 9371765730346996776988) (lf 74774172827656))) (node (node (node (lf 26939175854089) (lf 7305658327697637818380) (lf 26939175854089) (lf 26939175854089)) (node (lf 696325) (lf 891810587720859698) (lf 696325) (lf 696325)) (lf 3326221) (lf 8855419042361449857082)) (node (node (lf 105014032031895) (lf 1098976175143141390) (lf 105014032031895) (lf 105014032031895)) (lf 185823505596499) (lf 3457359) (lf 141296774529038)) (node (node (lf 855780697969049742) (lf 90170020413462) (lf 855780697969049742) (lf 855780697969049742)) (lf 8389369941) (lf 7527055287578597376016) (lf 16375881770)) (node (node (lf 1531963) (lf 16375906346) (lf 1531963) (lf 1531963)) (lf 1974449) (lf 9372080982320913285148) (lf 801730902752641032)))) (node (node (node (node (lf 40133852274697) (lf 7748434226463977652232) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094124061) (lf 91264431505446) (lf 4094124061) (lf 4094124061)) (lf 69827243499579) (lf 9371765736944066543656)) (node (node (lf 1252047979033067543) (lf 76973196525580) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 14027399305) (lf 108859839332422) (lf 14027399305) (lf 14027399305)) (lf 3473693) (lf 9372081016405773746266)) (node (node (lf 161631833489447) (lf 11006197780) (lf 161631833489447) (lf 161631833489447)) (lf 14564384967) (lf 3211631) (lf 88521021407258)) (node (node (lf 12483723443) (lf 82471560265750) (lf 12483723443) (lf 12483723443)) (lf 17114587343) (lf 5829873772398985314328) (lf 17248977006))) (node (node (node (lf 1269903) (lf 134149546393608) (lf 1269903) (lf 1269903)) (node (lf 4228243487) (lf 91266847686694) (lf 4228243487) (lf 4228243487)) (lf 1056893) (lf 7896044228741662457902)) (node (node (lf 1269787) (lf 675618014397382670) (lf 1269787) (lf 1269787)) (lf 1695823) (lf 3457325) (lf 725162012774154252)) (node (node (lf 11342749833) (lf 4966400020) (lf 11342749833) (lf 11342749833)) (lf 14564368585) (lf 3219847) (lf 11006910538)) (node (node (lf 30239992635415) (lf 84667361738778) (lf 30239992635415) (lf 30239992635415)) (lf 2105553) (lf 8855148809891132719132) (lf 6124958618387998687240))) (node (node (node (lf 43432789811215) (lf 675616918106980364) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515681) (lf 945864778902454314) (lf 1515681) (lf 1515681)) (lf 3350935) (lf 9372080995515052818484)) (node (node (lf 85837127663781805736230924) (lf 747675608435441678) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 5436448841) (lf 3211591) (lf 141296773791758)) (node (node (lf 11611185293) (lf 115456103563284) (lf 11611185293) (lf 11611185293)) (lf 104576584825608357357895706) (lf 6420169578360718196752) (lf 141299189956650)) (node (node (lf 8120639543) (lf 84670583521306) (lf 8120639543) (lf 8120639543)) (lf 16174915757) (lf 9150422815860589019164) (lf 675614713715015688))) (node (node (node (lf 79724190736521) (lf 747674512145039372) (lf 79724190736521) (lf 79724190736521)) (node (lf 1468220762757857351) (lf 891810590942085170) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 3375377) (lf 9298239979323086733370)) (node (node (lf 270367) (lf 1098993767329447950) (lf 270367) (lf 270367)) (lf 14631469267) (lf 3277139) (lf 2818842644)) (node (node (lf 7583703085) (lf 747680004334469142) (lf 7583703085) (lf 7583703085)) (lf 16980353243) (lf 8043591143241168617488) (lf 97867340005426)) (node (node (lf 34638576115755) (lf 945853789289201714) (lf 34638576115755) (lf 34638576115755)) (lf 136355885252788) (lf 8043564129339985739806) (lf 90169081184264)))) (node (node (node (node (lf 9740205152083657170948) (lf 891787497976676360) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8389107757) (lf 91267652730918) (lf 8389107757) (lf 8389107757)) (lf 2072701) (lf 9371765739143089799212)) (node (node (lf 117658348617879) (lf 945832895749701644) (lf 117658348617879) (lf 117658348617879)) (node (lf 1486237360290627659) (lf 8188182602) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 3490079) (lf 88520216551438)) (node (node (lf 11678318759) (lf 115459727441940) (lf 11678318759) (lf 11678318759)) (lf 118211661586583) (lf 3408241) (lf 141297579835418)) (node (node (lf 33538661834773) (lf 891802896508174362) (lf 33538661834773) (lf 33538661834773)) (lf 729169) (lf 6862900447727854010392) (lf 16375619706))) (node (node (node (lf 42334217707533) (lf 90169348882444) (lf 42334217707533) (lf 42334217707533)) (node (lf 17114325179) (lf 1098993768940060710) (lf 17114325179) (lf 17114325179)) (lf 2105597) (lf 9371864819434403758126)) (node (node (lf 50031738740763) (lf 747687707626749966) (lf 50031738740763) (lf 50031738740763)) (lf 61028197556239) (lf 3309875) (lf 747686058225090572)) (node (node (lf 163830319906859) (lf 8187625492) (lf 163830319906859) (lf 163830319906859)) (lf 16711884953) (lf 3342715) (lf 91270269976614)) (node (node (lf 12416639127) (lf 801725401033752602) (lf 12416639127) (lf 12416639127)) (lf 16644964552) (lf 6862963500321660567580) (lf 675614712372822024))) (node (node (node (lf 1216014783430656015) (lf 90169349062668) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 2105505) (lf 115454224449578) (lf 2105505) (lf 2105505)) (lf 3514795) (lf 9372080996614564446262)) (node (node (lf 17044242358287) (lf 747675611656667150) (lf 17044242358287) (lf 17044242358287)) (lf 7583965201) (lf 3342663) (lf 78068144414734)) (node (node (lf 25841409253391) (lf 8188182548) (lf 25841409253391) (lf 25841409253391)) (lf 122060556427418) (lf 9371648630159615164432) (lf 10805133354)) (node (node (lf 8120639513) (lf 91270471565350) (lf 8120639513) (lf 8120639513)) (lf 69826572574767) (lf 8043699236229295472668) (lf 675614718278418440))) (node (node (node (lf 15944596496389) (lf 945832893065019404) (lf 15944596496389) (lf 15944596496389)) (node (lf 118211393167559) (lf 97864722759730) (lf 118211393167559) (lf 118211393167559)) (lf 3178773) (lf 9372081006510169096264)) (node (node (lf 1319071) (lf 90170019987476) (lf 1319071) (lf 1319071)) (lf 12544200349672429731860) (lf 3359063) (lf 10805428244)) (node (node (lf 11879702701) (lf 891795194289405974) (lf 11879702701) (lf 11879702701)) (lf 6376087631) (lf 7896044212248988041232) (lf 141303620190258)) (node (node (lf 67623924949019) (lf 945864784405479494) (lf 67623924949019) (lf 67623924949019)) (lf 17047683254) (lf 8855274911780210950174) (lf 747672312316477448))))) (node (node (node (node (node (lf 872488965) (lf 74771757088776) (lf 872488965) (lf 872488965)) (node (lf 104466222637234) (lf 11006754890) (lf 104466222637234) (lf 104466222637234)) (lf 1693423836756377656) (lf 8043699237328807100446)) (node (node (lf 10182981046451145187332) (lf 801717704452358156) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1646665) (lf 97864723054642) (lf 1646665) (lf 1646665)) (lf 3490073) (lf 9298140911126400680014)) (node (node (lf 98967590600869) (lf 90170288455700) (lf 98967590600869) (lf 98967590600869)) (lf 1761367) (lf 3375457) (lf 88520752709654)) (node (node (lf 1466419) (lf 891795196973989910) (lf 1466419) (lf 1466419)) (lf 6376054815) (lf 9371864802941729341456) (lf 10805428298))) (node (node (node (lf 92369178460297) (lf 134149546000392) (lf 92369178460297) (lf 92369178460297)) (node (lf 12685058221) (lf 801732001324744742) (lf 12685058221) (lf 12685058221)) (lf 1153060609204125884) (lf 8855419034664868462636)) (node (node (lf 13745439023113) (lf 747675606019375118) (lf 13745439023113) (lf 13745439023113)) (node (lf 5436448843) (lf 16375562350) (lf 5436448843) (lf 5436448843)) (lf 3424553) (lf 725162012505718792)) (node (node (lf 101716168335525) (lf 891803990382395412) (lf 101716168335525) (lf 101716168335525)) (lf 8120901719) (lf 3252619) (lf 11006197793)) (node (node (lf 134702591025317) (lf 90170289242138) (lf 134702591025317) (lf 134702591025317)) (lf 1826977) (lf 9372026936926361485336) (lf 6567671468958578475016))) (node (node (node (lf 9887797121271134789636) (lf 945832893064839180) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 499761) (lf 891810587452260394) (lf 499761) (lf 499761)) (lf 3219847) (lf 9298140893534214635566)) (node (node (lf 14698373275) (lf 945846091231412238) (lf 14698373275) (lf 14698373275)) (lf 999913480378695822) (lf 3408193) (lf 945832896219463692)) (node (node (lf 33538124898317) (lf 97864722563092) (lf 33538124898317) (lf 33538124898317)) (lf 67626206978075) (lf 3359103) (lf 141298384846886)) (node (node (lf 12282388631) (lf 891797396802551834) (lf 12282388631) (lf 12282388631)) (lf 2072817) (lf 7600842270470639566876) (lf 891787497707831304))) (node (node (node (lf 1187857) (lf 90169349619724) (lf 1187857) (lf 1187857)) (node (lf 598021) (lf 115456908869674) (lf 598021) (lf 598021)) (lf 3293449) (lf 9298086856935755857978)) (node (node (lf 86441664369572614550798350) (lf 78073513197582) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1522266157846528083) (lf 3293515) (lf 88520216100878)) (node (node (lf 855780697969049742) (lf 90170020151318) (lf 855780697969049742) (lf 855780697969049742)) (lf 8389369947) (lf 6420241635954756255760) (lf 141301337702442)) (node (node (lf 12416622761) (lf 11006459946) (lf 12416622761) (lf 12416622761)) (lf 1648386740299874350) (lf 9298140883638609985564) (lf 693629116787933192)))) (node (node (node (node (lf 106501) (lf 74774978314248) (lf 106501) (lf 106501)) (node (lf 104466155454618) (lf 115459727769682) (lf 104466155454618) (lf 104466155454618)) (lf 69827377979483) (lf 9298140884738121613342)) (node (node (lf 47830836387863) (lf 891789699415851020) (lf 47830836387863) (lf 47830836387863)) (node (lf 5973286921) (lf 1098993771087544390) (lf 5973286921) (lf 5973286921)) (lf 3326235) (lf 9372026971011221946454)) (node (node (lf 1368103) (lf 84667361607700) (lf 1368103) (lf 1368103)) (lf 12617996333166656897046) (lf 3490145) (lf 747686059164614682)) (node (node (lf 168229171806259) (lf 82471559970838) (lf 168229171806259) (lf 168229171806259)) (lf 17114587355) (lf 9371927853336512643088) (lf 10805526602))) (node (node (node (lf 900812294652559497) (lf 945830696726446088) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8523341883) (lf 1098987171870195750) (lf 8523341883) (lf 8523341883)) (lf 140754602934462) (lf 9372080991117006307372)) (node (node (lf 972878685320454294) (lf 738672811790483470) (lf 972878685320454294) (lf 972878685320454294)) (lf 14027432077) (lf 3309867) (lf 725157614727577612)) (node (node (lf 11342766217) (lf 91267652698132) (lf 11342766217) (lf 11342766217)) (lf 14564384969) (lf 3473785) (lf 141300533067846)) (node (node (lf 1499191) (lf 747682208726433818) (lf 1499191) (lf 1499191)) (lf 1810593) (lf 7526983236581629083676) (lf 630578722004631560))) (node (node (node (lf 918828892453732493) (lf 675616912738271244) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 2105535) (lf 134152364376106) (lf 2105535) (lf 2105535)) (lf 3293443) (lf 8043618184630142189620)) (node (node (lf 51129237069837) (lf 747675606287958030) (lf 51129237069837) (lf 51129237069837)) (lf 5436465225) (lf 3522881) (lf 141303619878924)) (node (node (lf 11879686309) (lf 7382581268) (lf 11879686309) (lf 11879686309)) (lf 50033349713947) (lf 7526956208386795044880) (lf 141303620091942)) (node (node (lf 7010591510958326464662) (lf 84670583226394) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2072749) (lf 7527109337371195686940) (lf 134149545558024))) (node (node (node (lf 82209907429036952849072140) (lf 747674508923813900) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1459212463857270788) (lf 7748524321546269409330) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 3211535) (lf 9150566947541339553850)) (node (node (lf 8191075032088930599054) (lf 801718807185211406) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 120410953392339) (lf 3162451) (lf 141303619895310)) (node (node (lf 3288719405) (lf 945846091768283158) (lf 3288719405) (lf 3288719405)) (lf 8389369933) (lf 7600842263873569800208) (lf 17248976938)) (node (node (lf 33539064422427) (lf 11006853162) (lf 33539064422427) (lf 33539064422427)) (lf 139104664330421) (lf 6862963501421172195358) (lf 891802895300214792)))) (node (node (node (node (lf 40134926082057) (lf 801715507845021704) (lf 40134926082057) (lf 40134926082057)) (node (lf 8389107771) (lf 945847186716180518) (lf 8389107771) (lf 8389107771)) (lf 1702429936701104186) (lf 9372026945722454507560)) (node (node (lf 118208171548823) (lf 134149814435852) (lf 118208171548823) (lf 118208171548823)) (node (lf 14564270217) (lf 134153707143238) (lf 14564270217) (lf 14564270217)) (lf 3490077) (lf 9372063014101892137072)) (node (node (lf 161631833538599) (lf 97867541135380) (lf 161631833538599) (lf 161631833538599)) (lf 119311441649815) (lf 3244399) (lf 945844442769276954)) (node (node (lf 12483739827) (lf 747687708432056346) (lf 12483739827) (lf 12483739827)) (lf 14966972575) (lf 6862891440528599253016) (lf 17247977582))) (node (node (node (lf 1155085) (lf 6124958620587021942796) (lf 1155085) (lf 1155085)) (node (lf 8523341855) (lf 134151559266342) (lf 8523341855) (lf 8523341855)) (lf 1056889) (lf 8043618181331607306286)) (node (node (lf 32437673631771) (lf 738675010813771790) (lf 32437673631771) (lf 32437673631771)) (lf 44535523139655) (lf 3195187) (lf 1157507577001721868)) (node (node (lf 32438747504683) (lf 115454224187412) (lf 32438747504683) (lf 32438747504683)) (lf 16711885013) (lf 3244411) (lf 17248321610)) (node (node (lf 101717107957927) (lf 945840589646413850) (lf 101717107957927) (lf 101717107957927)) (lf 1712289) (lf 9150296715071022415900) (lf 639585916695986184))) (node (node (node (lf 43433863553039) (lf 6567734521552385032204) (lf 43433863553039) (lf 43433863553039)) (node (lf 2105529) (lf 108859033698346) (lf 2105529) (lf 2105529)) (lf 3416479) (lf 9371864823832450269238)) (node (node (lf 990895282853224602) (lf 7748380186566983991310) (lf 990895282853224602) (lf 990895282853224602)) (lf 7583965261) (lf 3227975) (lf 90170759168014)) (node (node (lf 846773498580074636) (lf 134154512121876) (lf 846773498580074636) (lf 846773498580074636)) (lf 122060556427474) (lf 6862891436130552741904) (lf 108856349114401)) (node (node (lf 3825639449) (lf 91270471303206) (lf 3825639449) (lf 3825639449)) (lf 16980222125) (lf 9297996768450533867548) (lf 7305586267904576503816))) (node (node (node (lf 7674638256168252850316) (lf 801717702841679884) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 179225630408775) (lf 945853783786209330) (lf 179225630408775) (lf 179225630408775)) (lf 3408145) (lf 9372026955618059157562)) (node (node (lf 270365) (lf 945833995261329422) (lf 270365) (lf 270365)) (lf 14631485651) (lf 3293523) (lf 10804871188)) (node (node (lf 3288670225) (lf 747680006481952790) (lf 3288670225) (lf 3288670225)) (lf 14832804045) (lf 9371765723749927010320) (lf 945853789087875122)) (node (node (lf 34638576050203) (lf 97867541626930) (lf 34638576050203) (lf 34638576050203)) (lf 138554908508340) (lf 7527109338470707314718) (lf 90169081282568)))) (node (node (node (node (lf 92919001391241) (lf 7748524298456525225992) (lf 92919001391241) (lf 92919001391241)) (node (lf 8389107741) (lf 7305712385186817523750) (lf 8389107741) (lf 8389107741)) (lf 1711438235534573660) (lf 7527109346167288709164)) (node (node (lf 117659959230615) (lf 134149814730764) (lf 117659959230615) (lf 117659959230615)) (node (lf 181424653697099) (lf 16375562314) (lf 181424653697099) (lf 181424653697099)) (lf 3522847) (lf 88521021857818)) (node (node (lf 12215189671) (lf 11006754836) (lf 12215189671) (lf 12215189671)) (lf 14430134423) (lf 3441009) (lf 134151224377370)) (node (node (lf 1387141674337476628) (lf 90170288848922) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 106390194915959185433296928) (lf 8043492068447412797464) (lf 17248977018))) (node (node (node (lf 42334217805837) (lf 747674506507747340) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292335) (lf 945847189400862758) (lf 12819292335) (lf 12819292335)) (lf 2105593) (lf 8043708253324154880046)) (node (node (lf 1270064574955225115) (lf 90169483280398) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 61028197523471) (lf 3326259) (lf 76968632786956)) (node (node (lf 163831125213227) (lf 891810587452260372) (lf 163831125213227) (lf 163831125213227)) (lf 1794139) (lf 3391869) (lf 141298384584742)) (node (node (lf 105015642841255) (lf 7748434236359582302234) (lf 105015642841255) (lf 105015642841255)) (lf 16644964520) (lf 8043555121041219354652) (lf 90169080446984))) (node (node (node (lf 1216014783430770703) (lf 801730903021076492) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9445588753034933305504) (lf 16375169066) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 3547567) (lf 8043699252721969889338)) (node (node (lf 52228882915351) (lf 801718802353307662) (lf 52228882915351) (lf 52228882915351)) (lf 14027448521) (lf 3162443) (lf 88520215838734)) (node (node (lf 61026049810471) (lf 16375562260) (lf 61026049810471) (lf 61026049810471)) (lf 120960977617050) (lf 6346391609265000529936) (lf 17247584298)) (node (node (lf 12416639157) (lf 945847192219435046) (lf 12416639157) (lf 12416639157)) (lf 62129856700463) (lf 9371864809538799108124) (lf 675614719083724808))) (node (node (node (lf 29139004497941) (lf 76973196263436) (lf 29139004497941) (lf 29139004497941)) (node (lf 117661570236615) (lf 945853785665323058) (lf 117661570236615) (lf 117661570236615)) (lf 3277077) (lf 9371873843126332932172)) (node (node (lf 1319069) (lf 82466190835732) (lf 1319069) (lf 1319069)) (lf 134704738771155) (lf 3424599) (lf 17248976916)) (node (node (lf 11879702697) (lf 82468338483222) (lf 11879702697) (lf 11879702697)) (lf 8523604059) (lf 8043618164838932889616) (lf 108862456283206)) (node (node (lf 67623924883483) (lf 108862657904710) (lf 67623924883483) (lf 67623924883483)) (lf 16644751542) (lf 9150422816960100646942) (lf 1098969577670623240))))) (node (node (node (node (node (lf 1409359877) (lf 945830694041763848) (lf 1409359877) (lf 1409359877)) (node (lf 855787295844221082) (lf 16375906378) (lf 855787295844221082) (lf 855787295844221082)) (lf 2040053) (lf 8043708244528061857822)) (node (node (lf 10182981059645284720644) (lf 7748434228663000907788) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4899528713) (lf 134153706750022) (lf 4899528713) (lf 4899528713)) (lf 3244315) (lf 9371927887421373104206)) (node (node (lf 11544101029) (lf 747682203089190932) (lf 11544101029) (lf 11544101029)) (lf 48934106587207) (lf 3408225) (lf 88520752971798)) (node (node (lf 32439284441139) (lf 891795197779296278) (lf 32439284441139) (lf 32439284441139)) (lf 6375989279) (lf 8043708236831480463376) (lf 17247879242))) (node (node (node (lf 109961364504713) (lf 74774978576392) (lf 109961364504713) (lf 109961364504713)) (node (lf 16980091061) (lf 891803990651093030) (lf 16980091061) (lf 16980091061)) (lf 2089087) (lf 9298140892434703007788)) (node (node (lf 31337759301653) (lf 801718802353127438) (lf 31337759301653) (lf 31337759301653)) (lf 5167996941) (lf 3195179) (lf 74769609531400)) (node (node (lf 92919941079177) (lf 91264431472660) (lf 92919941079177) (lf 92919941079177)) (lf 8120901705) (lf 3408249) (lf 17248321578)) (node (node (lf 134702859460773) (lf 747682203357724698) (lf 134702859460773) (lf 134702859460773)) (lf 1810649) (lf 9372080980121890029592) (lf 7305541231908302716936))) (node (node (node (lf 95118293082253) (lf 134149813993484) (lf 95118293082253) (lf 95118293082253)) (node (lf 96718788214909369626001440) (lf 97861501337642) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 3227907) (lf 9371927869829187059758)) (node (node (lf 981886983952629915) (lf 90169483837454) (lf 981886983952629915) (lf 981886983952629915)) (lf 122059751022734) (lf 3440961) (lf 88520082178060)) (node (node (lf 11068316686594672508940) (lf 108859033698324) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 67626341195851) (lf 3383707) (lf 1157540564095877158)) (node (node (lf 12819292327) (lf 945840589646675994) (lf 12819292327) (lf 12819292327)) (lf 1974477) (lf 8043564128240474112028) (lf 74771756908552))) (node (node (node (lf 9346855575561) (lf 90169349718028) (lf 9346855575561) (lf 9346855575561)) (node (lf 696397) (lf 16375463978) (lf 696397) (lf 696397)) (lf 3178765) (lf 9371873833230728282170)) (node (node (lf 86441664369572614550765582) (lf 801718803963985934) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 185823237144659) (lf 3342667) (lf 141296774234126)) (node (node (lf 104465417232550) (lf 801730903692165142) (lf 104465417232550) (lf 104465417232550)) (lf 6241869853) (lf 7600833256674315042832) (lf 10805428266)) (node (node (lf 12416524441) (lf 115459727441962) (lf 12416524441) (lf 12416524441)) (lf 1974385) (lf 9371927859933582409756) (lf 693629117593239560)))) (node (node (node (node (lf 172037) (lf 7305712368694143107080) (lf 172037) (lf 172037)) (node (lf 4094124085) (lf 11006853230) (lf 4094124085) (lf 4094124085)) (lf 69827377979451) (lf 9371927861033094037534)) (node (node (lf 47832447000599) (lf 1098987170125365260) (lf 47832447000599) (lf 47832447000599)) (node (lf 14564270279) (lf 945864781586907206) (lf 14564270279) (lf 14564270279)) (lf 3375389) (lf 9298239996915272777818)) (node (node (lf 30239724216359) (lf 84670582833172) (lf 30239724216359) (lf 30239724216359)) (lf 12617996333166656798742) (lf 3514795) (lf 88521021145114)) (node (node (lf 102816619602099) (lf 945838392502534166) (lf 102816619602099) (lf 102816619602099)) (lf 17114587351) (lf 9372026932528314974224) (lf 8658042954))) (node (node (node (lf 1171597) (lf 134149546295304) (lf 1171597) (lf 1171597)) (node (lf 4228309023) (lf 891803993872318502) (lf 4228309023) (lf 4228309023)) (lf 2105473) (lf 9371765740242601426990)) (node (node (lf 7969822190145161576584) (lf 675618012249899022) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 14832738445) (lf 3326251) (lf 88520081440780)) (node (node (lf 11879653541) (lf 97859890659348) (lf 11879653541) (lf 11879653541)) (lf 16711885015) (lf 3506553) (lf 11006459937)) (node (node (lf 31339772796967) (lf 801725399423074330) (lf 31339772796967) (lf 31339772796967)) (lf 1777873) (lf 7600770212876601507868) (lf 630578722809937928))) (node (node (node (lf 1171471) (lf 7305586270103599759372) (lf 1171471) (lf 1171471)) (node (lf 1548449) (lf 97864722563114) (lf 1548449) (lf 1548449)) (lf 3318163) (lf 9371927873127721943092)) (node (node (lf 85837127663781805736280084) (lf 6567788565847425204238) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7583965263) (lf 3178821) (lf 88520082276364)) (node (node (lf 103915460010125) (lf 16375169044) (lf 103915460010125) (lf 103915460010125)) (lf 67626072694811) (lf 8043465042451602014224) (lf 97867339808810)) (node (node (lf 3825655861) (lf 945840592331096090) (lf 3825655861) (lf 3825655861)) (lf 16980517069) (lf 8043618171436002656284) (lf 74774978134024))) (node (node (node (lf 82209907429036952849072136) (lf 747674511339733004) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1630279) (lf 891810590136778802) (lf 1630279) (lf 1630279)) (lf 3244303) (lf 9298140900131284402234)) (node (node (lf 8191210140627843104910) (lf 891790799732785166) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 119861130461395) (lf 3195219) (lf 88520752545812)) (node (node (lf 3288703017) (lf 90170020708374) (lf 3288703017) (lf 3288703017)) (lf 8389369885) (lf 8043564121643404345360) (lf 10805526570)) (node (node (lf 67624059232299) (lf 891810593760657458) (lf 67624059232299) (lf 67624059232299)) (lf 138555110105300) (lf 8043555122140730982430) (lf 90169080889352)))) (node (node (node (node (lf 9740205143287027277828) (lf 1098976174740488200) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 4094074909) (lf 91266847424550) (lf 4094074909) (lf 4094074909)) (lf 1702428837122097210) (lf 9372080988917983051816)) (node (node (lf 118209782161559) (lf 76974001831948) (lf 118209782161559) (lf 118209782161559)) (node (lf 972891882211819656) (lf 115456908869706) (lf 972891882211819656) (lf 972891882211819656)) (lf 3359007) (lf 9372081028500401651824)) (node (node (lf 100617059377319) (lf 108862657576980) (lf 100617059377319) (lf 100617059377319)) (lf 14967038163) (lf 3285391) (lf 1157540563290570778)) (node (node (lf 1482805) (lf 90170288586778) (lf 1482805) (lf 1482805)) (lf 778329) (lf 7526974227183351070744) (lf 16375562273))) (node (node (node (lf 24740957921293) (lf 639588117866725388) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819325111) (lf 91267652993062) (lf 12819325111) (lf 12819325111)) (lf 1056881) (lf 9297996778346138517550)) (node (node (lf 50029859676187) (lf 1098962981003411470) (lf 50029859676187) (lf 50029859676187)) (lf 61028197556295) (lf 3227955) (lf 725164211797442572)) (node (node (lf 1342104577880981547) (lf 7382319124) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14564368537) (lf 3277179) (lf 17248321646)) (node (node (lf 12416639155) (lf 134150753697818) (lf 12416639155) (lf 12416639155)) (lf 9445732885817342951584) (lf 9297870667660967264284) (lf 639585918843469832))) (node (node (node (lf 43433863667727) (lf 1098962980869193740) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450145) (lf 134153706717226) (lf 1450145) (lf 1450145)) (lf 3449251) (lf 9371900852629469298742)) (node (node (lf 990895282853224588) (lf 747675610851360782) (lf 990895282853224588) (lf 990895282853224588)) (lf 5436448785) (lf 3260743) (lf 747686058359308302)) (node (node (lf 1433647) (lf 115456908869652) (lf 1433647) (lf 1433647)) (lf 999920078253867162) (lf 7600761199080276983824) (lf 108862456250410)) (node (node (lf 8120639541) (lf 801732004143317030) (lf 8120639541) (lf 8120639541)) (lf 138554572898476) (lf 9371783744745506291740) (lf 675614715862499336))) (node (node (node (lf 7674638256168252850312) (lf 891789696731267084) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 179226167279687) (lf 97863917453362) (lf 179226167279687) (lf 179226167279687)) (lf 3440913) (lf 9371927884122838220872)) (node (node (lf 270361) (lf 78073513754638) (lf 270361) (lf 270361)) (lf 1744981) (lf 3342675) (lf 97867339808788)) (node (node (lf 7583703081) (lf 747680008897871894) (lf 7583703081) (lf 7583703081)) (lf 16980353237) (lf 7527109330774125920272) (lf 1157540564901183538)) (node (node (lf 32439015923739) (lf 97867541725234) (lf 32439015923739) (lf 32439015923739)) (lf 16711868599) (lf 7896044219945569435678) (lf 747672307753074696)))) (node (node (node (node (lf 110511187435657) (lf 1098987169856929800) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685107381) (lf 801731998103519270) (lf 12685107381) (lf 12685107381)) (lf 1711438235534573628) (lf 8043618180232095678508)) (node (node (lf 963870386419859607) (lf 76974002126860) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 181425459003467) (lf 134154512351314) (lf 181425459003467) (lf 181425459003467)) (lf 3211559) (lf 1157502079175065608)) (node (node (lf 12215238823) (lf 11006853140) (lf 12215238823) (lf 12215238823)) (lf 14430036119) (lf 3457393) (lf 141303619993626)) (node (node (lf 101716973740197) (lf 945846092036718618) (lf 101716973740197) (lf 101716973740197)) (lf 1827037) (lf 7600842268271616311320) (lf 630578715964833800))) (node (node (node (lf 9887652997286160605188) (lf 76968632680460) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 17114325175) (lf 134151559561254) (lf 17114325175) (lf 17114325175)) (lf 2105585) (lf 9298086850338686091310)) (node (node (lf 1270064576834273307) (lf 801730903155294222) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 100949364644900102929465358) (lf 3391797) (lf 88520081621004)) (node (node (lf 163831125229611) (lf 97861501337620) (lf 163831125229611) (lf 163831125229611)) (lf 51133398278219) (lf 3416479) (lf 801732003941990438)) (node (node (lf 12819292339) (lf 801725404254978074) (lf 12819292339) (lf 12819292339)) (lf 16107765928) (lf 9297933718055750565916) (lf 747672307484491784))) (node (node (node (lf 113811198713999) (lf 891802895568650252) (lf 113811198713999) (lf 113811198713999)) (node (lf 630857) (lf 8187887658) (lf 630857) (lf 630857)) (lf 3383707) (lf 9298077849736501100602)) (node (node (lf 52228882915343) (lf 891790796242894862) (lf 52228882915343) (lf 52228882915343)) (lf 16174948553) (lf 3195211) (lf 141296773971982)) (node (node (lf 61026049810447) (lf 7305604289999667413014) (lf 61026049810447) (lf 61026049810447)) (lf 122060489244826) (lf 6862900443329807499280) (lf 115454224187425)) (node (node (lf 12416639145) (lf 91270471860262) (lf 12416639145) (lf 12416639145)) (lf 69826438094895) (lf 8043735265026314502172) (lf 738675010411118600))) (node (node (node (lf 46731190542357) (lf 134149814173708) (lf 46731190542357) (lf 46731190542357)) (node (lf 13826064583) (lf 1098993769745367090) (lf 13826064583) (lf 13826064583)) (lf 3277079) (lf 9371927886321861476428)) (node (node (lf 1319065) (lf 891795194289242132) (lf 1319065) (lf 1319065)) (lf 134705007206611) (lf 3473751) (lf 8187551764)) (node (node (lf 16174686383) (lf 945838390623158294) (lf 16174686383) (lf 16174686383)) (lf 6376087583) (lf 9297996761853464100880) (lf 141300532330566)) (node (node (lf 103916399648923) (lf 134153707487302) (lf 103916399648923) (lf 103916399648923)) (lf 17047404726) (lf 9297996769550045495326) (lf 747672313121783816))))) (node (node (node (node (node (lf 73733) (lf 74774173007880) (lf 73733) (lf 73733)) (node (lf 104466222637210) (lf 11006853194) (lf 104466222637210) (lf 104466222637210)) (lf 2040025) (lf 8855419026968287068190)) (node (node (lf 10182981059645553156100) (lf 801717706868277260) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 44535120453641) (lf 108859839037510) (lf 44535120453641) (lf 44535120453641)) (lf 3277083) (lf 9372081009808703979598)) (node (node (lf 12080971941) (lf 84665214124052) (lf 12080971941) (lf 12080971941)) (lf 52232641470535) (lf 3440993) (lf 134151224344598)) (node (node (lf 168228903354419) (lf 82470754664470) (lf 168228903354419) (lf 168228903354419)) (lf 8523603999) (lf 8043735258429244735504) (lf 16375881802))) (node (node (node (lf 109962438246537) (lf 945830695921139720) (lf 109962438246537) (lf 109962438246537)) (node (lf 4228341815) (lf 7748524314949199642662) (lf 4228341815) (lf 4228341815)) (lf 14093889002893577273406) (lf 9371927868729675431980)) (node (node (lf 84628054252200188107210772) (lf 134149948211214) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 5436448781) (lf 3244331) (lf 801729253485199368)) (node (node (lf 11342766245) (lf 91266847391764) (lf 11342766245) (lf 11342766245)) (lf 8120901657) (lf 3424633) (lf 97867542044722)) (node (node (lf 846777897163571364) (lf 747682205505208346) (lf 846777897163571364) (lf 846777897163571364)) (lf 1810641) (lf 6346391615862070296604) (lf 630578719588712456))) (node (node (node (lf 112710479126669) (lf 76974001389580) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564861) (lf 945853783786012714) (lf 1564861) (lf 1564861)) (lf 3252619) (lf 9298239972726016966702)) (node (node (lf 15944730714125) (lf 134151425605646) (lf 15944730714125) (lf 15944730714125)) (lf 999913480378695822) (lf 3473729) (lf 141296640311308)) (node (node (lf 1351112876781576204) (lf 134153706717204) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 67626341195803) (lf 3539327) (lf 91270270533670)) (node (node (lf 12819292311) (lf 84669777920026) (lf 12819292311) (lf 12819292311)) (lf 1974445) (lf 8043591149838238384156) (lf 945830694041583624))) (node (node (node (lf 26939175854093) (lf 747674506776330252) (lf 26939175854093) (lf 26939175854093)) (node (lf 630789) (lf 16375562282) (lf 630789) (lf 630789)) (lf 3244301) (lf 8043735281518988918842)) (node (node (lf 87421577519247) (lf 801718806379905038) (lf 87421577519247) (lf 87421577519247)) (lf 185823505580115) (lf 3391821) (lf 88520216395790)) (node (node (lf 104465417232526) (lf 891802896239738902) (lf 104465417232526) (lf 104465417232526)) (lf 6241820749) (lf 9371720687753653223440) (lf 17247879210)) (node (node (lf 16711622809) (lf 11006754858) (lf 16711622809) (lf 16711622809)) (lf 1657395039200477232) (lf 9372026939125384740892) (lf 90169080627208)))) (node (node (node (node (lf 1122313) (lf 801715505429102600) (lf 1122313) (lf 1122313)) (node (lf 4094124077) (lf 891803990382428198) (lf 4094124077) (lf 4094124077)) (lf 68727731871803) (lf 9372026940224896368670)) (node (node (lf 47832447049751) (lf 891789700221157388) (lf 47832447049751) (lf 47832447049751)) (node (lf 13490512009) (lf 134153707044934) (lf 13490512009) (lf 13490512009)) (lf 3391773) (lf 9372026973210245202010)) (node (node (lf 161631296618535) (lf 91270471270420) (lf 161631296618535) (lf 161631296618535)) (lf 14564384979) (lf 3539297) (lf 801729254693158938)) (node (node (lf 12215287987) (lf 945838393307840534) (lf 12215287987) (lf 12215287987)) (lf 14967038111) (lf 9372080975723843518480) (lf 141301337931858))) (node (node (node (lf 1269901) (lf 74774978871304) (lf 1269901) (lf 1269901)) (node (lf 8523341879) (lf 945847186716442662) (lf 8523341879) (lf 8523341879)) (lf 1056895) (lf 7600896323561772761134)) (node (node (lf 972878685320454280) (lf 7305586271203111387150) (lf 972878685320454280) (lf 972878685320454280)) (lf 120960239378572) (lf 3391789) (lf 141296639574028)) (node (node (lf 12416524453) (lf 108856349114388) (lf 12416524453) (lf 12416524453)) (lf 14564384921) (lf 3187075) (lf 11007172682)) (node (node (lf 34638307680295) (lf 891797393312661530) (lf 34638307680295) (lf 34638307680295)) (lf 2105561) (lf 8043492070646436053020) (lf 738668413341253640))) (node (node (node (lf 25840603766799) (lf 675616914885754892) (lf 25840603766799) (lf 25840603766799)) (node (lf 2105533) (lf 108856617779242) (lf 2105533) (lf 2105533)) (lf 3326211) (lf 9372026952319524274228)) (node (node (lf 85837127663781805736280076) (lf 7305658328797149446158) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5436465169) (lf 3342661) (lf 88520215658510)) (node (node (lf 12684992677) (lf 8187887636) (lf 12684992677) (lf 12684992677)) (lf 67626072629275) (lf 5829873768000938803216) (lf 97865192325162)) (node (node (lf 3825655849) (lf 134150754254874) (lf 3825655849) (lf 3825655849)) (lf 16980517037) (lf 8855274910680699322396) (lf 6124994647185017716744))) (node (node (node (lf 82209907429036952849055752) (lf 1098969577939058700) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 47834058006599) (lf 1098987172675502130) (lf 47834058006599) (lf 47834058006599)) (lf 3293455) (lf 9371927876426256826426)) (node (node (lf 1318945) (lf 945833994456023054) (lf 1318945) (lf 1318945)) (lf 14363033811) (lf 3227987) (lf 88521021014036)) (node (node (lf 3288702993) (lf 90170020806678) (lf 3288702993) (lf 3288702993)) (lf 14832853205) (lf 6862999522521609830416) (lf 891810593559330866)) (node (node (lf 67624059232283) (lf 97867541332018) (lf 67624059232283) (lf 67624059232283)) (lf 138555110105268) (lf 7600842271570151194654) (lf 945846090828759048)))) (node (node (node (node (lf 9740205152083120300036) (lf 801715508650328072) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4094009373) (lf 134151559004198) (lf 4094009373) (lf 4094009373)) (lf 1702429936633724986) (lf 7527055302971760164908)) (node (node (lf 100066162573463) (lf 945832894944395276) (lf 100066162573463) (lf 100066162573463)) (node (lf 50033081294923) (lf 16375464010) (lf 50033081294923) (lf 50033081294923)) (lf 3408159) (lf 9372081032898448162936)) (node (node (lf 100067236446375) (lf 11006459924) (lf 100067236446375) (lf 100067236446375)) (lf 14430134471) (lf 3309935) (lf 88521021702170)) (node (node (lf 31339638579221) (lf 801730903960600602) (lf 31339638579221) (lf 31339638579221)) (lf 761937) (lf 8043483061248158040088) (lf 16375881850))) (node (node (node (lf 42333143965709) (lf 639588121087950860) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819325103) (lf 945847188595556390) (lf 12819325103) (lf 12819325103)) (lf 2105599) (lf 9371783754641110941742)) (node (node (lf 50031738724379) (lf 693632416128122894) (lf 50031738724379) (lf 50031738724379)) (lf 43435743043599) (lf 3277107) (lf 90170759151628)) (node (node (lf 1342104577880981547) (lf 16374906900) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14564270233) (lf 3309947) (lf 17248977060)) (node (node (lf 12416639143) (lf 84670582964250) (lf 12416639143) (lf 12416639143)) (lf 16712081577) (lf 9371657643955939688476) (lf 639585922064695304))) (node (node (node (lf 1216014782356914191) (lf 693631316616495116) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 2105521) (lf 108859839004714) (lf 2105521) (lf 2105521)) (lf 3482023) (lf 9372026953419035902006)) (node (node (lf 1302559) (lf 1098969578073276430) (lf 1302559) (lf 1302559)) (lf 5436416017) (lf 3293511) (lf 1157516373229092878)) (node (node (lf 26941189349415) (lf 16375463956) (lf 26941189349415) (lf 26941189349415)) (lf 999920078253867162) (lf 8043483056850111528976) (lf 4966400033)) (node (node (lf 8120639529) (lf 891803996690890790) (lf 8120639529) (lf 8120639529)) (lf 69826572574799) (lf 7600977378459460927516) (lf 7748308125674411048968))) (node (node (node (lf 7674638256168252833928) (lf 76970780344332) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 179226167328839) (lf 134152364572722) (lf 179226167328839) (lf 179226167328839)) (lf 3490065) (lf 9372026963314640552008)) (node (node (lf 270353) (lf 134149949046798) (lf 270353) (lf 270353)) (lf 5704933397) (lf 3424597) (lf 108862456250388)) (node (node (lf 7583703057) (lf 747680009703178262) (lf 7583703057) (lf 7583703057)) (lf 6376087639) (lf 7822257235954015617040) (lf 141299190448178)) (node (node (lf 67623924949035) (lf 108862657609798) (lf 67623924949035) (lf 67623924949035)) (lf 17047683286) (lf 8043618172535514284062) (lf 747672309900558344)))) (node (node (node (node (lf 110512261177481) (lf 891787501197901832) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685107373) (lf 7748434242956652068902) (lf 12685107373) (lf 12685107373)) (lf 1711438235534327868) (lf 9371783753541599313964)) (node (node (lf 117659959279767) (lf 134149814829068) (lf 117659959279767) (lf 117659959279767)) (node (lf 181425459019851) (lf 115456909099090) (lf 181425459019851) (lf 181425459019851)) (lf 3309863) (lf 725157614459142152)) (node (node (lf 1384489) (lf 91262283989012) (lf 1384489) (lf 1384489)) (lf 5973401685) (lf 3482023) (lf 88521021800474)) (node (node (lf 103915996995749) (lf 90170289143834) (lf 103915996995749) (lf 103915996995749)) (lf 1827033) (lf 8043618169236979400728) (lf 738667313829609480))) (node (node (node (lf 9887797112474236461060) (lf 801717702841499660) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12819226783) (lf 91267653287974) (lf 12819226783) (lf 12819226783)) (lf 3162371) (lf 9371873826633658515502)) (node (node (lf 1270064576834289691) (lf 891802895702867982) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 100949364644900102929432590) (lf 3350935) (lf 801729253753634828)) (node (node (lf 1417261) (lf 945853783786012692) (lf 1417261) (lf 1417261)) (lf 67626206978131) (lf 3473789) (lf 891803996489564198)) (node (node (lf 100617327796375) (lf 891797393581326362) (lf 100617327796375) (lf 100617327796375)) (lf 16644636840) (lf 9371720694350722990108) (lf 74769609424904))) (node (node (node (lf 113811198828687) (lf 90169349324812) (lf 113811198828687) (lf 113811198828687)) (node (lf 5167980549) (lf 115456103563306) (lf 5167980549) (lf 5167980549)) (lf 3178761) (lf 9371864826031473524794)) (node (node (lf 52231030431771) (lf 945833992576647182) (lf 52231030431771) (lf 52231030431771)) (lf 1728595) (lf 3244363) (lf 801729253887852558)) (node (node (lf 34637770711055) (lf 693636810953408534) (lf 34637770711055) (lf 34637770711055)) (lf 6241869909) (lf 7526983229984559317008) (lf 115459526115370)) (node (node (lf 12416639129) (lf 91270471958566) (lf 12416639129) (lf 12416639129)) (lf 1648386740367253550) (lf 8855419025868775440412) (lf 693629112224530440))) (node (node (node (lf 46732801155093) (lf 76974001569804) (lf 46732801155093) (lf 46732801155093)) (node (lf 14362935495) (lf 945853786470629426) (lf 14362935495) (lf 14362935495)) (lf 3326231) (lf 9372026965513663807564)) (node (node (lf 1319057) (lf 82470754238484) (lf 1319057) (lf 1319057)) (lf 120960776315090) (lf 3391835) (lf 8658042900)) (node (node (lf 11879686313) (lf 82470754402326) (lf 11879686313) (lf 11879686313)) (lf 6376054863) (lf 9371783738148436525072) (lf 108862456578118)) (node (node (lf 105015911276699) (lf 108862658003014) (lf 105015911276699) (lf 105015911276699)) (lf 1693423836756377656) (lf 9371783745845017919518) (lf 801715503818424328))))))
set_option maxRecDepth 524288 in
private def p16034 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x193c21d83af04b2094c0578069015a163400d83c0815b117421e843702e605bc3098b0f0c5101a621e8437003a00842c681730c25019e2618497090210e421b843d0d2a086c079845d08761a4c21683b104b2095c0ea86eb0b4617241ca8323064a1a2c33b8483012602543078171045a0914072804d00e61634034843d086e0ebc129824102e6019c30980e50042183c04980ac80d310dc21e843b0d261724192867706461a2c1ca84810dd6168c0ea84c3092e10e434a821b01e6117421686b3012602543078171045a0914072817300d2184c010869c8b9310dc21e843b0d2607542e446eb83aa03cc193807b014d1b2e21d843703820fe222ec437087610f4349845d0b46076419384390d2a10b41d48259049e00bc06982190bcd02a607a80a88d530a3c1dc467f885a100a339c3af07620a5232fc43d08760eea22ec483011200cc21e8437087610e412c824f049600b401785db163a179c307867f0cbe05c404a868b070611740598673040206341f7467b82ba1d2222ec439086e10f434a821b06da03cc127824b019e123422e849501c208a410386728cbf10e421b843d0d2a086c1b680f307520e84116867b019e123422e849501c20df432f467b886e10f41d483a10cf519fe21b843d04b22c7430783a907421c7433dc0b50cbf0d6434745db8752096412785da8907096412983af01551166286848281a3086c06840a981521164068465985ca2b4c0c34657887610dc18e83f68ca70e6c20184550a0d18e621e843b07620ebc14a83b88c3310f421d812b077512be57f84ae8bb700bc06945c9885a2c4a2c1c3b104b2095c00f8076820310f421d8127077501162e48045087210f41ea843b0b0604041dd45c9808a123c2c18107024e1e443b5843704ae092c0b2874b02b618e22c1c439087a17241ea448f887610e41f74459891e14f42404045887210f41ea8033086e19fc21683b10742095c12586190bb601142c180f702ee0b641f3852108b211dc035804d02ce0b1431c80530cf5186621b84390d0210b41d483a1049e092c079836d0436107c2a084590926033c058820706b2197c05b867c88af115c28e4611864e076410c45c984ae093c0a94573887a10ec1dd80210771146621d843707f101be0bb82d900dd0dce0bb82d907cd086610d836d0806107c29281a78a7a14ea0b8c219049e05c4129843b08721cdc1f781a7049e092c0c98369805e081a10cc62d02e30da421b843d0cae10e432c842d0066054430c81710432051c25784b108a6115c28c853f083e0e5c1f3436986d210dc21d843d0cae10e432c842d07620ea412c824f01aa17241b6821b083e14ec22985190ae60fb41b983d50ca60404169861102ea0f9a1b4c43b08720fbc1b485728cab1e6c3b581f70ef10da60198437087a195c21c8659085a0ebc1d4873702a218640b88219028e12c418084570caa14fc1b4841e8c5b10e421e83b10752095c1278153055e0f522b9c437049e0ea412c80d50b921b2c37d80c70e3a10dc1d48259049e03542e486cb086e0ec412c8257049e18b401880730d52046c2b98125006a054c30c462d8e9610dc12b824b00621dac375816302b218b2354c6eb086e0ec412c82570d5201d403285728e6b07dc56a452f85d213c600084f10a2a112222fc001003210fc297845e894312845758274894f06c424e4447887a10e43b383d5027e04e42538447096a1cd2591c34905cd1cd63c987910e6a10ec21c83ef032a2b143bb8b2183ee06222decb210426083c2de4b218b7208642e94b1f88660c8c1bb839a963b092c1d080ec8803091420084c486ab0bbc1aa4b1b89a209d21b9c373055d2c662618244895b12b45758272898313041224b1783ee062a2a1c45b0a1d1006200845588aa149a285c53d095d10a622c850b073507360e682450852130626085450a852c56505834b140d12f629e84bc962714941ff4b1189de12162918484961f05fc111810102a52c3615b82728ea31d443a6825a96171ce439d825a9613121c254c51509512c1e150829a95830a6c560813a815b03f4056446b88d614c426e4b0589be13ba581c52308d9110e13984d10886137414d4429885e10a2580c2450a3a147c2634aff8a7a146257ec4ef0a67148c29944f98a8a13e257dcac1053911f628a847c8dbb056c0b086dc95f32b9413944d78a02135a57bc15902792bd60048add00022b1c242445188a212b2226c4ab08970004226844a95e70a7c578cac102792bbe22884a095db128413b8aeb88a21362574c53108d5127624e811295cf10f421d83b907760a0c08f8273021e2b9626b8501093d2b8e26e829e95c309dc1748adf89a214c427644df8a46137a021c0c70012010a23cc52f08f12b7606380bc95b7062456982e689e714042794ad98a2a13c256bc15b02712b56174818b15a713cc28084b895a30584089449d893a110c259818a959f061c2598443093a0442232c52f08c92b3628a84b695970a74564c00109be2b1e2918444958b10ec21c81a107dd2b0e271829e958312ac271c50109c52afe15a8abd853e2aee13b8ab995621372266c52f09992ade21d8437062e0fda55ac43d08760ee2559c43d086e190432283d7053d2ac629884d0955f148c2534aad894a2aae298849c95530ad413b4aa782b604f2552c15b02251d163c7815b0e89) (q (ReplayFast.packedGroup 6 0xa7c0c584bb09c912fe1a582e8886b0adc13b406781e6019a0e6c22f0399034607980d0843310c410c40cd81e60332067c0f3019d109e217842687ff10cc1ff441d886210721f3c43507cd029e07a80a6883f10c420f441b8862106a24cc50d0931113e25f844e897712fc25d448b897e122a23fc4bf08fd11a625f84688913140424444638a02118a25bc51f09d112c628f84b0895314a427d44a38a5213da250c53d09fd126e29e84e6890f1454243447b8a2a11ea233c52308cd118629884608737143c1cd44978a120e6a24ac5070735124e282839a891f140c1cd42458992091221fc4c70489000621f8000889f113c000444188820002070c0f101c1038e07880e2809310e402440d381ee034a1b9c43506e502be07e80ae81d703e407540ed81f203b2215c4370855108e21c8422808f03f4023448d848a131429484a28907062c23a813a890309141cd8543099511de0c5813d08eb12a425b4473853e11c658282e888df05840ae8a0e88db0b641cd85090a3e14741b9445d887a10ec1d883af0772186414a444987320ad4372422d889200020ebc1d7003a10e421b822c80b3019402c445b869a0b9a229c50108dd11162228000885b13a428f84fc8783145429a439987820e643c04403880605640b08766880719ec39d43db956212921e0c2b905761df21ccc2b70f09006e21e843900361a342068668872f2be408943958a46144a1c1cac9053d0c9608983238896127a18cc001027a2abc22242eb86120b3216bc4d704ed0b4e073809e859b09dc163c00109a214c422042598a622c6a121c5310a2109065768112803b1044207801c845b075c342840d0d05075e21c84370cc21994205866282eb10e4022865d0816196a0b9c437003a1914207863682d306ac08940d58c3a103431240ab95f604ea054c3dd07b6006a04ac71903f61e4a03bc5690b0201542af407580ea158402a856c80eb014402985f080e7016c0008ac708d901be1f0829b09c6145a035caad026d019e07184950a8a11c4246806b0486033a024c3eb06ea108a023c09503be0cbc055401d808e00b400e404787520ec41578439008e10f412b824f07aa054c098865e808f10dc21c80670d020ec412b825900ee163c07b801d009a006c21e842d049e092c1ea837302a61484080850d02ca11dc32480d3054a1d6c3a1815b0f09007e2508110803b007c00e8ab5051e01bc21c843704b20ebc1d48253049e06a405783010ca2169437d807f0d11007e00e8439086e10ec21e82590762095c00f858f0d5201d200fc01d003e0a3c00f80630262009a00fc06f008e1bec21c843704b2094c1d780af0b4a01bc1d485db003d011e21b843904b2094c1d780af0b4a01bc1d4824f01aa012400fc22d0bd1007621c843704b20ec41d7825704a6007403a858f008e02bc2d28049003e04040b440498d5e1a8403286d0808f10e421b85db0bd20ec412b8259003a01d42c784370872096412983af015e169403783b107520a5418086790d12004403e86a0803f01bc21c843704b20ea4129824f01aa06a42f4807b0ca1007621c843708761a5c55a8173156a05d400e84370872011c28e851f0a5610ec34b842d003e185401085a5064e100a023c01b085a0f9a00fc11f0cbd0076007806f087210dc21d8697003609641d883af0752095c1cc839705b20b4c2c7868100e6007c00e8049008e00cc30a85a50c5617a40eb8217015208b603e822c82eb006c21c843702ea05dc30a801f0b1d05a61d883a104ae092c0b4422d86021a220b4c2c702d210e421b8687003619241ed8439086e1a1c32480530dd10756286847681a705dc16c806a80df10e421b843b0d2e10f42168ab500de034c2d281d9064e100c29385290a3607542c183ba83ab006c21c8437085a0dcc2c740d38ae6034a037c0d3087210dc03785730b4901be01980d3001e10e421b843b0d2e006c21680f503b20c9c20185270a5211d40ea806f0b1d075621d80d3156a10f400f83ba81a72ad421c843708761a5c12c8253075e02bc2d281d9085a0c9c20185270a52141c07a801b0752093c31c806d03aa09e434382cd07da0bfc175869106f200bc1cd80d306ca17a20eac43b086e0fda0b9c1d703b2185401085a481a30db40688173083d074618c8098819b0db410d841f019a05ce2a081718a1a124a049c0930bca175405c85b68127024c2ff80b50cdd03961d483a106b1030622d849a815b2c041f34093816e02cc306406d887a10ec21c8067091e0f5458783ba80d301a42ac803b0acd01a601b80390b7d019e1d483b1055d006e21e843707520964127845d003603542f3401b887210dc21e869508761a4c216801b0c22168a00dc01b0112120a00dc43d086e006c229853b08721a5410d836d085a107a00dc437087a10ec349842d0a4a006c2d1832703b2100a00dc3af04b2094c055845d086e10ec21e83b104b2095c033858d00ee006c00e83c080cf10dc21d843d0d2601a434580670c9e02b404981d700da184a049c437087a01a43458525086e10ec21e8693064619fa036c25904a60ebc057800f086e10ec21e86930646141423984390d2a0db4079842d004219dc16b839b163e01b41c1868f009a183c0608b1c80d310dc21e84c308721a5410d80f308761a4c2168093012a183c0b881d1045a091421b843d00ce) (ReplayFast.packedGroup 6 0x94412a824908a60124388834905e216da122c245081e102c2bf42458afa10442c741d58262008a06fc1310209037620283b881b710141dd40d38a1a09da03ec07d0ddd032e02586b4819301ec37740a781b60b640bb8481048a032406581d508b2034c06c80a681b705dc06f80dd01b609140ea84590c110c2e24a84a90615166607c80fb0bf602d42e8439b81f203ec1cd459381f203ec07e8593016a1662304c0d3018e029a2f0c5e1016618222cdc0f901f603f42cd80b30b2d17f607c80fb08221034127439b873617f22ffc1c1032507f60fe81908bdb0cd405745a382ba0f8202dc2b902c2016a16dc27f05b60a0208ac115027908862118221033e0642294c2b9070505fe11a810902fe041a290c2f705cd14661738afd0829122e07c80fd063a02620e8c0f901fa0742241c40507dd11fe20283be88e30684364446b88c211020f1c1e303b6046a229c151021109f6147827c86cf0adc166414f85aa0d9c24a414d86620ca413f414b829e052c105414982920534105444986120b92092c1250b1a041c022801b823608ec0ed801a888f0d24294443d8916139221dc12702350ba61a482e888730e44215443781460062201c34908e50ed6095811883bb0ae414f417f83ba05fa02dc29f08d6016a0bfc17f043e082a1d8c127077d0ebe07f80fd075d061e07c80fd030d0ebe0928022871f0e3c07543a988fe136219cc1b10891096e18d82ee83cf0ce40f380ae82f30c741404129825206dc08d401b803605e2123c01b0769082e00d825a84130824123820a874313cc173424f849e182a1cdc0b50ba504de2898136873315640c543558b4e17b405b85ea84f30144027809484af055423b425383f604f2127c66d0166178a125c1f708ed075e1a781fb15e5061e0df809682eb0d2c173411588a6016a080c2b708850396060839a81872bc414d4045824a041200dc045087610f41dd801b022a1462054c11f0b450256290829a808b006c12b824b02c900760b0810e8037006c1cc843b08720ebc1d4879b07da2adc17f401b80361e141cc804507520e8400e87670d96120a022c04500361e1420186e9012a0d54016862c812b0e641d483a1003a006c3b3804508061ba4054824f049602540188206812b05d4018809481530ec41d4802d055d011600d8045073101b6271829c808b1e1421d8437156e0fdc3c78303069211c415084468037040400d8031008a1b2c2ff4045873201141d0843d08720ea403683d70c8e102c00e864080db0ec41d0801b00620b14061401d956e0d4a00dc045087a10e4127824b040e039400d801d081619c41ec8634803710e400d83d90c1a18ca022c399156e092c12780a9040e040428c83a907420d4c018843707620ea41d082c5038217fc01786450c7e0abc0368045052e1e220b9c1a7092502a621d843707f2061c0808399087610dc1d483a1156e0fdc0e08353060605cc054815b0e8a075c3a1834904f211c412e8674830f04043b58ac50e490406125824f04a6095c08087510eb60e6421d8439086e2adc28c83f70ec606ac181834915aa0ba427a84bb030e0654307460d87b21832080c6150732094c12585190cae04040e5461587320ea41d08ab706a6120c399460f87de1952241c3990a3210dc21d83f7060606ac55b843d0872183c3c7877503ee11dc241818b015204fc25c83d509c62c1a307c3490e6a1ddc17484ef09be0a7c0548ab28c1b103432145ff84ae094c127824b0dba18345854399873217fa22ec34908e111261918110873311243c0845d0e920e6401686e887330e643074613856a110a224c4490bfd1846001844e8c1f100c573460d82ba056c36b45ff887610f41dd83b907620ebc14a81310c59112621d843d07760ee43398131005a17fc36e84490e5517fe21e843b07720eec22e867302621c821edc3db02711126573802d089117c6001844a831b063408440c3887218f421b863f049e092c206840b0c5e18ec061820686ab10f421c82a1054a0f540a886c6865f0e941cf8335065e0d5211fc36f06b103b611f80ec804300840f280ae858f0b1c13943bd85060ef2020c063008117a60aa84fa8bcf0ad414d446988d213922edc09f012e0cbc0574535835614d22e4c44d027516fe17a82ee8a2704fc2894179844605e412d45b78e2a1c4c12d45a5889a04e22d1c195020d115622a83fe8b1b049c08c45838342063a2b9c12f0346041a2b6c4ab097213222b4c131051e0ef2290c52109c9159e00384448ab32b341164545800e00343dd4475827611d40c44543801a244a29ec33b06060bca00ac44108c2005229dc005045914d60ca81868a630ad414d84dd15622aa2294c29f0a4f2c14173451d8a3a0a6a229c4530955148e27882e48a43114409c451d8a3a138228fc15d0271147656c82e488e311c414e44998932091225bc1590225125e25b84968a3707a40d581928a2b056409c4513823e0412288c2b715760a6a287c2750a1b2b7c172450981460014048847d0459141e22584b9030d1416227850389ca0a6a280c005089d13fe0c3807f05c913f6002844a89f706ac08e44f7853e13a618184e785620a02268c34b04fa09fc1588303053e2c1425f44cb869612fc0fa84ef15aa2abc0d5813d02aa0472264c1f5098f062409d84c5832a04fc084425984b21102261c34b03ea))) (q (q (ReplayFast.packedGroup 6 0x3442342a985ee24da13ccae900ad095e05f84890971093e006890e848b0aec0ae80d9022909062558514846710941f14119823604640d582568047047c011422b850a09ca114c4bb0a71086e184825884330d2c0684217861209d210ac2ad048d084e10e819284230a1413a4125824a23c2106c39d073e0c020f7c3a7075a0c020f6c2ef05e60dbc18041d986960a720e9c1c1031d07360fd8aa6835307a40c841a782b6237a0bbc28d062609fa0b9c0a1003105c6147827e82df0d2c565414f863a09fa0a2c357009104ce0fc834d15b5049617b88a681ab0c2429140d189e20b9a067c42f0399033610d80d0819708e403340b9875e0492010c337004102de10e81a8816b0aec0b0824081670d741ce835a815b072408e40a78386063a049c0f503a62c6203dc1510209019e1c5842a8093032c05a80b7015a012410b821504361874325866d07d60f4c33382650cb5012605a80f9015a17dc07d804900ce024c11980cf00f603f42cf81d9064e03fc2bd843301de029c30e816f0801029e05a80ad01de012407c85f701fe15ec05b80fd0b3e033c03d843303b203ec033809304660c9c0538669070e0f3c1e880cd0cb60db420f82d502e502b605b80cf016a01ec024859b064e07640568219019902b602480b501de033c03d80b70422166c0ec80ff01f202cc2b080fb00ce024c11580ad01aa10cc1e683cf0c060d54025803702de1b3421f81fb09620512056c43302ee0b6405640b7819e02d403d84330196012407f80f901de03ec07e85cd0aae165c2d7832703b2019c0498387016e083c109820d0b76178c2e383d307d617642ee8455029d02de05c80f901f602d42d7804900ce024c1c385cd0452033c03d80fd0b2e076419380ff0aae10cc077813302de05dc05b85bb01aa03341e8841d0bb2069c16a836b092504ce21980ef080102e607c80fb009202d403380930b9a16bc11480cf00f603f42cb81d9064e10cc07781ef0bfa100405bc0fb01fe155c2e6804902de05dc2dd83cf01a902d602483a301f203ec12480b5016e10440b840b7809202d405b80f901fa03ec05c8591019e16cc0ec8327086603fc2a783a301de092409985ab05aa0d841ff852d08520dec0b8c42b012504ce07c80fd01f616442d981d9064e0ffc07d80ff01f2153c292852b034e115c0f685b5079a0dcc2d840b5819e012407f80fb0b26166419381d9016a154c09981710b960ffc292852b034e115c1b985cf079a0e6c0f6c363083505c607c80fb0b520df407f85530b260764193843301de0b541b08652826703e407d80b50b520df407f85530092164c067859903b20c9c21980ef068604cc2e582d50ca504ce024834301f203ec05a85a906fa03fc2a98593019e1664193843301de04cc292852d034e10a416c85cf079a0f441cd85bd083d04ce0248593019e16640ec832707fd02d60248593019e16640ec8327086603fc07c80ef016a0d942ae8133073605c41a7834703da17cc1e6846d0bf107b616a80370926126c154417181f203fc2ae804901f60ffc295845706e617e41e683cf009617cc1aa80390d9904ce0248593019e16640ec83270431035607c80fb0bbe02cc30340cf880a032a03dc04900f619aa066c04901f203ec12740cb8f2e09341d5842300920e8c07f80f901f609243c3876908560d3c0fd80930b9a15ec336821b06da107c29f845706e619a41e383c501aa012c01a86c881930d2c29740c588f2000203dc0f901f61782024c0f901f60314024870c80d303fc07c86050b0a013c31d40498092019e1d182490855012602480f901f6031438d404980ce012407c80fb018a01a412283c5078e032430e406980ce012407c80fb018a1c7c0f680f901f603140fb870f00d2103412a82490e2e032c20283f903821c2c0b2815b0786190a034c0f901f6031434d824d04aa03f42d085e500d21a441b680cd083e01ec2a0864d02e206840678033006a054c313406981f203ec06280ff07920f2c33e804b00d21ad2065c0f901f6031412281f70e1e103407c80fb018a1c5c065827902660f6431183cb0d19032e07c80fb018a1c4407f829d053e0a841eb868d0bbe0f2c01b80ca84f3095412484e508a204e413c85ff02c909e609f80f901f6031407f86430b8a0f2401a80ca848b03e407d80c50cde19a4388871707b20f5c579406781f203ec06280670e1e06440d0870880cf03e407d80c50e3e01240fb824500ce04ec55786ef00121112033c1f701f203ec06286b500ce054438440678d6a03fc07c80fb0c3e16e42f5804b070e08cc1b282a10e222b0413c82cf00cd091607c80fb018a1c7c0fb804902de091435a871106820ee410b80cf092212c40a343b981f203ec062871f0baa102c2e983b90e11091607c80fb018a032401a85d508160f242e940c9827e03fc07d804b0d6a00e403ec0350b95012607c80fb018a1c7c024807d03221c3a03ec0ff01f203ec06280fd03ee15242a980c90add012612680f901f6031438f80ff08b2091407e8049081e1c3c0fb85490aa601f42bb440f849a03e407d80c50e3e03fc22c824504a20954124840f0b6e0d24388445981f203ec062871f01fe093407e85570a9a15ec2c5840d0b121164024807d0b0d116607e80ff0a9a03ec2ab80f9018a03242b8440f8322012417843b9849a03e407d80c50e3e) (ReplayFast.packedGroup 6 0x3f404b809903560c0c28a8765016a1d5228ac515155a12da011c0ff01f20e8c1d982c104aa09240b280610daa1b9c01186da86b7070c04b414581f203ec2e1804f0b5901360268069874609341d5824900d101360268145009a1d1c026813f0eca1be4006824086a70e8c12683ab0492080c1a98048828b00c4373413587460512026c3a3049a0eac124804d006201a610383590091013609f804d0db61b54011c6cf02b604e42528aab095603fc07e84fd094e008c34f404d87460ecc02682c506b609241d183b3009a0b1403a825502ca04fc1d58353009201a41b481e90a5204d43ac875f06921db2294c4ab0a32112a128c33b03b901d6128824d04aa09240ae8161161501a607f80f900ea01a20a9c255049a14a40a9452d856a0ae43704529805e0e8c1d5835906d10d0e1a1876e8a33003400586ac86d30124126824906d114361268249009200bc10044d182b60ad404a44a18472081a091c12302350ea61d482748427070410981d289270ccc177417b823605ec08e43f191a2235415a88ce86eb07ec0fb899686530ca41ba824687db00bc1ac4351852e0d8424984a106a10afe13782be81770d2c05d422587e208941f6423b834208ea25ac0c5010511a617b8082807f0a74234803e8963002422044a782b6043a224c1c9023510fe21f89a3133a0d244cd443f962a0d3c1a68a00886f28344cf834f140506d60ce81b5031d10560d0810287df24a417b8a38847705fc0c8417d847605f410543e18ad204c41e381048147028c002808483c30a9414e41db83b607841f743398ab2062213dc15902ba28da02ccb0300b108a60fb8ada81530ce4054835c819f0e040674133800a10da038c071004d0466141827a817b0564253408f8436023c005800704d2099c0ec80bd0193224c502807b0262208a05ec1330829023e05e808f045204cc08c80c909a20d94147880a8233297408c8a068453023c0998229150d05be10c826502dd02f604780bd0266101428c80c907c21124405843f0ff911260988401851e0efa1f0c9df087e27aa05ec08f096a143405e8a86811f023c1f08449017216342948155081e12c4255840104a62a6a224c4b114090f861148a84811f11240478a0514662a6c22b81f907c2224a08cc1f5023114ae093807a88af06c422b432b85ba0cac14a452990120d9441145278256046a28cca35087e2972064c405081e032410c84b906060bd41fd8535075d023e10c808f05ee256a047c34b03f2102c04787fb07330a3c26842298a320d2c1cc821905ea0bdc11489488a330d2c28c800d0a4e02f44a44527800e002c4fe888d0a4a207228cc4b508910e6654981f9011e2074095811b03560e6225ac34b04320bd41d7819506ba28b4114c1f9045111265498449145510660988106882b00344a743e18016102a114c3af0782065420c8189045210521dec3e10779121656f8274877b2ac45558273077a043a1b6c2f70a45086e1b683090436148a035c15b00d504de0ab8480810703cc07a808280d701ac0ca8189096612d45558aaf026e043a035c1070212047c09f806b021d10c619483fa885f27843aa801a882710bc218841286db09a413182d482670d3405ec3c5069a07e405e82e705ea09a41b6822c819b0bdc0998519032a106424140bd83f213bc27a84850a6610e420a8431019a02f21e2c00d07890f0620283ec86db2b341e0818906da105210dc26104351496098807a8a1b0d341a58a8689f30bdc10c44f7823e11fa265c34b053d13261b589d8897f068408444b1889e0d5a254c5210947140427a449b86921482248c1a108a511b609f85c8877b047c1de445982b223ba22bc45300f6065408f8ace88ab13c422d444983f2102a21fc1f508150e8613283a08873002c22743e187ca0f82219c32315a110a65888adc884b028c0484423852e09aa20fc12702091076279852088370f1c06d43258362056c192440f800e112a08cc1270231103606c80be83b30d2c29381d888031004533440b83620e62200c1f9069a023e2b3822d0a5e1214566808e87ff0d241f9c44f07e50fde095811887e714bc27284f687d706c418843dd83ee0e621ecc3dd082d0c460fb831087af0d240fb8af287a713e418643d185ee04ca1e6c34b07050d8e0fb836287930d241e2c4f10a4108160ad81f70631051612483ab049a08140a243c3869214a21c6c38d08550bfe20283af07de0dd417f428d851a0fda1dcc15d0631030606085468737056c225849f09560e6a1d7c40507e10dee277837b09e90eb60ad839b8272144c087437d880a0fda076c1fb06d5017e1a7829c80371634093810700360412010c021015a017c0bc839301d90dee55784bb09910db620c836c86e707d40fc89ea86db06541f9436b889a2a9a02fc1790042017c056436583ea0d2c265830305020ac426185e915e50d8e2268af68043072418e814f0236008404e435d8362141a155c00b10c1045606c81f502290856155821486b70c5c140425784ae062a1abc34b09ea139427b84be8483112c120435582ba1692047c0bf011e062a1a3c1f5154d0c460ad849c851b0fec11e843884ff0a34188827e86870adc55e433783ee04f217cc4a305f10c9e27285e68627002c42f42d980160b62119c23307f90b66006883885ab085c56f8448859f002c42c42ad8016)) (q (ReplayFast.packedGroup 6 0xbdc4974215864209bc16583d3091d054e1af815283a7070c03e831b0197032c1fe403f83a6070401f41e38386085403e4187869a10a422d417b827e037a07bc285056a0b1a07ac00700161f3c424852512c103ce20883e281e30aa45304071837e063c01fc03f0325015e1fd83f904720e3201fc17b023a078c0c34015848a1d5c07b80f101ea03cc00a86d900ae2ba426e825d0535005600a86a501ea0a0c01f86bb00e204c439140f588822ac413980f38eae00fc35d82b7005a1b6200ac24501ea03dc1428014807f00fc17a80f2807f03143ae803f05e103ce0058248807f002c07980f706761d5c152803e849312d437840bb81e603c405d41e78136079c1fd4247860605c2062c2450de203142344245801a1bc2114c34904510766133826903b108ee0fb8474846f151411b852b036508de00680070f9a003400385450f7e1ef40d987cb09221f040fb806b0f91080e15b8202819f022c0678231825a04120d9c00d0016001c3ce4123801a001c3e340d78366048a032c06504f2110204fc0d70606027a0a6c31705e60bbc14082db07120dbc0a680a4842b0a041fe8391047210aa105c3330861080e13382630885080628f82bb095907c615c82a50535077e1c0842683a30b2c0e840118022160a0eac00b01a107461bf82be831b234c13d8a12830f087411b808a82ff0ad40ad8af282fb001c005879e81cf0d240fb844705ce13bc557853307b204f204bc0e7012d03060f8838703ea07dc07080c1084d05a60fc833882cf0b2414b82bc82cb0a3c0a7416382c622240fa885682c707ec0fb885282a70ddc170831f05f212520a5c37905920d4204cc0e70131052625984ed09fd04d64e681f7137503fe14282d481fb0cec17640fb95da043a008c011047503e6008832881df00440be40e38022085200dc0110035033e0088148816b00440a540af802205fa052c011048d022e008820a80fb070c0c94075856e0b1a034c0e705a602640ef80ae8097113c26c827080930adc14d403786920a72008c06907560ecc008802f055d00d61b5815b088207a455581690325008e0ca85068023004401180ff01f601d435e4011802201a2012c3491595004601183a307660954124801100621b6c0b38134804701240118069004a00d401886e2806b01a4008800b054a172401a808b009500d615280b1001600c418c8699006e03fc07c80ef01fa05040a186cf014a00d42a5807d0abd029601b80f901de03ec07e85ab0b2a01f6118838501c6029424c404b81fe03ec2c08621006a175a012c0110046002c024804b02aa056401282b100fa0a94282407d8e821634397404f850a0b1a025c00b0631008e024807d009e012c01186aa809701f407f80fb009501f61d183ab001a1ab41f68368809711b4025404f809203fc07d80110096112c255813d02ba1b12024c04f07460eac0f4804903220fb403e84710d6d01f602781e900920cec005807d03d2064439781a10f0d016602c8444809f0d4c12682490406012419d83a3075601a401883ed016a002c027807d0ee1013e00880490676013c03e8758809f012419d804f0f1601f61528aca809f03fc07d81f7009e1b8c152861b00fa15d2027c1f700920cec1d180ef0766112c25584b90a6e04ec09e8b170312105c0a0814302aa05740678025009e0c5c16140b58d7e1b3435e851903ee00dc22580b4828b17a458b40b5895612e4205813d162e17a435c404d83ea091201bc04d0e0a00dc15080ff01f60a9403a86b0806f013401b870481170ac4282403780220134383824d049200dc024808b040500de02683a307560cec14e84e507da1ac402680370dd9022e25f870080f30c0c1b3406188d6005a028c323021d0136028806100f2013428686be80f30184024824d049201e4018808a80f301e436980b504aa09240c3816307560ecc01982af00220e8c09ac2c5004902d603c80510e4d01e6008841f01fe03f40ea80788117013410040798022018402480f901fa01e40c6809680f301840248051074603fc12683b304aa09243a682010ee2143439e848b0d4e00c435f82c30ede1b7c0b182b702b201942b54077889a094a027c0ff01f218c42fa804f0af101860268060804b03fc07c80fb004a01dc03c8617006a170203cc04f00a61802030c05100c200bc35f833b01f203f43b882a5053a138456c803101321b7c1818079060601440e8834280f31dcc37a82f705c50186030813480a30144030c0f901fa018203ac0110095018618d809880ab2ae414c405183060d4a026c0f901fa0d6a01bc009089d009607f80f9004a00dc026803b0ab601542b1404d81fe03e407d855100aa153a01bc0f901f600e402880370b4d009601280370289009607f80fb0aca00ec2aa401184aa0924011816702a616340084023806201a2008c04d027e008c07c80fd0022026405a83030e821ce43a3873f086a01d41ed401181fe03e41d183b305820954124816500c2008c294851500f200440ac815d0e8d004607f80f901fa04e42ce856b0bde1294558827304ee0a0c008808b004a1a8a03cc2550492059407d80fd0efe11bc37b85c30b3a01e41aa45298a521dec296877e8a530adc15d87828a2b0954124816507460ecc16080f901f603f43ac87650eaa1c0c37982b700ea170c2ce85ef00f2022c16640b581f2) (ReplayFast.packedGroup 6 0xae1f0802b0412007c123824d0626280c0b88325063a25a2126c20913c5091e104817913b108261f08209048e00ac104824d05560034278828e855705c413e83030562100c423424d805e081a104c3e1041205341558861049a09f2104c02b005e0822123c2a506a2091c22e4351923a0bdc0b8827d06060ac428e428f9072126c432425786920782126c44f054a0ac4281420987c2081a0c3c2b9088d05e60b8852707ea09320b2c2f703f2061a015c3e1005602c40a68165055102ce4f18347140500ae1cc83e1016600ac13e82b1029a276c50489e502b6075c505402b82e20a3c13e802b0a4d03ae0ec816e81670f84059839901b305344f840b381660e64058814d087e276c4618a0b04ae25ac0bc82b1123200341c140b387320534461814d016202cc21f8a0b03f20084075896b01b208242fb42578362095a047c08f06ca258a1a1c1ab05a5011e1f283de805704ac1da804700550cce0f0805d88721392015c05d00550cbe006800b10810cb60058864862700bc189432b93de23044f18329940e07dc1dc4327801a245a02dc0d9069e016a168c2f305a20bba191c00d12090c7e0068926862f001c3f843118622001400487a286231f04001883e861b003447c430b801a246a08ac2b902290c06006891085fb001c3f442fb801a2472129c34f04a5095e06c81f9069e095a119c49f09560eb20b0c1610572112c219851704650be6120851300a103f617a80fc85db0a9402f41678592059a111c261044503e61ce80f885cf070c0f340f7800e03da07cc37101f20bc2048c4d5156211f404842e38d821b0c58c42e185c229ea0eec2b503ba129a170c2f712810b7614184f684ff0ad42654251856a09fa0eecae50455029627181dc803b0074052849f0606138c12882f280c72b0c031409f8356027a16dc2f712990b5e0068914859b0aec16b806280e7056403942cb800600d2162c00d11410a662258063893e12ac14c403d814200f4031802a85870974106421f854a0832103c21f040d089617a8224853713a41744207840e2672146c1f707ba084e2f48318840f081c0a6801f134626544cc8213132e0dd4146829387ee08da146c3dd0356149c3ee80f7133d084e10381c10426064c25083f9080a268213fc2cd04d314f41c1424d82561002103c2071325091629e843483df0ad40f78ae2847f101411f4207843e081a11fc179063a0a3211ac4f11645087e16f843f043d088e1348074843f0f14481420d889e0c9a02bc07d0386015a103c99d132a007c4d1899f02b6081c4cc82b503c6129426e8337027a179c4cb81e904ba064c0d58396840f0c5c1798067134107be0ad82b503c5064618d819083db0c6c15041e384860ef20d4c323094d06060ca81a882e70654590401f803e27220a4c09b023e05ca00fc01f1336035e21d8129038a074a014c0d7005103ee18481b10cb1032e18e81e2814b0aec0b080fa803f02944cd890b13920f844df801f05ee007c06f8419026210142b9822301b60efc0c0828301160b54287895f0606071c1fd40a59392266c0a487e1134e007c20280cb014a26fc14280ff0a1e257c18181b986fa0fec11e81b903a7093412a808b07d2036a052c405014a06ac0d883fb063a257a065c0cb003d068617a83ae829327244dc87e1003e0b7c4cd81a1014e257c48582f701fe26fc13f82fe81970bdc48540a5938e272c18889b0805302d420a401f933602944e2801f02620bcc1508029052607b2052c9c5014a266c16d8127058902963f0890b134e032c4af80a505b6271416182ca8197271400f825b05e60a6c11f40a5933627144dc80cb0022007c17782f306de04c410681ef0602029414983be819726e44e2801f13360bbc17982db05a2032c0de82550291032e17980cb032506460e982f2805300a419781ec803f007c4cd82db017210ec1fa812707760cac1d8401f934e2724181899b032226e44e2831b12be06c42028315061e0b6c00f8131040e0efc17e8244840f266c16d8303138a0c3c0c889b90636257c0d8801f01be0f2c1e0401f937e1f841178285023e007a0c8c2db137e06842c18419032206ac3f08235050a007c08f8415043e081a0c7c18f032612841fc41338266127a16dc14d13890b46106823e859706c40078111023e0b164e48149845e0e941cf835902910b0e27e849e8583072429341d186420dfc13781d1085a0c3215fc8ad12f20adc4bd42bd960a2c8a157c2d10615069e0fc8188831b06340b081a6814b0294196849284a707ec1298b09081908765778451053104ce2318132831f064c10e818e817b07dc05e423b800e1fba118c2310115041e0828107027e065411d42a993de266c500808f12d10a8603382f285370e2c1be820c85332bdc28d84b6836f06dc21d405182b2014214ac2bb058d052617d830f05d902460a48090828b051419b40eb871e03ac1c9828085230a4453f834f14e50a461a5834d14f109ee15883e2822b057408a4279801208b213bc4fb162d08ce0d5823284e314ec23d80a280cf10141be83fb047a019a12ac24d025e04b404540af832202bc0c7422f880a036c1df82dd05290196001806483bf08bc0ef40c5818a1d7200ac0150ea508962028224849b06942108482849307d418c416786f2059a122c291014908561bf821482cf059c1b084968473)))) (q (q (ReplayFast.packedGroup 6 0x228404488b280c7030c04f80d300c627ac45d834905720c041c14063804202cc05f808d123a22841a48062811b02341a4806306920bdc290844709ea0ac4280827d0f5d02360ad88c90572003428283190896014412082a3054a083c28b816d011902fe4ef80bf030e22e2069c9e30042027c4ec83130069030e04f80b30062030c10380d312220c0427c40d3887e081c069835708a2073405f824f0431034e48e800d07e5030e018809f13c6008405b89d9122e081c00680ec816f2474006803513bd02ce00b8021013e275c4f082d70069018e15c8062813f00fc010408d8572168c0a384af07cd008600b80210166023400b8021029a27b44ff809f133202cc05b89e0817b0d3c05e40b783f2053448a80b713ae0fac1a389670956077c244802d06762b7442e40b783f20fda04fc0b3002e008404f808d829a27fc4f689e103ee0b5c1fb808c813f00840598017029a27fc4f689e1029a07dc03e89d702b60fac23b809f12cd02ce00b8021029a02cc05b814d13ae27fc4f6820513c102f60f0843d15b902de00b8021029a02b64f080b3017a27b2044c34d039a10742554021815a00ac044802113e2244c17e899709f227ba010c0ad0042023e06c8a00804302dc044820703f210fc2a280ad002e008406980c3122212a43f34021840e008404782a881a702ec26489e2816f02dc4fa8a0b0112268c05689eb06e60dac4ef80cd86ca281a056c01713da24544ff89f9011226644fe834d03f20332044c017015a034c2a2808881df244400287e681a700ac48a89ed13fe27e44f082f701cd030e0738205017f0bdc4874089811202b401880bf01b20ffc4f588c90fe60ae40ae8059005e219205fc9f107fe27d2044c01713da27fc4f08089002e02f614689fe815b005c05680bb93ee245c01580050fd902ce48a80050fd502b6018832a811b27b44ff89e113ae0d8c45f408993da278410289d680f309742f3405784d20d9a029c2c300e901361118446802f01344f38057002e01e44628a03056e00fc4ee821d00c61364122404f856e013a025c4d90455005e0268a0d13ce015c4f981f700f2231450182b7002e012c0fb80bd02b225b40f38af280970fdc4ee4017862e1fc414281f706c6112c220831913ba12e42308155162e02b40d5896d022e047c22f8017011a014c0254079809a280c01688630016113c27281e1006210da026c04d00ae022445d89e313d20a8418080788113278c0168859059e087a038c2670a210136059807100ae013401f80890176093c0f940bb82fe14f4166408991720b1401a404d816602ec038804d03e602242a1815d056a0bec0fb82670185013605980bb00e202fc0ae804d12ca27d41298207005e216c00581f2809b0ad40ae804d03ee0cdc061825d094a2ac4586404d92de01340f9802f065902fe46488bd03ee0a4c0f940bb80e2015c15a81df06760a7c26e8ab104e6098c0f940b380e200b415a82d9029101c60388969064e02cc4f78035007e2762059ca0703ee0fac4ec80b307ee1fb2059ca0707d6276420780a6809b268c02689f4811322ac46488bd07d622e2038c32700ae01c40c889ee80e301c419488c080e302244f78071006a2762044c057140e02244ec815b016502260fb83f70fda0a1404482951181022602b808913b207240ad8a070167092410381f7093a027e0d5831b05a502260e7805780ae2824044821b12d9022602b809f14120c2c044844f02de052427a8261056e0744172409f9406015e04f8057016602ec10d8962817702ec01f821b12c207bc1a4896e8167015c0598963061202fc4f140b380ae02cc05d82b50292086c07a815b03c6099c26e85e68177086c4b440b380ae02cc05d80d304362592069c3b502aa0ad41eb80d304360c32069c2b505d625ba05dc0b300ae25a4502852702560ed4094847f01b60a0c077822505a9015e02b809f94020ad448c800d029101f60fb83f680af015c03e82b5013e04844e980bb132a07641e640bf856a2b841a489ea81770ad4180891105ee034c1818161006222ea04fc07d056a04840df820704fe0d2c26e84e109ca2aac121848708a202ec0bb81f5098611cc04f80be837f01f40f9802f05b1048616080b280fb02cc09089e3037e27640ad807d03d20c9c18c41bf837e149a090c9e313de0c9c059872d0e62003c2228441155e2aac16089d902b62a942538ad70632089c0d6816d0242083c24640b38166282418b82090fe20a140b7c2c7056e2314018816f133d082650180b381661f9c07b89e3016702cc2a281f3856a0526163825d0a0902ce0598a0103e61fb2059c2090fda081c00382850896096422084ab060611840a489d90166072601a89ee829307240a4844884131fb40038285052a00c446041f392d203fc17b891683d7001c02741e78676077e18d82f282ff0ad414f84dd155605fc28d8aa4839f072418d81e682ef0ad439489d502b605fc55284a7039a2b5c55f83e303d607cc0e7816d0982077a02cc00300b102de05b87f282e3000c2f880a6816f001448e40a7895607dc09e822d02aa2b3413b40918362085c184809080af015c053807d0812101405b406982ee0c0c03440d9829a060c10480d913b6279411d8a0b040a282206cc14d030608243f78919000a27941468a0a80570f8401580d902e20c0c2a1836d1225) (q (ReplayFast.packedGroup 6 0x77c3ec4061904a0d8c01887b480b708dc40182a5041a201a025c02500b6018403f88891106221c0ad82b50456012c269845109be0e5409e80f3053d01fe142823704b201fc0f9889b01130c0c150407f912a07dc032c31902b62242030c05b10ee03dc43d405b80b600940308285046e10e412c84e5099e0c0c03182a114ed018611b82850872096427284cf0606018c030801905422a6a030c089129d016e142802500b6291415286131491016e142823700c2113c12c84e5099e0c0c031805b14b5018e15281e101fa09aa02dc2a106060c6c4bd81b100b5018649880f71269009603280d900ca009411b809100c220ac102882680c3018444c8205112d018614284b108722ac4267801900c62a5200cc1f700320ce201cc1ab075e082c17f4019889612e4258846103ee2c5c18c85c9021a0064030807f007209aa048c23710861f1c4aa8089850a10e429c809280cb0224032823701220bdc080843909ea026429088170692203a04cc2f7050a03fc21c81eb09ea133c290826b052e29dc4c08405075e0bfc1058331077e071c12a4091907e1f04142893d054a184c4a040898122009411b80bf01320bdc0cc8197089e08b427a847b0a42020c04480b1046a116c00f40b18fca03ac41240898a460c1c182844b0956113c29c84cf050a07ac13582970592007c04481f506d61e3457b8166813308dc05b80988123009403282370122026417b80b10f4e08d43d640b185ee10e422580d50a46133c25c830301622094152814904de09aa058c363046a2c5c3da83430fa902663e287cd01f21e72048c237050a02dc17b80910a1e02c404c889501ee227204cc303046e0d8c11a88351126213c17f8099066a0eba058c28505ee143c1838305016210e40b0822d03d613d426785390332065c23d852104d6020c15282a701121e340a540b7826e210405b8846826f0a1421c81eb04b2139426785390126253c37f86fd054a0acc14e815304d5024e2208461089612e40fb8b1708260ce418c85c9035e06b40ab810d0286066c00c84bd012503ee4ad82571299022622584b903ee2c5c19f8319082606bc09b402580ca0094402828510f208dc5308a59054a113c26781a104d5009601282f701f61e8414280ff0a1e212c43e8303011103ee01282f7022e03ec09ac80b018a200a07dc237050a03fc2878303089e133c13582a512f6022620281b8804b20f449c823712620a940124065832a019404480bf846e02fc07d833903ea04d207dc23714fe26ec0fd831902b629ea05fc237089e13d405f80fb0a420a444de8349003d03ee48480eb127902fe11b844f099e0ce40fa81f702c6007c3f2890d054a0a1417b826a8113019404480bf01b322145398811054a0a143098a7a817f065411b835d067207dc55080d9131d02260328237011202fc17b80fb0203220c11a888881f700c417c80e111cd02fe3e0883f127a0a14152810100622292044c195046e04ec17b80fb02c20ce404481f7034602fc428408981120ce20b0c339006207dc17c80e111e904ee0ca823706720d740fb895b120203660d180bf8276074a032c195046e01940b0844f089613d425c80d9017e24b206cc2f70a42036400f8349136d05865318a4702d226ca032c03100c9057e17b80c586920752032c1950162031411b81170346057c4968a470e9e29343ff887311b6291417b827100c9057e0e9826d046e0d7409d87d1057e07aa09dc0e90a0e06ac2ed412b829a260a094c22d088a07dc5668aaf098d02ae1a481f7027602ac1d084aa82430d240fb818915b612e42718265006d01b6076856d06960994036411d83f60d3c055411794ce298452d887d01f30a941a4800b159503be015880e81db0dec0ba40e5800e0e6a03cc2b50466135c271807904e50386005839a81bb056c22c40b5816a08c202ac2b500aa09ca06cc17508b62972069c02f136d03361d380f8818302ec046809e804300844ee40b78692111422784df09ea0a741328b22811b02dc04680210615023622784f50042023424d891a80e70ae40ac83b9064a112c039851701820f8a026c2b70099032e15b807506ce113c1c18377064213941a082af0091019615b838300b2019403a836706820d140af80e106420a1c07240bb802e053405940ad92d605344b34077807e01da053c017016501de00b8076811f0f9406e4057856e015a044c1f7113d01f6142882480ef01dc04489ed13fe01f44f04089815a01de0a6807713e227d44f783490056023a03bc1790112053403b80a70692033425584b9028a03bc1f940a78176032a044c0a7029a282c044802f1345029e0bc80a6819b0d2427184f305360a7a065c44b0972278c0fb8213162d029e0be8021141a112c05389e681870c3c11740bf9272069c48340b78042280a059c02113f5027e0108a08811f0bf41f9408d80422832044c9eb019a27d203bc08f13e1018e54f882b056a08aa02dc3a908490086010814d0165008602d8919141627940068063133a008407689da8043016c4f280630042282c4ce8919001a070408e815500ed018e02d89e51232008404f89db006a0024017886080b702cc010809f0186018c04489eb1176274c4ca89e300b6032c4b1408980c6027c0618021016e023405f820702b6022415c81d6811b008405b89d90112245c00682988113) (ReplayFast.packedGroup 6 0x255c11b81a880bb0174002812901ca2a8a02ec82d00f2207202cc00f046e01ec08f81a9150100f6007803d00b6292a01ec00f00b601fc1cd800f00b62a02019c12f0205003e008800f14b60044007893700b200cc007803d01e2299c2928b2309ea14044044059807a003c01980f114ce0d2459184ef09be078443e4033801e00f4530400f80220164007803305b6253454d800d08aa00d6017801e8067003c02c802d0066256c453834902b201ec08f810f093e02944ab4033805a0bdc006823505f223da007c0331126003c1f0882305962a5a019c00f00b20174037889f00660f844184033854a003417b86110a0a148c26782b106060464135400f80b202045428059006a020416d80330192003c07f8285131201a428740818102251c03c89568103003417b8235089608cc551403580b202041978035152d0206040805d908a017407d408185ee00340378a93113e1e543cc8439054a0754267826b067a0524291821b042901be00683c880d30c0c1734059807a254c01e800d07362a7201ec03d00b206d404180b480b3067c0fe403d802201644da80590022053452a808f00b201bc0488011126e00f443e40598022053402c89c100b2007c008808f00b2215415282d1060614c44e740598022023c0a68059128e223454981fb017a2a1202cc091011e00440348081129a004404780690102256c02c82a502f60472040c08f0022016401ec4190262037c0ca803c80b3227c0fd8058807b04fc0638279010e111423d828308ce00f4040408784f2096423d8303018e0bbc17982f50676021c0c08af48123023c0a68011015e06540488a55136a06cc404893710fa0a1413c80c704b211ec18185bf010d0246048814d011e00440d98035151d0246008808f0366110401a8ab1105a084418182d0811f00bc00880af033e02440de82d1011e063a041c1bd01050246057819d019d023e203831500f6054407183b707aa0334110408383fe064a03fc00b001a20fa039c44b046629ec1708a83046a29d2034c00b001a211202dc01307c2016c034806f8016003441e406980b6004c034806510f901a6009805b00ca295452d82a5041a2992032c1310836037a030c1f50671016e030805b08721394005812901c202a454c81e10676077c4c8405b80b6018600980610252112c119889c80b7004c02d8061855a04c4083405b81c2016c00980df083204fc0ca806102522a62030c06d015605844e8405f867213142e4405b953a2a7c012c1f7004901660bd85c880770be4473403985720162012c44b09720ce40c581950071004e00980250076205c3d187c1101a0534408815f01dd00ee00980250076053402d88050f7e1e8417b813480b70094009803b029a016c3d4879d0f5a1e9c17b80e70f55016e02d823700be1f343e581f7081608fc3dc405f846e017c411815f1061017e11f805f03ee102c0af87d480bf1f6c192882e80b7053411b882b03ee102c414823f0fad00ee11b87c310021e9440c881f03ee102c3e982a5103a00dc0f6881a806f0bdc00cc2bd006d004e012823700b6004c00c883f1102053444282f70201006600c814d046e00ec421884707fe210201dc14d046e00ec44c889d112a0bdc0398325043220dc428852300d2215a01dc14d03ee01940fb83dd0672172418c81af035a06640b581470a160f241714019846e223c102888a8027016c0128237002600640a6844f09ca00ec49f894304ae24f201dc14d007629fc53c82f7054a011e28284e90a4500ee0a6803b05ee08d40418a748077113c272844b0a2e127c53e8a7314f607840ad84a70632047c208804701b5006611b8a6914e229bc152844b089e127c27284cf03c200dc19d8a6b05e20bd4536826b05ba129a009c23700be004c22584ab00fe25644a7834700e6243401888a88027000423c844f099e112c255849f029a006401d82f70a460c0c009815b15320a9427385048077039454f40138632043c0898139030a02140438013007609aa02fc23700be112c2558061150e2a441a38073138600c44764061846e07dc030831902b601bc544408382b60c6422784f50896145c17b85210a460c0c208827b0501006622784cf029a07dc00c806108160c64141815b029e263203fc44b0a6e07dc049840b06320a0c0ad814f11fd01be22584b903ee2c5c20581890b920c640d58195027e056c081812b0636096c04d81e50bd9018622784f50a420bdc1728377000211e404184cf089614dc25c81f7162e006419f81890b92104c0d781ad05120a2c0cc81410901017e4a481f70632056c4a2405b804a016c43a887f107a053443c82f710ee128c591405b804a08dc02d8a4d125a2914521814d0792291a02dc025046e016c0a68a57149e0a9422784e500be26bc52981f10062237202dc025046e113c27a804b022e016c499823f00c225f418181b10a11016e22784e509ea016c17b82e506060186225849f021608fc202837d07f606ac11e85070222072c0ca811f03b6036c1e7810280b724e412b8930809729444978a570936293a012c025046e012c02d87a10f461eb410287aa80b7016c030880f054a2054409815b056a184c0378283011d018611b843908961394255806100fe0a94106882f00be1f8a03fc825003e073441040618872139403081f303c20cec41781f70816))) (q (q (ReplayFast.packedGroup 6 0x3c07a800503e625d201dc127020d00e600b800585be00ec0858085029a001445780b9005a1f4c4268003089605344bc84ab097205144c24005825605344bc82df02ba00e409f8139095600ec0a6807701721f4c225800511f900e60a6897905be00ec0ae8077008a1f4c11b803904922134017895c8107019c0324079829a01e2030c01100c9014603083f0803f003c00f40478066277c02387fd0a4a21c402883e1145a087c51f4047947e01944ef803301ee28b402388710922021a023c033054a28fc07b8a2d000e053451d892b0106011a044c15d056a080404a825f06a9021e01587fd1446001c0608a19089615b401789aa810b01dc4b0403b8076003c056408385ee28ea040ca2b0102286c4eb84530066283c491819505ee08a451640818922275a03ec525046d006615282f7003228b203cc035143501ce50787f512e203fc509406d806601a61998349143101960328a3c8073057401c40658066019402d8a411252285c01889a903f600b405e886e80cb019451c8033029a28ac0f9800d1251019652082df00660ae41f784468067276400fca3314220194517801f01be1064008813f032a287423a81f71469007e0348a25124a00cc00f406b8062016a032c14d144a01ac0328a3280d71fdc14280071466113c26c808904e901a63fb89d9124a0bdc07f8973146601a40e1858280d3287451987f7146a0b7c0038025142100ce519801113b1007e0a68a2f001a287401587f7146600cc0168a3510d60594018801e8067016c508892500660d545184033889e13d44ec82f705ca0c0c09f8033045a11ec225856d0212041400f8195034a04b40518507010a022c4b981ab014203a404e406180c2289415c8a2880c30aec15b8a3080bf160c09381bb0051017609381d3038a046a02cc05900ed016e46c88d101820154469834900b620cc0f084e115b21484451405b80b6124446688a300aa234c1a4852109ea12ec22981731195016e02d8077007e23a421d858d11c206ac0aa824b11ed016e46b800f118d016605c81ce80ab234402a87b1029a233c07b88d480ab030406f8131078e036c46b4051801621c2027c0b900ed013624282e88097003c4f0403d8016003441d403b92e2258407a812912ed00d6007808d001e004c0a6809e803b030c1504015801e005a009c0a7001f0054009800f127a016c03d8131046e24c44a5815b049200d2009c03d0026114c00e800f0056005401d8195046e115c025823f11f5012e0a68129009e255201dc01d001e00ac00a892d0f8203944a0401d809a00ec00a801302a2037c03d811f08a606540258237003a014411b807912661efc1a48235050a099402a404d802a00ec009815101be01ec08f804b08ae08dc0268051825224ba026c03d03da23ec03c88fe8097252449c895903ba1f3201dc0150026054406f807b023e003c49d892d0f8207744a0401d926a04844a84013803a017400a800f127620fc496801301be04fc15284d112810056026803b0096005401e805108ae08fc4bd4051809a00ec03d811f001e0054015804b046e00f40288457047e00b4458404d807601ec08f800f002a00ac0258237148a00b402888e4809700ec2298195002a003c015804b009a003417b804f043203441a480d2809f00b417c806d024200bc45b404d80f6047c085814d024600b42208aab021e063406e8a5e809700ec00a800f005608dc02582f7005a013411a8a4c809b003c17c823511d5012e0a6826d001e016452380e514f500ee00a801d801e00ac0094015801e020c00a8453032a00745348a4f001a01a200ec083002a01ec0988237007600742298195005e007c0308a5d07a2296201dc03d03da007404180150076115c4bd403b810601ec098801d023e005401d81f708ae01ac4c3403b80fa209454c898b0266129a00ec00f002a0034522839b14e900560418525002a0204041807b023e007452b823700a223b200ec01d010600542298195007a00ec11b822d06ba141c2028ad912f206ac1fd831b009500ee0fb800d00bd00560418525003a020c039803b000a02040268015010e013c4714087800a0f243b088df0152032a026c00502520be428088f309ea133c142804d03d502060168082809b0bdc21185208077020401d880b0f660134402403b801a00ea040c03d0102202c4028349046e03ac17b85210fbe13ac22b845300f6095423c87d1032a071c04280a1012d02060068129105600c40584073803a020c01e800d005a02040f6800d050a01d407b88f5025201ca040c03b00ae1eca039c0f7015225fa01dc12905f21eda00ec081003a003c406800f14860014225823314d90076007801d0076293452380eb009a26b401888da807700340078072803b020c007803b005a236c03d811f003a292201dc083001a003c2258233005a00ea019c1a30065020e00780130103019401e407f85ea09aa02ec00f00b50166535802b102100f602c8a5b007a016402e8a6101d600bc4da405d80b224dc02e814d00b2238452a800d00ad01be19d82f280bb00b401e4059807a0164229807b032a047c016805d026208dc034c06100690176007893d11ca0034028405980ba00f402c807b026200b4017823705f2049447880ed1169016601e807b0262016202ec05d0a4a00f202ec14d007a01ec08f805900ba) (ReplayFast.packedGroup 5 0x2e009800f000600fc43440038002000c00a800b14d6049c21d81bb00522a2a005c015002e002c02f8946802f002c001893a8017000c00582a5006e29c401f80148017002c00ac001001e00cc51380191245002e001803f14d1000e0078003008e003c00180330016057c49140038306013c001400b801600040078a27001a0a345464003802e0054001800d000a0a345494017800229ac5348a7102be24ea00ac80d001a002c146881e80270004007852b0102289a006c00114a208e40008a51001e283c527812700f6295c0628874800b035c03b4001800200fc01a8021000200440008035007e0192000c00d000a004c00780790002077c18d80828027001400680790002077c18d8067029a27f2006c005029a006c02c800113d90026007803c800b00140048a810012003403b814d0172049c00e400d829a004c5104009801205340098921001a07cc0194009802e053400480b9024e007453b4009802e02e4004831104a100262958016800b00540028009142a005c01187f501ee007a011c0df027e00cc011800d123d008e029805b005a00c443389a5054a179c26d84650086247a004c023002e00140198009060600e402d802d007a11140f9825908ce1fe4436828301be04c41528027027e010201cc07106cd00260028033029a00e402d803b0012097403a403b800a016c00b800d046e249c06f813f011100e6002802d007a00140f9886d00de0cca011c005029a001c142844f09ca133c1638259060600cc02881f300c600b4436400980660144282400580b2000600280770a560004002808500ed0006002800900ee00e405c81270046053401d844509be000426682a50666179c19d880705e20a1403f403b803a296a01cc023000a01dc05c8127029a007443e4023889612ac0028077024e10ec0d5858d02aa04e409f8023020500be01d888e801300240a6802e80130024002814d008a00e411b828d111d0116002852b017500e600280b9017500260a68009005f10bc0024009800a053400481f700760fdc0b887ea801300140a689ff029a06dc02e8a92800b00d4002814d0012275c017814d025228b2017c005029a00d40068922801300140a68a0f029a012a002c015000a00b4004802d00b6080c01940098066015c02d4005800a00540198867008e002422784e5054a0bb4024806b1349002600280150012247a002c015000a00bc01c8016805f00cc005800d063e20ec0168055022a00bc19140398252011a002c0050072007c4b44039800a25ec03b803b13150016002897f000a00e4022828d1321001601c81f3000900e601c8045010b02e411b40458072)) (q (ReplayFast.packedGroup 3 0x4004800f008e04a40014009801e00444904001801e00cc000800f008e0f240048011143d002600180010049001e03e8008800703040078005123e000400680c10026001400380030016003c3fa828505ee01cc2b9840503a6071c1fd8033060601340234005800a004e060800f00360192005c0c1001e02e4019800f01720034292806910cd001e060801b0182003c009802b0fea001c006800b00b600cc50a83c3008d004e00980c0801700b4060800f0016006c433400b8182003c00d800a8027003c030400d8002298400089e5001e0014509400b800201b450940038166004c001800b1102003c434802f0019) (ReplayFast.packedGroup 0 0xa0304003800f00ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16034 : (runProg 6 (evenMask 217) (s16034,get4 s16034 0) p16034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h69 h73 h74 h85 h98 h116 h118 h121 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u59 := (R u123 Z2999 123)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have u119 := (R u118 (R u117 (R u113 Z2708 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have good : Claims4 f s16034 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z6820 u85 85),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1513 u85 85),(R (R Z7539 u18 18) u101 101),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R (R Z3077 u52 52) u59 59),Z5277⟩,⟨⟨(R Z480 u9 9),Z6983,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7727 u58 58) u119 119),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3433,Z5816⟩,⟨⟨Z920,(R (R Z7187 u74 74) u125 125),Z920,Z920⟩,(R (R Z2188 u74 74) u98 98),Z3756,(R Z6238 u18 18)⟩,⟨⟨(R u96 Z1242 96),(R Z7345 u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2407 48),Z4868,(R Z6588 u119 119)⟩⟩,⟨⟨⟨Z187,(R (R Z6859 u101 101) u119 119),Z187,Z187⟩,⟨(R u96 Z1549 96),(R Z7584 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u118 Z3202 118),Z5473⟩,⟨⟨Z565,(R (R Z7039 u18 18) u74 74),Z565,Z565⟩,⟨Z1924,(R (R Z7831 u58 58) u125 125),Z1924,Z1924⟩,Z3506,(R Z5964 u74 74)⟩,⟨⟨(R (R Z1015 u18 18) u52 52),(R Z7216 u74 74),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,(R u48 Z2247 48),Z3831,(R Z6352 u18 18)⟩,⟨⟨Z1342,(R (R Z7408 u18 18) u58 58),Z1342,Z1342⟩,(R u112 Z2475 112),Z5050,(R Z6719 u85 85)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z6909 u74 74) u101 101),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1629 32),(R (R Z7631 u58 58) u125 125),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z3319,Z5577⟩,⟨⟨(R u69 Z659 69),(R (R Z7087 u18 18) u101 101),(R u69 Z659 69),(R u69 Z659 69)⟩,(R (R Z2024 u101 101) u119 119),Z3614,Z6073⟩,⟨⟨Z1098,(R (R Z7244 u74 74) u119 119),Z1098,Z1098⟩,Z2303,Z3878,(R Z6418 u101 101)⟩,⟨⟨(R u123 Z1401 123),(R Z7458 u58 58),(R u123 Z1401 123),(R u123 Z1401 123)⟩,(R u116 (R Z2680 u114 114) 116),Z5106,(R Z6753 u74 74)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6952 u18 18),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u50 (R u34 Z1726 34) 50),(R (R Z7670 u58 58) u85 85),(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,Z3352,Z5727⟩,⟨⟨Z747,(R (R Z7115 u58 58) u85 85),Z747,Z747⟩,Z2084,Z3666,Z6134⟩,⟨⟨Z1167,(R Z7307 u18 18),Z1167,Z1167⟩,(R u48 Z2350 48),Z4779,(R Z6467 u85 85)⟩,⟨⟨(R u96 Z1446 96),(R (R Z7503 u18 18) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2810 u51 51) u53 53),Z5184,(R Z6785 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6826 u58 58) u85 85),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1517 u85 85) u125 125),(R (R Z7548 u18 18) u119 119),(R (R Z1517 u85 85) u125 125),(R (R Z1517 u85 85) u125 125)⟩,(R u123 (R u116 Z3087 116) 123),Z5304⟩,⟨⟨Z512,(R Z6991 u125 125),Z512,Z512⟩,⟨(R u34 Z1831 34),(R Z7778 u119 119),(R u34 Z1831 34),(R u34 Z1831 34)⟩,Z3447,Z5852⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7191 u74 74),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z2204,Z3761,(R Z6294 u18 18)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7374 u58 58) u101 101),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2429 112),Z4896,(R (R Z6620 u58 58) u101 101)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6866 u58 58),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1575 32),(R Z7601 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z3236 u59 59),Z5505⟩,⟨⟨Z591,(R (R Z7052 u74 74) u125 125),Z591,Z591⟩,(R Z1948 u54 54),Z3522,(R Z6020 u58 58)⟩,⟨⟨(R u116 Z1024 116),(R (R Z7224 u58 58) u74 74),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u112 Z2269 112),Z3861,(R Z6359 u18 18)⟩,⟨⟨(R Z1359 u74 74),(R Z7420 u58 58),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2479 112),Z5062,Z6724⟩⟩,⟨⟨⟨Z289,Z6919,Z289,Z289⟩,⟨(R u96 Z1646 96),(R (R Z7639 u85 85) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z3323,Z5586⟩,⟨⟨Z678,(R (R Z7094 u18 18) u125 125),Z678,Z678⟩,(R u48 Z2032 48),Z3618,(R Z6090 u58 58)⟩,⟨⟨Z1133,(R (R Z7264 u74 74) u125 125),Z1133,Z1133⟩,Z2312,Z4740,(R Z6436 u119 119)⟩,⟨⟨(R u123 Z1406 123),(R (R Z7465 u58 58) u101 101),(R u123 Z1406 123),(R u123 Z1406 123)⟩,(R u118 (R u117 Z2768 117) 118),Z5137,(R (R Z6760 u74 74) u119 119)⟩⟩,⟨⟨⟨Z359,Z6962,Z359,Z359⟩,⟨(R u50 (R u34 Z1732 34) 50),(R Z7697 u101 101),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,Z3380,Z5743⟩,⟨⟨Z762,(R Z7125 u58 58),Z762,Z762⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3684,(R Z6156 u119 119)⟩,⟨⟨(R Z1199 u119 119),(R (R Z7312 u18 18) u101 101),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u48 Z2360 48),Z4817,(R (R Z6482 u58 58) u85 85)⟩,⟨⟨Z1466,(R (R (R Z7509 u18 18) u58 58) u85 85),Z1466,Z1466⟩,(R u118 (R u116 Z2879 116) 118),Z5192,(R Z6795 u18 18)⟩⟩⟩,⟨⟨⟨⟨Z159,Z6832,Z159,Z159⟩,⟨(R u32 Z1522 32),(R (R Z7570 u85 85) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z3121,Z5362⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7012 u101 101) u119 119),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u116 Z1863 116),(R (R Z7793 u119 119) u125 125),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z3455,Z5868⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z7203 u18 18) u74 74) u85 85),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u123 Z2223 123),Z3820,(R Z6318 u101 101)⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R Z7394 u119 119) u125 125),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,(R u112 Z2435 112),Z4904,(R (R Z6692 u58 58) u119 119)⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z6882 u58 58) u125 125),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1580 32),(R (R Z7608 u101 101) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 (R u32 Z3280 32) 48),Z5536⟩,⟨⟨Z618,(R Z7060 u101 101),Z618,Z618⟩,Z1977,Z3531,Z6038⟩,⟨⟨(R u116 Z1031 116),(R (R (R Z7230 u74 74) u85 85) u101 101),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u112 Z2279 112),Z3868,(R (R Z6371 u18 18) u101 101)⟩,⟨⟨Z1374,(R (R Z7426 u85 85) u101 101),Z1374,Z1374⟩,(R u112 Z2484 112),Z5069,Z6735⟩⟩,⟨⟨⟨Z309,(R Z6931 u125 125),Z309,Z309⟩,⟨(R u96 Z1653 96),(R Z7653 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3328,Z5652⟩,⟨⟨Z697,(R Z7099 u101 101),Z697,Z697⟩,(R u48 Z2041 48),Z3644,(R Z6104 u74 74)⟩,⟨⟨(R u118 Z1140 118),(R (R Z7274 u74 74) u119 119),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2319,Z4754,(R Z6452 u85 85)⟩,⟨⟨(R u32 Z1420 32),(R (R Z7485 u119 119) u125 125),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u118 Z2776 118),Z5145,(R Z6767 u85 85)⟩⟩,⟨⟨⟨Z380,(R Z6970 u125 125),Z380,Z380⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7704 u125 125),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z3392,Z5748⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7155 u58 58),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3703,(R (R Z6185 u74 74) u85 85)⟩,⟨⟨(R u32 Z1216 32),(R Z7320 u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2377 112),Z4833,(R Z6502 u101 101)⟩,⟨⟨Z1477,(R Z7515 u18 18),Z1477,Z1477⟩,(R (R Z2996 u114 114) u121 121),Z5230,(R (R Z6802 u18 18) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),(R Z6848 u101 101),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1534 32),(R (R Z7577 u85 85) u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z3158,Z5453⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z7021 u125 125),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R (R Z7814 u101 101) u119 119) u125 125),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z3465,Z5883⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7208 u18 18) u74 74),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2230,Z3827,(R Z6336 u119 119)⟩,⟨⟨Z1313,(R Z7402 u18 18),Z1313,Z1313⟩,(R u48 Z2465 48),Z4926,(R (R Z6707 u58 58) u125 125)⟩⟩,⟨⟨⟨Z263,(R (R Z6903 u18 18) u74 74),Z263,Z263⟩,⟨(R u96 Z1602 96),(R Z7615 u58 58),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 (R u96 Z3306 96) 112),Z5558⟩,⟨⟨Z634,(R Z7082 u18 18),Z634,Z634⟩,Z1993,Z3560,Z6050⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z7237 u74 74) u85 85) u125 125),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R u112 Z2287 112),Z3872,(R Z6402 u85 85)⟩,⟨⟨(R u123 Z1396 123),(R Z7436 u101 101),(R u123 Z1396 123),(R u123 Z1396 123)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5091,(R Z6748 u74 74)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6947 u18 18) u85 85),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1657 96),(R (R Z7660 u85 85) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3337,Z5707⟩,⟨⟨Z735,(R Z7106 u125 125),Z735,Z735⟩,(R u48 Z2050 48),Z3651,(R Z6121 u85 85)⟩,⟨⟨Z1160,(R (R (R Z7289 u74 74) u119 119) u125 125),Z1160,Z1160⟩,(R (R Z2345 u101 101) u125 125),Z4767,(R (R Z6462 u85 85) u101 101)⟩,⟨⟨(R u32 Z1432 32),(R (R Z7493 u18 18) u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2796,Z5160,(R Z6775 u119 119)⟩⟩,⟨⟨⟨Z470,(R Z6975 u85 85),Z470,Z470⟩,⟨Z1796,(R (R Z7711 u101 101) u125 125),Z1796,Z1796⟩,Z3412,Z5788⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7174 u18 18) u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R Z2159 u58 58),Z3716,(R (R Z6218 u74 74) u119 119)⟩,⟨⟨(R u96 Z1229 96),(R Z7334 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2403 48),Z4853,(R Z6524 u58 58)⟩,⟨⟨Z1485,(R Z7532 u18 18),Z1485,Z1485⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123),Z5264,(R Z6814 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6821 u85 85) u101 101),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1514 u85 85) u125 125),(R (R (R Z7542 u18 18) u101 101) u119 119),(R (R Z1514 u85 85) u125 125),(R (R Z1514 u85 85) u125 125)⟩,(R (R Z3078 u52 52) u58 58),Z5280⟩,⟨⟨(R Z481 u9 9),(R Z6984 u101 101),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1818,(R (R Z7729 u119 119) u125 125),Z1818,Z1818⟩,Z3437,Z5830⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z7188 u18 18) u74 74),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2189,Z3758,(R Z6246 u85 85)⟩,⟨⟨Z1254,(R Z7366 u119 119),Z1254,Z1254⟩,(R u48 Z2408 48),Z4875,(R (R Z6614 u101 101) u119 119)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z6860 u58 58) u101 101),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1556 96),(R Z7587 u125 125),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z3207 u125 125),Z5499⟩,⟨⟨Z567,(R Z7040 u74 74),Z567,Z567⟩,⟨(R u34 Z1925 34),(R (R (R Z7850 u58 58) u119 119) u125 125),(R u34 Z1925 34),(R u34 Z1925 34)⟩,Z3510,Z5966⟩,⟨⟨Z1017,(R Z7218 u74 74),Z1017,Z1017⟩,(R u48 Z2248 48),Z3854,(R (R Z6353 u18 18) u85 85)⟩,⟨⟨Z1348,(R (R Z7410 u18 18) u125 125),Z1348,Z1348⟩,(R u112 Z2476 112),Z5053,Z6720⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z6910 u74 74),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1633 32),(R Z7634 u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z3320,Z5579⟩,⟨⟨(R u69 Z664 69),(R Z7088 u18 18),(R u69 Z664 69),(R u69 Z664 69)⟩,(R Z2025 u101 101),Z3615,Z6075⟩,⟨⟨Z1103,(R (R Z7247 u74 74) u125 125),Z1103,Z1103⟩,Z2305,Z3880,(R Z6420 u101 101)⟩,⟨⟨(R u123 Z1402 123),(R Z7460 u125 125),(R u123 Z1402 123),(R u123 Z1402 123)⟩,(R u118 (R u117 Z2762 117) 118),Z5107,(R Z6755 u74 74)⟩⟩,⟨⟨⟨Z353,(R (R Z6955 u18 18) u119 119),Z353,Z353⟩,⟨(R u50 (R u34 Z1728 34) 50),(R (R Z7672 u85 85) u125 125),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,Z3357,Z5730⟩,⟨⟨Z748,(R (R Z7117 u85 85) u125 125),Z748,Z748⟩,(R (R Z2105 u9 9) u33 33),Z3668,(R Z6138 u101 101)⟩,⟨⟨(R Z1195 u85 85),(R (R Z7308 u18 18) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2351 48),Z4799,(R Z6468 u85 85)⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z7504 u18 18) u85 85) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2813 u51 51) u53 53),Z5185,(R Z6789 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z6828 u85 85) u125 125),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z1518 u85 85) u125 125),(R (R Z7551 u18 18) u125 125),(R (R Z1518 u85 85) u125 125),(R (R Z1518 u85 85) u125 125)⟩,Z3108,Z5305⟩,⟨⟨Z519,(R Z7005 u119 119),Z519,Z519⟩,⟨(R u34 Z1833 34),(R Z7779 u58 58),(R u34 Z1833 34),(R u34 Z1833 34)⟩,Z3449,Z5859⟩,⟨⟨Z936,(R (R Z7194 u74 74) u101 101),Z936,Z936⟩,(R Z2212 u59 59),Z3762,Z6298⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7376 u101 101) u125 125),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2430 112),Z4897,(R (R Z6626 u101 101) u125 125)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6868 u125 125),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1576 32),(R Z7602 u58 58),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z3261 u119 119) u125 125),Z5508⟩,⟨⟨(R Z614 u74 74),(R Z7054 u18 18),(R Z614 u74 74),(R Z614 u74 74)⟩,(R u118 Z1966 118),Z3524,Z6030⟩,⟨⟨(R u116 Z1025 116),(R (R Z7226 u74 74) u125 125),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u112 Z2273 112),Z3862,(R Z6368 u18 18)⟩,⟨⟨Z1360,(R Z7422 u125 125),Z1360,Z1360⟩,(R u112 Z2480 112),Z5064,(R Z6727 u119 119)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6920 u85 85),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1647 96),(R (R Z7640 u58 58) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3325,Z5603⟩,⟨⟨Z680,(R Z7095 u85 85),Z680,Z680⟩,(R u48 Z2035 48),Z3619,(R Z6092 u58 58)⟩,⟨⟨(R u118 Z1134 118),(R (R (R Z7268 u74 74) u101 101) u119 119),(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2313,Z4742,(R Z6440 u58 58)⟩,⟨⟨Z1407,(R (R Z7467 u101 101) u125 125),Z1407,Z1407⟩,(R u118 (R u117 Z2769 117) 118),Z5139,(R (R Z6761 u58 58) u74 74)⟩⟩,⟨⟨⟨Z377,(R Z6963 u101 101),Z377,Z377⟩,⟨(R u34 (R Z1734 u33 33) 34),Z7698,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,Z3384,Z5744⟩,⟨⟨Z772,(R Z7127 u125 125),Z772,Z772⟩,Z2110,Z3697,(R Z6160 u58 58)⟩,⟨⟨(R u32 Z1203 32),(R Z7313 u18 18),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2362 48),Z4818,(R (R Z6484 u58 58) u85 85)⟩,⟨⟨Z1474,(R (R (R Z7511 u18 18) u85 85) u125 125),Z1474,Z1474⟩,Z2991,Z5211,(R Z6797 u18 18)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6835 u119 119),Z161,Z161⟩,⟨(R u32 Z1523 32),(R Z7571 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z3127 u53 53) u57 57),Z5414⟩,⟨⟨Z545,(R (R Z7013 u58 58) u101 101),Z545,Z545⟩,⟨(R u116 Z1864 116),(R (R Z7795 u58 58) u125 125),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3456,Z5870⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7204 u18 18) u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2224,Z3821,Z6322⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z7398 u18 18),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u112 Z2436 112),Z4910,(R (R Z6700 u119 119) u125 125)⟩⟩,⟨⟨⟨Z247,Z6888,Z247,Z247⟩,⟨(R u32 Z1582 32),(R (R Z7609 u58 58) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 (R u32 Z3283 32) 48),Z5537⟩,⟨⟨Z621,(R Z7068 u18 18),Z621,Z621⟩,Z1978,Z3555,Z6040⟩,⟨⟨Z1044,(R (R Z7231 u74 74) u85 85),Z1044,Z1044⟩,(R u112 Z2280 112),Z3869,(R (R Z6372 u18 18) u101 101)⟩,⟨⟨Z1388,(R Z7427 u85 85),Z1388,Z1388⟩,(R u112 Z2485 112),Z5070,(R Z6736 u85 85)⟩⟩,⟨⟨⟨Z310,Z6935,Z310,Z310⟩,⟨(R u96 Z1654 96),(R (R Z7656 u85 85) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3331,Z5679⟩,⟨⟨(R Z720 u74 74),Z7100,(R Z720 u74 74),(R Z720 u74 74)⟩,(R u48 Z2044 48),Z3645,(R Z6114 u18 18)⟩,⟨⟨(R Z1142 u85 85),(R (R Z7275 u58 58) u74 74),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R (R Z2342 u101 101) u125 125),Z4757,(R Z6457 u85 85)⟩,⟨⟨(R u32 Z1425 32),(R (R Z7489 u18 18) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u118 Z2780 118),Z5146,Z6770⟩⟩,⟨⟨⟨Z403,(R Z6971 u85 85),Z403,Z403⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7705 u101 101),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3393,Z5749⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7157 u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3704,(R (R Z6186 u74 74) u85 85)⟩,⟨⟨(R u32 Z1218 32),(R Z7324 u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2385 112),Z4848,Z6506⟩,⟨⟨Z1480,(R (R Z7518 u18 18) u119 119),Z1480,Z1480⟩,(R (R Z2997 u114 114) u121 121),Z5259,(R (R Z6805 u18 18) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z184,Z6849,Z184,Z184⟩,⟨(R u32 Z1535 32),Z7579,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z3179 u54 54) u58 58),Z5455⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z7031 u58 58) u119 119),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z7816 u58 58) u101 101) u125 125),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3467,Z5895⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z7211 u18 18) u74 74) u119 119),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u123 Z2231 123),Z3828,(R Z6338 u58 58)⟩,⟨⟨(R (R Z1333 u18 18) u58 58),(R (R Z7403 u18 18) u101 101),(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,(R u48 Z2471 48),Z4932,(R (R Z6708 u58 58) u125 125)⟩⟩,⟨⟨⟨Z267,(R Z6904 u74 74),Z267,Z267⟩,⟨(R u96 Z1603 96),(R Z7617 u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 (R u96 Z3309 96) 112),Z5561⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z7083 u18 18) u85 85),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,Z1996,Z3561,(R Z6053 u85 85)⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7239 u74 74),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2295,Z3874,(R Z6404 u85 85)⟩,⟨⟨Z1397,Z7437,Z1397,Z1397⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5097,(R (R Z6750 u18 18) u74 74)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6948 u18 18),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1658 96),(R (R (R Z7664 u58 58) u85 85) u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3339,Z5720⟩,⟨⟨Z737,(R Z7107 u85 85),Z737,Z737⟩,(R u112 Z2061 112),Z3661,(R Z6122 u85 85)⟩,⟨⟨Z1161,(R (R (R Z7291 u58 58) u74 74) u125 125),Z1161,Z1161⟩,(R (R Z2346 u101 101) u125 125),Z4769,(R (R Z6464 u85 85) u101 101)⟩,⟨⟨(R u96 Z1440 96),(R Z7494 u18 18),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2797,Z5164,(R Z6778 u125 125)⟩⟩,⟨⟨⟨Z471,(R (R Z6978 u85 85) u119 119),Z471,Z471⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7714 u119 119),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z3417,Z5795⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7176 u74 74) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2165,Z3719,(R (R Z6224 u58 58) u74 74)⟩,⟨⟨(R u96 Z1232 96),(R (R Z7335 u85 85) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2404 48),Z4854,(R Z6570 u101 101)⟩,⟨⟨Z1486,(R (R Z7535 u18 18) u119 119),Z1486,Z1486⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123),Z5265,(R Z6815 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R Z6822 u85 85),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1515 u125 125),(R (R (R Z7543 u18 18) u58 58) u101 101),(R Z1515 u125 125),(R Z1515 u125 125)⟩,(R u123 (R u116 Z3080 116) 123),Z5287⟩,⟨⟨(R Z483 u9 9),Z6985,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u34 Z1822 34),(R (R Z7773 u58 58) u101 101),(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z3445,Z5831⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z7189 u74 74),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z2191,Z3759,(R Z6262 u101 101)⟩,⟨⟨Z1255,(R Z7369 u125 125),Z1255,Z1255⟩,(R u48 Z2410 48),Z4878,(R (R Z6616 u101 101) u119 119)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6862 u101 101) u125 125),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1558 96),(R Z7597 u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z3211,Z5501⟩,⟨⟨Z568,(R Z7042 u74 74),Z568,Z568⟩,(R u34 Z1931 34),Z3519,(R Z5981 u85 85)⟩,⟨⟨Z1018,(R (R Z7219 u74 74) u101 101),Z1018,Z1018⟩,(R u48 Z2259 48),Z3859,(R (R Z6356 u18 18) u85 85)⟩,⟨⟨Z1351,(R Z7411 u85 85),Z1351,Z1351⟩,(R u112 Z2477 112),Z5056,Z6722⟩⟩,⟨⟨⟨Z287,(R (R Z6914 u58 58) u74 74),Z287,Z287⟩,⟨(R u32 Z1642 32),(R (R Z7635 u85 85) u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3321,Z5580⟩,⟨⟨(R Z667 u73 73),(R (R Z7091 u18 18) u119 119),(R Z667 u73 73),(R Z667 u73 73)⟩,(R (R Z2027 u101 101) u119 119),Z3616,(R Z6086 u119 119)⟩,⟨⟨(R Z1119 u54 54),(R (R Z7261 u74 74) u119 119),(R Z1119 u54 54),(R Z1119 u54 54)⟩,Z2309,Z3881,Z6424⟩,⟨⟨(R u123 Z1404 123),(R Z7461 u101 101),(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u118 (R u117 Z2763 117) 118),Z5110,(R (R Z6756 u74 74) u101 101)⟩⟩,⟨⟨⟨Z354,(R (R Z6958 u18 18) u125 125),Z354,Z354⟩,⟨(R u50 (R u34 Z1729 34) 50),(R (R (R Z7682 u58 58) u85 85) u119 119),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,Z3372,Z5731⟩,⟨⟨Z749,(R Z7120 u101 101),Z749,Z749⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3670,(R Z6140 u101 101)⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z7309 u18 18),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u48 Z2352 48),Z4805,(R (R Z6478 u85 85) u119 119)⟩,⟨⟨(R u96 Z1456 96),(R (R Z7505 u18 18) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2840,Z5186,(R Z6792 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z6830,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u32 Z1520 32),(R (R (R Z7563 u18 18) u119 119) u125 125),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z3109,Z5306⟩,⟨⟨Z522,(R Z7006 u58 58),Z522,Z522⟩,⟨(R u116 Z1852 116),(R Z7781 u125 125),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3451,Z5864⟩,⟨⟨Z941,(R (R Z7201 u74 74) u125 125),Z941,Z941⟩,(R Z2214 u59 59),Z3763,(R Z6302 u85 85)⟩,⟨⟨Z1281,(R Z7379 u119 119),Z1281,Z1281⟩,(R u112 Z2433 112),Z4900,(R (R Z6627 u101 101) u125 125)⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z6878 u58 58) u119 119),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u32 Z1578 32),(R Z7604 u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z3264,Z5531⟩,⟨⟨Z616,(R Z7056 u85 85),Z616,Z616⟩,(R u118 Z1970 118),Z3525,(R Z6034 u74 74)⟩,⟨⟨(R u116 Z1028 116),(R (R Z7227 u74 74) u85 85),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u112 Z2274 112),Z3863,(R (R Z6369 u18 18) u101 101)⟩,⟨⟨Z1362,(R Z7423 u85 85),Z1362,Z1362⟩,(R u112 Z2481 112),Z5065,(R Z6730 u125 125)⟩⟩,⟨⟨⟨Z300,Z6923,Z300,Z300⟩,⟨(R u96 Z1650 96),(R (R Z7642 u85 85) u125 125),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3326,Z5646⟩,⟨⟨Z694,Z7096,Z694,Z694⟩,(R u48 Z2038 48),Z3632,(R Z6098 u125 125)⟩,⟨⟨Z1138,(R (R (R Z7269 u58 58) u74 74) u101 101),Z1138,Z1138⟩,Z2314,Z4746,(R Z6450 u85 85)⟩,⟨⟨(R u32 Z1414 32),(R Z7473 u125 125),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u118 Z2774 118),Z5143,(R (R Z6763 u74 74) u125 125)⟩⟩,⟨⟨⟨Z378,(R Z6967 u119 119),Z378,Z378⟩,⟨Z1765,(R Z7701 u119 119),Z1765,Z1765⟩,Z3385,Z5745⟩,⟨⟨Z774,(R Z7144 u125 125),Z774,Z774⟩,(R (R Z2130 u97 97) u121 121),Z3699,(R Z6170 u74 74)⟩,⟨⟨(R u32 Z1212 32),(R (R Z7316 u18 18) u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2364 48),Z4821,(R (R Z6490 u85 85) u125 125)⟩,⟨⟨Z1475,(R Z7513 u18 18),Z1475,Z1475⟩,(R (R Z2993 u114 114) u121 121),Z5217,(R (R Z6798 u18 18) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),(R Z6836 u58 58),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1531 32),(R (R Z7574 u85 85) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R Z3130 u53 53) u57 57),Z5417⟩,⟨⟨Z548,(R (R Z7015 u101 101) u125 125),Z548,Z548⟩,⟨(R Z1866 u98 98),(R (R Z7802 u101 101) u125 125),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3460,Z5871⟩,⟨⟨Z967,(R (R Z7206 u18 18) u74 74),Z967,Z967⟩,(R u123 Z2227 123),Z3823,Z6324⟩,⟨⟨Z1307,(R (R Z7399 u18 18) u85 85),Z1307,Z1307⟩,(R u48 Z2457 48),Z4912,(R (R Z6705 u58 58) u125 125)⟩⟩,⟨⟨⟨Z261,(R Z6893 u101 101),Z261,Z261⟩,⟨(R u96 Z1599 96),(R (R Z7611 u101 101) u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 (R u32 Z3284 32) 48),Z5540⟩,⟨⟨Z622,(R Z7079 u58 58),Z622,Z622⟩,Z1989,Z3557,Z6042⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R (R Z7234 u74 74) u85 85) u119 119),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,(R u112 Z2281 112),Z3870,(R (R Z6388 u18 18) u119 119)⟩,⟨⟨(R u123 Z1390 123),(R (R Z7431 u58 58) u85 85),(R u123 Z1390 123),(R u123 Z1390 123)⟩,(R u112 Z2487 112),Z5071,(R Z6740 u101 101)⟩⟩,⟨⟨⟨Z320,(R Z6943 u58 58),Z320,Z320⟩,⟨(R u96 Z1655 96),(R (R Z7657 u58 58) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3333,Z5692⟩,⟨⟨(R Z723 u74 74),(R Z7103 u119 119),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u48 Z2045 48),Z3647,Z6118⟩,⟨⟨Z1148,(R (R Z7277 u74 74) u125 125),Z1148,Z1148⟩,(R Z2343 u101 101),Z4760,(R Z6458 u85 85)⟩,⟨⟨(R u32 Z1426 32),(R Z7490 u18 18),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u118 (R Z2786 u114 114) 118),Z5147,(R Z6771 u101 101)⟩⟩,⟨⟨⟨Z404,(R Z6973 u85 85),Z404,Z404⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7708 u101 101) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3394,Z5782⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7169 u119 119) u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2136,Z3706,(R Z6190 u74 74)⟩,⟨⟨(R u32 Z1219 32),(R Z7328 u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2386 112),Z4850,Z6508⟩,⟨⟨Z1483,(R (R Z7521 u18 18) u125 125),Z1483,Z1483⟩,(R u123 Z3035 123),Z5262,(R Z6806 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z6853 u58 58),Z185,Z185⟩,⟨(R u96 Z1546 96),(R Z7580 u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z3180 u54 54) u58 58),Z5459⟩,⟨⟨(R Z563 u67 67),(R (R Z7033 u119 119) u125 125),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7827 u58 58) u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3500,Z5956⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z7214 u18 18) u74 74) u125 125),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u123 Z2235 123),Z3829,(R Z6340 u58 58)⟩,⟨⟨Z1335,(R Z7404 u18 18),Z1335,Z1335⟩,(R u112 Z2472 112),Z4971,(R Z6714 u74 74)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z6905 u74 74) u85 85),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1605 96),(R (R Z7627 u58 58) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 (R u96 Z3310 96) 112),Z5564⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7084 u18 18),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z2001,Z3564,(R Z6054 u85 85)⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z7240 u74 74) u101 101),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2300,Z3875,Z6406⟩,⟨⟨(R u123 Z1399 123),(R Z7443 u125 125),(R u123 Z1399 123),(R u123 Z1399 123)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5100,(R Z6751 u74 74)⟩⟩,⟨⟨⟨Z336,(R Z6950 u18 18),Z336,Z336⟩,⟨(R u50 (R u34 Z1724 34) 50),(R (R (R Z7666 u85 85) u101 101) u125 125),(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,Z3341,Z5723⟩,⟨⟨Z739,(R Z7109 u85 85),Z739,Z739⟩,(R u112 Z2073 112),Z3663,(R Z6124 u85 85)⟩,⟨⟨Z1164,Z7298,Z1164,Z1164⟩,(R (R Z2347 u101 101) u125 125),Z4773,(R Z6465 u85 85)⟩,⟨⟨(R u96 Z1444 96),(R (R Z7497 u18 18) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2807,Z5173,(R Z6779 u18 18)⟩⟩,⟨⟨⟨Z472,(R (R Z6979 u58 58) u85 85),Z472,Z472⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7715 u58 58),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z3427,Z5810⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7179 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2168,Z3721,(R (R Z6229 u74 74) u125 125)⟩,⟨⟨(R u96 Z1236 96),(R Z7336 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2405 48),Z4857,(R Z6572 u101 101)⟩,⟨⟨Z1498,(R (R Z7536 u18 18) u58 58),Z1498,Z1498⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123),Z5266,(R Z6817 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z6825 u85 85) u119 119),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z1516 u85 85) u125 125),(R (R (R Z7545 u18 18) u101 101) u125 125),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,(R u123 (R u116 Z3086 116) 123),Z5303⟩,⟨⟨(R Z484 u9 9),(R Z6988 u119 119),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1825,(R (R Z7775 u101 101) u125 125),Z1825,Z1825⟩,Z3446,Z5837⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7190 u74 74) u85 85),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z2200,Z3760,(R Z6282 u58 58)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7373 u101 101) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2411 48),Z4884,(R (R Z6618 u58 58) u101 101)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6865 u119 119),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1573 32),Z7598,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z3234 u59 59),Z5502⟩,⟨⟨Z588,(R (R Z7050 u58 58) u74 74),Z588,Z588⟩,(R u34 Z1937 34),Z3521,Z5986⟩,⟨⟨(R u116 Z1019 116),(R (R Z7223 u74 74) u119 119),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u48 Z2261 48),Z3860,(R Z6358 u18 18)⟩,⟨⟨(R Z1354 u74 74),(R Z7415 u101 101),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u112 Z2478 112),Z5058,(R Z6723 u101 101)⟩⟩,⟨⟨⟨Z288,(R (R Z6916 u74 74) u125 125),Z288,Z288⟩,⟨(R u96 Z1643 96),(R Z7636 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3322,Z5582⟩,⟨⟨Z676,(R (R Z7092 u18 18) u58 58),Z676,Z676⟩,(R Z2028 u119 119),Z3617,(R Z6088 u119 119)⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R (R Z7262 u58 58) u74 74),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,Z2311,Z3886,(R Z6434 u119 119)⟩,⟨⟨(R u123 Z1405 123),(R (R Z7464 u101 101) u119 119),(R u123 Z1405 123),(R u123 Z1405 123)⟩,(R u118 (R u117 Z2764 117) 118),Z5122,(R Z6757 u74 74)⟩⟩,⟨⟨⟨Z356,(R Z6959 u85 85),Z356,Z356⟩,⟨(R u50 (R u34 Z1731 34) 50),(R (R (R Z7686 u58 58) u85 85) u125 125),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,Z3375,Z5733⟩,⟨⟨Z761,(R Z7124 u119 119),Z761,Z761⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3672,(R Z6154 u119 119)⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7311 u18 18),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u48 Z2359 48),Z4812,(R (R Z6480 u85 85) u119 119)⟩,⟨⟨(R u96 Z1458 96),(R (R (R Z7508 u18 18) u85 85) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R (R Z2866 u52 52) u54 54),Z5189,(R (R Z6794 u18 18) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6831 u101 101),Z141,Z141⟩,⟨(R u32 Z1521 32),(R Z7569 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z3115,Z5309⟩,⟨⟨Z531,(R Z7008 u125 125),Z531,Z531⟩,⟨(R u116 Z1854 116),(R (R Z7791 u58 58) u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3452,Z5865⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7202 u18 18) u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u123 Z2218 123),Z3764,Z6306⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z7382 u125 125),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,(R u112 Z2434 112),Z4903,(R Z6640 u119 119)⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z6880 u119 119) u125 125),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u32 Z1579 32),(R Z7605 u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 (R u32 Z3274 32) 48),Z5534⟩,⟨⟨(R Z617 u74 74),Z7059,(R Z617 u74 74),(R Z617 u74 74)⟩,(R (R Z1972 u98 98) u101 101),Z3528,(R Z6036 u74 74)⟩,⟨⟨(R u116 Z1030 116),(R (R Z7229 u74 74) u85 85),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u112 Z2275 112),Z3866,(R (R Z6370 u18 18) u101 101)⟩,⟨⟨Z1371,(R Z7425 u85 85),Z1371,Z1371⟩,(R u112 Z2482 112),Z5068,(R Z6734 u18 18)⟩⟩,⟨⟨⟨Z308,(R Z6924 u101 101),Z308,Z308⟩,⟨(R u96 Z1651 96),(R (R Z7652 u85 85) u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3327,Z5649⟩,⟨⟨Z695,Z7098,Z695,Z695⟩,(R u48 Z2039 48),Z3641,(R Z6102 u74 74)⟩,⟨⟨(R u118 Z1139 118),(R (R (R Z7271 u74 74) u101 101) u125 125),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2315,Z4751,(R Z6451 u85 85)⟩,⟨⟨(R u32 Z1418 32),(R (R Z7483 u58 58) u119 119),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u118 Z2775 118),Z5144,Z6766⟩⟩,⟨⟨⟨Z379,(R Z6968 u58 58),Z379,Z379⟩,⟨Z1770,(R Z7702 u58 58),Z1770,Z1770⟩,Z3388,Z5746⟩,⟨⟨Z777,(R Z7154 u119 119),Z777,Z777⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3701,(R Z6174 u74 74)⟩,⟨⟨(R u32 Z1215 32),(R (R Z7319 u18 18) u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2375 112),Z4827,Z6498⟩,⟨⟨Z1476,(R (R Z7514 u18 18) u101 101),Z1476,Z1476⟩,(R (R Z2994 u114 114) u121 121),Z5227,(R Z6799 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),(R Z6838 u125 125),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1533 32),(R (R Z7575 u58 58) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z3131 u53 53) u57 57),Z5422⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z7018 u119 119),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1873,(R (R (R Z7812 u58 58) u101 101) u119 119),Z1873,Z1873⟩,Z3462,Z5872⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R (R Z7207 u18 18) u74 74) u101 101),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u123 Z2229 123),Z3824,(R Z6334 u119 119)⟩,⟨⟨Z1310,(R Z7400 u18 18),Z1310,Z1310⟩,(R u48 Z2462 48),Z4916,(R (R Z6706 u58 58) u125 125)⟩⟩,⟨⟨⟨Z262,(R Z6900 u125 125),Z262,Z262⟩,⟨(R u96 Z1600 96),(R Z7614 u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 (R u96 Z3300 96) 112),Z5541⟩,⟨⟨Z628,(R Z7081 u125 125),Z628,Z628⟩,Z1990,Z3559,(R Z6046 u18 18)⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R (R Z7235 u58 58) u74 74) u85 85),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,(R u112 Z2286 112),Z3871,(R (R Z6392 u18 18) u58 58)⟩,⟨⟨(R u123 Z1395 123),(R (R Z7433 u85 85) u125 125),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u116 Z2672 116),Z5072,(R Z6747 u125 125)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z6945 u125 125),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1656 96),(R (R Z7659 u85 85) u125 125),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3335,Z5704⟩,⟨⟨Z724,(R Z7104 u58 58),Z724,Z724⟩,(R u48 Z2048 48),Z3649,Z6120⟩,⟨⟨Z1149,(R (R (R Z7287 u58 58) u74 74) u119 119),Z1149,Z1149⟩,(R Z2344 u125 125),Z4763,(R (R Z6461 u85 85) u101 101)⟩,⟨⟨(R u32 Z1431 32),(R Z7492 u18 18),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2795,Z5157,Z6772⟩⟩,⟨⟨⟨Z405,(R (R Z6974 u85 85) u101 101),Z405,Z405⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7709 u58 58) u101 101),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3397,Z5785⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7171 u58 58) u125 125),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u34 Z2145 34),Z3710,(R Z6198 u74 74)⟩,⟨⟨(R u32 Z1221 32),(R Z7331 u125 125),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2402 48),Z4852,(R Z6520 u119 119)⟩,⟨⟨Z1484,(R (R Z7531 u18 18) u101 101),Z1484,Z1484⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123),Z5263,(R Z6810 u101 101)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z6855 u125 125),Z186,Z186⟩,⟨(R u96 Z1547 96),Z7581,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z3184 u54 54) u58 58),Z5463⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z7035 u58 58) u125 125),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7829 u119 119) u125 125),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3505,Z5958⟩,⟨⟨Z989,(R (R Z7215 u74 74) u85 85),Z989,Z989⟩,(R u48 Z2243 48),Z3830,(R Z6346 u125 125)⟩,⟨⟨Z1338,(R (R Z7407 u18 18) u119 119),Z1338,Z1338⟩,(R u112 Z2473 112),Z5007,(R Z6717 u18 18)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6906 u74 74),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1606 96),(R (R Z7629 u119 119) u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3317,Z5565⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7086 u18 18),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z2002,Z3613,Z6058⟩,⟨⟨Z1095,(R Z7241 u74 74),Z1095,Z1095⟩,Z2301,Z3877,Z6414⟩,⟨⟨Z1400,(R Z7453 u101 101),Z1400,Z1400⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5101,(R (R Z6752 u74 74) u85 85)⟩⟩,⟨⟨⟨Z346,(R (R Z6951 u18 18) u101 101),Z346,Z346⟩,⟨(R u34 Z1725 34),(R (R Z7669 u85 85) u119 119),(R u34 Z1725 34),(R u34 Z1725 34)⟩,Z3351,Z5724⟩,⟨⟨Z740,(R Z7111 u85 85),Z740,Z740⟩,Z2083,Z3665,Z6126⟩,⟨⟨Z1165,(R Z7299 u101 101),Z1165,Z1165⟩,(R u48 Z2349 48),Z4775,(R Z6466 u85 85)⟩,⟨⟨(R u96 Z1445 96),(R (R Z7500 u18 18) u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2809 u51 51) u53 53),Z5183,(R Z6781 u85 85)⟩⟩,⟨⟨⟨Z475,(R (R Z6981 u85 85) u125 125),Z475,Z475⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7717 u125 125),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3430,Z5813⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7184 u74 74) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z2184 u74 74) u98 98),Z3735,(R (R Z6231 u74 74) u125 125)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7339 u85 85) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2406 48),Z4858,(R Z6586 u119 119)⟩,⟨⟨Z1504,(R (R Z7538 u18 18) u125 125),Z1504,Z1504⟩,(R (R Z3075 u58 58) u59 59),Z5267,(R Z6818 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16034 ok16034)
