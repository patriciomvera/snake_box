import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s10745 : Store4 := (node (node (node (node (node (lf 1204357) (lf 139654621749462) (lf 90168141365284) (lf 1204357)) (node (lf 98967590576260) (lf 3227987) (lf 115455969345610) (lf 98967590576260)) (node (lf 12819292335) (lf 76970780409868) (lf 12819292335) (lf 12819292335)) (node (lf 134705007206597) (lf 882787994900447254) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 122893) (lf 17114783935) (lf 115454224252970) (lf 122893)) (node (lf 97318390243469) (lf 3244411) (lf 97318390243469) (lf 97318390243469)) (node (lf 13826064583) (lf 738668409180684302) (lf 13826064583) (lf 13826064583)) (node (lf 14564384921) (lf 90167201529882) (lf 14564384921) (lf 14564384921))) (node (node (lf 10134659219) (lf 3227941) (lf 115454224449578) (lf 10134659219)) (node (lf 64324987412517) (lf 666607516607741960) (lf 64324987412517) (lf 64324987412517)) (node (lf 59928820162629) (lf 81366679240724) (lf 59928820162629) (lf 59928820162629)) (node (lf 14832804045) (lf 107756703334426) (lf 14832804045) (lf 14832804045))) (node (node (lf 7969822190145161560200) (lf 3473719) (lf 891820485607211076) (lf 7969822190145161560200)) (node (lf 104465954168982) (lf 675616914885754892) (lf 104465954168982) (lf 104465954168982)) (node (lf 185823505596499) (lf 891794097328144404) (lf 185823505596499) (lf 185823505596499)) (node (lf 16644964552) (lf 135247849668634) (lf 16644964552) (lf 16644964552)))) (node (node (node (lf 11074084997) (lf 16712130805) (lf 4966400038) (lf 11074084997)) (node (lf 22542605918217) (lf 3318163) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564861) (lf 945832893065281548) (lf 1564861) (lf 1564861)) (node (lf 9002984002601856041108) (lf 82468338548758) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 221199) (lf 3318163) (lf 107757106135082) (lf 221199)) (node (lf 11142112669538808283150) (lf 7822230227550390878248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535120453701) (lf 78070291972110) (lf 44535120453701) (lf 44535120453701)) (node (lf 67626072694859) (lf 4966367258) (lf 67626072694859) (lf 67626072694859))) (node (node (lf 1220629) (lf 3326247) (lf 8187887658) (lf 1220629)) (node (lf 134702859460773) (lf 891787497708011528) (lf 134702859460773) (lf 134702859460773)) (node (lf 121509793800333) (lf 738671707715567636) (lf 121509793800333) (lf 121509793800333)) (node (lf 14967070935) (lf 8187691034) (lf 14967070935) (lf 14967070935))) (node (node (lf 1286173) (lf 3178821) (lf 945863679390859332) (lf 1286173)) (node (lf 12416524441) (lf 76970780213260) (lf 12416524441) (lf 12416524441)) (node (lf 119861130453138) (lf 81372048343060) (lf 119861130453138) (lf 119861130453138)) (node (lf 68726792233005) (lf 882795691481841700) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 13221601413) (lf 1702428837122097210) (lf 4966465574) (lf 13221601413)) (node (lf 11342749833) (lf 3285391) (lf 11342749833) (lf 11342749833)) (node (lf 178125984563269) (lf 76974001831948) (lf 178125984563269) (lf 178125984563269)) (node (lf 65426781003799) (lf 945838390623420438) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 614427) (lf 3178773) (lf 1107993268392067114) (lf 614427)) (node (lf 16174686377) (lf 10804871194) (lf 16174686377) (lf 16174686377)) (node (lf 14027399367) (lf 891790796511559694) (lf 14027399367) (lf 14027399367)) (node (lf 14899970267) (lf 107756703268890) (lf 14899970267) (lf 14899970267))) (node (node (lf 47832447000599) (lf 3162419) (lf 107760327360562) (lf 47832447000599)) (node (lf 1098979476296204436) (lf 891787497976676360) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 13893165199) (lf 891794094777778196) (lf 13893165199) (lf 13893165199)) (node (lf 106390194915959185433296928) (lf 1098986069003108378) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 270353) (lf 3342661) (lf 945863682075279428) (lf 270353)) (node (lf 67623924883483) (lf 76969169731596) (lf 67623924883483) (lf 67623924883483)) (node (lf 64327135158341) (lf 891795194289274902) (lf 64327135158341) (lf 64327135158341)) (node (lf 2089167) (lf 90164919943204) (lf 2089167) (lf 2089167)))) (node (node (node (lf 110512261243017) (lf 140754468700348) (lf 134148203823142) (lf 110512261243017)) (node (lf 24741897609229) (lf 3252619) (lf 24741897609229) (lf 24741897609229)) (node (lf 116561655931012) (lf 78070291841038) (lf 116561655931012) (lf 116561655931012)) (node (lf 135804653068487) (lf 90163309215770) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 95668115996815) (lf 3293463) (lf 108858899480618) (lf 95668115996815)) (node (lf 1482805) (lf 10805133354) (lf 1482805) (lf 1482805)) (node (lf 13490495625) (lf 78073513459726) (lf 13490495625) (lf 13490495625)) (node (lf 14832853205) (lf 7248101402) (lf 14832853205) (lf 14832853205))) (node (node (lf 1253401) (lf 3309875) (lf 7248363570) (lf 1253401)) (node (lf 65424633258007) (lf 639588117866725388) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728595) (lf 81368826920980) (lf 1728595) (lf 1728595)) (node (lf 974919) (lf 108859839004698) (lf 974919) (lf 974919))) (node (node (lf 160532187643941) (lf 3293515) (lf 1107994367903744070) (lf 160532187643941)) (node (lf 16980091061) (lf 945832893065019404) (lf 16980091061) (lf 16980091061)) (node (lf 117112149942421) (lf 82466190966806) (lf 117112149942421) (lf 117112149942421)) (node (lf 138555110105268) (lf 7748524313849688014884) (lf 138555110105268) (lf 138555110105268))))) (node (node (node (node (lf 1196164) (lf 139654621749430) (lf 3355787302) (lf 1196164)) (node (lf 3691323431) (lf 3277139) (lf 1098993765584617546) (lf 3691323431)) (node (lf 12819292319) (lf 882782497745174540) (lf 12819292319) (lf 12819292319)) (node (lf 121510330671253) (lf 891795194289405974) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 221197) (lf 1056895) (lf 7248166954) (lf 221197)) (node (lf 103915460010125) (lf 3342715) (lf 103915460010125) (lf 103915460010125)) (node (lf 14362935495) (lf 78070291939342) (lf 14362935495) (lf 14362935495)) (node (lf 14564368585) (lf 90168141053978) (lf 14564368585) (lf 14564368585))) (node (node (lf 14161191059) (lf 3260709) (lf 7248363562) (lf 14161191059)) (node (lf 64324987412501) (lf 882780298318921736) (lf 64324987412501) (lf 64324987412501)) (node (lf 59928551661581) (lf 81367216111636) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980353237) (lf 108856349179930) (lf 16980353237) (lf 16980353237))) (node (node (lf 3959676955) (lf 3506487) (lf 9002902928456405270596) (lf 3959676955)) (node (lf 12416639145) (lf 738667307118837772) (lf 12416639145) (lf 12416639145)) (node (lf 119861130461395) (lf 945837291111792660) (lf 119861130461395) (lf 119861130461395)) (node (lf 16107765928) (lf 8187887642) (lf 16107765928) (lf 16107765928)))) (node (node (node (lf 13221568645) (lf 16712130745) (lf 115454224187430) (lf 13221568645)) (node (lf 10920724715757726105608) (lf 3514795) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1548473) (lf 76973062307852) (lf 1548473) (lf 1548473)) (node (lf 9003002017000365523092) (lf 882787995303313430) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 352271) (lf 3350935) (lf 945863679390810154) (lf 352271)) (node (lf 12819226767) (lf 8043618181331607306286) (lf 12819226767) (lf 12819226767)) (node (lf 40136939708425) (lf 945833992576647182) (lf 40136939708425) (lf 40136939708425)) (node (lf 50033349713947) (lf 115454224154650) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1243039680132481045) (lf 3457321) (lf 115455969345578) (lf 1243039680132481045)) (node (lf 134702322458773) (lf 74771757088776) (lf 134702322458773) (lf 134702322458773)) (node (lf 1695823) (lf 81366679339028) (lf 1695823) (lf 1695823)) (node (lf 14967070927) (lf 891820483057057818) (lf 14967070927) (lf 14967070927))) (node (node (lf 86441664369572614550798350) (lf 3227973) (lf 1098986069003157572) (lf 86441664369572614550798350)) (node (lf 32439015923739) (lf 76973061914636) (lf 32439015923739) (lf 32439015923739)) (node (lf 1744981) (lf 738672804676976662) (lf 1744981) (lf 1744981)) (node (lf 1639378441399271468) (lf 891802890870800420) (lf 1639378441399271468) (lf 1639378441399271468)))) (node (node (node (lf 11074183301) (lf 1702429936633724986) (lf 115454224252966) (lf 11074183301)) (node (lf 828759099802157192) (lf 3482023) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 178126521434181) (lf 666610815142625294) (lf 178126521434181) (lf 178126521434181)) (node (lf 135804250415303) (lf 1107967979624677398) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 614443) (lf 3277077) (lf 107760327360554) (lf 614443)) (node (lf 168228903354419) (lf 17247322138) (lf 168228903354419) (lf 168228903354419)) (node (lf 14564270279) (lf 945833992576909326) (lf 14564270279) (lf 14564270279)) (node (lf 14765744338) (lf 108856349114394) (lf 14765744338) (lf 14765744338))) (node (node (lf 1252047979033067543) (lf 3195187) (lf 108856617779250) (lf 1252047979033067543)) (node (lf 1098981675319459988) (lf 945830694042025992) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14027448525) (lf 81368826855444) (lf 14027448525) (lf 14027448525)) (node (lf 1827037) (lf 107760327360538) (lf 1827037) (lf 1827037))) (node (node (lf 1319065) (lf 3162443) (lf 945864778902487110) (lf 1319065)) (node (lf 1540283) (lf 882782497342308364) (lf 1540283) (lf 1540283)) (node (lf 46734814781461) (lf 82468338352150) (lf 46734814781461) (lf 46734814781461)) (node (lf 1695919) (lf 882795691884707876) (lf 1695919) (lf 1695919)))) (node (node (node (lf 756688309946753156) (lf 2089087) (lf 107756703334442) (lf 756688309946753156)) (node (lf 59926403964965) (lf 3449251) (lf 59926403964965) (lf 59926403964965)) (node (lf 116561924366468) (lf 78072573542414) (lf 116561924366468) (lf 116561924366468)) (node (lf 135804116066455) (lf 882795691481792538) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 113261375897743) (lf 3326231) (lf 1098987168514752554) (lf 113261375897743)) (node (lf 31339638579221) (lf 17247584298) (lf 31339638579221) (lf 31339638579221)) (node (lf 1486237360290627659) (lf 675621312932266004) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 14832853197) (lf 134148203560986) (lf 14832853197) (lf 14832853197))) (node (node (lf 13745439023113) (lf 3326259) (lf 134148203823154) (lf 13745439023113)) (node (lf 65424633159703) (lf 666609713483513868) (lf 65424633159703) (lf 65424633159703)) (node (lf 1522266157846528083) (lf 882786895791685652) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 974887) (lf 115454224449562) (lf 974887) (lf 974887))) (node (node (lf 160532187676709) (lf 3490125) (lf 108859839037510) (lf 160532187676709)) (node (lf 16980091053) (lf 76973062045708) (lf 16980091053) (lf 16980091053)) (node (lf 134704470319253) (lf 82466727837718) (lf 134704470319253) (lf 134704470319253)) (node (lf 136355885252788) (lf 945846087204814884) (lf 136355885252788) (lf 136355885252788))))) (node (node (node (node (lf 9463472261) (lf 136356019486902) (lf 107756703268902) (lf 9463472261)) (node (lf 1324087980348211239) (lf 3293523) (lf 1108000964973576266) (lf 1324087980348211239)) (node (lf 17114325167) (lf 891789696999931916) (lf 17114325167) (lf 17114325167)) (node (lf 134704470204565) (lf 82468338483222) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 352269) (lf 1056893) (lf 8187691050) (lf 352269)) (node (lf 103365905588364) (lf 3383707) (lf 103365905588364) (lf 103365905588364)) (node (lf 14362984647) (lf 78068681359374) (lf 14362984647) (lf 14362984647)) (node (lf 14564270233) (lf 2818883610) (lf 14564270233) (lf 14564270233))) (node (node (lf 14161207443) (lf 3309861) (lf 134148203823146) (lf 14161207443)) (node (lf 64324987297813) (lf 74771756957704) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344827939109294114947084) (lf 882786895388688404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980353229) (lf 4966465562) (lf 16980353229) (lf 16980353229))) (node (node (lf 6107160603) (lf 3350935) (lf 9076689904751377694788) (lf 6107160603)) (node (lf 12416622745) (lf 76968632729612) (lf 12416622745) (lf 12416622745)) (node (lf 117661972979858) (lf 1098959680724090900) (lf 117661972979858) (lf 117661972979858)) (node (lf 16644636840) (lf 8188166170) (lf 16644636840) (lf 16644636840)))) (node (node (node (lf 10000375941) (lf 1702429936701104186) (lf 8187625510) (lf 10000375941)) (node (lf 11879653541) (lf 3539297) (lf 11879653541) (lf 11879653541)) (node (lf 9445588753034933305504) (lf 1098955282677579788) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1761367) (lf 891795194558070806) (lf 1761367) (lf 1761367))) (node (node (lf 614415) (lf 3547567) (lf 107759387836458) (lf 614415)) (node (lf 91882494582086001678942224) (lf 81368826781716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13490512069) (lf 78070292037646) (lf 13490512069) (lf 13490512069)) (node (lf 67626072694811) (lf 8187592730) (lf 67626072694811) (lf 67626072694811))) (node (node (lf 1243039680132513813) (lf 3457327) (lf 1098993765584617514) (lf 1243039680132513813)) (node (lf 846777897163456660) (lf 945830694041763848) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027448519) (lf 81367216242708) (lf 14027448519) (lf 14027448519)) (node (lf 14967038159) (lf 107757106135066) (lf 14967038159) (lf 14967038159))) (node (node (lf 105014031999119) (lf 3260741) (lf 1107993268392116292) (lf 105014031999119)) (node (lf 67623924949035) (lf 738667309669056524) (lf 67623924949035) (lf 67623924949035)) (node (lf 48933972369477) (lf 82466190868502) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089201) (lf 90164919877668) (lf 2089201) (lf 2089201)))) (node (node (node (lf 13221666949) (lf 2072701) (lf 108856617779238) (lf 13221666949)) (node (lf 3959808043) (lf 3178869) (lf 3959808043) (lf 3959808043)) (node (lf 178126521466949) (lf 675618014397382670) (lf 178126521466949) (lf 178126521466949)) (node (lf 135804116164807) (lf 82471559970838) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 1155085) (lf 3326229) (lf 108856617779242) (lf 1155085)) (node (lf 168229171789875) (lf 10805133338) (lf 168229171789875) (lf 168229171789875)) (node (lf 13490512009) (lf 1098956382189207566) (lf 13490512009) (lf 13490512009)) (node (lf 14899962066) (lf 4966400026) (lf 14899962066) (lf 14899962066))) (node (node (lf 1252047979033116695) (lf 3227955) (lf 108859839004722) (lf 1252047979033116695)) (node (lf 1499191) (lf 1107960283043282952) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 945837291111530516) (lf 14027448521) (lf 14027448521)) (node (lf 1810649) (lf 108856617779226) (lf 1810649) (lf 1810649))) (node (node (lf 1351717) (lf 3244363) (lf 108858899513414) (lf 1351717)) (node (lf 1556667) (lf 891789696731267084) (lf 1556667) (lf 1556667)) (node (lf 64327135158293) (lf 738672805079711766) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407238955171892) (lf 7748515306650433257508) (lf 1675407238955171892) (lf 1675407238955171892)))) (node (node (node (lf 900803498022609028) (lf 14093889002893308837950) (lf 108856349179946) (lf 900803498022609028)) (node (lf 59926403964941) (lf 3187075) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630279) (lf 78073513066510) (lf 1630279) (lf 1630279)) (node (lf 14564384981) (lf 891802890870751258) (lf 14564384981) (lf 14564384981))) (node (node (lf 82209907356971112272592904) (lf 3522847) (lf 1107994367903711274) (lf 82209907356971112272592904)) (node (lf 33538661834773) (lf 630578719588712456) (lf 33538661834773) (lf 33538661834773)) (node (lf 1679437) (lf 738671705165348884) (lf 1679437) (lf 1679437)) (node (lf 16980353243) (lf 135247849406490) (lf 16980353243) (lf 16980353243))) (node (node (lf 6789122479188201341064) (lf 3359031) (lf 135247849668658) (lf 6789122479188201341064)) (node (lf 93696104730989123407757334) (lf 666609715630997516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 185823237144659) (lf 882786898073387028) (lf 185823237144659) (lf 185823237144659)) (node (lf 581671) (lf 7248363546) (lf 581671) (lf 581671))) (node (node (lf 94569275629700) (lf 3162451) (lf 9002956972751445442630) (lf 94569275629700)) (node (lf 8523341879) (lf 1107962482066276364) (lf 8523341879) (lf 8523341879)) (node (lf 134704738771141) (lf 82468338450454) (lf 134704738771141) (lf 134704738771141)) (node (lf 138554908508340) (lf 1098968476817113124) (lf 138554908508340) (lf 138554908508340))))) (node (node (node (node (lf 10000343173) (lf 139654554370230) (lf 108856349114406) (lf 10000343173)) (node (lf 1384489) (lf 3342675) (lf 115456908869706) (lf 1384489)) (node (lf 96718788214909369626001440) (lf 9002902897670079692812) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8117540287063797563540) (lf 82471559708694) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 614413) (lf 2105597) (lf 891820483057057834) (lf 614413)) (node (lf 25841409253391) (lf 3441023) (lf 25841409253391) (lf 25841409253391)) (node (lf 1646665) (lf 882783596853936142) (lf 1646665) (lf 1646665)) (node (lf 67626341195859) (lf 107756703236122) (lf 67626341195859) (lf 67626341195859))) (node (node (lf 115458788458643) (lf 3326245) (lf 135247849668650) (lf 115458788458643)) (node (lf 134702591025317) (lf 738665110645800968) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912724033677) (lf 81368826724372) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523603999) (lf 115454224252954) (lf 8523603999) (lf 8523603999))) (node (node (lf 6107389979) (lf 3375425) (lf 891820486546735172) (lf 6107389979)) (node (lf 16711622837) (lf 882782497342177292) (lf 16711622837) (lf 16711622837)) (node (lf 119860996235410) (lf 1107966880113049620) (lf 119860996235410) (lf 119860996235410)) (node (lf 68727060930637) (lf 90164919844900) (lf 68727060930637) (lf 68727060930637)))) (node (node (node (lf 11074117765) (lf 13946306041455445753914) (lf 107756703334438) (lf 11074117765)) (node (lf 12416524453) (lf 3244397) (lf 12416524453) (lf 12416524453)) (node (lf 1613893) (lf 1107962482066538508) (lf 1613893) (lf 1613893)) (node (lf 47834326425623) (lf 891795196839772182) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 352283) (lf 3490065) (lf 1098986069003108394) (lf 352283)) (node (lf 11879686289) (lf 81372518105108) (lf 11879686289) (lf 11879686289)) (node (lf 110514274869385) (lf 882783597256802318) (lf 110514274869385) (lf 110514274869385)) (node (lf 67626072629275) (lf 3355787290) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 1237015) (lf 3211569) (lf 107757106135090) (lf 1237015)) (node (lf 1098981675520925844) (lf 882780298721918984) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14966972615) (lf 882786895388819476) (lf 14966972615) (lf 14966972615)) (node (lf 778273) (lf 945863679390810138) (lf 778273) (lf 778273))) (node (node (lf 270367) (lf 3293509) (lf 107760327409732) (lf 270367)) (node (lf 67623924949019) (lf 76970780311564) (lf 67623924949019) (lf 67623924949019)) (node (lf 51132995625029) (lf 882787994900316182) (lf 51132995625029) (lf 51132995625029)) (node (lf 1974479) (lf 945846087204552740) (lf 1974479) (lf 1974479)))) (node (node (node (lf 13221798021) (lf 68727732084845) (lf 115454224449574) (lf 13221798021)) (node (lf 1417261) (lf 3309941) (lf 1417261) (lf 1417261)) (node (lf 112163609419908) (lf 78068144357390) (lf 112163609419908) (lf 112163609419908)) (node (lf 118211661586583) (lf 90162772344858) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 918828892453707908) (lf 3211543) (lf 945864778902454314) (lf 918828892453707908)) (node (lf 168229171806259) (lf 17247584282) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027399365) (lf 1107963581578166286) (lf 14027399365) (lf 14027399365)) (node (lf 8389369933) (lf 115454224187418) (lf 8389369933) (lf 8389369933))) (node (node (lf 963870386017198226) (lf 3277107) (lf 115454224449586) (lf 963870386017198226)) (node (lf 30239992635415) (lf 639588115719241740) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432137) (lf 1098959680723828756) (lf 14027432137) (lf 14027432137)) (node (lf 9445732885817342951584) (lf 945864778902454298) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 160531650773029) (lf 3260747) (lf 1098987168514785350) (lf 160531650773029)) (node (lf 12685058221) (lf 76970780344332) (lf 12685058221) (lf 12685058221)) (node (lf 64327135043605) (lf 738672807227195414) (lf 64327135043605) (lf 64327135043605)) (node (lf 138555110105300) (lf 891802891139465252) (lf 138555110105300) (lf 138555110105300)))) (node (node (node (lf 900812294115631236) (lf 17114783967) (lf 4966465578) (lf 900812294115631236)) (node (lf 59926403915789) (lf 3219847) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211393167559) (lf 738668407033200654) (lf 118211393167559) (lf 118211393167559)) (node (lf 14564384969) (lf 90164919828506) (lf 14564384969) (lf 14564384969))) (node (node (lf 79724190736521) (lf 3178789) (lf 108859839004714) (lf 79724190736521)) (node (lf 29140480991253) (lf 639585918843469832) (lf 29140480991253) (lf 29140480991253)) (node (lf 59928551710789) (lf 81366410805268) (lf 59928551710789) (lf 59928551710789)) (node (lf 14832853149) (lf 8187625498) (lf 14832853149) (lf 14832853149))) (node (node (lf 7969822190145161576596) (lf 3424567) (lf 891820483325509700) (lf 7969822190145161576596)) (node (lf 135802505322647) (lf 675616912738271244) (lf 135802505322647) (lf 135802505322647)) (node (lf 185823505580115) (lf 891794095046443028) (lf 185823505580115) (lf 185823505580115)) (node (lf 16711753897) (lf 134148203823130) (lf 16711753897) (lf 16711753897))) (node (node (lf 98967322140804) (lf 3195219) (lf 945864781586907206) (lf 98967322140804)) (node (lf 8523341855) (lf 76974001569804) (lf 8523341855) (lf 8523341855)) (node (lf 119311307415701) (lf 82466727870486) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135043461982617780) (lf 1107975676206071844) (lf 1135043461982617780) (lf 1135043461982617780))))))
set_option maxRecDepth 524288 in
private def p10745 : Prog := (q (q (ReplayFast.packedGroup 6 0x4940f88201040e082c0ef820901c20424067807f0a37146c1cf4525824a0544014832c8a2b00c4017851489ef13dc28f80310a49078e25d81ef03c514960ed8523805e102228fc0310a3d14860a884ba8a3f00bc22344f7808600040ca80310246049427b81f10402082c0ef820900fe127c067451d80660e9200fc033005a0caa00ec01f0039146e019839686e30dc402283d68a33066c0ab4517848e0cd228ac385008a110224bc161092e044219ac17306690e76017839c8a2700bc22043dd8a120f7226fc3b709bd14460ca81568a1f05dc1aa404b80b6012a286c03109d9142e018802f088506860888127051d007e0d0801e8a1300c401983b8829f03d40cc814f0249141e01583ec8a0b00ac1da4503804a0ba2280c025060113f60b984fc82b7056c09d44ff805600b420f44fd82a212fa27dc18d02ad13e601983b2851700cc1a84051851604541388235049e014227bc02f07d90cd61438271066913d60b984ae89e703bc21f44f180ca0582099c1330326048a277c45700860d620afc17502bd0e261c4804106b113b6017841e89d700cc20d43b780660eda1d7c033075d13a61a980410709139e01983808757139c215429f853e02da19fc33f00860eaa273c043069d139601983b089c700cc26f44e187b601141b944df868e010c1ed44dd868e01041b944db869201041bb44d9876e010c1a044d78166035c20544d580460ec2173c02f05cd08c6118825086af05cc1ab4489891202d21abc17106ad134e0ee83a488a302fc03c41eb842a07aa202c43307a603ac22843a7817e131a14dc0bf05350dae1d3802f08090a7e14f82528533085c14c433d86d6010419e44b7868201041b642a380b2012a0d2c27f091e08dc0318054818b03140ba81a4844f093c15141a58096089c25b40e9805e0e1200fc03f00020074074801e80bf006c02ec05d00be069400f406183960182257c26f09260cd6257811284830cd40b88332845306a41144219842e08420f5c07b03d6086412044d182560a42133c0eb04cd0416082820280a302cc028804a84af01e4121c2570485133e10d820283a307440fa44cd80660c92265c12709890c5e0198031062d075609a8122831708dc0294189831607540c444c9835204fc0e444c781da099a24ac0c103a703bc0d6849482ab054c0aa401d800a00720dac015030a0462086c1c5021900660d2801881d303a402f40fb81f6070c0dd415582aa045a0d9c1b503a606ca262c19b0245130e0ca81688983024403e41e18412078225fc121024a049c0c6815c82fb05f40c080f484cf026c13340f78246055409240cd81ee03320a4c0110291039e0fb80e703f912d60b9815e844f089c12142a182be0a84108424982e2092425a42b98322123a114c21704510ad60c782b181ae123a03bc08900ed099e13380b4838f071c15c802f0569071e0188033056103fe10481f880d7071c07f806a83db080c0f681e0897b06b40b044bb826a04820d1c1ad02bd028e0d1819d0245028605080a301e505760ae8249892e044a0e4c171049102be0e480ae8973070407a449f80fa03dc03f40578336015a0cfc16b03f502be0cf80ae823f047c1004249822a075e24b815e821b03ec0dd410b83360492057c249015d03d612481d681e7092408640d381e6042407a40d181a6042c06842a5822a0a5e13782968523127c0894087810e01fa00ec03f0039056e148815a84af095c059422d835a0a92056c22d015912de0628078896b05c40ad44b383520582258c14b027501860dc81b0803300640748060853305c40fa40db8322036a063c00f012204d414c408f811e031c03f423d819608f20f1c091026a078a257c15d095b049c0c68122894b04e4252414d827e0452098c14d02620482255c0d9016d036e06d8054895304b409044a58016046214fc23700a90a7609681228537026c03d4299807e007a0e8c1d104a105260a4811a852b04fc0884293827e05cc08a4291831a052c092428f82a20482146c0bf05110a2e0b9825a851302cc133c48900f50996135821903d5097e00b808084b7057424b811480e30614252403d80e200f2127c26504b508ee132823a846b099411a4239851208e2126c293049908ce14d825e844f0a44119421985320a3a037c29f00dd074614e8294815b0a340e8406f849e02b2035c06f00d501ce00b811880c301cc030405f80e6017a0ddc2270431041e133810682af054409240af82ae06ec0eb40a5815e029211ec01300fd08be145822e825f002c0978116845b08b411e42a581de123a003c0070005092e149824a84bb0a9412e44a780860592252c0150235127e24f807880ef044424f80768947003c001400d801a000a250c11504e2091c03d449f848a09be144826e893b03b42474499832e049215dc1a902bd0ade07680b684f70a2c13d4237853e08da159c0ef08350176039805c8447058424c8236843b088c10e42a185020a1614c82a08453057c14281f504520a5a124c249005e00c415d4249856600cc15b422b8456092224dc0130005126614f827e84eb0a6413a42478456091a24bc26904f908c614e8230892b02d4246815e89270a24142428385220a0a248c0410005123e0b080b7091b0a14144825889170044001448984a208fe14e823e84af0a4412b4279851209e2134c29d04d1) (q (ReplayFast.packedGroup 6 0xa4143824f016e035c20c832302a2055c090818d024e092208ac0ef08ee05c40d18287049e02dc06b84148227047c0d880b9042a02d41138210820f063c0d2816081fb076c23c407b887e00cc23d403d80f603f401e8033017903f601e80cd01bb06841d940bd83ba0ea203dc07b007a134a05dc4350153009c17a406f835201ba045c1db087901ee066803d076501be0eb814c807b00bc01e806f03ba1032037c03d019a10fa01ec02f007a061c0ee8402807b00bc03d81c9030e06fc07781ad02de05cc25a81d304fe0a0413e8287017602f41428269049e00a40118213016e03f407781ad054208940ec8113022a03740958129036e098c130825d046600c4117827b04960934153803d028a022c054821d03d2079c0e7806f020d01ee0e48187037e01ec0b741c983ba061a0dfc0ef035a0ad40dec02f036700c420441b1841207da06cc0d90571068601983d4830f00bc0668031086901ae0d6847a803f01ac0a8801e82c7013c023413d832208e424981b280b700c4103405380b6014a09dc0310779044606b80e9817e02cc127833481cf009416c40cd819a007428540e1805a0c5a066c01d07b9031e0bb8482810f05c424a407b817e05cc0e9404d80660efa01bc02b0635007600e804d08220c7c026807b003a00dc0ca852480f7013401b8513009a00dc043806b02a20146014802f065101360188036803f00b4192401d809a011400f8037010e02fc133804900a2094411f803108a201ec204833d013e022417b801d0595014605a80b301de0e1c06b840c809b007c01b8087006202fc133844102e607ea01bc3af003e021c0288037009a0ef40ed83a4809b02fc04d84c7051a035c1d64037803e021c05f804d006e09c4123824f05361144059808307490146026804506da00cc1b940378092007c03a8001032a04940918127022604440b58177027a050c09f816307be0ba40e581b1037e06f401b81fd01ce0332026c04d00a2031a04bc209023e07e40e1818680d3090c2284051810e007c0268051088202fc263848680a30134070802d027e021c00f8051017e091c127829b09ad0146019827103420caa026c0e1010e01ac026815100a213fc1964051805a1332026c08702e6007c05f8051027a050c09f8335017e000411a8247049e013403d80b300d2025c06b803705dd038607482cc810f021c09d804302b203841a1413b810e04ec070808702760724276413b810e0f1c04383c502760f22043c08703de1364018844100860d4a0f7c087005e138a0f5c02f067d06ce27880da810f021c0ed81eb010e076c0d9414b8182131a043c08702960ef40e48446829700cc01783e0827706a409d4087803e07bc04381c9005e07cc0a580c103f7074c22441f3810e00bc0e48171029713a4222844901ae06b407783a2810f021c1da814b010f00cc043801f013600cc0b5817109ba0f7c06b82890172047a0f7c1b303d700bc20481c9835604ea0d9c1a7076a052e09d81a9077d04ee09f81b3029604ec139827704d20a0c08884ad02c106ce0908125024e063424b41a780660ea20cfc0b903d505be1bc80410695007e00f816d828200c428e415b83e204920a0c409005e0ea2053c02b081101ae0b984be803f01ac053801f01d303a426e8033096d03a60b980e9027e0a4c016826b04da09d4141815b035212fc0a8831c81d305cc25f815101a7141418c40ad862a00ac1c240a780d6007c01880ad02b206cc1c480e900820da40d680ef03b60d9c0858151062607cc0698353014e0aaa08fc20903f502b60b984bf006201240ac8047005202b40d1827d03b609a404284cb022502b60a88338810b054419b406b803e09e41cc806b006609e400f804f073201ac0ed83bd02b2011c09f83bf035200b418b81c902a20eec25f80cb0412067a035c3b5010a0f1406b81db07c201ac1ef8171010f12fc0a8802b063101ae0438209024a06340908127078a12fc0b5816f02da07ec0fb80b9019608540598369055e0ab4129825904aa03b424e823704de0a1410681a700aa0444015806b028202b2042c3b502e612fc0428151012b00ac196408783de07c408f40858002035c19a822b049e02dc05980950172021c042411f83c2082408f4399803e00c401783ef02e20e621f7c445089206b420f80d703b603bc22383a3891e0634104812503e208021ccc4bf02a20cf60148328863f076c22e4279863e09e426d8031067909e600f83ef073e0e6409f80d7074606a413c80ed072d09e605b848f04b2063413c84b102490fbe1f7803107e10fbe00f803101ae076c1ff8401035a03bc05b848f04aa0634142821904260ff410d83218412080218fc01f02e612fc0a88295852a00cc016831e852b141c190401f852a007a070c03109dd007e00f80e109bd0a5607080310a25007e00f80e1052a0b361db84e0852b145400fc0e107de007c0c5c4170066102a00fc01f018f115c0198420803f035c0c58033004e007c17c815702a2031c0c68121059a049c02d829500a608ec138418b888200ac012848706660c240768157018e02dc0c682d304a6016c0c540fb841202040fd80fb03f10fbe07083fb00660fba00ec1d5026a007227bc1db06cd0ebe1d783c481c313dc07085278212081c0ed851c840f00cc1de410987c2076c1d440e18002011402181950246) (ReplayFast.packedGroup 6 0xada092c147026d021e01982da80ff00ac19740238046078c00e4023801600c4043844f00fe00f401140878062021c092813b03b604f40f1803100b604d40d9413d83c60ffa09dc087006204ea092c08700620492043c03100fe06f409e80e10892021c0328385088a076c0718446827b00c40dc8521065d04ee0f183f2824b078c1f3407f8062144c02dc07f0a22016a08ac033027903de0b3840280b703dc08a80cf01ee016a08ac13b088d03de0ed816c81c300cc06740438086126a053c0330a0101fe07080a701ee01fc19b40f7814e03840cc40d386a6030c22240cf805e001a053c0a701c201fc0ed811480ff05ec0ca812502e2056c06980f7040201fc24f80430416033a053c0e1014d06660ed832282f70074028c0e100a1048e01082f681a706540ad80d3024505c60ca832102b706540ad402d804e00b401982d682bb00b4019832681f3071407c4153886e0334215414d804a0c1209fc025060504f601382f28267009c17c412f804e0bc2011c1870045047e018801c8223067c229410b805e0072011c023060104260ee835e81ff077421a40e9837e0b2a05ec1dd083902c605f81be81470044083409d82e605c41b2409b83ba10da049c02f086d01b60a6829703e9007603181dd000e13e400e8007025a0a3c070404d80e206140d380b1036100de005812d0125007600384e5003a149c00380370146013201bc51b000e00dc01e8509017a026c04e800d00d9038e085819b03e20c82051c033077213241dd406d87720d04034c17300dd00de1df80e307c90076293801d079e0e6c1e0803700d9018605f80b2806f01840ca836f03aa035c1618089037e01a4060834502ba0f4200ec007076e149c0518195003a0ee40ab803681c7026c05e40a3800e077427c401d832a007405184c2817b04fc08f816b035e128410a80b901fd01b60ee83ca80cf07741eb403982e20304257817a802f01b401c4007800e019c00b83a903ba041c1ea40678752019c05e837307520e7c1628109078a03a404983df018206fa049c2090126079407181ec81d3001c1d4812d033102f61d48109000e04c40cc4067800e002c0cc40078752019c084800703c60662003c39f03320f3405e803d078a001c1a380bf02e60444074833506e6035411a82a300ad001e05e803d000d019e03383cd017a00f409783b480cf02f41e28109058a0f341d4839f0112019c1ef8171018204f40df829107aa132c1b94067873e0ea41e28109058a02240998257017206640a980668267082406a80d7040a0dcc0cd8198812f04cc04b412f894604ba069c1df040102f606980bd07a9070600b810681a70f6c0698195021106fe04480d704ad034e0ab80d2833307741ea41158056111a086c0c3016903e608681bb01f2097a078c0f1083a13cc1d940f183320454078845483330f0c07683d88097035c025411581de045207ac19901e906e6015842881e7101407980f101da0f02079c2b3076101e6044807881930324079419f825a0a3a08fc11f033e06c20dbc227016d06ce1f8839f07f601941bb41af829a04fc1324095806602520d5c0bf0912114205ac0ed042e02d2030c04500c1069e10481f701f2047a0d2c001020d01560c781a300aa035c0b640638a3a0ea202ac287049e09fc11b8055016e018c0d2803309a50696143824f076a0adc1f141a38a1a0eba0d0c02f034d067601e836a81170774045419380660faa07ac19301e9065e019847883230cbc01e8332816b074405a4187800a000a0bcc37d00660de2083c12d020d036606c81790899060e17b830b01360bb2058c1c50375024e10481e103ca02c404941078246041c0904169802a000a0b2c43502ab00c41d9412f806600bc2814125800203de0ca81690147059409280f7039606e405180f48017002c0ea84a5025e12ec0ce81c1039a055407a41538412047c0e181f88257077421c404b816608c40254119803a000a08bc29d095204b40e68015022e04640a9812a82f7091403c415d82f6129a020c041001902760ae82e3072e02741d0417f804e0fb20bec03308ad036606c842b02ea0d3a0bcc357085d05be1b280bf08b504d609a84c482cf00cc208415d82ba027c04c83b882bb0bac04d82e4815f010c00a8179015d018624c819700c104de09b8116820f073408b8153020d01860b2806102d102be0b281c7015d041e0e381068257071c0954067838e019a0a7c1c702f902860e380a081eb071c07a40f3838e03ca0a2c009098101a605f8068827b05c42684073825a01ca098c12d098904ae0bf818301e901ae09583d500d611ca095c12b08fe06bc1eb412b835606a41ec411b823604ac0d581ad08dd04ae23881af08d1046e1e983cf03520f32057c119023602bc0b3411382e20572083c119022e067425c40eb843e080a06cc1710a1d019e099812a80cb03640188523031e035c083806700ca0a7a06dc0d704590366089851f01b6036407581b281b3036c06c81ab0a45036e0c8813d04b212ac06d80670445036e03180da822700c4089412b8262053a094c091001201fa089c113005e112208ac0eb087d044e07781ad022a044c10480ef035a068c0e98281050e02e4142824f01fe02dc10a80d5099e083a089c16b0225045608a8159025205c420c80d7045a06340ab8029048104a607781ad0346))) (q (ReplayFast.packedGroup 6 0x13401783aa809b011c066802f0135011e0228015079e0334033404582c600160268063008e0014022806b079e03340ee807c80d7018c0238005008a01ac017815280d707740264063808e0014022818b00c6069402381dd06e1018e0ee8005008a06940238092809b011c00280450315012e22b80bf06c5011e00b8001020e010e01e819d0006042a01fc165005e0372002c005007e010c1c580cd0719010e018803f0086033403e404389ce00160008179000a07740838382800b010c0bc8015008e000c0028033072a0e9c19d404786f6001c1bf4005800a0dd2021c03f02f201fc020c015008d00fe0ee81788077104c01e840e801300241fc401b80b6005e00b814101c203fa00bc031003a000c031401382e6031a003c095000e0094009805b023a00cc0888301089e01ac00684fd06b1004e02d817c801f050c03b4009852a016c0cf83f4800f07740b84005800600cc1bb40038036003c0098007000a005c001807106b5000e001801b0012003c00380050026005c03981250302010427b401b800a004c00382dd004a0d4a00bc005000e0424009c005000e006c007801700260d7403880070085004e00b801b001e001400980330232001c1a7401b800a009c0038086802f0704009c005000e0774145400583b6006c0078017000a016c037803b0026121201dc003000a005c00d806f009a008c007805b01c603ec01d838501720b2c220842902e6012a01dc009041200fc00780e301f6088405c83210406063406a8103016600ac129823700760afc02980ac8077054401d404d801e116408c844e8083082411080f50401006e0378005002e016c036807b02e60104012801a8083001402d8017000e076c026806d00de01ec0b9811d0006010418780e305c2056c025407b827e10a2036c309004a1102026c0170602009420f4017800a076c026806d002e01ec0078071000600240078033086610c407180fb04420e0405c832101ae0634059848d096501ee02d84eb02e600cc0574017801e005a037c1c1000901b6002809d009b00140e0805b0066009c05580a502e60be200bc03300b601c42154005802e0014026403f82020412002c003002e01b40ee800904120884101820101aa037c0c6838d08f601b40078003011e005c2298435000e0adc0158253066208dc002805305a10026007808f01420024040808d0191005e0ee803302a900160a280a1000a00fc00b406d83ba01b401281dd00f501b604882f4808707741b04041860a008c15e400381c2000c05384290086003c0204003814e0384021800f000e0774036834f06a2016c001835480db038403680a7000e0364054806f0086003c038406f83ba10e421b806f087d02be211842100de1092054c42d083610bc21580c3045210ca036c1dd014e038402d841d084e10ec21c8177018601b410b843e814f0384021800f03ba029c0838434814f0774003804301c2003c053810706a1029e07080a70086003c0ee80a9020e077421c843b086e030c0ba8229087d02a6083841c814f0774070805b02a90276007810680d7113c01e8456808701ac0038043013a036407380a501a61124222844105ee110c214829902860a92052c133004e0bfc17d806f05e5027600380a700660294012830305ba0c44186830b013a0432052c4690906121c2408363018605dc05a406b80d607740e08134812300cc182406b838203c2004c00f00d500160488005001101760ed81dd08c9006e22181430042096c27d83288013002404881450252127c00d80a501ca017203ec03d06e101d60d4815e803701f424f80a50035010e0ee805b026a077402d80750869001e021800680ff016c1c7407583ba016c0544013800611b2003c0070066033c003c00700ea004c22581dd023210da03ac0cb000d010622181dd023210d2003c0070066001c0578015085610cc0d481dd084e01d400a841b0082055c1c080f3031a0ac2003c0af002a10a4234846f03ba117c227807f002a01040ab838b000e063406d40e7825e107a057c0af03ba039c0658033002601c423940e78276032e0098003807a000a057c015015e009417340af802a02ae26a82f280eb00540ae4071819a000a035c0a100f9017e0ed846c805b039c01640178156005a00ac0af002901360ee80fc802b005403a805f00e1005608b80cb00d6005409c84a5036a05ac0ee8439087e10dc21a841d08760304114401580d6045c065801503ba022c164841d009a10ec06081bf09220e0a035c1170196076c0ee806b01f201340cb40f98066114c23d814b08ed03c60ee80ba80f7009c21a4071822e04ac08b81dd00d700cc23a402d805a048c194405f819601c408b806b03ba017a035c14d022e01ec0ee806b0876107421a8383042e06a406b80f1036e0842035c117029a01ec0ee806b01e200cc229847701f20e320a6c11703ba010405d81358066053203dc11703ba01ea07cc0d7026a0862065c117019607741fb40cb822e07740c94071830a06d411e80710196077c07c81fe827b016c09e40e78056039a0bdc075023d05c601783c282cf00cc21b4149829211f2073c03301cd056e05c8096829300f4231410b8216047c2144147849e0354030413d823e110209dc2f9004e110202fc437006611ca002c03f000a017a09bc1490362069c0dd4135844e) (q (ReplayFast.packedGroup 5 0xbc0018167005e0004001828b001205b4005827d050e08fc127801308a1002e01780030016009c00781a9096a01d42318005060d002e017800300160032007c003005e0036019843e8017000c0058001005e00cc213835100d210e2005c16d000600bc00080090066022c1a882090176004409b816b029e0aec0758147050d00260178003007a05b2001c16d0012000c08f80150016008c00081db001e0d9c16a80bf0019003e00780150016008c00084c5024e005c160808901c600e41b24017802a002c05f817309ea0a4412c8012801f00540118017003202fc007802b070a02fc074401980020c4c0158352802f002c01180150062043c00084fd02ae0a3c160833b031a049c0df8113017200a40b740158016008c0ed800300020b1c14a834907fe055c28c8335031a0ddc11d80d700a5004e0418060801b145c03c400b8036043c0ed800300020fec242802306c6012c1698089037e095c1c880d501c6131401d818901a2004c00c82a88013006c0b681db000600bc000800b023e002400a84850046012c09882d3037e0e42005c16d001a002c02f800300020d6c01182cf07e602fc04481bf04ae0e2c06a80e3007611ac02c80c4801704b4147816d002e00840158003052a002c0ed8001005a00c401b80ad059606fc060816e8063076c0008367072602c416a402d8262028c1874017825a05b40ed801702620214090401782da000c14a8001062602fc005800f80060a5418a81bf057d00360b6817b000600cc14a815109520fa2000c0e102da00c400b80230002003401382ca801b000c0bf80350006009c016828f024e00340078442803b009c20f4001834605b4001801d002e05b4001813d03b600c4032804100a2000428c82fc8083000416f403180620104214802500020c0a020c0310002045201ec00307d60774001839c801b060c04c809f08850006000800c8077000402b4031800205a2014c05b012d005602d84688023004409240078002061a002c48b0003001c018840d000a00540008055000a00540c7800709660502000c031000200a40838007080d00c600381a08053010c00a4007808a00ec014803b03ba010412a82850926001c00a803d02b2119c02e83cb01de12f40d68213031a086c190814904321182014c4930006005401e8159023600740b08031031a055c0148190808b00ec12c8041802a001c00280d7016e00f4079403b802a0564002804f0081001e000803b01ee001c08380bc8077005401e81590836001c01d401582da0774070801500b60ecc0708031002a016c21a402f83ba05b200ac0150816011402481ea802b011c02280150092) (ReplayFast.packedGroup 2 0x384000800500060bc2002c0030039000600280070002000c1a64007800e000c20d4007800e00bc01f8003003e107a003c01b0842000e01780030002001c005835e800f002c017800308f6002c0018007005e10d2003c009001600bc001816d01da00940d58089060a001c168400b8036))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10745 : (runProg 5 (evenMask 217) (s10745,get4 s10745 0) p10745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h77 h83 h85 h89 h114 h116 h117 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u116 Z2628 116)
  have u118 := (R u119 (R u117 (R u113 Z2708 113) 117) 119)
  have u125 := (R u119 (R u117 (R u113 Z2718 113) 117) 119)
  have u101 := (R u119 (R u117 (R u113 Z2719 113) 117) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s10745 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3046 u115 115) u121 121),(R (R Z7545 u101 101) u125 125),(R u65 Z21 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z3701,(R (R Z7798 u101 101) u118 118),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1603 96),(R (R Z6984 u89 89) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2179,(R Z7333 u85 85),Z2179,Z2179⟩⟩,⟨⟨(R u5 (R u1 Z195 1) 5),(R u119 Z3255 119),(R (R Z7636 u85 85) u89 89),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1133,Z3869,Z1133,Z1133⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7087 u101 101),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2275 112),(R (R Z7406 u77 77) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R u65 Z434 65),Z3491,(R (R Z7660 u85 85) u101 101),(R u65 Z434 65)⟩,⟨Z1316,(R Z6756 u101 101),Z1316,Z1316⟩,⟨Z1936,(R (R Z7190 u77 77) u85 85),Z1936,Z1936⟩,⟨(R u112 Z2385 112),(R (R Z7434 u77 77) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z617,Z3577,(R Z7736 u118 118),Z617⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6924 u101 101),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7260 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7466 u77 77) u101 101),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u116 Z3080 116),(R (R (R Z7570 u83 83) u85 85) u101 101),(R u65 Z64 65)⟩,⟨Z992,Z3756,Z992,Z992⟩,⟨(R u96 Z1643 96),(R Z7009 u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2186,(R (R Z7345 u89 89) u101 101),Z2186,Z2186⟩⟩,⟨⟨(R u5 (R u1 Z205 1) 5),Z3326,(R (R Z7644 u85 85) u101 101),(R u5 (R u1 Z205 1) 5)⟩,⟨(R Z1174 u55 55),Z5345,(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨Z1819,(R (R Z7110 u85 85) u101 101),Z1819,Z1819⟩,⟨Z2312,(R (R (R Z7415 u77 77) u83 83) u101 101),Z2312,Z2312⟩⟩,⟨⟨Z459,Z3506,(R (R (R Z7666 u85 85) u101 101) u125 125),Z459⟩,⟨Z1351,(R Z6820 u85 85),Z1351,Z1351⟩,⟨Z1968,(R Z7207 u101 101),Z1968,Z1968⟩,⟨(R u112 Z2428 112),(R (R (R Z7443 u77 77) u89 89) u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z671,Z3632,(R Z7741 u101 101),Z671⟩,⟨(R u96 Z1456 96),(R (R Z6938 u77 77) u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7271 u101 101) u125 125),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z2754,(R Z7502 u85 85),Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3130 u53 53) u57 57),(R (R (R Z7580 u83 83) u89 89) u101 101),(R u65 Z68 65)⟩,⟨(R u116 Z1031 116),Z3823,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7015 u101 101) u125 125),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2205,(R Z7370 u101 101),Z2205,Z2205⟩⟩,⟨⟨(R u5 (R u1 Z212 1) 5),Z3412,(R Z7650 u85 85),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1245 96),(R (R Z6302 u77 77) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u116 Z1850 116),(R Z7137 u101 101),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R Z7424 u77 77) u85 85),(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩⟩,⟨⟨Z522,Z3553,(R (R Z7696 u89 89) u125 125),Z522⟩,⟨(R Z1357 u89 89),(R Z6848 u101 101),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u119 Z2022 119),(R Z7229 u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u48 Z2471 48),(R Z7450 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3641,(R Z7753 u125 125),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1486,(R (R Z6971 u85 85) u89 89),Z1486,Z1486⟩,⟨Z2144,(R Z7298 u77 77),Z2144,Z2144⟩,⟨(R u119 (R u117 Z2827 117) 119),(R (R Z7514 u89 89) u101 101),(R u119 (R u117 Z2827 117) 119),(R u119 (R u117 Z2827 117) 119)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z3208 u118 118) u125 125),(R (R Z7609 u83 83) u101 101),Z187⟩,⟨Z1101,Z3854,Z1101,Z1101⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z7074 u77 77) u101 101),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2232,(R (R Z7400 u77 77) u89 89),Z2232,Z2232⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3428,(R (R Z7655 u85 85) u118 118),(R (R Z347 u67 67) u69 69)⟩,⟨Z1307,(R (R Z6462 u85 85) u101 101),Z1307,Z1307⟩,⟨(R u116 Z1860 116),(R (R Z7151 u101 101) u125 125),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2375 112),(R (R (R Z7429 u77 77) u85 85) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z565,Z3560,(R (R (R Z7707 u89 89) u101 101) u118 118),Z565⟩,⟨Z1376,(R Z6893 u101 101),Z1376,Z1376⟩,⟨Z2083,(R (R Z7240 u89 89) u101 101),Z2083,Z2083⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7460 u77 77) u125 125),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3668,(R Z7774 u101 101),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1558 96),(R Z6975 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2171,(R (R Z7320 u83 83) u85 85),Z2171,Z2171⟩,⟨(R (R Z2994 u114 114) u121 121),Z7532,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R Z3047 u115 115) u121 121),(R (R (R Z7567 u83 83) u85 85) u89 89),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u51 Z945 51),Z3703,(R Z7800 u101 101),(R u51 Z945 51)⟩,⟨(R u96 Z1604 96),(R Z6993 u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2180,(R Z7334 u85 85),Z2180,Z2180⟩⟩,⟨⟨(R u5 (R u1 Z199 1) 5),(R u48 (R u32 Z3274 32) 48),(R (R (R Z7638 u85 85) u89 89) u118 118),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1138,Z3872,Z1138,Z1138⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7099 u83 83) u101 101),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2279 112),(R (R Z7410 u77 77) u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨(R u65 Z441 65),Z3493,(R (R (R Z7662 u85 85) u101 101) u118 118),(R u65 Z441 65)⟩,⟨Z1317,(R Z6783 u77 77),Z1317,Z1317⟩,⟨Z1943,(R (R Z7191 u77 77) u89 89),Z1943,Z1943⟩,⟨(R u112 Z2386 112),(R (R Z7435 u77 77) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u5 Z632 5),Z3578,Z7738,(R u5 Z632 5)⟩,⟨(R u96 Z1444 96),(R Z6932 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7265 u101 101),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R (R Z7467 u77 77) u101 101) u125 125),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u116 Z3087 116),(R (R Z7571 u83 83) u85 85),(R u65 Z65 65)⟩,⟨(R Z1013 u52 52),Z3763,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u96 Z1648 96),(R (R Z7011 u101 101) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2187,(R Z7354 u101 101),Z2187,Z2187⟩⟩,⟨⟨(R u5 (R u1 Z206 1) 5),Z3328,(R Z7645 u85 85),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u119 Z1194 119),Z5537,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1822,(R Z7111 u85 85),Z1822,Z1822⟩,⟨Z2313,(R (R Z7416 u77 77) u83 83),Z2313,Z2313⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3512,(R (R Z7668 u85 85) u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨Z1353,(R (R Z6821 u85 85) u101 101),Z1353,Z1353⟩,⟨Z1977,(R (R Z7215 u83 83) u85 85),Z1977,Z1977⟩,⟨(R u112 Z2429 112),(R Z7444 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z748,Z3635,(R Z7745 u101 101),Z748⟩,⟨Z1483,(R (R Z6941 u77 77) u118 118),Z1483,Z1483⟩,⟨Z2136,(R Z7293 u77 77),Z2136,Z2136⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7503 u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3131 u53 53) u57 57),(R (R Z7581 u83 83) u89 89),(R u65 Z69 65)⟩,⟨(R Z1036 u83 83),Z3830,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7045 u101 101),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2223,(R Z7375 u101 101),Z2223,Z2223⟩⟩,⟨⟨(R u5 (R u1 Z213 1) 5),Z3417,(R (R Z7651 u85 85) u125 125),(R u5 (R u1 Z213 1) 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6304 u77 77) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u116 Z1852 116),(R Z7145 u101 101),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R Z7425 u77 77) u85 85),(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z2346 u77 77) u101 101) u125 125)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3555,(R (R Z7697 u89 89) u101 101),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1358 u89 89),(R Z6856 u101 101),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u112 Z2058 112),(R (R Z7230 u85 85) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u112 Z2472 112),(R (R Z7452 u77 77) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3661,(R Z7769 u101 101),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125),(R Z6972 u85 85),(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125),(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125)⟩,⟨Z2145,(R (R Z7299 u77 77) u101 101),Z2145,Z2145⟩,⟨(R u119 (R u117 Z2829 117) 119),(R Z7523 u101 101),(R u119 (R u117 Z2829 117) 119),(R u119 (R u117 Z2829 117) 119)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3211,(R (R Z7633 u85 85) u89 89),(R Z188 u67 67)⟩,⟨Z1102,Z3861,Z1102,Z1102⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z7077 u77 77) u118 118),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2235,(R Z7401 u77 77),Z2235,Z2235⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3430,(R Z7657 u85 85),(R (R Z352 u67 67) u69 69)⟩,⟨Z1310,(R (R Z6464 u85 85) u101 101),Z1310,Z1310⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7180 u101 101),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2376 112),(R (R Z7431 u77 77) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z567,Z3561,(R (R Z7709 u89 89) u101 101),Z567⟩,⟨Z1380,(R Z6905 u85 85),Z1380,Z1380⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7249 u101 101),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7461 u77 77) u101 101),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3677,(R (R Z7775 u101 101) u125 125),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1560 96),(R (R Z6977 u85 85) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2172,(R (R Z7321 u83 83) u89 89),Z2172,Z2172⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7539 u101 101),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3049 u115 115) u121 121),(R (R Z7568 u83 83) u85 85),(R u65 Z62 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z3704,(R Z7801 u101 101),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1607 96),(R Z7001 u101 101),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2182,(R (R Z7335 u85 85) u101 101),Z2182,Z2182⟩⟩,⟨⟨(R u5 (R u1 Z200 1) 5),(R u48 (R u32 Z3280 32) 48),(R (R (R Z7642 u85 85) u89 89) u125 125),(R u5 (R u1 Z200 1) 5)⟩,⟨(R (R Z1145 u85 85) u118 118),Z3881,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7107 u85 85) u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2286 112),(R (R (R Z7411 u77 77) u83 83) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3495,(R (R Z7664 u85 85) u101 101),(R u65 Z447 65)⟩,⟨Z1327,(R (R Z6785 u77 77) u101 101),Z1327,Z1327⟩,⟨Z1948,(R Z7192 u77 77),Z1948,Z1948⟩,⟨(R u112 Z2388 112),(R (R (R Z7436 u77 77) u89 89) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u5 Z633 5),Z3613,Z7739,(R u5 Z633 5)⟩,⟨(R u96 Z1451 96),(R (R Z6934 u77 77) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7269 u101 101),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R (R Z7482 u77 77) u118 118) u125 125),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3127 u53 53) u57 57),(R (R (R Z7577 u83 83) u85 85) u125 125),(R u65 Z66 65)⟩,⟨(R u116 Z1028 116),Z3764,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1658 96),(R Z7013 u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2189,(R Z7362 u101 101),Z2189,Z2189⟩⟩,⟨⟨(R u5 (R u1 Z207 1) 5),Z3339,(R (R Z7647 u85 85) u118 118),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1224,(R Z6201 u101 101),Z1224,Z1224⟩,⟨(R u116 Z1847 116),(R (R Z7120 u89 89) u101 101),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2314,(R (R (R Z7422 u77 77) u83 83) u125 125),Z2314,Z2314⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3540,(R Z7670 u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1354 u89 89),(R Z6822 u85 85),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u119 Z2009 119),(R (R Z7227 u85 85) u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u112 Z2432 112),(R (R Z7445 u77 77) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z767,Z3637,(R Z7746 u101 101),Z767⟩,⟨Z1484,(R Z6951 u101 101),Z1484,Z1484⟩,⟨Z2138,(R (R Z7295 u77 77) u85 85),Z2138,Z2138⟩,⟨(R u119 (R u117 Z2815 117) 119),(R (R Z7504 u85 85) u101 101),(R u119 (R u117 Z2815 117) 119),(R u119 (R u117 Z2815 117) 119)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3158,(R (R Z7597 u83 83) u101 101),(R u65 Z70 65)⟩,⟨(R u5 Z1056 5),Z3842,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7060 u101 101),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2229,(R (R Z7376 u101 101) u125 125),Z2229,Z2229⟩⟩,⟨⟨Z247,Z3420,(R (R Z7652 u85 85) u101 101),Z247⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6318 u77 77) u101 101),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u116 Z1854 116),(R Z7149 u101 101),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z7426 u77 77) u85 85) u101 101),(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3557,(R (R Z7704 u89 89) u125 125),(R (R Z538 u3 3) u9 9)⟩,⟨Z1360,(R Z6861 u101 101),Z1360,Z1360⟩,⟨(R u112 Z2061 112),(R Z7231 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u112 Z2477 112),(R (R Z7453 u77 77) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z883,Z3665,(R (R Z7771 u101 101) u118 118),Z883⟩,⟨(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125),(R Z6973 u85 85),(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125),(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125)⟩,⟨Z2146,(R Z7308 u85 85),Z2146,Z2146⟩,⟨(R (R Z2971 u50 50) u57 57),Z7524,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z3236 u55 55),(R (R Z7634 u85 85) u89 89),(R Z189 u67 67)⟩,⟨Z1105,Z3866,Z1105,Z1105⟩,⟨Z1765,(R (R Z7081 u77 77) u125 125),Z1765,Z1765⟩,⟨(R u112 Z2269 112),(R Z7402 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z375,Z3467,(R Z7658 u85 85),Z375⟩,⟨Z1313,(R Z6723 u101 101),Z1313,Z1313⟩,⟨Z1924,(R Z7188 u77 77),Z1924,Z1924⟩,⟨(R u112 Z2377 112),(R (R Z7432 u77 77) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z612,Z3572,(R (R Z7710 u89 89) u101 101),Z612⟩,⟨Z1385,(R Z6909 u101 101),Z1385,Z1385⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7252 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R (R Z7463 u77 77) u101 101) u118 118),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z3697,Z7779,(R (R Z932 u81 81) u114 114)⟩,⟨(R u32 Z1579 32),(R Z6980 u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2176,(R (R Z7324 u83 83) u101 101),Z2176,Z2176⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7543 u101 101),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z3051 u115 115) u121 121),(R (R Z7569 u83 83) u85 85),(R u65 Z63 65)⟩,⟨Z989,Z3706,(R (R Z7802 u101 101) u125 125),Z989⟩,⟨(R u32 Z1642 32),Z7006,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2184,(R (R Z7342 u85 85) u125 125),Z2184,Z2184⟩⟩,⟨⟨(R u5 (R u1 Z201 1) 5),(R u112 (R u96 Z3306 96) 112),(R Z7643 u85 85),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1160,Z3883,Z1160,Z1160⟩,⟨Z1818,(R Z7108 u85 85),Z1818,Z1818⟩,⟨Z2307,(R (R Z7413 u77 77) u83 83),Z2307,Z2307⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3496,(R (R Z7665 u85 85) u101 101),(R (R Z455 u77 77) u89 89)⟩,⟨Z1348,(R Z6798 u101 101),Z1348,Z1348⟩,⟨Z1963,(R (R Z7194 u77 77) u101 101),Z1963,Z1963⟩,⟨(R u48 Z2411 48),(R (R Z7437 u77 77) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u5 Z638 5),Z3614,(R Z7740 u125 125),(R u5 Z638 5)⟩,⟨(R u96 Z1452 96),(R Z6936 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7270 u101 101),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z2748,(R (R Z7493 u83 83) u101 101),Z2748,Z2748⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3128 u57 57),(R (R Z7578 u83 83) u89 89),(R u65 Z67 65)⟩,⟨(R u116 Z1030 116),Z3813,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1712,(R Z7014 u101 101),Z1712,Z1712⟩,⟨Z2204,(R Z7365 u118 118),Z2204,Z2204⟩⟩,⟨⟨(R u5 (R u1 Z211 1) 5),Z3397,(R Z7649 u85 85),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u96 Z1241 96),(R Z6203 u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1848,(R Z7129 u101 101),Z1848,Z1848⟩,⟨Z2315,(R (R (R Z7423 u77 77) u85 85) u89 89),Z2315,Z2315⟩⟩,⟨⟨Z512,Z3546,(R (R Z7689 u89 89) u101 101),Z512⟩,⟨(R Z1356 u89 89),(R Z6840 u101 101),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u119 Z2020 119),(R Z7228 u85 85),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u48 Z2460 48),(R Z7446 u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3639,(R (R Z7747 u101 101) u125 125),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1485,(R (R Z6963 u83 83) u101 101),Z1485,Z1485⟩,⟨Z2141,(R Z7297 u77 77),Z2141,Z2141⟩,⟨(R u119 (R u117 Z2816 117) 119),(R Z7505 u85 85),(R u119 (R u117 Z2816 117) 119),(R u119 (R u117 Z2816 117) 119)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3163,(R (R Z7605 u83 83) u101 101),(R u65 Z71 65)⟩,⟨Z1095,Z3848,Z1095,Z1095⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z7070 u77 77) u85 85),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2230,(R (R Z7399 u77 77) u85 85),Z2230,Z2230⟩⟩,⟨⟨(R Z298 u69 69),Z3424,(R Z7653 u85 85),(R Z298 u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6320 u77 77) u101 101),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u116 Z1856 116),(R Z7150 u101 101),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2362 48),(R (R Z7427 u77 77) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R Z562 u67 67),Z3559,(R (R Z7705 u89 89) u101 101),(R Z562 u67 67)⟩,⟨Z1374,(R Z6889 u85 85),Z1374,Z1374⟩,⟨(R u112 Z2067 112),(R Z7235 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u112 Z2487 112),(R Z7454 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3666,(R Z7773 u101 101),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1556 96),(R (R Z6974 u85 85) u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2156,(R Z7312 u101 101),Z2156,Z2156⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7531 u101 101),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u119 Z3254 119),(R (R (R Z7635 u85 85) u89 89) u101 101),(R Z190 u67 67)⟩,⟨Z1114,Z3868,Z1114,Z1114⟩,⟨Z1796,(R Z7083 u85 85),Z1796,Z1796⟩,⟨(R u112 Z2273 112),(R (R Z7403 u77 77) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z380,Z3488,(R (R Z7659 u85 85) u125 125),Z380⟩,⟨Z1315,(R Z6740 u101 101),Z1315,Z1315⟩,⟨Z1930,(R (R Z7189 u77 77) u83 83),Z1930,Z1930⟩,⟨(R u112 Z2378 112),(R (R (R Z7433 u77 77) u85 85) u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z614,Z3575,(R Z7733 u101 101),Z614⟩,⟨Z1405,(R Z6920 u85 85),Z1405,Z1405⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7257 u101 101),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z2674 116),(R (R Z7465 u77 77) u101 101),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z3699,(R Z7781 u125 125),(R (R Z933 u81 81) u114 114)⟩,⟨(R u32 Z1582 32),(R (R Z6981 u85 85) u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2177,(R (R Z7332 u85 85) u89 89),Z2177,Z2177⟩,⟨(R Z2998 u114 114),(R Z7544 u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10745 ok10745)
