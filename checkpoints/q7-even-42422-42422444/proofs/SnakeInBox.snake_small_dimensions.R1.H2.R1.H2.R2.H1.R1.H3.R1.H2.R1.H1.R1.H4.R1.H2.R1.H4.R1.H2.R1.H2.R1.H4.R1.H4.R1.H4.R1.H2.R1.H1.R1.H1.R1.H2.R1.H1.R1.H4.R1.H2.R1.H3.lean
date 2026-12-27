import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s23051 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5756068777307456864272) (lf 90117) (lf 90117)) (node (lf 12483739827) (lf 8855365009061525962828) (lf 12483739827) (lf 12483739827)) (node (lf 103367511432038939215052822) (lf 945838392368316438) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1153060609606779068)) (node (node (lf 113811198828687) (lf 7896107267041817853976) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001260109979) (lf 88521021685786) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003676356763) (lf 950308) (lf 138003676356763) (lf 138003676356763)) (lf 3375389)) (node (node (lf 120409073901723) (lf 8043591150937750011934) (lf 120409073901723) (lf 120409073901723)) (node (lf 581699) (lf 111061479784522) (lf 581699) (lf 581699)) (node (lf 1810641) (lf 13288439878) (lf 1810641) (lf 1810641)) (lf 3391829)) (node (node (lf 57727649128487) (lf 7379535393577343860780) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967751) (lf 78073110495246) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731607728) (lf 1126010965705195594) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3506559))) (node (node (node (lf 4899151877) (lf 7526983229984559317008) (lf 4899151877) (lf 4899151877)) (node (lf 65424633258023) (lf 9372081032898448162936) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571270) (lf 1125984577425539098) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445881521099197104318)) (node (node (lf 936845490254913678) (lf 9150296715071022415900) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12685107373) (lf 17248337958) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 945866977925742628) (lf 8389369941) (lf 8389369941)) (lf 3309861)) (node (node (lf 8117414157133615939724) (lf 9150512888952648220702) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14430052551) (lf 137449758998636) (lf 14430052551) (lf 14430052551)) (node (lf 1621361844068098120) (lf 135254024044626) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3228003)) (node (node (lf 11812577420) (lf 9298276000423524368428) (lf 11812577420) (lf 11812577420)) (node (lf 5436465229) (lf 7453376396575170412558) (lf 5436465229) (lf 5436465229)) (lf 1684412239320891446) (lf 837755297094647836))) (node (node (node (lf 24740957921293) (lf 9297933711458680799248) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655861) (lf 891801246435426318) (lf 3825655861) (lf 3825655861)) (node (lf 8120901657) (lf 8781451904489196240922) (lf 8120901657) (lf 8120901657)) (lf 3293443)) (node (node (lf 1252047977422454807) (lf 9371765730346996776988) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341855) (lf 17248632906) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 1126035154961088548) (lf 6376087639) (lf 6376087639)) (lf 3424565)) (node (node (lf 8191210140627843104918) (lf 9150368779262130241576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99740291233317385855918146) (lf 747674511742386188) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68726792233005) (lf 137455463252086) (lf 68726792233005) (lf 68726792233005)) (lf 3457393)) (node (node (lf 8781505959783715618958) (lf 9371765743541136310324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399313) (lf 693636813235109910) (lf 14027399313) (lf 14027399313)) (lf 113643749955257345633878072) (lf 783720897659125804))) (node (node (node (lf 25840603766799) (lf 8043483061248158040088) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622837) (lf 141297311383574) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195803) (lf 801731996492808228) (lf 67626341195803) (lf 67626341195803)) (lf 3211535)) (node (node (lf 14564139161) (lf 9150566931048665137180) (lf 14564139161) (lf 14564139161)) (node (lf 1564861) (lf 17248993398) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 8781559997477323096102) (lf 14967038111) (lf 14967038111)) (lf 3227975)) (node (node (lf 10773096719422698307588) (lf 9372080988917983051816) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758980237) (lf 9076707888363561631756) (lf 13758980237) (lf 13758980237)) (node (lf 140203907735727) (lf 1071965570348187718) (lf 140203907735727) (lf 140203907735727)) (lf 3473785)) (node (node (lf 11879686313) (lf 9372080996614564446262) (lf 11879686313) (lf 11879686313)) (node (lf 1531287651155116117) (lf 10067214358) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 1144052860663316666) (lf 963880277192015907)))) (node (node (node (node (lf 1161964990027087876) (lf 7526956208386795044880) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 64325524299827) (lf 9150666037728258162766) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804250415303) (lf 1107967979624955926) (lf 135804250415303) (lf 135804250415303)) (lf 69827243729007)) (node (node (lf 26939175854093) (lf 6346391615862070296604) (lf 26939175854093) (lf 26939175854093)) (node (lf 1126003273486450842) (lf 91270269943844) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003407790235) (lf 97863514603556) (lf 138003407790235) (lf 138003407790235)) (lf 3490077)) (node (node (lf 119859250954395) (lf 9371765731446508404766) (lf 119859250954395) (lf 119859250954395)) (node (lf 1679561) (lf 141300801110090) (lf 1679561) (lf 1679561)) (node (lf 2105561) (lf 137452242026566) (lf 2105561) (lf 2105561)) (lf 3359067)) (node (node (lf 101166882300070) (lf 8043681230626878980140) (lf 101166882300070) (lf 101166882300070)) (node (lf 113813078204559) (lf 108861181181966) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 1071972167417921618) (lf 66528305913909) (lf 66528305913909)) (lf 774698305241579536))) (node (node (node (lf 4899282969) (lf 6420223621556246741008) (lf 4899282969) (lf 4899282969)) (node (lf 93696104730989123407855638) (lf 10805673996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 111061009776666) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056893)) (node (node (lf 14295670941) (lf 6641602571436743295004) (lf 14295670941) (lf 14295670941)) (node (lf 12685058205) (lf 1125991177113255974) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 1126010965704917028) (lf 8389369885) (lf 8389369885)) (lf 3260711)) (node (node (lf 52228882915351) (lf 9298122870339612098590) (lf 52228882915351) (lf 52228882915351)) (node (lf 57729796874311) (lf 1157562559697469558) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 950376) (lf 7449976939) (lf 7449976939)) (lf 3178857)) (node (node (lf 1433647) (lf 8043618181331607306286) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 945833994053369870) (lf 5436448785) (lf 5436448785)) (lf 136905775308983) (lf 900806791724818462))) (node (node (node (lf 81000833945388945089052676) (lf 8043618164838932889616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825639465) (lf 1157555955648282638) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 891797396399898650) (lf 14564384921) (lf 14564384921)) (lf 3416479)) (node (node (lf 100615985504407) (lf 8043618171436002656284) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325179) (lf 852001) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 115459861659686) (lf 6376054863) (lf 6376054863)) (lf 3391803)) (node (node (lf 270367) (lf 9371765736944066543656) (lf 270367) (lf 270367)) (node (lf 120410416455883) (lf 115458116829196) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788191944845393964) (lf 1071954575231877170) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3178869)) (node (node (lf 3288719401) (lf 7896044233139708969014) (lf 3288719401) (lf 3288719401)) (node (lf 12470404365078758056002) (lf 909809593067274262) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 140754200232120) (lf 963864884028997667))) (node (node (node (lf 43433863667727) (lf 7600770210677578252312) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 1157560354231730198) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 91266444738596) (lf 67626072629275) (lf 67626072629275)) (lf 3162391)) (node (node (lf 50029859676187) (lf 6346436652957855711262) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105535) (lf 891810593559330866) (lf 2105535) (lf 2105535)) (node (lf 778333) (lf 108863597101106) (lf 778333) (lf 778333)) (lf 3162443)) (node (node (lf 10846928735012546469922) (lf 6862999537914772619308) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 990906280989769868) (lf 76973599424524) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654084812974) (lf 945866979402203210) (lf 139654084812974) (lf 139654084812974)) (lf 3219847)) (node (node (lf 16174686377) (lf 9371873833230728282170) (lf 16174686377) (lf 16174686377)) (node (lf 14832804051) (lf 137449020801046) (lf 14832804051) (lf 14832804051)) (lf 68727732084845) (lf 1117005965339246659)))) (node (node (node (node (lf 1237135) (lf 6420169578360718196752) (lf 1237135) (lf 1237135)) (node (lf 12416622771) (lf 9372081009808703979598) (lf 12416622771) (lf 12416622771)) (node (lf 135804653068499) (lf 10335059994) (lf 135804653068499) (lf 135804653068499)) (lf 115457138711704186097745982)) (node (node (lf 5435957261) (lf 6862900449926877265948) (lf 5435957261) (lf 5435957261)) (node (lf 4094124077) (lf 2105380) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 1125997771565187108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440927)) (node (node (lf 10478164998020239958042) (lf 8043618172535514284062) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630279) (lf 1108000967859552338) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 130855440597066) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408225)) (node (node (lf 101166882300070) (lf 9371864818334892130348) (lf 101166882300070) (lf 101166882300070)) (node (lf 131406606491847) (lf 9530343438) (lf 131406606491847) (lf 131406606491847)) (node (lf 1675407238955171892) (lf 115456506429522) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 954842291477438480))) (node (node (node (lf 1006739467) (lf 6641602564839673528336) (lf 1006739467) (lf 1006739467)) (node (lf 105015642841255) (lf 141296640360460) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401673) (lf 130852219371546) (lf 5973401673) (lf 5973401673)) (lf 2105597)) (node (node (lf 14228553884) (lf 6862972507520915324956) (lf 14228553884) (lf 14228553884)) (node (lf 4228341815) (lf 11946434610) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 135247849914404) (lf 14832853149) (lf 14832853149)) (lf 3359023)) (node (node (lf 86441664234464075638292494) (lf 9371927861033094037534) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14564270279) (lf 7453160222693544607756) (lf 14564270279) (lf 14564270279)) (node (lf 7449960523) (lf 950380) (lf 7449960523) (lf 7449960523)) (lf 3178861)) (node (node (lf 91277957943850287122137102) (lf 8855337970971087274030) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 78073111052302) (lf 14027448525) (lf 14027448525)) (lf 1144050661371592886) (lf 1134993975838007326))) (node (node (node (lf 94568470151309) (lf 7896134284241535614992) (lf 94568470151309) (lf 94568470151309)) (node (lf 8120639529) (lf 1157516373765963798) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 84670180818970) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 118209782161559) (lf 9371783744745506291740) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325167) (lf 1319020) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 11141021734) (lf 6375989279) (lf 6375989279)) (lf 3408193)) (node (node (lf 1319071) (lf 9298059825442386935848) (lf 1319071) (lf 1319071)) (node (lf 14631420107) (lf 9396191244) (lf 14631420107) (lf 14631420107)) (node (lf 69826572574767) (lf 909835984165224518) (lf 69826572574767) (lf 69826572574767)) (lf 3252619)) (node (node (lf 3288702993) (lf 9371846809433940754486) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 1107967979624366102) (lf 120410953392339) (lf 120410953392339)) (lf 68727732002875) (lf 1144008871808360492))) (node (node (node (lf 9961593105864873598986) (lf 6420223625954293252120) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11584834534455804051482) (lf 10335035418) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 138003542139091) (lf 1125991174495322148) (lf 138003542139091) (lf 138003542139091)) (lf 3326231)) (node (node (lf 50029859659787) (lf 8043537107742221467678) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105533) (lf 1157562555134066738) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 11946262578) (lf 1056857) (lf 1056857)) (lf 3391821)) (node (node (lf 100617059377319) (lf 7822230229749414133804) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197556239) (lf 675618016410648590) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 9224317903835385970762) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 32439284441139) (lf 9298140900131284402234) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 7748542320551616135190) (lf 1761367) (lf 1761367)) (lf 68727329366077) (lf 1080981565829988387)))) (node (node (node (node (lf 1630359) (lf 8043483056850111528976) (lf 1630359) (lf 1630359)) (node (lf 31339772796967) (lf 9372026973210245202010) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 945840589646364698) (lf 135804116164759) (lf 135804116164759)) (lf 140204578824415)) (node (node (lf 114908697059469) (lf 7822131141761518780444) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094009373) (lf 17247830052) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 108858899480612) (lf 6241869901) (lf 6241869901)) (lf 3178789)) (node (node (lf 12684861595) (lf 9371783745845017919518) (lf 12684861595) (lf 12684861595)) (node (lf 1468220762355195970) (lf 17247928424) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 66528037642313) (lf 14093713490) (lf 66528037642313) (lf 66528037642313)) (lf 3514795)) (node (node (lf 59926403915789) (lf 9298113870836938735660) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297806) (lf 137448483930126) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528440148023) (lf 130849669234792) (lf 66528440148023) (lf 66528440148023)) (lf 900803493189935128))) (node (node (node (lf 5033287691) (lf 7895981161854204739600) (lf 5033287691) (lf 5033287691)) (node (lf 135801968320663) (lf 9529729038) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901717) (lf 7305712378589747757082) (lf 8120901717) (lf 8120901717)) (lf 3195139)) (node (node (lf 47830836387863) (lf 6862999529118679597084) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309039) (lf 17248600134) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 137447141638180) (lf 16980353229) (lf 16980353229)) (lf 3195187)) (node (node (lf 122606218076311) (lf 6715398561528040243240) (lf 122606218076311) (lf 122606218076311)) (node (lf 58829979639883) (lf 945832893064970252) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722712109) (lf 135255903092846) (lf 62129722712109) (lf 62129722712109)) (lf 3285391)) (node (node (lf 855780697969049742) (lf 9150666020136072118318) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432137) (lf 693636808403271702) (lf 14027432137) (lf 14027432137)) (lf 66528440393833) (lf 1080956277062393896))) (node (node (node (lf 918828892453732493) (lf 6198808653873847435288) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639129) (lf 1157522970835828758) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278171) (lf 1125984577426128922) (lf 51133398278171) (lf 51133398278171)) (lf 3293449)) (node (node (lf 963870386419859607) (lf 8043708243428550230044) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 516145) (lf 950305) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 8781541983078813581350) (lf 17114587355) (lf 17114587355)) (lf 3522881)) (node (node (lf 303139) (lf 8855392010868080934952) (lf 303139) (lf 303139)) (node (lf 12249124504285802504204) (lf 7748524300655548481548) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13503584177088541573166) (lf 945864780647383110) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3375481)) (node (node (lf 11879702701) (lf 9371909859828724056118) (lf 11879702701) (lf 11879702701)) (node (lf 14631469267) (lf 108861718052886) (lf 14631469267) (lf 14631469267)) (lf 140204713140443) (lf 1116991671687995444))) (node (node (node (lf 113810124972175) (lf 7527046284777389129752) (lf 113810124972175) (lf 113810124972175)) (node (lf 138001394393243) (lf 801725404724740122) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003676356819) (lf 14093533220) (lf 138003676356819) (lf 138003676356819)) (lf 3522841)) (node (node (lf 10404369013426501148682) (lf 7895981169550786134046) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1450145) (lf 1107994370789785670) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 137450899849266) (lf 1827025) (lf 1827025)) (lf 3227987)) (node (node (lf 1384489) (lf 9150395803058917769260) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 84671925010446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279994892218925104) (lf 1126010965705162826) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3383707)) (node (node (lf 102816619602099) (lf 8855365006862502707272) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 909809595886157846) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792886373586534460) (lf 1117024657037197379))))) (node (node (node (node (node (lf 286725) (lf 6198790635077291409424) (lf 286725) (lf 286725)) (node (lf 1482805) (lf 9298086866831360507980) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 8781596017478249103382) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609606779068)) (node (node (lf 927837191354318991) (lf 9372026936926361485336) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 855787295844221082) (lf 1071941381091762202) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003407855819) (lf 16509747236) (lf 138003407855819) (lf 138003407855819)) (lf 3391773)) (node (node (lf 102265185861787) (lf 6863008537417445982238) (lf 102265185861787) (lf 102265185861787)) (node (lf 614467) (lf 141300801011786) (lf 614467) (lf 614467)) (node (lf 2105565) (lf 130855172161606) (lf 2105565) (lf 2105565)) (lf 3424597)) (node (node (lf 7046766631) (lf 8855274919476792344620) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967695) (lf 1125977980355772430) (lf 131405666967695) (lf 131405666967695)) (node (lf 140753663295664) (lf 1071967769774112842) (lf 140753663295664) (lf 140753663295664)) (lf 3539327))) (node (node (node (lf 2751668241) (lf 7895918111459421437968) (lf 2751668241) (lf 2751668241)) (node (lf 65424633258007) (lf 725157614727577612) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191327264458147414166) (lf 91269800181786) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445881518900173848766)) (node (node (lf 936845490254913676) (lf 9297870667660967264284) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12685107357) (lf 1157522971909570598) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 111057654333476) (lf 6241820701) (lf 6241820701)) (lf 3326245)) (node (node (lf 1302559) (lf 9371873817837565493278) (lf 1302559) (lf 1302559)) (node (lf 14430101703) (lf 1157560360137310318) (lf 14430101703) (lf 14430101703)) (node (lf 1621361844068098088) (lf 137453047332946) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3260771)) (node (node (lf 103365905588364) (lf 6863008546213539004462) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465225) (lf 7748542316153569624078) (lf 5436465225) (lf 5436465225)) (lf 1684415537855774774) (lf 783713199668355102))) (node (node (node (lf 42333143965709) (lf 7895990169053459496976) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655849) (lf 945844441963970574) (lf 3825655849) (lf 3825655849)) (node (lf 14564384981) (lf 801725403852324890) (lf 14564384981) (lf 14564384981)) (lf 3318163)) (node (node (lf 1252047979033067543) (lf 7379535384781250838556) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325111) (lf 14093533217) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 97867675353126) (lf 6376087631) (lf 6376087631)) (lf 3359031)) (node (node (lf 8191210140627843104910) (lf 9297942731852075089960) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99739700883462732043010058) (lf 97865930522636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314408012) (lf 909824988243640370) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3482023)) (node (node (lf 1071961176664227982) (lf 8043618184630142189620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948497) (lf 10066624534) (lf 16174948497) (lf 16174948497)) (lf 140754200477912) (lf 819749694678155308))) (node (node (node (lf 43432789811215) (lf 6198817661073102192664) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416524441) (lf 1071945232067444758) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 891803990382395428) (lf 67626072694859) (lf 67626072694859)) (lf 3244303)) (node (node (lf 972878685320454294) (lf 9298140883638609985564) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564857) (lf 16778535034) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 945847188192903206) (lf 17114587343) (lf 17114587343)) (lf 3260743)) (node (node (lf 10773132748219717271556) (lf 6641611587432091074604) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 121509793849485) (lf 945832894541742092) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507191861423) (lf 1107994367904022598) (lf 132507191861423) (lf 132507191861423)) (lf 3506553)) (node (node (lf 11879686289) (lf 8043699252721969889338) (lf 11879686289) (lf 11879686289)) (node (lf 14564368595) (lf 130851950936086) (lf 14564368595) (lf 14564368595)) (lf 138555311210682) (lf 1080973869248479299)))) (node (node (node (node (lf 106501) (lf 7600743184681767469072) (lf 106501) (lf 106501)) (node (lf 64324987412517) (lf 9298239990318203011150) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 1071939182471790614) (lf 119311441649815) (lf 119311441649815)) (lf 69827243663423)) (node (node (lf 3288473615) (lf 6420178592157042720796) (lf 3288473615) (lf 3288473615)) (node (lf 1126004372998078618) (lf 294945) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675210) (lf 97863783039012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522845)) (node (node (lf 119859250970779) (lf 7379535385880762466334) (lf 119859250970779) (lf 119859250970779)) (node (lf 1745097) (lf 1107996569813041226) (lf 1745097) (lf 1745097)) (node (lf 1777825) (lf 115462277578826) (lf 1777825) (lf 1777825)) (lf 3391835)) (node (node (lf 101166882300070) (lf 8855337969871575646252) (lf 101166882300070) (lf 101166882300070)) (node (lf 131406606491851) (lf 111060204470286) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727329169461) (lf 115456506396754) (lf 68727329169461) (lf 68727329169461)) (lf 783705503086960656))) (node (node (node (lf 1188972293469110276) (lf 6715371526736136437776) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 93696104730988573316399126) (lf 9396297740) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 115459056353306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056889)) (node (node (lf 12080873624) (lf 6862963500321660567580) (lf 12080873624) (lf 12080873624)) (node (lf 16980091061) (lf 1157562554328760358) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 115455700910116) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 52228882915343) (lf 8855419026968287068190) (lf 52228882915343) (lf 52228882915343)) (node (lf 57730333745223) (lf 639588115316588556) (lf 57730333745223) (lf 57730333745223)) (node (lf 8255283307) (lf 16509747304) (lf 8255283307) (lf 8255283307)) (lf 3211625)) (node (node (lf 34637770711055) (lf 8855274920576303972398) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965257) (lf 945833994321805326) (lf 7583965257) (lf 7583965257)) (lf 140204310192311) (lf 927828389891694622))) (node (node (node (lf 81000834017446539126980612) (lf 7896107262643771342864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825639449) (lf 141296774578190) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 8781596019677272358938) (lf 14564368585) (lf 14564368585)) (lf 3449251)) (node (node (lf 118208171548823) (lf 8855274910680699322396) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292319) (lf 1319016) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 11140923430) (lf 8523604055) (lf 8523604055)) (lf 3473723)) (node (node (lf 270365) (lf 8043618178033072422952) (lf 270365) (lf 270365)) (node (lf 119860593524939) (lf 9396092940) (lf 119860593524939) (lf 119860593524939)) (node (lf 1957999) (lf 7748542346939895201862) (lf 1957999) (lf 1957999)) (lf 3309941)) (node (node (lf 3288719377) (lf 8043618185729653817398) (lf 3288719377) (lf 3288719377)) (node (lf 1522263958689046594) (lf 82470351699990) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 2056315) (lf 1080958476085649452))) (node (node (node (lf 9961448981879765196810) (lf 7895918115857467949080) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 67624059232283) (lf 1125988427595989014) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357961242) (lf 1071947978161569828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211543)) (node (node (lf 50029725442059) (lf 6715371534432717832222) (lf 50029725442059) (lf 50029725442059)) (node (lf 1548473) (lf 1157536166854606898) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 111062620389426) (lf 778329) (lf 778329)) (lf 3195211)) (node (node (lf 1324083581899038754) (lf 7379508371979579588652) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1695823) (lf 1125976880844734476) (lf 1695823) (lf 1695823)) (node (lf 131957436039342) (lf 945866979670638666) (lf 131957436039342) (lf 131957436039342)) (lf 3244411)) (node (node (lf 16174686353) (lf 8043744288718243676218) (lf 16174686353) (lf 16174686353)) (node (lf 1745107) (lf 7453286328980669349910) (lf 1745107) (lf 1745107)) (lf 68727732084797) (lf 1135020364117164099)))) (node (node (node (node (lf 1368207) (lf 6862891436130552741904) (lf 1368207) (lf 1368207)) (node (lf 12685058227) (lf 9372026969911710318676) (lf 12685058227) (lf 12685058227)) (node (lf 122609976631447) (lf 801725399423025178) (lf 122609976631447) (lf 122609976631447)) (lf 115457138711701987074490430)) (node (node (lf 5436219409) (lf 7379409283991684235292) (lf 5436219409) (lf 5436219409)) (node (lf 4094124061) (lf 141299189956644) (lf 4094124061) (lf 4094124061)) (node (lf 9224362949183415074970) (lf 909835981346619428) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473695)) (node (node (lf 85837127663781805736280076) (lf 8855274911780210950174) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 1157562557281550418) (lf 47834058006599) (lf 47834058006599)) (node (lf 876611) (lf 13556940874) (lf 876611) (lf 876611)) (lf 3440993)) (node (node (lf 12349472937) (lf 8043708252224643252268) (lf 12349472937) (lf 12349472937)) (node (lf 8781650092566125297862) (lf 130851414065166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 1108000964973789266) (lf 2023543) (lf 2023543)) (lf 1080943082922860560))) (node (node (node (lf 1812045835) (lf 6862963493724590800912) (lf 1812045835) (lf 1812045835)) (node (lf 100617327796375) (lf 1107974028415385612) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901719) (lf 10335715354) (lf 8120901719) (lf 8120901719)) (lf 2105593)) (node (node (lf 116560313417880) (lf 7600842270470639566876) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228341807) (lf 17248436274) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 137447141605412) (lf 14832804045) (lf 14832804045)) (lf 3457327)) (node (node (lf 86441664369572614550798358) (lf 9372026940224896368670) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 118761216090310) (lf 693631310845132812) (lf 118761216090310) (lf 118761216090310)) (node (lf 8255266891) (lf 16509747308) (lf 8255266891) (lf 8255266891)) (lf 3244397)) (node (node (lf 131403519221927) (lf 9150485876150976970798) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 1107963581578412046) (lf 14027448521) (lf 14027448521)) (lf 136356019486902) (lf 1144001175226703902))) (node (node (node (lf 112160656195725) (lf 9372026932528314974224) (lf 112160656195725) (lf 112160656195725)) (node (lf 8120639513) (lf 10066599958) (lf 8120639513) (lf 8120639513)) (node (lf 14564270233) (lf 1125984577426096154) (lf 14564270233) (lf 14564270233)) (lf 3178761)) (node (node (lf 12282224791) (lf 8043681221830785957916) (lf 12282224791) (lf 12282224791)) (node (lf 17114325151) (lf 2105452) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 135251071254566) (lf 8523603999) (lf 8523603999)) (lf 3440961)) (node (node (lf 1319069) (lf 9371846801737359360040) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 135249326424076) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 9076707920249398837318) (lf 62129856700463) (lf 62129856700463)) (lf 3277175)) (node (node (lf 7583703085) (lf 9371864823832450269238) (lf 7583703085) (lf 7583703085)) (node (lf 119861130461395) (lf 1125982378402283542) (lf 119861130461395) (lf 119861130461395)) (lf 68727731871803) (lf 927837185984806947))) (node (node (node (lf 10671497359) (lf 6715371531134182948888) (lf 10671497359) (lf 10671497359)) (node (lf 11585104751533025091610) (lf 10805788698) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510733439131) (lf 11945787428) (lf 121510733439131) (lf 121510733439131)) (lf 3408153)) (node (node (lf 50031738740763) (lf 6641602572536254922782) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 909835987185123398) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 130853829984306) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457357)) (node (node (lf 11745435815) (lf 7896017206044386557996) (lf 11745435815) (lf 11745435815)) (node (lf 61028197523471) (lf 675618017215954958) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946281) (lf 111057923014730) (lf 62129856946281) (lf 62129856946281)) (lf 3506557)) (node (node (lf 1378131176279400482) (lf 9371927876426256826426) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 48934106587207) (lf 909809595080851478) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792889672658419772) (lf 1117010363385823267)))) (node (node (node (node (lf 1630375) (lf 6198817656675055681552) (lf 1630375) (lf 1630375)) (node (lf 31339772698647) (lf 9298276037806919712880) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 84669374955546) (lf 135804653068487) (lf 135804653068487)) (lf 140204310388959)) (node (node (lf 792721505079378060) (lf 7895918118056491204636) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8389107757) (lf 137447141048353) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 1071965570347876388) (lf 8389369947) (lf 8389369947)) (lf 3195173)) (node (node (lf 14832345243) (lf 7896125284738862252062) (lf 14832345243) (lf 14832345243)) (node (lf 1468220762757849154) (lf 137449758998632) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 66528037642281) (lf 14093746258) (lf 66528037642281) (lf 66528037642281)) (lf 3539297)) (node (node (lf 11068532865974057410572) (lf 8855419034664868462636) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8781650092566125265038) (lf 801718805977251854) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826975031351) (lf 1126030756914511980) (lf 69826975031351) (lf 69826975031351)) (lf 1080947480969371672))) (node (node (node (lf 5033385995) (lf 8043555114444149587984) (lf 5033385995) (lf 5033385995)) (node (lf 7010591510958326464662) (lf 10805690382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 7748434236359582302234) (lf 5973385241) (lf 5973385241)) (lf 3227907)) (node (node (lf 47832447000599) (lf 8043591149838238384156) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 13556596769) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 1108016358136594468) (lf 14832738461) (lf 14832738461)) (lf 3277107)) (node (node (lf 122606218076303) (lf 7379481348182792060968) (lf 122606218076303) (lf 122606218076303)) (node (lf 50033081278475) (lf 76972793561100) (lf 50033081278475) (lf 50033081278475)) (node (lf 68726792478797) (lf 137454926381166) (lf 68726792478797) (lf 68726792478797)) (lf 3342703)) (node (node (lf 1071961176731410598) (lf 9298239972726016966702) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948557) (lf 84672461881366) (lf 16174948557) (lf 16174948557)) (lf 66528306077753) (lf 1116985074618228776))) (node (node (node (lf 1171471) (lf 6346382606463792283672) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 88520753217558) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978075) (lf 9224443978236673507354) (lf 67626206978075) (lf 67626206978075)) (lf 3326217)) (node (node (lf 1253401) (lf 8043735265026314502172) (lf 1253401) (lf 1253401)) (node (lf 1056831) (lf 2105460) (lf 1056831) (lf 1056831)) (node (lf 14967070879) (lf 7748542329347709157414) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 319523) (lf 9150666016837537234984) (lf 319523) (lf 319523)) (node (lf 14027432139) (lf 7748542315054057996300) (lf 14027432139) (lf 14027432139)) (node (lf 13503521126143666798638) (lf 1071965570348154950) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3408249)) (node (node (lf 11879702697) (lf 9150666024534118629430) (lf 11879702697) (lf 11879702697)) (node (lf 14631485651) (lf 111060741341206) (lf 14631485651) (lf 14631485651)) (lf 140204578660539) (lf 900819985864507427))) (node (node (node (lf 113811198713999) (lf 6715398552731947221016) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015911276699) (lf 891801247240732698) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 852004) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 102815008792731) (lf 8043555122140730982430) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105521) (lf 1157562556476244038) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 111063962566726) (lf 2105567) (lf 2105567)) (lf 3277139)) (node (node (lf 26940786663461) (lf 9297969755648862617644) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858300615) (lf 7748326143371455447054) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191877809) (lf 1071967769371443274) (lf 132507191877809) (lf 132507191877809)) (lf 3408255)) (node (node (lf 102266796671155) (lf 9150512912042392404040) (lf 102266796671155) (lf 102266796671155)) (node (lf 65426781003799) (lf 9076707893861119770646) (lf 65426781003799) (lf 65426781003799)) (lf 139105067049149) (lf 1135039055815114787))))) (node (node (node (node (node (lf 548869) (lf 6346364587667236257808) (lf 548869) (lf 548869)) (node (lf 64325255864371) (lf 9372026965513663807564) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415315) (lf 1071939182069088278) (lf 135804250415315) (lf 135804250415315)) (lf 140754468700348)) (node (node (lf 1187857) (lf 9372080980121890029592) (lf 1187857) (lf 1187857)) (node (lf 1126004373065261234) (lf 141297579884570) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 120410684874907) (lf 16778215460) (lf 120410684874907) (lf 120410684874907)) (lf 3440925)) (node (node (lf 119857371906203) (lf 7379517371482252951582) (lf 119857371906203) (lf 119857371906203)) (node (lf 680003) (lf 141300801044554) (lf 680003) (lf 680003)) (node (lf 1810593) (lf 13288505414) (lf 1810593) (lf 1810593)) (lf 3359063)) (node (node (lf 7046766629) (lf 9371783753541599313964) (lf 7046766629) (lf 7046766629)) (node (lf 122609439695047) (lf 91268994875406) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727597867093) (lf 1107996566927343690) (lf 68727597867093) (lf 68727597867093)) (lf 711647908310794256))) (node (node (node (lf 4899151889) (lf 8043492064049366286352) (lf 4899151889) (lf 4899151889)) (node (lf 34638307581975) (lf 1157507577001721868) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 97866870046746) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105473)) (node (node (lf 14295474329) (lf 9371657643955939688476) (lf 14295474329) (lf 14295474329)) (node (lf 16980091067) (lf 91270270484518) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 111058459639844) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 17044242358287) (lf 8043744273325080887326) (lf 17044242358287) (lf 17044242358287)) (node (lf 117661570236615) (lf 1126030759531855982) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621357445551554600) (lf 884840) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3309923)) (node (node (lf 12617883788) (lf 7379517380278345973806) (lf 12617883788) (lf 12617883788)) (node (lf 5436465169) (lf 909805197302775822) (lf 5436465169) (lf 5436465169)) (lf 140204444672215) (lf 819741997224189982))) (node (node (node (lf 42334217707533) (lf 7379517363785671557136) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655833) (lf 88520216346638) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 9224173762259030786074) (lf 14564384969) (lf 14564384969)) (lf 3326211)) (node (node (lf 1252047979033116695) (lf 7600896313666168111132) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325103) (lf 14094180434) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 108862791794726) (lf 8523604059) (lf 8523604059)) (lf 3424567)) (node (node (lf 8191210140627843072142) (lf 8855247895680004816936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99740291233316286277107722) (lf 108861046964236) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314407980) (lf 8781560004074392862770) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506545)) (node (node (lf 1450033) (lf 9150666023434607001652) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 801723200399769622) (lf 1728595) (lf 1728595)) (lf 140754200477880) (lf 900814488306475052))) (node (node (node (lf 43433863553039) (lf 6715326495137909162008) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622825) (lf 88520753315862) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 909818389160312868) (lf 50033349713947) (lf 50033349713947)) (lf 3440913)) (node (node (lf 1269787) (lf 9371927859933582409756) (lf 1269787) (lf 1269787)) (node (lf 1564849) (lf 16778272890) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 945847188461338662) (lf 14966972575) (lf 14966972575)) (lf 3293511)) (node (node (lf 10773132750418740527108) (lf 7895990184446622285868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027432077) (lf 945832894810177548) (lf 14027432077) (lf 14027432077)) (node (lf 140203773255855) (lf 1071965570750857286) (lf 140203773255855) (lf 140203773255855)) (lf 3539321)) (node (node (lf 16174686381) (lf 8855355991966666555450) (lf 16174686381) (lf 16174686381)) (node (lf 14564368595) (lf 10067279894) (lf 14564368595) (lf 14564368595)) (lf 139654822838458) (lf 1117002666804314179)))) (node (node (node (node (lf 303109) (lf 5829873768000938803216) (lf 303109) (lf 303109)) (node (lf 64325524299813) (lf 9372026966613175435342) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415255) (lf 9224443976037650251798) (lf 135804250415255) (lf 135804250415255)) (lf 115457138711704186634747998)) (node (node (lf 5435957263) (lf 6641539521041959993372) (lf 5435957263) (lf 5435957263)) (node (lf 1548349) (lf 1318948) (lf 1548349) (lf 1548349)) (node (lf 8191345281055680184474) (lf 1071954575231434788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3359007)) (node (node (lf 1286173) (lf 7600896314765679738910) (lf 1286173) (lf 1286173)) (node (lf 1745101) (lf 1157560357721391178) (lf 1745101) (lf 1745101)) (node (lf 2105553) (lf 13556842570) (lf 2105553) (lf 2105553)) (lf 3318163)) (node (node (lf 11812544678) (lf 9150485875051465343020) (lf 11812544678) (lf 11812544678)) (node (lf 122609439694991) (lf 115458251046926) (lf 122609439694991) (lf 122609439694991)) (node (lf 1675407239156768820) (lf 1108000964973756498) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 810727102260609040))) (node (node (node (lf 1188989886728896516) (lf 8043537100045640073232) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 101717107957927) (lf 891801246301208588) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 10335617050) (lf 1777753) (lf 1777753)) (lf 1056881)) (node (node (lf 14228357272) (lf 7600833263271384809500) (lf 14228357272) (lf 14228357272)) (node (lf 16980091053) (lf 11945787425) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 1071972167417741348) (lf 14832853197) (lf 14832853197)) (lf 3326247)) (node (node (lf 52231030431771) (lf 9150566932148176764958) (lf 52231030431771) (lf 52231030431771)) (node (lf 7047028807) (lf 78074720927756) (lf 7047028807) (lf 7047028807)) (node (lf 7315742795) (lf 16778215528) (lf 7315742795) (lf 7315742795)) (lf 3309929)) (node (node (lf 61026049777679) (lf 9297996778346138517550) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 8781596013080202592270) (lf 5436416017) (lf 5436416017)) (lf 139654621749462) (lf 1116979577059827742))) (node (node (node (lf 112710479126669) (lf 7600977371862391160848) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639541) (lf 1107974028549603342) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 945840591928442906) (lf 16711885013) (lf 16711885013)) (lf 3482023)) (node (node (lf 12282175639) (lf 9150422815860589019164) (lf 12282175639) (lf 12282175639)) (node (lf 17114325175) (lf 1056872) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 11140956198) (lf 6376054815) (lf 6376054815)) (lf 3350935)) (node (node (lf 270361) (lf 7600959370658021179432) (lf 270361) (lf 270361)) (node (lf 13826097355) (lf 9396125708) (lf 13826097355) (lf 13826097355)) (node (lf 69826572574827) (lf 909835983359918150) (lf 69826572574827) (lf 69826572574827)) (lf 3342709)) (node (node (lf 7583703087) (lf 8855274924974350483510) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157712302146) (lf 1071939182068531222) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 69827377979483) (lf 1116987273641484332))) (node (node (node (lf 9961593097067841052682) (lf 8043492068447412797464) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 67624193450011) (lf 1157562553255018518) (lf 67624193450011) (lf 67624193450011)) (node (lf 104576584825608357357895706) (lf 91267250044964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277079)) (node (node (lf 50031738724379) (lf 6862945487022662680606) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548465) (lf 141299190497330) (lf 1548465) (lf 1548465)) (node (lf 1056863) (lf 115460666966066) (lf 1056863) (lf 1056863)) (lf 3244363)) (node (node (lf 1324087979945549858) (lf 7527082324569524437036) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 61028197556295) (lf 82472901722126) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788145326) (lf 945866980207509578) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3277179)) (node (node (lf 8855234388183685070992) (lf 8855419042361449857082) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1777877) (lf 7453376400973216923670) (lf 1777877) (lf 1777877)) (lf 68727732019261) (lf 1117009263874179139)))) (node (node (node (node (lf 1630351) (lf 7600761199080276983824) (lf 1630351) (lf 1630351)) (node (lf 103366442524850) (lf 9372026971011221946454) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804116164807) (lf 891797393312612378) (lf 135804116164807) (lf 135804116164807)) (lf 140204578889967)) (node (node (lf 82209907429036952849072140) (lf 7526983236581629083676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 141300800765988) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956382669815962) (lf 945864778902454308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490079)) (node (node (lf 10478164998020239958028) (lf 9150422816960100646942) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12027664488512367419458) (lf 17247862888) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 876579) (lf 135253487173706) (lf 876579) (lf 876579)) (lf 3473761)) (node (node (lf 1417261) (lf 8855364991469339918380) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 9530408974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827109511255) (lf 1071972167820623954) (lf 69827109511255) (lf 69827109511255)) (lf 1116971880478695440))) (node (node (node (lf 5033271307) (lf 7379472327789397770256) (lf 5033271307) (lf 5033271307)) (node (lf 135801968418983) (lf 141296773922830) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401625) (lf 135250265948186) (lf 5973401625) (lf 5973401625)) (lf 2105585)) (node (node (lf 1237015) (lf 7895990175650529263644) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 13288128545) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 130849266565156) (lf 16980353237) (lf 16980353237)) (lf 3506479)) (node (node (lf 86441664369572614550798350) (lf 9372080983420424912926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663051) (lf 84671790792716) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 16778215532) (lf 68727060930667) (lf 68727060930667)) (lf 3211631)) (node (node (lf 131403519221903) (lf 9150512897748741242926) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948559) (lf 1125977980356362254) (lf 16174948559) (lf 16174948559)) (lf 139654554370230) (lf 774711499381112872))) (node (node (node (lf 112161729937549) (lf 9372080975723843518480) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416639157) (lf 10805755926) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 1071941381092376602) (lf 16711884953) (lf 16711884953)) (lf 3211529)) (node (node (lf 118209782210711) (lf 7600977378459460927516) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 15973228654) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 137450094542886) (lf 14967070935) (lf 14967070935)) (lf 3473729)) (node (node (lf 1319065) (lf 8855364989270316662824) (lf 1319065) (lf 1319065)) (node (lf 59928551710733) (lf 137448349712396) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438094895) (lf 9224281872839343685702) (lf 69826438094895) (lf 69826438094895)) (lf 3309943)) (node (node (lf 3288670225) (lf 9371873831031705026614) (lf 3288670225) (lf 3288670225)) (node (lf 119861130461395) (lf 91269531746326) (lf 119861130461395) (lf 119861130461395)) (lf 69827243499579) (lf 1135002771931029550))) (node (node (node (lf 13892722831) (lf 7895963151853741735960) (lf 13892722831) (lf 13892722831)) (node (lf 103916399648923) (lf 17248239642) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 13288128548) (lf 138003542139083) (lf 138003542139083)) (lf 3424537)) (node (node (lf 50031738707979) (lf 6862963501421172195358) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515681) (lf 945864784204152902) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 11946328114) (lf 1827037) (lf 1827037)) (lf 3359055)) (node (node (lf 12282355879) (lf 8043591158634331406380) (lf 12282355879) (lf 12282355879)) (node (lf 100949364644900102929465414) (lf 9076473702282449567758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991998988336) (lf 111058459885642) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539325)) (node (node (lf 1378133375302656034) (lf 9298239979323086733370) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 65426915254355) (lf 909809595349286934) (lf 65426915254355) (lf 65426915254355)) (lf 114852675792889672658288700) (lf 1135024762163740707)))) (node (node (node (node (lf 108862792450190) (lf 6346391609265000529936) (lf 108862792450190) (lf 108862792450190)) (node (lf 34638307680295) (lf 9372063014101892137072) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976533143) (lf 1071941381091786778) (lf 122609976533143) (lf 122609976533143)) (lf 9445881521099734106334)) (node (node (lf 936836693155233932) (lf 8043492070646436053020) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8389107741) (lf 11140382753) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 108859436351524) (lf 6241869853) (lf 6241869853)) (lf 3227941)) (node (node (lf 12684861581) (lf 8043699237328807100446) (lf 12684861581) (lf 12684861581)) (node (lf 118211393167559) (lf 141304022384744) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 130855977467986) (lf 62129453998121) (lf 62129453998121)) (lf 3162467)) (node (node (lf 103365905588364) (lf 9150666019036560490540) (lf 103365905588364) (lf 103365905588364)) (node (lf 8781650092016033906830) (lf 8781451897892126474254) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1684415537923154006) (lf 1116976278524944408))) (node (node (node (lf 1155085) (lf 8855211853688846254096) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 9530515470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 801725403047018522) (lf 8120901705) (lf 8120901705)) (lf 3252619)) (node (node (lf 47832447049751) (lf 6863008536317934354460) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 13557309514) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 1126030756914511908) (lf 16980353181) (lf 16980353181)) (lf 3309875)) (node (node (lf 7010483411371519295630) (lf 7600842277067709333544) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 58829174300683) (lf 91268860657676) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727060930637) (lf 16509747316) (lf 68727060930637) (lf 68727060930637)) (lf 3408241)) (node (node (lf 1071953480082833550) (lf 9372062977818008420398) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432081) (lf 7305604289999667413014) (lf 14027432081) (lf 14027432081)) (lf 113643749955258445950812216) (lf 1134999473396146216))) (node (node (node (lf 25839664226315) (lf 6862891440528599253016) (lf 25839664226315) (lf 25839664226315)) (node (lf 12416622761) (lf 141297311350806) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905995) (lf 1125984577426194458) (lf 52232909905995) (lf 52232909905995)) (lf 3244301)) (node (node (lf 10330573028833030774806) (lf 8043744272225569259548) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 466993) (lf 16509747233) (lf 466993) (lf 466993)) (node (lf 14967038159) (lf 909818391173873702) (lf 14967038159) (lf 14967038159)) (lf 3162439)) (node (node (lf 417827) (lf 9372026945722454507560) (lf 417827) (lf 417827)) (node (lf 114912724082829) (lf 909804097522712588) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584176538449985582) (lf 108859436630086) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3424633)) (node (node (lf 11879702673) (lf 9372026953419035902006) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 115458787917846) (lf 1744981) (lf 1744981)) (lf 139654890217690) (lf 1116992771199516707))) (node (node (node (lf 13892837519) (lf 9371765728147973521432) (lf 13892837519) (lf 13892837519)) (node (lf 138001528610995) (lf 909815645750247450) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003676356811) (lf 884772) (lf 138003676356811) (lf 138003676356811)) (lf 3277083)) (node (node (lf 120407194837147) (lf 8043564129339985739806) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105505) (lf 945866983227408458) (lf 2105505) (lf 2105505)) (node (lf 1826977) (lf 115462009143366) (lf 1826977) (lf 1826977)) (lf 3293523)) (node (node (lf 2751782949) (lf 9371756731943835041836) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967755) (lf 9529753614) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663541456) (lf 111058459918410) (lf 140753663541456) (lf 140753663541456)) (lf 3441023)) (node (node (lf 12215287987) (lf 9372026963314640552008) (lf 12215287987) (lf 12215287987)) (node (lf 65426780905495) (lf 9224281846451064619030) (lf 65426780905495) (lf 65426780905495)) (lf 140754468946140) (lf 1135043453861691459))))) (node (node (node (node (node (lf 548875) (lf 6715299469142098378768) (lf 548875) (lf 548875)) (node (lf 33538661834789) (lf 9372081008709192351820) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748119) (lf 1107967979624923158) (lf 119311441748119) (lf 119311441748119)) (lf 2089087)) (node (node (lf 1140973581) (lf 6198817663272125448220) (lf 1140973581) (lf 1140973581)) (node (lf 1126004373065261210) (lf 1107974029354909722) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407855771) (lf 945853783786012708) (lf 138003407855771) (lf 138003407855771)) (lf 3473693)) (node (node (lf 981886983952629915) (lf 8043600158137004769310) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14295867593) (lf 111061479882826) (lf 14295867593) (lf 14295867593)) (node (lf 1777873) (lf 135253218738246) (lf 1777873) (lf 1777873)) (lf 3424599)) (node (node (lf 7046897705) (lf 7896107278036934131756) (lf 7046897705) (lf 7046897705)) (node (lf 131405532717255) (lf 97866064740366) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 9224480033421971603530) (lf 68727597867061) (lf 68727597867061)) (lf 756683906732064784))) (node (node (node (lf 4899282961) (lf 6346436645261274316816) (lf 4899282961) (lf 4899282961)) (node (lf 65424633159703) (lf 9395511308) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 108861986488346) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1056895)) (node (node (lf 14295670937) (lf 6862945485923151052828) (lf 14295670937) (lf 14295670937)) (node (lf 12685058221) (lf 1157560355305472038) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 1107996566926999588) (lf 6241755165) (lf 6241755165)) (lf 3227943)) (node (node (lf 34636696870935) (lf 9150548917749667250206) (lf 34636696870935) (lf 34636696870935)) (node (lf 1646665) (lf 141303753916532) (lf 1646665) (lf 1646665)) (node (lf 1621361843598065704) (lf 15972810856) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3342691)) (node (node (lf 103365905588364) (lf 7600896323561772761134) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448841) (lf 9224281842053018107918) (lf 5436448841) (lf 5436448841)) (lf 140204444672183) (lf 837756396606275614))) (node (node (node (lf 42334217805837) (lf 9371765723749927010320) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639543) (lf 141296774479886) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 891797395863027738) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 10671562903) (lf 7896044218846057807900) (lf 10671562903) (lf 10671562903)) (node (lf 12819325087) (lf 17248698450) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 111061815083046) (lf 6376087583) (lf 6376087583)) (lf 3359035)) (node (node (lf 1318945) (lf 7896026211044618059816) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 111060070252556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749316948012) (lf 9076707909254282559538) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3539313)) (node (node (lf 3288719405) (lf 9372026952319524274228) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 891795194289356822) (lf 50033618231379) (lf 50033618231379)) (lf 1153058410315055288) (lf 927836086473351212))) (node (node (node (lf 43433863536651) (lf 6862900447727854010392) (lf 43433863536651) (lf 43433863536651)) (node (lf 16711622809) (lf 141297311449110) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 945847186716147748) (lf 67626072694811) (lf 67626072694811)) (lf 3457297)) (node (node (lf 32437673631771) (lf 9372026939125384740892) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564833) (lf 17249026170) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 8781596026274342125606) (lf 17114587295) (lf 17114587295)) (lf 3342663)) (node (node (lf 1368103) (lf 6715425585324827770924) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 8781596011980690964492) (lf 14832738445) (lf 14832738445)) (node (lf 139654084813006) (lf 9224444002425929318470) (lf 139654084813006) (lf 139654084813006)) (lf 3187075)) (node (node (lf 11879653521) (lf 8855364999165921312826) (lf 11879653521) (lf 11879653521)) (node (lf 14832804051) (lf 135249997512726) (lf 14832804051) (lf 14832804051)) (lf 2072701) (lf 1135017065582231619)))) (node (node (node (node (lf 2483134469) (lf 6198808649475800924176) (lf 2483134469) (lf 2483134469)) (node (lf 11363716799950966136868) (lf 9372062995410194464846) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609976631495) (lf 747682203089272858) (lf 122609976631495) (lf 122609976631495)) (lf 115457138711704186634616894)) (node (node (lf 3288473613) (lf 6715326497336932417564) (lf 3288473613) (lf 3288473613)) (node (lf 4094124085) (lf 1056804) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675162) (lf 1107983372787269668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408159)) (node (node (lf 10478020867438799962124) (lf 7896044219945569435678) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14228750536) (lf 1157562556744679498) (lf 14228750536) (lf 14228750536)) (node (lf 1712289) (lf 13556875338) (lf 1712289) (lf 1712289)) (lf 3375457)) (node (node (lf 12349415590) (lf 7600977387255553949740) (lf 12349415590) (lf 12349415590)) (node (lf 131405532717199) (lf 9530310670) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675405039931916340) (lf 1126015363751673938) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 927820693310300176))) (node (node (node (lf 1188989886728962052) (lf 6420241635954756255760) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 135802102669491) (lf 945844441829752844) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401685) (lf 10335649818) (lf 5973401685) (lf 5973401685)) (lf 2105599)) (node (node (lf 14228553880) (lf 9297933718055750565916) (lf 14228553880) (lf 14228553880)) (node (lf 16980091037) (lf 11946696754) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 1126015363751493668) (lf 16980353243) (lf 16980353243)) (lf 3457325)) (node (node (lf 52231030431767) (lf 9298140884738121613342) (lf 52231030431767) (lf 52231030431767)) (node (lf 14027399367) (lf 82472767504396) (lf 14027399367) (lf 14027399367)) (node (lf 8255299691) (lf 15972810860) (lf 8255299691) (lf 8255299691)) (lf 3342697)) (node (node (lf 11142328850567662002190) (lf 9371783754641110941742) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7583965201) (lf 1071934784022577166) (lf 7583965201) (lf 7583965201)) (lf 139654621749430) (lf 1116979577060089886))) (node (node (node (lf 112711552868493) (lf 7896125277042280857616) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825541145) (lf 1157562552718147598) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 84669643948058) (lf 14564368537) (lf 14564368537)) (lf 3514795)) (node (node (lf 14429659287) (lf 9297996768450533867548) (lf 14429659287) (lf 14429659287)) (node (lf 12819226783) (lf 2105448) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 130853024677926) (lf 8523604047) (lf 8523604047)) (lf 3375425)) (node (node (lf 270353) (lf 7896107275837910876200) (lf 270353) (lf 270353)) (node (lf 14631403723) (lf 130851279847436) (lf 14631403723) (lf 14631403723)) (node (lf 69826572574799) (lf 909835983628353606) (lf 69826572574799) (lf 69826572574799)) (lf 3211639)) (node (node (lf 3288703017) (lf 9150422830154240180278) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157846519874) (lf 82471157006358) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 69827377979451) (lf 1135001672419401772))) (node (node (node (lf 9961593105863934074890) (lf 6346436649659320827928) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 67623924949019) (lf 1157516374034399258) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510733439179) (lf 1107976775717404708) (lf 121510733439179) (lf 121510733439179)) (lf 3293463)) (node (node (lf 32437673615371) (lf 7895963155152276619294) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548449) (lf 1157560356110778418) (lf 1548449) (lf 1548449)) (node (lf 1056861) (lf 11946229810) (lf 1056861) (lf 1056861)) (lf 3293515)) (node (node (lf 1324087980348203042) (lf 7600869300864496861228) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 43435743043599) (lf 6567716508253387145230) (lf 43435743043599) (lf 43435743043599)) (node (lf 139654017433774) (lf 9076743951245441122378) (lf 139654017433774) (lf 139654017433774)) (lf 3391869)) (node (node (lf 1466419) (lf 9150566947541339553850) (lf 1466419) (lf 1466419)) (node (lf 1810645) (lf 891795196571336726) (lf 1810645) (lf 1810645)) (lf 68727329366109) (lf 1135023662652096579)))) (node (node (node (node (lf 1368215) (lf 7895909104260166680592) (lf 1368215) (lf 1368215)) (node (lf 1499191) (lf 9372081014206750490710) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 909811792090529818) (lf 118211661586583) (lf 118211661586583)) (lf 140204578889951)) (node (node (lf 97316511015053) (lf 7600770212876601507868) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074925) (lf 10805379108) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 108858631045156) (lf 1810525) (lf 1810525)) (lf 3522847)) (node (node (lf 10537361549) (lf 9297996769550045495326) (lf 10537361549) (lf 10537361549)) (node (lf 1468216364308684866) (lf 130852689133672) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 194620672196642) (lf 137452510462026) (lf 194620672196642) (lf 194620672196642)) (lf 3490145)) (node (node (lf 59926672416805) (lf 9150539918246993887276) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781587041621250719886) (lf 135249460641806) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69827109511223) (lf 9076870056433054236754) (lf 69827109511223) (lf 69827109511223)) (lf 1134986279256612880))) (node (node (node (lf 1812062219) (lf 7600833256674315042832) (lf 1812062219) (lf 1812062219)) (node (lf 135801968418967) (lf 1157516373229092878) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973385289) (lf 137449289236506) (lf 5973385289) (lf 5973385289)) (lf 3162371)) (node (node (lf 30238650343447) (lf 8043564128240474112028) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341883) (lf 13288874054) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 135247849947172) (lf 14832803997) (lf 14832803997)) (lf 3162419)) (node (node (lf 86441664369572614550765582) (lf 6641602578033813061672) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 50033081294923) (lf 9395535884) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722712141) (lf 15972860014) (lf 62129722712141) (lf 62129722712141)) (lf 3244399)) (node (node (lf 131404458746023) (lf 9298086850338686091310) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448465) (lf 1071934784425279502) (lf 14027448465) (lf 14027448465)) (lf 2039929) (lf 900812289283219496))) (node (node (node (lf 112161730035853) (lf 5829873772398985314328) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416639145) (lf 17248206870) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 84670180851738) (lf 1794139) (lf 1794139)) (lf 3260681)) (node (node (lf 14429905047) (lf 8043699236229295472668) (lf 14429905047) (lf 14429905047)) (node (lf 516153) (lf 17248927854) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 7453376409769309945894) (lf 14967070927) (lf 14967070927)) (lf 3506497)) (node (node (lf 1319057) (lf 9150512894450206359592) (lf 1319057) (lf 1319057)) (node (lf 12249052440094493458444) (lf 7453376395475658784780) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13503584177088541573198) (lf 945864780378947654) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3342711)) (node (node (lf 7583703057) (lf 9371900852629469298742) (lf 7583703057) (lf 7583703057)) (node (lf 14363033811) (lf 97866601611286) (lf 14363033811) (lf 14363033811)) (lf 13946297033705294348346) (lf 1116991671687872547))) (node (node (node (lf 96217938927759) (lf 6641602569237720039448) (lf 96217938927759) (lf 96217938927759)) (node (lf 138001394393267) (lf 801725399423000602) (lf 138001394393267) (lf 138001394393267)) (node (lf 122610245066955) (lf 13556596772) (lf 122610245066955) (lf 122610245066955)) (lf 3490073)) (node (node (lf 10404368998033204142090) (lf 7527046288075924013086) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105529) (lf 108862456561734) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 135251876560946) (lf 1827033) (lf 1827033)) (lf 3195219)) (node (node (lf 100067236446375) (lf 8855247897879028072492) (lf 100067236446375) (lf 100067236446375)) (node (lf 100948774286038799349235726) (lf 693632410356760590) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111225898279995991730552880) (lf 1107996566927245386) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3359103)) (node (node (lf 1378133375436873762) (lf 9372026955618059157562) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 65426781003847) (lf 8781559988681230073878) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792889672121417788) (lf 1117024657037197347)))) (node (node (node (node (lf 1677860869) (lf 6862900443329807499280) (lf 1677860869) (lf 1677860869)) (node (lf 30239992635415) (lf 9372081028500401651824) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 84670180261914) (lf 135804116066455) (lf 135804116066455)) (lf 9445881521099733975230)) (node (node (lf 7674638256168252850316) (lf 8855148809891132719132) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107381) (lf 11141390374) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 1107994367903711268) (lf 6241820749) (lf 6241820749)) (lf 3260709)) (node (node (lf 14832345229) (lf 7896134291938117009438) (lf 14832345229) (lf 14832345229)) (node (lf 13893181639) (lf 17247928428) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 14093811794) (lf 66527500509225) (lf 66527500509225)) (lf 3195235)) (node (node (lf 12617908397) (lf 9372026947921477763116) (lf 12617908397) (lf 12617908397)) (node (lf 1712209) (lf 9076599803072016171022) (lf 1712209) (lf 1712209)) (lf 1684415537923153974) (lf 1134990677303123992))) (node (node (node (lf 42332338626571) (lf 9150359758868735950864) (lf 42332338626571) (lf 42332338626571)) (node (lf 9076653869361651826838) (lf 17248141326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 801725403315453978) (lf 5973286937) (lf 5973286937)) (lf 3260675)) (node (node (lf 1252030385236410391) (lf 8043600157037493141532) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228243487) (lf 13557047370) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 137447141703716) (lf 1826911) (lf 1826911)) (lf 3326259)) (node (node (lf 8191075032088930599054) (lf 8855220874082240544808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 58829979607051) (lf 7453232280287582666764) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727060930605) (lf 16778215540) (lf 68727060930605) (lf 68727060930605)) (lf 3441009)) (node (node (lf 1071961176731410574) (lf 9372080992216517935150) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948553) (lf 693636812966674454) (lf 16174948553) (lf 16174948553)) (lf 113643749955258445145505848) (lf 1144006672785104936))) (node (node (node (lf 43431850270731) (lf 7526974227183351070744) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416622745) (lf 88520753250326) (lf 12416622745) (lf 12416622745)) (node (lf 52232909905947) (lf 11140382756) (lf 52232909905947) (lf 52232909905947)) (lf 3293453)) (node (node (lf 14563877015) (lf 8855419025868775440412) (lf 14563877015) (lf 14563877015)) (node (lf 96718788214909369626001440) (lf 16510099574) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 909818391442309158) (lf 17114587351) (lf 17114587351)) (lf 3211591)) (node (node (lf 29139809902597) (lf 9372062974519473537064) (lf 29139809902597) (lf 29139809902597)) (node (lf 14832738507) (lf 909804098328018956) (lf 14832738507) (lf 14832738507)) (node (lf 140203907735759) (lf 1107994367903989830) (lf 140203907735759) (lf 140203907735759)) (lf 3449251)) (node (node (lf 16174686383) (lf 9372062982216054931510) (lf 16174686383) (lf 16174686383)) (node (lf 1531274456747122770) (lf 10067181590) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 139654890217658) (lf 1135007169977540662))) (node (node (node (lf 13892968591) (lf 8043618169236979400728) (lf 13892968591) (lf 13892968591)) (node (lf 138001528610971) (lf 945844442769276954) (lf 138001528610971) (lf 138001528610971)) (node (lf 122610245001371) (lf 15972810788) (lf 122610245001371) (lf 122610245001371)) (lf 3293467)) (node (node (lf 120409073885339) (lf 6862999530218191224862) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445588753034933305504) (lf 1157540566511796298) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810649) (lf 13288407110) (lf 1810649) (lf 1810649)) (lf 3342675)) (node (node (lf 57727112241189) (lf 9371765739143089799212) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 945833992576598030) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541424) (lf 1107996566927278154) (lf 140753663541424) (lf 140753663541424)) (lf 3473791)) (node (node (lf 12483723443) (lf 9372081006510169096264) (lf 12483723443) (lf 12483723443)) (node (lf 103367511432038939215151126) (lf 945838392099880982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140754468946108) (lf 1144050653250650179))))))
set_option maxRecDepth 524288 in
private def p23051 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbdc484468d8ef21a32484c0c71c151d3e3b4874e918305640ae8a928c7f18fc004487d8146214a423c51f12b91d7628d89528e83108c2d6473f8c6618c43178a210b32285a39ec2fb05ee0bc417480170d811c7631a862f1106257401489fc8e2b2bbc6e98aa687c30bec3178631140e18d450282f1034e0f82380c12b0c5e18c45038635140a0f864c8853f15a509466d98516841f052c10741d38e3a145a097c64d0e8104ae17d82f1033d013e095803d0c5e013c43e825113a2143417e82fb004a396a095c62f0c6a277412889d1075618cc4ef85190c622784095897f0a7e18940e985790e82193438a86d50e7e192c33a873d0c921a0c58f85871382013c43e8253029a0f8421e80a901ba04bc460412b8c5e18d44ee863313be09444e885190c62278409589d30a7a2c52095c62f009e21f412889d1004a395c423404f87c218bc31989df05f60bc4380812b014e02944e088c1049a013c0d3412b87c218bc31989df0c6204ac4f0470187c218bc31a89dd0c66277c31889e112fe14fc58f812b8b0e1c02027c03d0c5e18d44ee863313be09444e88519087a18c44f086251cb204ac29e8847009e274a380c0a713810f86317863513ba18cc4ef825113a2146431889e113ae161458c42518a1a1424199862f0c6a277431889e104a2274c29e84fb05fa0bec17b82f105d2005400c8321028a1b0453089d9121202e443e4251860e18bc31a89dd0c66277c72e89490a36094431889e10c4a275c2c2843909420f82095c6310c5e278414e84a90c6a27741d781d7029e18cc4ef862505fa17043ad875d0c92192c34186650e26044c04a84f301ca04ac02d8e4312110f862e0875b0c921c041f04e5d8a1a142417d82f71c4104be05a86310c5e278431284fb05fa0ba4254829d09e6044c16f812f01ca05044844e5b8146211a72cc29d095217042fc875b0edf1dc43b74e578a1a0bf417d804f0145395622b83f107b519e632886789ca700447054e518ece1c72727c28104011bee1e780090df61ce431f4e4d8502040a329c7670ca5379e352816e8d5b1ab46f383189c970bec174801b002a06e2724c2fb05d2005c00881b8915f18bc2718510915712742608e2a85370a6c14a8291115d0a6e455829b119d391e16f85bf1c8b38b43694e2b9c560452719c4fb0c5e38ca721c2e909f6050a720c4451c81172631985c89c830ecc71fc31d066538f61eb848c9c770c1c0584e1f8c6a387a2c1c6350b0538e61a483949c6f1b4416f455b8ae6156a71ac34906d1388e71182de9c6715a41cd423b83fe08ea718c6510e3538be2a581be9c5b192c3ae4e2b89e61a0c3b887109c53386c087417382e606e238bc3610729193e327871709e5389e18f83329c4b13dc1ca4e238d9e1dde3bc87768cf719ec335c7690cd532a66578465195138860c8801b0665387e1df858284fb09f411882008d830554705850905fd083e08a820f0d0a1d7c3604e1d854e085209ec1510279386e34482df0c9e1b5a70cc4b90c09385e0a8815510c538565598aaf05fd2a8654f8aa105fd384e0558e0f016138462968c7c9c1f113c7054e0d82aa114c0714e0b82aa038a704c151058e04f237cc6ed0df137ee14e8dfa9c0f1a9c702c7510cc5380e30a85b49c0310541ed46c78ef21b1a6ffc3110039184e31384cf0c2537f631386129bf718a425482df022a1b446fcc7710d0537de316857705be1d043a186d49beb0fac1ec476b8ea21daa382c7790e091bd63bc86f48c871bf42c886430e951cc63b387309be70d840294df18d4a05aa38fc71f0a2d19b639c866c8317059c31a862f05f60ba40c585670ad201fc0dc46e58e1a1b9231dc63b001137be1f88ded87d60f5a6f5c0090c83190c32046478c8e1ab26f3c6470dcd367e1828d9e9ba3049407c80710cf619863b48660928b0c041b789449b831b9438686aa93b718d4319851d0a3e276a6d0c30507ee367e18d83cf12bf1b7c3b486f6928b14b46e246ed8ea21bb20c5c6310c5e062c2ee46378c6e0022351c15b1ba118f632386a2831718f456384570c6218bc2ef8acf15a60bc4174828302ce0bec0dd82f70316056c31a86330c5e2b5c56d8da11b3e15cc4af85b91bce2b846e08944879b0c141e64db7801236dc0b24ddb82b6376a6f4c70d0df9379e18285891bc51c8e39185169bcb0c142c58de38a2e0f34391c7231bc31ce437d46a58a2e1a943b4871e9bbf0a0c2ef4ddd860a0f3c0fb86fd0e1a1af26edc1ad02dd18f6241863c9bb305fc0b64dd782b60884560c517158207da6eacda50d71374e10f8a689ba308840fb4dcf8e46145a6e6c6b71b971d9c34c4dc99b8e2b0428b4dc7841607d26dfc3eb016136d6181852d1b852b0639186bb8e721aea390c7510c7518f656b84571b3e36d4390863d0dda29d456083031b7d36d66da8303158136d66cf8db49b8b36bc1a346ef8e1a1bba6e1cdaf0689257e31a86330c5e257c4ad8551128137060fc85ae9b5f36bc3764dbf80760d1c1b8836d147e005455c4dbd9b621baa6ddc6330c5e10542d64db9801236de34c87670c6d36d60ad85169b671c7c6d8c7690dbd369e6d38ab89b5f18f46d6c7210a2d36ae2d68237084536a620b83da9b4f0db45604da58ed21a926d1c15b15413686567817f1521367e2948ad29b3b056c0b741f382ba07ca1e4c3050791) (q (ReplayFast.packedGroup 6 0x1cd20b7c16f0c83002432086aa8ebb14bc30487510e6e157239fc517001219043924717941e26d42a88a088e2b1c5c528871504462a8a39ec51b0a3a26ca39ac9b9127e147c4d847278aaa18d431789e70aa227a2391c30106361b7e00486df0ed218e2390c723079d1bf637e83ce8e2f1c54110822714b11c06352816c8de325544ab851912991b463b487348d831c9c28b46ad8baa174c06445558aaa154c026469782b637c2344c7010c6a18c4500854f131e14fc50146838b722b6a331c12500e2002439086628ce713643114603855e180a333c3b11c7119461dc84ad0a2115de31685768c93055406581448c4b0a742fb43e189ea13e41b443a9888a13741d9851086b30e9c1ac42fd89e6254c09b424d82960a4c0768110841f10d405c80dc822b053c02184a7022904c6129844109e6199c06e40e38d5a05b2064c131019218c431782fd0a1a142417d82f700260044199819101c627fc4b08029110905ce1b4830e82630054064c6310c5e03244ff82fd0a1a142417d82f701422154098801901c6009444241318c5e18c428682fb05fa02840988854819314342848e270c5e18c41078855142203240b98e490c6218bc5088635137e15b40328a4882e718c43178a110192083c42a863505fa142427d82f705d2038c0a28885126a018c52480230ada05cc4b040c98c6218bc02686330a1213ec17d82e90a96154c4df81c10e7a05d400b801b110a27842d780c8841f0bf428682fb014102560eb83af0129032621480c8826318c4317850d0a120bec17b81930666258401389fe819318c4317873f0192285a068c7190d11032605d8a688113022447288d101e62292044c089123203a44f940a594ea2b9c1378ab2811b194434b408981da039c498404d811a0134518862f0c6a143417d82fd009a028c429808d010e292c31786350a1a0bec17e804d0146214c04488830046257417b80130311022631786350112239c28482f7014a382a046c62f0c6a02244738631143e18cc50e85850b0e1c5a044c62f0c6a0bec17482f105ee022405a86c11106143417e804d0146214c046802307510236317863505f60ba417882f7016a1b04441850d05fa013405186f0811318bc31a804d05f60bc4044819d133d0226318862f0c6a287c254814b011219243418847009a143417e82fb008221f2045c14b022902263178635029618cc50e86730112220c220825301b9022617d82f705e20ba4360804d0c5e18d428682fd05f621f431786330c6a28740688a1508661c443478631143e12a40a5862501120b5c123804f019224cc26684f3011a04da044c75b0c5e18d404489c70c6628740688a150866022c38886d10d1e18c450f829d0952052c31282f105d20b7c4e885bd0b32013c0648933099a0ad427989f703f20a0c072808d0261022e31a862f0115034631786350da218c450f829d029601343198a1d0c4a143417e82fb01960344499804f048e0aec16f80a310a6022e0ea897f12b90226368868f0ce618c43178635143e0a740a5804d0c662874312850d05fa0bec12689d71106083c2758433142a274c06580d11266013c15d82df026e016c04f8853011618d4317850905ee0b6404481371266032c705408b8c5e18d43198a1d041e10cc50a84eb0ce6275c441824d0da21a3c3188a1f053a052c0268625144a032c0688933009e0aec16f808b026d083e31786330c6a28741268631143e161c312875b0b82083c318862f0c6a287c3198a1d0b0e299c31786330c6a2874101810d009a143417e82fb05ee028c429804307c238ec3ae80170321083e31786330c6a28741268631143e161c14e84a905f60bdc1078193030a25724ebc24d0296110406e49498c6618bc11a85ae8ceb1d7c33a46d38da60b7a38ece4505bd192e31a862f0a1a38cc2b6417385f60ba40b943a99cba2572026c62f0c6a25243188a1f075212a425084a511ce284c380804d10a618bc31a8883060e00944fe43a992920ea400a80130c951c5e50980a9138d192e286850905f60bdc0c883330e390ea61d4862f0c6a2524441850909f60bf417481451266192c05c8a150e2e108c1f589490c6218bc31a8a1f0c66287450980ad0b0a045c542812514951c5e31a862f0a1a0bf417d832101421bc64fe802510a5192e31786330c6a28744a4888304a611040a6803d0c62287c53380dd0b0a161c3398a13138e19240548683108e239a1d4c62f0c6618d450e89491106094c220814d007a18c450f86250a1a13ec17e80b50022006406e86730cea192432586830de21c4c42388e7022e390c49983a909e6131c2688a19141a0e541a4833506ae1c021d4c62f0c6a143417d82fd0142214c27d83a50752283438b8700929300f4318862f0c6a287c3198a1d0c4a143417e82fb13a6252406680cf00220294499804f142a02844738149048e0aec21984cd10a612a414e8dfb012638aa4e8c6310c5e18d450f8633143a16142c38a13014e271a361c7790d850296318862f0c6a287c3198a1d014a284c2c289d093a70bec17b82f105d21b024e8c62f0c6618d450e80cd019e013c2d88a150b322c9a33bc7190ced270600981ba932303447054847853a04523aec6350c5e1d7428c88468ebb18d4317875d13f925fe17d82f70325254e346870e8ccf19d43af87128c9b193433349498a12) (ReplayFast.packedGroup 6 0x16ee6d189490b75182e0e0860a8e631cc42a44e2382fe05aa70cc16b1bf7191c3974dc38606370a6f8c2171bcf080c0fe4dd98bbe1774140848c937b26f456b4dd380fe0e524e7c9cf0635373631a862f05f60ba40dd81b9071e159a49fc2f105d224fc42a82828b3b16e42ce4dc7824a01c26dcc6350c5e0e1c2b34db38dca0c5a6d5c9c1037d070617d82e9002a006c0e04bc78d420582593c1ad02d51c5e01b8dea8c17182c31a86330c5e1c5a591c463079d26ee2a789ba963f056c6d649ab9c1602ba4d3c9a70c6a18bc4d589ae809700c4025476980621da24decae70c122b824d5c54f135515362a6851693731a6c6d2816c8e6b19040b646f19b961d2232dc65b0dcd1a0e097877e8c17155431a86330c5e26e42a789bc8bf31cd42aa86f08b771a0c570457983ae0ebc14e84a902961dcc3a285f70bf215d42bc85bb0c160b7a58ac121055202ba151c2a302412c16255849095f7121c1ec4aef8dbe0c5a291c5b90a452b061fb831a94bb24ec0f94a5b94ba296c17f4ab3844205b2553c22702d92a8e24383da9527028402a4a85844607da0ecc2a703b20bfa534c5e50bbe12bc50b4a678b721632530c3bb0b0516862d08a598ea61aa24fdc3fb13f529261fb83189463388c3084a2587e20c6a510c6bb0c7d287e1ec83d70806283250ecdb902c128662f285dd054a181250bc2ab0c09285612d85c69427060c0b64a1187d20f62507c3eb07ae0f641878403065e283623884790a2128262f1860505c2188a398c73103a5025e04b8050940f0dbc502c6e50635280e1408958940315cc292477988ca1de24ffc22313b127f61ee83cc93f7089c06249f984a61b62455c17d115527de1b6831a93e700346f549e9844e36724f3c66b0189278634a82de93bf36f41a349dd88ae0f3a4ecc20b03e5275e2d0851f02d91d0e2d0859d0c4e0af43a1861093a70cb418c49d18dae37e4126458f8b72163a4e7c95f0795272635e81f284ff09e413f49c7877a028213fc27f05fd26fe22a80ae936b0b2c0a2404b810e012a4d9c3f707f62f1a4d8c185115700340b04779868e1be43944771835215c42b54769810e002c31d865d00951d9e6e681648ebf08cc7274751801a05923a4c00f02c11d0e32787808e73045c02b4733850207fa395c6391b620c62394c465079d1c661b7831a8e1b045c05846db829638aa366c14b1c51127e0a588aa82630534098420f829a083a1acc49f06b1189631486248b8318ac2e045bf8c5616fa089c14b022504460a58110821f052c087460f8c4e183a308c6270c211836313860c8b7b18ac2de45f38c5217ca0b0c15902c10c56180831486330c0418c416582b205920b1c15902c515e6316857881bb053406e45f58c5217d22fcc6290bf117de31485f6868b0c0c1a2434386060d0a1a0c30306810d1e18183468aeb18b42ba468b8db61a2a34ac7190d29002636680088d7f1b3435f46718d9a19c232dc6cd0cb519fe386867e8cdf1c34337465f8e1a197a32cc70d0cb11bce3a186f28d671d0c35946af8e861aba383c75f0e0d1c0e3af87028d8b1d7c362470b8ee21c2a364c7710d911c263bc87088cfb1ce433e47258ea21cca32ec7510cb91c6e3b4872a8cab1da432a47138ece1d22388c7670e51145e392851689e71c6c279470f8e2613ca36bc71109e51b5638784f285bf1b5c16f46458daa0b7a004c645001118e631c8008933f18d4317856687970c141e543cf860a0f3a099c149026504d60a4813492c305746e341f582ba07d20b6c15b02d905a60ad816882d7056c0b5431b86020c6a09bc149026d0e76297839c8c931384324466789ae199a339c62f0ce5180e3188602812b053c04a424d893a09324aec6311c31028e0ab80a2813b055c04e409b82ae026a050c1570141027e0ab809e8243054c090414582a205120a0c1510281160631a85808aff18d42bf457d8c6a15f2302c6310c09188e31786228b8f18cc2e345c58c6617122e1c6330b8504fe0a8813e828705440a146218c5e188230fc62f0c3d1876317861c8c0318c430045ff8c6217fa2fec6310bf91b6616f84f31c621b624acc11702111b3e36782de92af0b7c36d86d892ab056c6ec49538a6614ac687439d8a5234d21cbc1ad1989070e1ce84f9072d06f60de82e50385198e01b8662928b14c42948b04928300e44a240e38602038a358c7790d611d066d8869a81c7056c07142398b5e08e43a0493382ba3772356c15d0c6618bc2d782170d591bf6319862f0a1213ec49946ad8a2e1c94560870d0d5a1bf2128c30102b614bc128894106350946297830102b609424a6cda51b3925062aa8de6927f18c431785de90ab18c43178854927736c435c493587fa0c6a499cdab0b5d08f617482f7047a18cc28484fb0e2a10a402789c90b2a273a498c6f1159d24662dc85a08de318d437889190a3e146c4fc49198c6a18cc504851d13f5239e242835091cb18c431784830bb92346180831b0b421b8c3a9c7390ea51db639c876c831712240c548a580ca01a441148858aa22c8a39ac6330e691bc631a86330de1220e4418ae090ab12242ee473d95f6215459447358e6a1cf44a085191275220e56383f7157121f62f480c890ab0fdc58941f782ba07da18bc301062d1a6628b8e510d31214e2c289588e6f1d4439b484782ba2b0239ac6350c66))) (q (ReplayFast.packedGroup 6 0x1fd61fc8d9e8fe3054c0aa80ac8f931b943964761877e15f239ec4e1027d1cd6062831b0ce21b9a393c4430e43137417f47018c2a16b22d8c2370b62176c10046fd860637122cccda51b620c642cc816c8d5b056c10f87348d4b16a450a4699888e171a344c44307a2109233dc41907ad194613285c88c970ac41208e368c6b137c16685ab0c3d18ce0c185271bf605b2318c11d015518be241834e8c17140427f84f50026006c21185f90b7612c425b83d88bf312b425983d88b77015c02981e30141166e27f811f07d30fa40ecc0b1015a097c705404d809a07622aac04d141d150e0268a1e8a830134506427f809a09fa288c04d0ca10ea602683a885ff0134288428b809a0bfa144c28905c20a2a291c18b125d148607488ce8a1b00c46f54509935a26bc2e689a88a0737a43a544fb8e3e1c6c500439991ae247407389e28683121c0824309911223ec07688f485f7044c17bc0950c9a1a1a178c253088216fc2bb812f0ec10ba60ad87008507060c0b5423991d6251c05c88728383087c0f9418b93e2039c47140a5806e371a026c6350c5e02942b48567009a143427d8e4b1ba503260ac85870d32058a052c97f15a603240528ad681930704064818b009a18d4318850d09f60e6450541c183162b4c0268ad703822a545818b0902b217a45878239161a16e430542398c5e18c42ef82690bba115c02686330b5a16bc6dd83f1042e2bfc6ec8ddd15d5070656d8ad715a603240e08acf0bd22b9c181804d128a18c431782fb05ee0bc417485df04d208e414088c10d821afc54889611c2908e631786310bbe0bc41748283047218bc31885dd08ae0c0c02689451b5a29d4376825180760d1a11cc6350c6616ec3fb41c181922b4c0268ad7128a18c431785730a7a2a645818b1902b20c0c2f48b1d0bba115c6d783408193062c5698ad703820dc40648573002a291a064c18b002a032456b81c106e20dac0c586350c6628d452382391495032656b855506d603240c5423d9c5a1c3a0e0cad70aaa0dac0c5823d01930704064423d809a2a541b5818b15a62b5c31a863316062c242b9823984720c2c0c2885312b508e60e085f88317013456b8da7009a143427d839315a62b5c31a863103160294505418b85e20bec0cf804d0a1a13ec1c98ad315ae062c2a08689061224c20c5c2f105f6067c026850d09f60e4c5698ad70c6a02944ca412b9b9e013e35d81f2809b04ac0c58305009e18d4318862f0a1213ec0268db90ace15a455c836b1b9a2b4c11c842111060c6c6d8823d08ae1774573852b0e3e1fd43e4853f0fe108f60268db9157218bc31a856706d6013c2b48dcd0472220c6cf818a809b013456b42398c6618bc28484fb04710136026818b809e2b1a026cad30a52062c0268acf060a18d42b986310ff636b4392854306a608f431786330b5a0fc435682fb05ee0bc4174834f08ae094470a423d8316172c2a58726809b062c5698acf0b96152c3938573009a1734294823d04a318cc31785ad07e225246d183050e41032606486350c6226ec4db423d8c6618bc2d782170b5a0fc42f485cf12662bb20c5c62f0c62062c2ee8ae68317062c42a8ae6831708f40c5845715a6013c318862f0a0613ec24785df158e2b8418285290c6a18cc3188adb159e15cc2dc804d0fee286c38f8dcf1bca1c6c6f089c50a4614841e781f90b36276a11ec04f0c6218bc28184fb05e20ba411e8ddf091d08f60c5845715a614a4027885516262ca4578830502ba373c6f083cf0e7a0fec00c8a6c8317115c5698529009e18cc31785ad07e2062c5898305047a2bc40ae8720847b013c58983050c6618bc2d7821715a614a44a486fd1556056c00a8251149d062e319862f0b5e085c2d683f108ae013c318850909f6177c0c5885504d208f4211893f129229bc528864b002a28da325c125006e03e433d80c4847b08f449f42518d4a376a11ec6330c5e08dc2d7404f95a605d4027864b047a239417882e9050e09444428ae7120615442a584fb0a1a0e6c56d86310bd201fc4d6490391ca192c12882e905e20a1c31782fb019214fc0cf8984910b2394027854b1b761c9a128c8e505d20bc4143804f0a960942325c04f0a9608f447282f105d205d4143864b0692094431a863105f60bc44fa89e50a82067c4c1464b87b20c341a74175890a240c4d140a58ae62b3a027c23d134e115c4cf89a306d6013c47282f105d2221402d828715ae0e1c32581a91b9a26f40528175040126f652b8a75006e37424d3c99f069d268e242834e933f08f41a48903861a0f62442cad7047a0e3c51f487d921e240c05d8866847b239417882e911ce0a1c473899f11ca08f4128c6330c5e0bec17b82f105d22b5c57380a50402085c3938dbb0b5a252455c83f104a22a82393c87d15a508f611e872705d2267c17d8daa90fb2b9c4de887d15b508f64cf8ad6809f239417d82f105d2013c4cf88e7050e08f40528011037e2b5c393c727134d08f6027823c8e2b0d841a6404f8e2a106402747158c6618bc2d6804f8c6a143400c804f002e3734719423d91ca0ba417888e7050e080406b834d061a0f5a027c8e50c6a18bc28484fb05ee0bc417480130022373411f84290ad20f6c242828704021c54052823d009e273444289a29bb318c4317850309f63762305c50d09f6182c1ccc0150731) (q (ReplayFast.packedGroup 6 0x16fc6fb85930a96188a136c77502a60be4287858311be024c0a8851911a609b42f985f70b0a129446d8307073109b60a982f90a1e160c46f851911a6055c40c83af0882094c3148151113a051c29e839904da13cc09480dc84db054c250826c85b718a40a981571032054444e809309fa051c28782f905ce2c8416d861f0112134c1ff858311be075c2b98a3087ff05440a9889d09a618a40ab8819028e0ffc46f81d7075e255c36c87650bde17021ffc15102a62274269862902ae20640a3850f05f216042a586110efa1e043c18e2d12ae17040e585ef116e193c2b183a511b10b6e2c98093164218a40a98157103205440a3850f05f2160c58d88df03ae146429e895711a60e643b28a9104db0c1c46d426b840216ac1ed42298a160bd42e441378d9e1b0c114409389fa05440a982e702aa172c09b861f04d6169c2d280d9012609b412582db01ce237445f80bd14a90b6e0a8815501b2241c49280bb14a909b60a8815501b2141417785cb0c0224444f889eb139602f452f85e914c9024e2e584fd05ce187c2c986210a0a0bbc3008151028e055422d846708c209b416c85210c52024c07482db10fa243c21a870f0e0e0ffa049c62902a2055406c8157028e054c4488813117a231c05b8245057610d41ff8a5f0e0a17b436780930da909b60a881530ba509ae09b850505de172c300815102a609ac13685d381e603b42e988a284db172c27e82e70c3e164c310815702a6173413685eb05b603a440983af074a232c2af88c48bd70b6422082530a0a0bbc2e586010a4218a4230845b02ae051c0a9850f05f2193c3b185830b7a17ac36c852301d2204c0eb88ca8a47055c0a8881f03ae244a136c50505de172c300852105b213f417386210a96187c2c9852304d917360a88153122a03a4466452182a2054c290452382ae054c16d80e9057e204c45883af0ac2232a16dc15702a2207c1d783a51226157c48642d982a2054c0aa885d01d2219a136c2d905ae0b6c230845b02a2051c0a9850f05f2110432787630e8a160c2de85e90aea244c07488ca84d7172c27e82e7026e18842a5861f0b261414177860102ae05440a3850f05f205542c1874704d6244442489f110fe27bc4f68629053a094c22081d7075e148c33c8957024e0372135c15702a2051c135826d0496039c496892f104a1734495474782ae051c0a981551192238c470881910c2237c135826d0b9b18a4129844103ae0ebc4ab85238eca1d1c2de85e90ae9142607384a9125d092e0a8815302aa21b40738860847b18ac1298441047a16fa09bc50505de172c300815702a2054c28782f90112148c2e68849026e092c0eb85508497054c464850505de172c30089f109520a740a8891109a60b0431381470a1e0be412589570f0637f42c985090aa3160c4f64509828e055443f81571092142c17a83af0db211042e389ee8497055443f850b04a6092c4f78a57138506fe28782f90b0504de28282ef0b9618040a881530112148c2e688c913e20a7448884d30582055c42486270a1e0be42a5858113da15440eb850902aa21fc0ab884902a224440a382f905ce06ec0df805b026e272c0b886458046252a2e7c64d0c8904de05b824513c204da291c15102a617542e785228b9b05440a985cd0a43148448b4903846a07f411a86150b5e098411a86150b5e240c7014a9984ea07fa54ac4d508452a4621c85850b7929d607e8a6f89620482536c431099213ca52bc2610b91294601b8008949f056c004477980761de2525c34f07620d42523c4ad06d11c9e1d885f907b61c9c1ec4a3f8a52074a510c3e5080e0f522adcdad0e6e156a500c3051bc5212e22b850509fa28041e2884b091a122c51f815302a239345578153002229540a8810304d2004c00a8a9f14422ada51fc84b141928de0cc87489097212c565494f8a5e1a5a425c50b140228dc00a801105f20bd400981910a1e0ccc42548818c2a159a425c50b078a13f42118a55156e0fe4196815702aa212c4408023129d28de0ab81531be628d24e0c15702a20be417389c10105108606c8019084128d65148031147528861fc821f1265286e6e083169403280450d8ac4943f055c0a980509437121453980331452283e0ab81531be5283655e80391475282e55e803b14e528064f289f5945200d455e49e582a6055c4f1c05113b70bbc17c819e8e6317a439849cd822204cc3468680938b037433a86d28ccb38b433249bd944207da4ddc0611445069623383ce8343068417681a4936f0dbc391442b83ae0ebc2bb4427885613dc21349af80c20afc09b49ad84ae076c0b881909353094c2de49a789ce05124cfc9a70402382416381430826267a4d3c2cb10a6050c4cfc4db07b52656258848e930b0b3426f85ab0c45260e1c7834c8b87111c2e1497f8ca600b23e9c3f907951eae1ee80ac8f47045c081478f876a15f23c5c01717ad1e163c587ab0f461e123c5c7d30f1601a43c747d380c21e8c3e9495b8ace077e2b781df0b051e8e03280630f4525262218428928b0efc2c0493f8dba1c4450046af8d5e1b2a498c15902ba31ca48ec5af0b6a240e22385c891eb138c31048e58b721f2429348d788c61be2460c41107b5221626b84dd07b5220e24183da8df30d1c37c83ce90ab0d7c19882fe90a70b2c06a87fb89c205123fbc1591519) (ReplayFast.packedGroup 6 0x1a9216cc4bd0c050b562cc852685830edc04f42bb892a13d4249429d87fa0c6214dc23703f90a5621e85190b7d0a4e22685c884db07342bb424f8bb61364310424b84a616fa122c5d5056e183a114cdd502d906fe07388ba8377082c32183ca83170e3c1a84107888227e200fc15102a6041c00f8a7282e300944c041698d160442044c0890d1d051e3688558825b14ac39840eb84a6110472340938e8a034412640899bf2044200fc0eb02a604b400f80f302ae0544076880d037e227c1d781d70c5a055442b809305de141430288a309360a540b480890bc20adc590853d112a051c21d843f11320c1c449414782a205540a988570a16051c36a86d90eee0914129860f111e22842c98a1482d3054c096801f01e60544076850505de18144518295093603ac0ab880d037e227c1d7862d0126051c17c81690dae1dbc22d85f682d3054c0a8815510ae10d4220889b08c22282075c12d02a6054427e82ef0a0a0b9c2628089049e054c096801f01da03cc0a882ef0a0a03ac14a8605114503ae00f812d01e603b40a88153098a022426188970aca222c159854b02aa215c260889b08c222841298157101a06fc44f83af03ae142c0a3850f1bee146471f8892803f055c0a8850f05f205a440f818b037e04b416c82290b9a11040a3815102a605a4448849d02e206ec04484c50c9e1d143b9878101d6055c40f87a701261fdc17785051226007c6f5826d0496152c2f286110c1a180416a85b90bea1482136c54d0855092e0a8815702d2207c09682d902a6224411485cd088205c424e81470376022426289130c9e024c177850504961794300424b82a2054c04485210bc215e42b98b24837704b416c82290b9a11040b8815102a605a444880eb093a055c40f87a701261fdc0a382ef0a1e141417c824b0c9e1dcc0dd85811226007c30285210c4a14d439f41bb8a1e0be42c1815102d206ec486854b02e204b416c82290b9a11040a98891093a051c12586d50dea193c3a280eb02ae207c3d387f70a16143c48985230aea0094485801f06660c441ba852d0e7d06ee2a58171025a0b6411485cd088205440a98169112212740a3824b0c9e1d140ab881f0a160bd428782f90376244c2918577004a146c4858e2111d9092e096815102a605a404982ef0a0a0be4261890d0376244c12586011642116c290424b85de1414125424f8c42092e30285e28377143c17c855f0b0105c60a881690a1e0be4316817083170ebc0b8c583122505a617785050c0a05a40a9812d01d206fc4658171012617845908b250ae62c6a0b4c15702a604b40748813037e232c1d7815102e202243138169098e0b64049850b05ea051c17785050a9618443c085e50c02148424d864f088217242e6417182a604b4074850f05f205c42c188ca82e305a40a9812d01d20b64049850b05ea05440aa8171031606ec2e684a508c222f406c80b714d618542e341bb8a96055c0a980e9102622c403083af03ae18b43d080f1098e0b643fb8147088206ec32786d50d6a1d1434681b10aee26bc28d80b702da007c320418b825a03a40a982ef0a0a062a0b8c169025a03a40a982ef0a0a05c40c5c24b0b9a062c09682d90882094c0ab815301d2204c1d781d70c5a05a4263814705de141417c86d90c0a067c14d424b85ce054c07482d905ea054417782f902aa129423088bd01b202dc52f8a630ae6296a0b8c15702a603a440983af0c5a131c16c81470a9615944628063037605c42e684a508c222f446380b7086a0bf20b8c44102e106ee0a982ef0a0a062e24d8605119d05c60ab815310260ebc0eb862d0a16051c287864f0daa1d1437a857706f214641888333118505a60ab8153025a03a440987a101e20b6404987f702a20b0415f82bb011222c445e8023003e37ac45386ab094205c40b481bb1552185429f412d8496143c17c855102aa092c43f824f13de09b40a988c902ae21240a88911028e0bbc282818b03ae1104129829d052604b409489c485af19dc06e4293853a12a41d781d70882094c36c8127026109b6125850f05f218b42a8424f8496055443f81571092093c322418b8c0a062a127c50b0ca1092e049815702a2051c0a9824b04da039c149882505ae13ac27884350882249449683ff08c202242b1824f0732255a127c50b02a2093c32888f08ac7142c17a87830c1e14262c985c688c3142c17a85a50b8d0ffe0a8815305620adc48384a501110b5e0a8826d01ce055c412824b05ae008c47842d782a209b40738157104a092c049814702a60bbc28283ff08c20b5c1228253120e24b40df892b075e129404485630b2616a449284cb0c1e1e0432786050a11158e28582f50b8d129628582f50b4e171a230c26d01ce0544049815308c20acc15882b711fa241c0448171094206ec252853f89fa0b9c2f1861e894b185457141bb85f20b9c0dd44a185de1414302446184da039c0ab8151104a11841ccc1d70731118613680e702a2051c1ff8293037e24ac4ab877505de1414302826d01ce024c0a8815305de0be4284892f0c4a116e29f819f06110ffe0a8862d073306fc49542db87f20f3a136c15305de1414136860511c509b60a88153113a0ad41258295045223842f3825308820b6c2f0862902a6055c40c84fd028e143c17c82e70b06237c0eb83af12ae0b7c3b2867704da)))) (q (q (ReplayFast.packedGroup 6 0x227e1fb889e932311244c840f9806e03e2567cacf184230642318c16959f32a4234846719411ece4d983f9193d1e9609287a50f5a165c3d94a638c1a298a563c4ad0692124255cc2370b692aae33d8419046e0a6c05380d8955308440fe4a91846a16d2364cb81179e049460f42cb82060a3e165820084930a3c12442718d9209c2124c2490d9d29b60f986b91b620a72535c053076e01d42dd4a658e02096c7014a6388861b6252fc32d15dd296e255844309aa0bfa527c285058e0412512c467034928760d68cf2942b01f408549f9822e204a4f9c031166d244e01c89128e530564394492d860624b247ec03911f9243e181890e93e30c046f54521860a1482488cd0f0a5a244229fc4530a7d27b612f8214925f115c08545f3818617cc0f9416f822e02aa0aec15d02dd07de01b8b8881eb05fc3bf40f1806e2e12077c3f9043e24bc07780f501e207da497c21f07f2057431f852113da24ba2f9c2030be527be1fc89ef067a0cfc3fa49ef82ba1c8c19c852093db19b407980c481df0fe407783ce93d71b1c139468989be1a220f4c1e90b011d96295876493cf14ac68049e19a1214cc67d49dd9a1214bc68149cb87f2118c1b68d9e938f1aac593425188ca09424e2c1e70141187626f861c938714cc5f449bd9bd22c8a4dccd230a5e34724dbcca10a6632ba4d7c03b006e2e8a07cc12501f1269e4d38d3e9353345c2978d10934f14cc689498192a634d24afc95f0a6614c46cd495f9b0214bc6bd492f82ba24ba42bc03910ad243648685330a5e2fda486cbfd0a6230323bfc9b902c1151e2a381608e3b1c742de42cd89be18820e4c037024a257c31f41a5806e0494486863e82530b342d6412787f627ec4f48227034a168c0938125025205b430881c90efe1acc0d7495f8cda03124abc039170925361648622927f098434c416f843e05ba320c15902fe190249ac1ad00e124ce37581a9129924be10f89bc925b14c4360492b807633aa471c52d11c5245e20a8e028c831904593491580763042489c53106e21bf2488c5311a5d243e2988516904b12241a74819903211f423a8824921b19f407c481986a220641a7490b9c360452483c21f1bb523d62948cce859b16cc16688f48e5306643b446038c061bfc394425b84b61722480c2c7028123fe0bf8a1c91fb0dbc4ef871891e30fe4180873f0a2e1b946f4888d06760f3a476c88103be15ec70f48b989ee05120fbc8b903ed1ca61fc872891c714a468846298c5218ac2c6466386020dbc33148e1827e382416985e48ef30dbc3bc46df86021b7c433465f8cbe1a82466c1251199237e1b58a2491bb0d7c50c48db80622dda45dc8bb0b690b060f382c091b307942c148d3999a066459e48cf83823754453473587fa088c39a48cd87fa0312465c5730306386429248c98a521cfa463c48906a1231610f88c382fa22fe4dc8162917b30dc2958c2e8e2f0c0438b48a782fe229a45dc6070ab922e64f386b8916f0c0452848b193ba0d3a453c21f02d9228e101816291431b9c37f85cc913f0884071489d881a1c0244cc3f91132219a44dc89b0a5214bc65c489b996a14ac65e4747927e0c5a2a3c7470a8d03be37b89330cd603bc062473184160614196800d0e6122664af83ce912714b43bc48919a02223e2948d0283bf18540ef8880911b0fe418d488b8b0615aa43fc327061d17861fc85e090fb1c541b0836b0bc20d3a436c4650c061bfc1e4486787f20c622e9c69b0d4236c42e9486189ea13fc211485d89ae2c1242bc03b16f1215608b80ac909305b401480c2904b0d7417f837b0699207e0f281eb00a920661c2835c902701444e380568f4f0a9c0cf42a9842a0aa405647a1822e12423bec25f0892382a3bac29f0401154615482a70aa20bb415482a7014201423b9c23502ed1dbe5c5852d17211d962f485d68a9305942a487478e4a1a72398c1630e571d0418b4721823e015a382c6e706311bee28384288aa3015c1de805086bb0d742a841bf8df606fc44680ed120106fe07981be8df722e44e180e911fd1b661a88a4b0e411b0e30a85dc827f136c09f46b782aa054c05546b583ba0282352c40505fd013e0b1804f0d3d1a2616886208cf312bc2fe4677910a0e52328c01716d9192e30a85ae8c8b08cc0fe4643846a07f2317cb930a522e42312c6170735183625584b3069d182e0bf85f68c0700ec004460180322db22fbc22702da296448c45f5880e0f961f283d68be7036c05745ed89060f622f5c37d06ba0d322f0c4571b3d174e6f485cd863617061b589dd06a116ae0c285268b53120c317872706a1169e22683d68b33372c35b89608af319ac06141c1841607022bac41507ad158e01d872a8abf157c299852b1749157e5d3852d1769156e23185331401156610b85b70b6515461b182fe8a9b382c706853f88920c9229ecb990a562e4229ac45706a60d3a083c14d020d04ae0ae812a8a4714a42ad40eb829a03aa290c15d0df513ee01c89b6895305646e444a58a5213ea11ec14d0479126e1d18a6c892b05745284493851e192a230c32f10a9116e0ac89f2826318ac098443f8602293a025c00b009510d600b860a84cb0c0449a424b84ca0a4a0c7c441049506360c782f303190ffe22089a887331354344424f8592093a1bcc44d14ad0b4e16989a686eb114432842fd888e) (q (ReplayFast.packedGroup 6 0x1a60be8183152d0186008892d02aa0544161806107e2006406c8237158a2b7c1fb8ab680c3055428584fd02a2018410b842101b2107c55b801700d2055428584fd02a2018410b842101b2107c17c82e70372283c06b880706360c641b58373065a067458b4807860201a4507884b1452272437340d79096288c520800b106e1c12030c2c3002e035c11b801900c228ea0cec50f05f2222a030c50b0a1e0ccc17c82e703720bd40c8819d02aa201c030887b004624e2403c15702aa201c014882a80c305440aa8061004a21920cec15702a221144d280611209035e034815702a637cc17c82ef033a035a405c4570cef0c144df4343902e20e4023884e81af055428584fd02a2108417c82e7002e06e4034815702a2054c06b8a3b14520d0c04388a5102e20e442880470692213a1a1c15702a622d4421804112c901a616184fd02a2054c2828069091a39342454069957a00644ed80171096115c17a815702a20bbc28782f905ce055455b8aa1002219dc0dc8a3b06de01a41a189130dd60fc46d88da501b20c5c10b816d004e00a4405406982ae054c1a9806900b228a24f8cdb10bdd27260058008905f20bc1e449bf905e0f3a382c3010e0925062c789c8926305440a98104925b054c0aa83eb0159244e1b787191b7a0d0a487c3eb0cf521b60378e0702d51eae006817d0b7b14340b142c385ea0bbc16143cd8f560f3216bc2530b7a0b5c3b14837865a2912417c0090dfd1c16004870490230d5421d406982ae054441b886d1022011c40e8069105d20460ab815102a62044034880c90db05440a9804500c6010c4444837902a010c436481582ae054c41b804710291fce3f984fd02a2054c28288ff89160412478c3f907fa2c42464c3470dda18ea45bc91911671d4c2f8489781721572436c15102a622cc03088968fef0c5c00486e68fe713f4177850505ce0a1c248801e8fc313f4282848d0502122a3eec30506062bf23edc30106062bca286c58f0d41000e001850c8faf000c56947c98006297a301c0030c05156e001855a8f5b000c49641c9800607223d4c00312251e9600188c88f3b000c4874799800623fa3c2c00311e11dd60018a508ed3000c6db46638006198a38bc0030e2d1cfe00188b68dbf000c36f4737800627c2391c00310d9158e0018562825b000c096471f80061cfa27dc00309f51bf60018a008dc3000c51f45238006148a369c0030df9129600184a48d83000c6e14639800618e231bc0030c6d18ee001863a8c7f000c31f46b780061b022f8c0031b9d074e00181d28a2f000c28b45ef80061c7a2c7c0031bd5002600180088abb000c39145158006250221dc0031b6910d60018de487df0dcc18d41a580060692161c2150d6d09860c28183151108ce0018768845b000c51241e187da0fbc17f415b85920a1a0acc5010665000e0f0893102b2056c62f8233000608b40fe400383c208cc00185c7089a26fa119c00304c21712001c1591262056c62f8643045e05640ad8c5f002e2f0c001801b18ea0fe4498823518f62b6c2e4832d0b4a11443f041e182b2056c62f815903c208cc640428f802e2f0a119c15912620a3c3218232851f24c40ac8c81051e08d464185b902b231ea147c1591902000c1e2801717860a3c2d985af09be004c00d877d05a631d4211844518f60cb43cc87a9016e1f6a147c1590467320c2dc8c7a83c305640ad81e10fae317c147801704650af619685270f920c62119c2bd0f3a056c0ac8c5f04661df42d942bd82b22f0c3ee815b18be02dc3d6801304660b4c2d7428f926205640ad8c5f046a08ca0f0c20312620784321823382b2320c00183c5002e006c21389b30fe507860ac815b18bd000e0ac815b0006317a0e2c2c7051d06ce11a87750c85061e2ff860508e212d41ec400395c22b9c00181870b8e1a642d341879262190c1bc870b07ad000e0ac8c7b15c22b9c49887f70a2a061c11a86430b5e16cc100860707e210642028415053e0b2463a828b00262df4169832d06321b7437086530e6e000c0bb81a9036631fc1b9855c800705640098b7d0fee000c0bc81db03c2079c0168785010e2cdc21a8055076222ba0c3cae102b2320c161818702b2005c5e18ae712621fdc0ac801316fa084c14582310f4a08020c3c15915c231f41618203190631ec5478a8b0466071400b801b178631d41968aed07fa0c640c386dd0dc61c4c3a98c810b72299c2c7859d12321e742f885ef08760af4369870307bd2bae0c98176858705641618645803631d2161c159126219145e181fd042e320c63d83fd05862bac46842c382b224c43228c8318f6004c1b58159178624c40fe81ff05862df41b78c7711ce304409e812515d61eb23d2c93102b20b2413d82c70f4a3042339c6230ce6137c1ed4aed87fa056419683190dba1c442938aeb8b723202573c931045a2aa2119c931046608b4571c25f03f92646224844f07ad08ce4988ae30466383c571899107ad2b8e49881fd002e1df405383d695c3056463c4adb8b5e295e548870b888e295a25ec4bd055e181224cc443096a0bfa13bc27703fd0cde19b84990dae1c2c23646838a9e15dc341861083bb07742b643c7878e11aa56bc1f907b202a4084499184b22642390ca1f05fe0d743904ad3860a37aa4ebc74f1b4a36c41fb822113ae2922117c22f1551) (ReplayFast.packedGroup 6 0x13cc01e868b014609340b8883281b7036c316899d089a02ca184c62b0b6e0fc421684f70a0e0c2401e86db093e133426488fb0a16264c03c80a0861305340518505075e142c24e84c10a1e18ac36b8df9026202d405c811101ca0504184450f931a009441f450b9312009441d43af8a16262c1d788348a1700941d5883c8a0b261c012883889fb121c7278ad70e6504065558419009604041ed41478ae6051c2f744a187ae21741ed449988c61b4a230c953130214b468b44258002058a210cc751906368463c43cd80720dbc41343cb87660efc44041e18bd611d40c4401f803e07821d4c01f09310d7600f8a628687007c36c4315803e296a17fc01f10310be600f85a885eb007c1ae42ef803e1c9a173c01f08c1013600f804c8517007c2aa427f803e150a130c01f0a8108fe00f827e8473007c28841b9803e0ea20d1c01f115d062600f82fe82af007c1454155807200220a9c01f06a2292c1ed838b0d49054600f8069069a0d441838a5b064901a61ad834c809708dc10040478a621b4a00fc15302ae278c00f40418cbe012a00fc5050082143c1b4801f08422b14023815480c30c040c4404182a228ec020892d145e06e4516804784c20fe4034885b101608fa020c1b902a2007c030850b09fa0bbc17c8239084208fc211845703460102022c0090dce0c52020c04100d2216c130880d008e018c44b80448473018428584fd0a1e276c1ca880d05ce018c428804784c2203402380b902ae054c1a141b9862205560208457047d011e0ab81551012011c4004151803e05440a98105037201a442d826108ae010411c892d0fc22b141fc8521155d0116404804510590b9e0a98837102a011402188ac8473201c00f41b984c2007c11f84570082260c4e0836b084206e41fc8ac483730104034885b0ab901060208069909608fa020c85b047201042ce80090472010437f815302aa24b41e68af48083098402080b90036055c17a815102a60be44ed819100a201a440d8887079623a2020c0150036276c17c82e7037205540ab82f502a60be40c8805100d22164401886f10e2385c02089ba879701045144239956e08e40a981571be6005451a885b0cee213400f42398796007c0a88153047227944fa8e4d0682005442d8af50a422ba211cc92d0fba28340a98155047202b21e9c41515450f2e49687f2847f24c400f423987ba2b1442d882e803f20a400f8a7283130024450401f803e2b7c00f850b00c213f40c48429047208fc441826102a6055c6f983d310b60bd40a882ef05f20b9c1e588f110ca1574355836b010606a400989e915410f2e0c48ab6847f054c0ab82391be60f4c00f850b00c213f40c48429047e109425083cb0b3b0c144968af48797007c285806109fa0624214823902a6055c6f983d3047e1094250826110b61dd437f892d15ea0fec1e583dd0fe11286130812510b60ff4382815102ae208c0aa802510d51096130823f024a054c0ab82391be6007c285806109fa0624214815115f228cc49688f1010e208a11fc26102a6055c11c8df307a6007c285806109fa0624214885b1482293418083fd0012220c4508a428473279449683d304720f740c487db003e216c130823f15f22bd453d8af307f61c8a1e9c87b14e508fe00f826111e206243ed885b0c7e37841e58ac48473098400f850b00c213f40c4842910be0f4c3ed885b047208fc5438b0b0c062c4211fc01f0a16018427e81890852217c1e98261047223c425085dd0c0e141428783690fb608fc53e8b01160e21ec43287550b3908fe00f826111e2216c11f8a7f150214b43c2423f90b621fc2b1423983122bd453d8af3145a2bdc43d84651021062627e80610a16007c496842505ea0be4173801b047e0624444806904c205440aa823891130be417a818904c201a444480bd0176385a444c26102a2055443a80b711dd0b0e4718910803f24b45398ac502ae054c00f8df3058621ee0198a28905727f418742c38586007c43d8305105521ee030850b09fa0bd411a85c90b66006c211482b82a6055c6f9885b159628a454f8a8d10561e6200fc82909fa14142468a0b003e0bbc28286050d85007e55e830508ca007c1b5885b15aa14c4464401f93820c14130801f04d2216c23281a5147520a617782e7125a20a243cc9f11119219642d858f0fae0c0457a485f89fa1414496848c90b7054c0ab89e3001628a2428c92d0845213e1ee87d2909b108456248218a52145a402c52b0a2d011e02388049003055c0a981551012216c0228800903b0fe42ae480d901a2072404c15302aa217c0ab815510f20104404480d82ae05440a9880d112a0104410480d82ae05440a98047008a2032422c63d1145210e1fc867690530a1c414481d82ae05440a988f71112010c40e483782ae054c426898f00822352416c15302aa216c0218878905706645684829803e13f40a881530a0a040c24748278a66235a40bc63d0d6d203e0078768900f05440a9810288431214498429987e213ea130c06114a90946296895e833b36746e0831881d30c0406b816a81b30dc4298825080c301844ed8a1f14510186008806081af369431c40619476276c03080b505ea055c0a8815305de0be41738017037206245508a8d02fa021c416880f103620a4413849d053203a426381ab139901a603482611549))) (q (ReplayFast.packedGroup 6 0x16fa083c2af055a0aac45482a512d2172c2ec897501da0f1a048c2af05560242068c2ad0556023403c897d055e041c15682ab09fe13044ba80a38bb217f2046c2ad055601e44be802312d6023c4bb83ab01160b841d4844d01a2113c4b989790bb221dc28c86210c3e152c2c982f1047a073426489630aca25ba03cc08b011a062415682ab004625ac0478977075602ac15788a9051a0bb405189790a3201e2083c09112e5028e216844708aa25cc43b84cb0db600f401280a2811b02ac15682ab004625ac15788a9054a25a414682ed097212d4257896d12e225d421b808c80f30ab4155802312d610f404580ab055e22a41528969051a0bb403c8189097212bc4b6808d12e901e615682ab054a25a415b802312d610f40478977075602ac15788a902960a3417682e109fe03744b9844910ee041c26784d312de23cc03c89670b2e03ac0c781d7039a1d6c41889631bf201ec0408110820f041c36d81d7007a028a06ec4cb0b2a193c3c0860f0b9617f2049c54b055a0aac011896b011e25dc1d5808b01560abc45482a512d20a341768189097212d44b68971086e02344be856512c6024c13640d1855a0aac011896b011e25dc1d5808b055e22a4152828d05da0b841d48973089e036c43b40bb92e210dc1d5814b0986274204fc68b049901e64298079004a20c2046c3a7029603b42ea8171098a16944b784f300b61a2c0468135022623cc02180791061024622480b2811f0bb42c1408b85560ab41528969055e22a411c84f7097e13d4011896b02960a34176808b1062023c47982b501221e0c04f80ab09e60e8c1d5896f12ee068c26b897d12ea16042ea830881570aac15682ed0c5a160c4bb409f89ee12fc15682a5055625a4175843d086225e44b985c709aa137c2c9897512fa17543074091851a0bb4345808d022604d401e805b013d023e11c814b09ce1394270897d12de25cc31381690935022e15582ad054a25a415788a90472008c4b5828d02220eb44b488a9047213dc25f84f502961a04345808b0eee1c2404788f300c625bc0d184dd12fa25cc313843109e5008e15782ad055622a41528969051a04bc05588310046062411c811112d222a40c48239097e1a043bb868d0e12022c04788f3056a018c099896f0372068c26b897312fa25d42ea860f07f611aa047c4bf09b6139c272897512fa25bc15b810e81171a04384868d0eee1a2c4b488a9047212fc0a581bf12e604d447984db09ce13944ba897d12de189c15b85d50c1e0e9423583f509e5008e15582ad015620c415788a9054a25a414682e109ee10b4228844508a625e44b9887704a6008c04081110d0a19d406e820f016a0514479408181ca050a011c2ab055a114c43b845112f2094c315844512e60abc454842d09ee052c152896905d60a3417682e100b6008c021808f012225b40408111049a0394073897511e6050405a81310992132c4b7897d0bb22b1a040c68501a237e433a82df0dae083c15984c911e6258c040896e8047114c43b8023126e11444bc8253088a25cc216808b0d021a1434386b10cea193406e8095017625dc4b389ad032225144b181670a960acc0e581b08473039c07688f309b625d2055c239015506fe25f896909c2135447981bf026b0ad409a40ab85560abc055423985d60bb47068011014104be15782ab096a02c205cc2ad0556022405c896f055e22a41768497094612744b8897509ae0624227844b10ee25ac012883100ea0282044c2ad054a0aac4b482b5055e22a407382e109f2141c04484a7093a25b44ba8239077a0eec1d8896b106225dc4b7851900c604d4349812f0856152c2a7897d0bb21882044c2ad054a0aac4b482af1152039c1468089073e14044b482b501ce18ac0a58135080237e436b843d086625ac4b981b9078225bc0318830880310044b440b9855a0a941558969056a0abc45480e705da02e42ee86810d1a16a2087c5d50c220dc423640b985560ab405c8973055e22a4251810f088625c22eec2ab055a0a944b482af11521006073828d022102e615682a5055625a415a82af1152039c315814b051a0bb421985a90d1e1a346fc80b902261b5401e83a50147028c41840b985da0aac15682af11520a944b480e7056a16a4348870708660b84251849d12e225d408784f7089e112c43b896b01720c4c20085930b2a25f42ec861e821f0ab415582af115212744ba8497021e06222d4c13500b6018c0508830821f0ab415282ab12d20ad415788a901ce0a3417684d509b225cc4be85950b52184c3bd87811bf21a5409a805b00c620c404f803d021d16a615682ab05da152c2a7858112ed050e07380ed11e625d426d81428b4b0e9c36b8df9022600f4021809f1061099e13384551c15167616381448aab12cc1dc8188817b15542ce8875017a21ca2cec0b70172251a2aac8ef10c602ec47544ab862a12ac1e883bb069a122a2a1c5a50d31150663a8d0103322d12290ccff1a0215cc6814511876238d2287c3e30311142e18089f11491030e11383fd0185141601988da899b2fe45e4820b17d5127e1c08188875f0c0c38f40e982fa003407443a188ea0d3a19bccf1041634c2184c54b0c2105c626183a1066d036e21685070612036c4cd850b0c5a0284051803d0db6133426488fb00f2264a06dc42d0a0e053426080db093e) (q (ReplayFast.packedGroup 6 0xb4c13380bc83bb0e4424f41d79592060c00d8a9c83ab14cc1b7849880f70edc03d41cb860a05340a483f90c7219ac06041bf94262b220d8c3f711a20c6c4e7858914b9068e0928919018a19c43ab418f8aa208520b8c22314d905a62d883790535054e2838e24829714bc28b414389ae0ec40c44135984e0cb46164131860a18e2097c66d0d7617ca08ac52b0be21db43b2411384ca24ec542411187b20f5c23784050311043e27288e680f701ec35a41098a6611a4360410783ce026a080c6151102256c2bd8a6081db0cb439589b081d7006419940e7815e095406ec2a9015d036e082859d021103562b580590acd034617682f30429032e1b68db30f3902ee24488250c2a237205cc09900a502ce1f5857481570fac57d40a3962a02b204fc77d0159024e08b8a6a81230d841a7408f89ae199c18783b3072a02361eb846f0371022e1a785f902a50226080899f1555020615780b080f318542b4407780aa048202cc2d10c3d01161808044808707ac0ee4023855a0aac0118043106201644b883bd078625dc31683b7051a0bac1528969055e22a404484a309f20e7c280814b00ee13cc387868b0e06044412683df01ca25d41e2834d091901de15682ab0046010c41883b712de0f044b583c312ee0abc454805912e2128c27c839f02960a944b482eb051a0b8426784c9098613444be897312ea23cc2ec85430c6a188430f897912ce152c2c982470a320ac414a8df70eb607346fc8963022201dc040404380b2008c15582ad055e22a4152896905d60a34170808b09da01e44b583b907660efc4b6896f12ee010c08a84cf0992130c0eb868712fa25cc4ba864d0bb2150c04a863512f2016c4b3824701020ac4366407985c20a3417582af05560ab415289690046016404588a9011225c4251839f011e020408886850d0e38b438186f300f225dc048896f076202344b6804306b20f7c1ab853708ba00e43694091804613e415582ad05d60b8426784c9098613444be897312ea23cc2ec854310a6187c4bc89670b26091c14a4079851a0abc15682ab00b20a9401182e112d20bac04583b512de133c261807912f9023e170828d05d60abc15582ad054a25a40118059011613b427c839f0a0222a40a5805b011a25bc26784c9098625f44b989750bb2150c31a862112f2259c2a582470562023c4bb83bb0ac225b44c18963008612440e580e50d99023e0eb85191bed02361d883b512da25dc02182f70229022e454808912e2128c27c839f0a02052c059808d12ee18b436d86d509e6010c37a868b12da044412683b901ca039c040897512d623cc02d8141019638f44b9833501160c4c1bb408d877e0eec187408992e2141c2758437087210bc4b5897912e60ee41d983c1077e150c4b6896f106225dc4be82b70a9e045434087770a1237f202cc023055e0ab415588a902960a944b4828d00b225dc1df83c3077625ac418896d011213c421e843112f225cc17e824b12ce24dc15881d50486242a044c2af055a0aac454802300b225dc1dd896d094e0ed44b783c310620efc4b584f9073e052c14681150d160224279849b099e130c4b9897d12ea17642554089855a0aac011805912ee0f0c41883bf12d618ac4bc824b004e24da02cc023055e0ab415588a902960a944b4862d00b225d424e808907720ec44b5896f011a25cc04f849a811b0ab4155805912ea0a944b482af1152093415682ab00b225d40118089076225bc26183b912d60abc454849d0c5a141c1cf814b054a25a417586811bf21ddc36b843d12f2171c2a18593048a25f2044c2ad054a0aac4b482af115201644ba80ed093a008c14682e112da022426084c3098e25cc4b788f3076e0ecc418896b00860bec02d8649004a21da044c2ad05560a944b482af115201644ba862d0046141c1cf82eb011a25e404488f3093a052c1268df90dae1104484887680b318b41ee8023055e0ab415588a9054a25a42f38457011a25e404885cb0bb225f415b809312da129c047897307a2028c267896f076e0ecc418805912d6010c28c8b6916c6164428183c881470ab415282ab12d20adc01182af11520a3404488f30146183c2c98597073203544b340a3894e0e7c0a5877b0f0237e43278115087a20c41e0896a81270e7c1de83b9076220c44b5896f03ae146426786828123008c28085fc811f10cc3168023073e140415782ad055622a40a582a512d20adc06e408d85d6008c28385c881170ec44b7402385560ab415788a905d6008c251897101160a4c4bc408b855a0a94155808b12fa0abc4548023093a25d42518971062a129c4b684ef09d2125c14682ed05c202e447984db0312112c2278877011a094c4b589730b2a25a415b8519052a03ac3ac81d7039a1ddc41889631bfa01dc717408b8116008a046ca6112ed022e15682ab055e22a424e807992ea176433c4023855e0ab415588a9054a25a417582e1004625ac04580ab011e25dc03c897d011a06242fd84b5095e18842e4897512f2146404980bb12dd023615682ab00f225f4011896b011e25dc1d582af11520a9414682ed05c213fc046844708aa25cc43b80a301b5023615682ab011a25c4216807912fa008c4b5808f12ee0eac04580ab055e22a40a582e112f21464068864f0daa1d8c3a28709012225cc08386210c3e152c2c9857705ba) (ReplayFast.packedGroup 6 0x2822012c5370a1e01a42a6850f0a6e0054205806905ee03542228443089210c42be8305013a137c20e87e30f3600943c944df860a362c5d48b63010e150a20ec561083a15cc2dc8d90883b36542dc8d888817143c29b8555060a0354034857d0ff2102c0c484dd09be138420e88c70fd21ffc3d7854f175a300c0928c4a88170c1428780d500d214dc2aa857d0ff20bdc2b083f1088a102c3f2853f060a36546c48c03195a182c00d8ce68a7f0c142b18bff19562ea400d8ce302fa14fa2b1c5730a3a364460085f70036339217bc41b05ed15866c98d970ae636322aac069088e15360c484d50685150e3c885890b0a1e3450b87968a7f2c9c11385a08a6f0d7c1d04523860233ea288c2f919f5143e182830119fa0be4287402380461812287c301060633ea133c35f04cd14362388a108a130c0c1828d0a88570c0421543af8a5a0eba281c2cb06e636ca255c00d095513c605884f1015913b6100829f03f911fe0cc8b488813348c2f48d1e8787346c2958d22870f006c664435985061dc423a415188ee0f0a06ac409070e0d340a8838701aa0c941dc835108ee0d64088805980b2256a06ac151070e1054207840306a20b441dd80d488130e1c1a884ed02a20e1c256850308fe01a4173818912b60c94204805980b2187c2b582e514c1140e27684ad02a2123c27ac4d9044913ce11389e914b2168a25dc1830bed05461c3834d06c2054223ac1830a4905461c384bb003213c4463815106a211d405144f184be1532277cb2d06122df225dc38709760bac0a880af0a7e006470544ed870e0d320a8c38702a112ee1c38151070e231c05780b10a7e0bfc0908a6f09760d2a275c3f70e310e4e12889a8811b22141c984eb011a0f62275c60d08960622274c1c91caa06920a3c609028d139e00686330a4e085c397884503f9139610b81fc89a714cc35b44d188ee11bc28783d6899f0e94264c74113a50af62dc83f70579131e2dc83fd057913162dc82bd830a0af2155c3030072163a13bc03906de0e7a0c3c187055609da261c213153113061fb88a0814b06b44838e07014912be09283f9018912ae28688aa88d70a6c11b846a894f0d9418744a388920b4224fc3bd05a1013612f804c893b00dc22d449b8b320f0224cc25915c503ee0418011120203ec029449783be141c532448d96fe15cc59c809d0016021c3c987a488db16e4459859e88d7185470184698e1616ba22ec37304c910f61c68188822709a408941a387f6068a21cc0230bfd10de1b0898288670e2c0c4443186c20c3a217c42f0862265c2c589a0886316242c38998885f25ec4bc858512e1051e294814682ab05543d6442d86ce0c3a1e3c033078d10ae1828cfc88470d844124401844208a20c5c45703150fd61d2845b0d410f7e10b88ba845308a44ec43c9860614b435b43c78332203a04fc09f01610f0e23781888783082c1d243ad806e2e3216ac32d03061c6c16a43ab801a230a1d4c4ad07c212421d3cb35168609bc5aa43a5830a0e8e0068162873f0c043fb439986021f22157c531055d0b3618082cc82930c040a44109807604221cac23515b50e4605a87b2845b0c1411640ef860203ba165c3011041078623e81e084f709ec1654377895a1442128c33504a1050e256814286b3112c2aa4357817e2ad219dc3030ac50ce61e089c4862b0a3418a431b9b620c646d2866b10910c4e0cc88aa861306645c842fd833234ba17dc4450782062217bc40903110bc61c788c685bf034470942dd93d61b3a169c4df12990b4625684d503110b3e0fa8bd6859b0dcc29789f106350b2620a8324856b082c0cc8961001e1d9a157c36d13be27da156c61502b5046626a842909fe1242081c11904ea040a04fc09f07ad0a8e25882a2855315cc19387610f72129214ec32d1b6608e2112c4f90539086e08b805083a300340c1832d07f2219c07186dd044a086c3298dcb0e2200b44d881630a4a074404a82970b9d0a9616787fa81030c3c25c8a170102257214ec38b12b50a5614e86e504710a4e3138a30851b13e4283842284db00d4360426786b60622129c17f117d093618281d2849706b42914247860a21e2122c3eb07a908e6180851680d30dec03441eb8b6616bc16482cc83af0f6c1ec81cb881e06fe1f38188829f08d4727414d85c60bac1088284829320841b98a0481830dfc1a6402b805602f46f68ac2805705340a781bf018219a432982390055030605f8ab5017a2b0c20b8a5307e205340a480c0837f02fc0eb8ab4817f02f45618ac9151606140068def037d02f60a681eb14a602fc0a480bd156a030433686e3111a09140e5866b0dee19c41e7833b11422aea122c14d03d6294c05f8149017a2ad4060866b0dee19b4371830510ce223419387d3079e0f741878a8b0be2003c19c8a2706c22aea0f5c011147207ac01c8031006e2aec5138a71047b0d84049c093069907ae0f58239801a2a2a107c533093107ae05e8ab5017e0c1400486e713a62b220dfc14d029e274c32d802a817f02f455a83f914a6005c05e8ab507ee2b741fc8a53029a053c54e8a8b001a05f401586550d362b640b1820304160a6c55640bd803600645298149153a02f456e89fb044e19b435481be817b2a7400c8a53029a053c0a48a8b001a05f401586570cda030405f83f1042e00542da85b3031a))))) (q (q (q (ReplayFast.packedGroup 6 0x60c1f88419082a2ee460a821f065a038a152c6150e0211340f4427184e2124a141c2e505da0a12131c0050d2d0976315820b040e1c7212dc3fd1a4109161968a1b0505079e5ec801516d900160f383030602001467d41e98b5a096c2da400583d2001401241e98a12079e0f38301060a33f4002834d03d2001418f830e83d300141a6838506f6007a0f3c1e7000a0d320f3c00502820712088c11108ee0f620ebc34b06fa10ca0e5c26f03e907166f683eb03720c3a046c30f07660232040c37f087900966f6802507d6103c20b830f065e0c740eb80810311064666481ad1719018e2258062828311bc50840b7869a0d3c1be815080c711141eb402587c60cc41874005839637b403181c5000a0c0c0128415032205041dc83bb0b86097405b4141838a064428083b9077a17f40a041cb800a14220e2c303000a148a0d3c4911be905063cb87e7004e1ef204ec189088e169a003c083002207140a04005800e00140d3809d060e0c920dfc3e302a102760d38007000a06fc04e847707a902760d38015034e0d6c18280d50afa006c1b0809d1a3106fe1738324834f0014003842b11ce0d7c1ad8361048a0fac0a889910145001e003800506920914215400787120e1406a8349076200141b082670036069c1b58007060a1e3c04e8ba916c636246718cab035a021c0be886c813b063404e81e7060a02740c681bf175633940e58b6483cf0c146738b67175a072e04381830f0d06fe0038305091a15cc0c287b8834f0f8c1ea400586b60014222833303230c84002c005088612cc0c481a706c206440e5850883230c0c18283011a9610440c841a7800a0fac215800509660da417b80d50afa110c0e5830500c634642e1825c800b001403181a7003606fc52383d906060c146508d6b1ad2336c5ad817f033206843da41bf834e006c002802506060c141f8836705ee00640df83d9194235a466d8d6f1ada182c5f841bf89aa122c20182d0834f001418183050602352c1ec8191080a0b42002c36106be00141ec84850946028a002c35f06c20d4c00282d10685001603183050602111c0d38d59000a32520d3c44700c6009418280d500360bdc30e857d04ba363c6558d891b1a338c304817d0f7d00161828301000a144c5ac8d57033209742b888d90a8e1f1428f87cc80c7018c0f381a709ba07a40df826306920f62131c1e7034e13740f481bf00c60c3c22281b902a228420dfc443037d07a60d383b307620c3c03181e707a20d720d3c02500c6079c131850709ee110c1ec86790e2a101412b8301069a01640f481a10a821f3c3e387cb034e0a92131c06304c60d6c1688350854b359c6b085e91ac9098e1a6806284af100c207826704ae103c201826706f60c740e5830e84af01a40a8834a83cf018c21581e704ab0c8c38a41e780c60c142158d1b1692079c1c48b8d0582068463c847f010e1e220f3c063060a10ac06a8d1d1a3605e401280050a26068463c847f02c21f1c34e8725034e10242a241a7804a153c2a987d10d121f02083c86106c21c541a781b9062a0c3a031c06300260632040c4b109e1018e0408062816f35e46b985e91ae9020600d818c80c7069c181830100c62d5c5d08107010e02dc0128080834f0fac05b408186060c046a78d551aa217a43cb867907b1018e05b802506060c040408415082210642028d551a9e2e846a885e907d6019428085fd00c501960c4833304a9018e3f784a71c820ce41ba87eb0f2e018c03282a50fa9020605b8081034e079a12ac3e70859079e2018417081e076e1f5859b094e06220d3c3210103009418183011aaa353c6a98d4d0102111419985010b8635442fe81a68103020405b419186020c0c6a68d531a9e00946aa85c303223542040c301060635346a98d4f004a35541f580810b8635440d3c5e90b721ff205bc303060a0c046a58321060a0c0c05b8d6f1ad235ac0128d711ada170c0c8c5e90b721ff42fe84b5034d02de1818301060a352c20d841f1ad600946b88d6d0bd202dc00d8323002a06445d182ed03b6079c2ff87d50f2e01943f541a789720c3a05bc303060a35ac6b88d6d0bd22fc41808d4b05c60bac12b82630bfe1f7c3cf80b70f6200540a24025860a0c0c0128d0b07e2143c0128417082a069c201840f0a1a062400d83eb07020c0c19785c3031a0c3c1dd85670ad6181c0d4825d04aa2fca12ec25d0ff21f9428e87ba84bb09743db85190f71097628f851b0fc509561818d7709e633720d3c50d034d018e12a80630f2a16143cb42558f5e16143d841a78a1e103c20a81a7130a0b4c311820105c20b8c10a850f034e103c20a862305c6102c1e88403082e26aa0d3c50f081e1054205841d0bbe143c201841707e2009420a83d10b86103c0c4832f094e069c7058487015e0cbc253829f0242027a0d3c30305e60bac2bf81a7086210bc12a825d003612ec5f98d770892337411387c289770c0c26f84e1194e319425d8bc889c313840cc8d7f19be182c5fa44e196622d843058b3e89bf1f2c3e6851b0f6910c617582f3034e15fc1818d7d1aea360c6528b5f0ae606643e5442f860610bc21884490b7235fc653819916c111266b98ca303322d72218c7ed0fb2162c3fe441d8a1e103c20a840b0806062428783d1065e0202012c50f01aa14dc012840f082a120c205ca1905a6) (q (ReplayFast.packedGroup 6 0xf9c69342fd82fe11e43eb8b4f05fa2f1a255c033006e2cb20fbc00d03ed12366e5848c83ef12ac0fb83610e2a10dc1d080c1071a01d40408055003e06541878453015e080c0b28dcb1a021234681440d84160e020fbc31503ee14742898ce909921f5c35086ab09a633fc0bf88a71a0605840b685eb0c2a2f640ca8217044a1c842068e028a3b07dc18a85410fae1a840b0817f19fd12ae2a084ab00662d12289c1f719fe13960bf87d70a121aac10184e502d9132668084c91711134e3eb86ab19fe05fc5598d06899300dc2534479806e12e223ac03701ad0c5618a82f919fa00545c68441893a05f44e343ff84160f1a1f3c00d02fa0dee2878b26862b0c5406a82f91a390c5617c8cfc83af0c341f381d681c705fc19684cf1be2038a04ac1d31b9605fc006832d0782025213bc29105b908361fb820c838f0cb413b416b87f20dea064cc11038e03240b58c291776006c006831482d730a40b580c8879f0fac1eb8df507e2115c157416b9856006c6138c2f002605ac5bc43cb87ee19da144c289079d0e26503823886cf003420d435d8b7216aa18ac35d0f0a309a173c4c913610b4610585088547118c1a342899bc210ca12ec039075d064e14382e305ca0b140c987728483157472a8346841b102c4fb41f18072106a0e3c0170191061e289823882d7145409bc4571be9032661180c9078a0b442c98c2904ba061c15d82e718220d9c1c481d31b9610bc6d2817f031a0a8c0b6816b026e0c54231828903e2252a09bc2b914f229dc6228c4308c60e944d8832d048208340e38899026d0e2660d8c5118a630f410585330a3a093218ac3c118b9061e12e82d118520b9c6168c1102fe061c1ae842f184e0bde6d28db10c2a05b40b582170352380c46f856e830f164c269818685cf09746148c2d182200641ae82f683e307c41d2418785ce30bc0bf842f03a619546d28dcb184e25540b58537030e0ae410c8a8303990bde2178da5184a229c5dd42e78e3610ba12ecc290712304204ac42f0862106c32a871b055600d4017802d0a4a149c1ff8665012903260648c2a839b05fc006832d074a00bc23a85270882073412e40c985a20324160c3eb1bea19ec1eb809f08220bda151cc391892076e13083c081930b4417380c903b5098631e843483b730a4160890f062a11e41f583d707b20fc420282610a3e18541e583d7080a10441ec809f097a177c0ed82a28a3f134c28bc42f1b62274a23ccc391892233c5de41879882061c61f42c19836304c60a82c101960f5c1528c1c881736c421742e781920b4461482e7081630ec626820b070200e400a8b7a88170b442058471882a38041eb83e306422c12205c2d101920b9c00c8c29081614b428b440b85a210546148e0107ae115c23c847107c6062400a832f05920dac42b86d285cf0b9c60c40c99822147c0648c2a864313640f440c9985203242054187865a148a064c2d1030e30a40c6853f019230a4616852d064103266278c4718ae31540bf800d065a139c1ae85b701921c044a88e4111d914fe6148c2f185a14de0bf8c27026a148a19cc2170671148e1b687468a3f0b446088c2b082a380418083d7042e0f8c0f484d9160a176c19c81fe81970cb40654347868e1bb4221451d9b960e8a28dc1eb04010e8e0be83a28a3300e40ea4517987e2f04176820b18ad144e01c87368a1f10b435544d38a6230c211bc2370b65001600284d2895700142554147800a051a274c00509d11276002849c8a1300142de446d800a11b2125c00504950f1e00283c687eb00141fa4155800a0552279c005116d052e002814a822b001408a44e1800a250226fc00510091376002880e8007001400141a5800a06920aec00502b912ee00289ee8973001432041c9800a0722254c0050e51129e00287a4894b00143cc44a1800a1dd224ac0050ed1124e0028494825b0014096448d800a1b82243c0050d5911be00284a481930014064445b800a116a225c0050c71112600286368887001431d443d800a18fa21ac0050d6d10ce00285f083a700140e94431800a145a217c0050bdd10b6002858e801300140044233800a08ca215c005108d107e0028dd6883b0a6c11b84691571106e002871e862b30f46288315177d0b461688c22882f0f7437e440f87f22c8a1a4c0050d6e18f458f876b074a0d24101821703f609a421a85d688170d9c1be43b9804a0fac6fa85f907ae103c24843b383060ba2168cc35182230a4168838986ba0df21c0c0050f550df600286b70c7a05f400683491be2058a1bdc9bd04710dd61ec811907ad0da600284a886cf14cc61b434b8eba1a9a129c20304a50b466128c2f186608841a582d086bb14b4617435982fe0ba2027c221041605fc027434b8d7627621a4c17d05d10ce610183aa864b0cb436f4323865a142a190c00502fa1adc174863d042e0c766f383a4862b082c176430787ee0cb447289d2860b001440b831286070bac70942e9800a0ba2180c3db07ae08042da84d9049e18545824171801a082c11183fd13fe05c402786b9005215e2095c00502550bde258849081af001406b8dda85db003446242e7800a006c20a8e01002a303c5bb8c1b03060b9c60b80d51106307461081ad129d0b9e22b83d7066a1ea460e82a5160a128427c861b12b50b4e1b5835885a3001429685f08583) (ReplayFast.packedGroup 6 0xe3413381a106fe0dac069848905e2059c007801f002201fc03e8075031a05f42be810b03da09a411f80e1015e080c0b1869b0d3e36c435d888d059d0476024801500ba0bc45a28d0306f63402077c12b02be0ba202ec049002201740138c2f166a2eec18983f90ba5034e24488c70502285205fc7330672393a02ec027184e0054024c049017e034c463836b165a00340778b4b02fe0cb4122831700ba25fc36e40ef969a231c1b5855d094e0fdc5a780bb16a5034e0138b35017f012405f88c706d6034c01884ef01da2e3a069c8c706d6003c188855d07ee003c21686a1104a0d7c46383b109120ffc05d8625143101de24488c700ee03ba05fc00f004e2de400186a1185e28dc0bf8c2c8093009c05f80d3001a01245a280d500322cbc5a682a9169d01264128353118e122408e80d5070a006406d810d00922e4c1bd8b90823b15041198b8881a7003459a8b790062034a05fc11d118e20942448353017e03bc5a1851d170d04760fb80d5004e2cd40078b79006204720fbc027184d047661884b9185903be14080ef09c61792077ce4f050226d408540498062110c32e80870091034e61380d51862129c61740bf80ee006467440778912393c14080d30215009e1e2802701de020427b850709fe02fc0f780e506c21c5400f8a6b00ea0c3c08e81f700ed03be21083c5017e08bc077804b17860f140088026845f0f14117802780960cac01383610e2a0d3c1b584571b422df402583610e2a320c1b58c7b18fa091429b81a918fe01e42f5881f0b05009e210832b017e012c01383610e2a0d3c1b5845716fa00dc2498526804f0cac0258b7d00960f2c1b1844b004e31ec63f818305ed009e2218e0506e60cc40d6839f004e01ba1b1c04b190610fc26043439c06192c22381e1069e0d8c1a1432b817e012c195871504970dac20b8c7b16fa092c63e432b8656108602583a08657012c20b804b0656087c23a8b7c882f31d406a8c7e8657012c19543cb806600dc595432b98ea0ca600c8bc2817f012c63c804b017e0ca419583610e2a00441a7836b0bc22f0a1d6c2391bd21b941fb85cc8657012c19583a180162cda195c0bf0652012c59b8c7b00660cb436f801117850ca611780be85fb005463a422f802a0bf205fc04b16fa08bc05f804b0652321c64483610e2a0d3c1b58c8b08ae368429b8d9f191e32341f882a503c21c04228830e865308bc05f804b18f2012c1888c7b06c21c541a7836b18fa115c21085370fea31fc2358bc2845f012c5be80bf00961c541b58c7d18ea31ec06a824b18fd02fe0258c79009631cc0258b7d074212ac0258b370016012c63d83ad18fe02fc2e5844b0cd632041948c830c2a08bc235891d1786085c2574329887e1b9c3eb875507ee0f2c52485b908be116419583290e850eb61b981ad04890e8617e804b16fa012c59b8c7b0016035463f818306610bf60258c74855305f425241f788a602bc068819e80970be417e82a9009607dc04083610e2a0fb41b5830f064e114c18b80af0dba080c68c8dcb07490206040834d06a211f417a4081871a020417a83a085530be40fb82fd009600341d68d190e2a0dac1cc404b85fa07dc0258543082e00440b383610e2a10dc060838d17c22f8c00f830f17be06340be82a88a8703bc10f83f91142191c35f816d02be07ca20bc04b05fa07dc1b08715069e0dac22b8da1001a1c541b5817d082e2e3c3988b94882f00dc22585090416105c69e404b85fa012c0fb83610e2a03041b5838d003e11e603a830f00aa0c9c0ca83170dba372c455404b83ee0c440b3847903ee012c17e4527873e1bfc293404b801a012a293c3271055012e1b08715069e0dac0258b87083b33bc0b4c0370731012e22b8da102d22db45cb804b0bb610720b4c4571b4200dc1cf855d09ca0c9c1f88bdf1a5605a41874479816a007216bc52707820b5a17ec47905fa150a252c21f0a520ba217ec47905fa016c0fb80bf14562d2c00881d1165d11e62a38033001e11e417c84a48a9b088427044a59a3611fc252454785fa151c01981f7001e1f5c350817d146e00442a641cd843207322a6ccf101de2f821c7c199092904064c1838f0201151e00780330fae1a840be8a3709ca34921ffc3131a650bf617e84ab165a2e3c007817f085a1a8451b8b9085fb0bf41ff8543001e12ac00186a108f205fc2848a37066d11e617c8d1887ff07dc17e84ab07fe2d0c5a5800d02fe112c23c89d7169e0bdc5a943ff801e000c35083ff02fe14fe51b833702c50ffe6778d2907fe349217ec2fd0a7d151621686a08a7f12ac5968b8f0a7e0be45c6453f801e139217ec2fd0a7e150e17c8b488a7f0bf45a584ab001a139229bc37304950bf60fb82fd0a6d094e10b82528a6f003c00186a105f2346468d817f146d0bf600784ab089614dc17e846b05ee05fc6928bdf078e0fe4289cdf103910bf617e85131a4d14de007844b0caa10fc0be84c11a56021c196802c8a3f37c4284451d895233c2269c6ab02da085c0fe82030701105e6948417099305fc17b44179a5211e469b437b8a520c12198c03706f50c561878457082d07de0fb831505ff0bfc1b0833107da0c3a18ac00d03ee005425580d5062a1f5c355851d099205f4284816d0406082c10b82fd09a514765ca83e71a6d144e2538d2489a707f45c344c9971e))) (q (ReplayFast.packedGroup 6 0xfc419d40e1817e33ba05ec0bd017f025405f80e11bde038a070c0bf004e13f406482331a1902fe0068033004e342c0708d18812b03a404a8ce8817b00cc6764095801a009c00481f301c20252020cd190067003401980bd017e042c0d5817f0012004419680cb113e0102085c0bf017a00cc00481ab04a502fe05e80330012009c008817a817b07cc019800900b6004400a81e7119e3412019c00d03ea0024013803300b602f45588cef19d605fc00a8ce9017e00d40e840bf87f202d421681310aba1aac1b6811d059d00ce0138033038200ec0854033817a07d4004805b004e343455f823f017e032401981d10129038601380e1007608620fac1f5040e00240088bd6840f081c006824884a700445ef4249804e086401d84e48433032439982531c9d081e0278bde83eb009c0278bda83e7002400a8cfe81df087c07741af909e04ba0d5c4bb0f0905ee5ed821f07f20c6c35c8244823b0bdc67940e9802a002204ac01519f5013e0088009801a0022020cbe717c22f8c29682f7085d0026027802700820324004811d012a02ac5c64095971603a43b78095171d03a62e580e9035608842e5841f086a0ba4095864702f6081c6ce82b304e600ac51e824883570cfc19e8da0823b0024027802717122e3c3b7842f1b4a229c30040e9844210b42a686ab0d7a081c5598d9d0d4605ec20d82b304e614c40d786b30d9500260048311009e009c020811d035600e41b784fb07e207cc0f680e9035a0e6469341f3873234aa0d5c0270082013c004811d1a2a009c68681ab1a2605fc17b820b0d36058a0d5c3110386059c6868d11037a05fc0d68373031a24f208ec1f500720aac35586bd0355002608e804f008200e415586bd0012172c01582770416276424a8509043205ec0bf8acd03e509de1e48d308357172c110854d15661a8c6ce820702f605fc0d5827300562b34124c6c704910476027802719f6009c08e82d483eb34340bf84011a25066e148819b0d5e09ca0f9c1f303ea087413b42d580320bb45ed42a9824624ba145c17d05ed013e006804e84ff12044da424b86e2115c1a3404f84962e1c125804f00720ebc678424b804e0104085c0bf0191027638981d280eb102c275404f804e010406480bf19d5011e1b680468083009c0858041009e2e2c01d809d001a05f40af842d0012112c35586e707d60f5c1f8807513a60bdc5cd8ab3176508ce01d81c1801a05f421684d282bf0db42988240809f01040858027001a2e2400c8b8b00760274059804e813b2e2c01d800d01c22e3a027c04f013a10b424386bd02fe07045d8404f96de2dc45ba804f16e502765cf8b9b16de05fc2878aa680830034020408187d60a2c1b2827e80f31b944e94041806e042c01380090dce057c0208233089636940be8ab300121b9c1f383eb1a220f5c1f882f713a635da020c15f006e112c6d2810b02fa0f9c559808100f2027400c8041114e284c20d82170a5a245c604404187d60f5c1f884150082301a04ec44b1b4a10b4350843d0d76027445383c10032302a04ec019180a07046cc4079806e112c6d2817d15660f9c21686a10a1a092c1548e231426106c0d482170a5a358c30a80791c06192c2b78411076a0272154cd5f055218542fa841903d1092e6ad83c11ac902062258da503de009c04080190702082c6ba88a709990206013824b121e0202117c1dd0591057e01b80090dce042c013822f02be08ce6f78718845f00dc2258da502160f9c1178ce902fa00641198cef14260b3c10b8916845f00dc070822f00320e0410181fd03fe085c13484e917bd08fe11f8cea859f33dc5538bd682bf00dc2258441047e350c0af82d51a8d02961b880a4855300dc21e86bb17de07046ae424b97da229c6a640819aa602046a6424597b60704689423f81c23432119ca1d1c463522117c03719d2038467f41f787e207b65328153092d042e006810a80eb2ebc5ce8075176d057e6a184c91a89038621680e08217009c08589af004e342c1d78d1a81c31aac070410b804e042c5c580270ede00ec20d410b806e009c0af810b075e00dc692817f066e1422085c0370fae1aac070810b1a49057e01b87d70d5634340bf80e10a1233ac08ec20b1a2503860bf80e0821714b41be40ed82fe3432073ca6903fd038628f816c810305fc559407f8a62106a03ac17f05a1010610f81c8804f0be4020802718f1012e0058087065a060c024c97f08910106024882506c2010402488c709122094177802700962d240078d1b002206645ee821f02fa1dfa025c041004e012446388250912034c1778cec80830be4013804b0082108c6154041804e012424488c7104a0bbc1a98b8d1692346c0cc804106250126025802705f230aa013c0490846009c6088049004e0d8438a836b00ea01fc04083ed08f101fe013804900ea059c6ff8027009201d438a836b06c20d3c22b8da108fa01fc1b0834f03c230d4235889d0686113422a80e680ff0c441b5839b076e01540ca80ed185901d617f8c2680bb309c06a8c30809301fc03a804900ba231c178836b18fe31f40088529048e2f0a03fc049166e012403a805d16fa00c41d088c706d60e6463d407580920bf4024805d0496231a02ec02718220126024805d00220474463836b05e201d45a68b4f165e14a41234075823a01744128049118e) (q (ReplayFast.packedGroup 6 0x191400d82a9168a0acc68242b79a02097467d42b39712082c1598cfb047a309c67f803707e90ace105803907ea33fa154c01b001e00f45c480310a8212541058d04854b00142884293800a31d2120c36d0a6200341204249873a0922145c54513610a1630385a30e9e10ba13fc4cf1a1909de0958d2684af30c42948c2e8217042c6764255822a326a129c285053e0c0a125c11518e90926697852b1a75091e133834c848b0c7c18a418f87d6063c6df423f9bde052210cc3fd0291044e089821884670f2c2828b32845f088c46642278066319a110c4ff09ee122a10cc7f505521cd2104ca6b09ae047c24740f984de03e2103c3d912920f6a087c485022e2884082810f05ea268a102c3730ab9045608a8c7e83e70fe43bc41dd9c9e280c13f8e4c83af00ec1e74115822a31dc0658c7a8383086c03987a283271c340c7c85504be063a097c035166d045663f8c7d032604bc6408115002631e463e8529002e075a08ac17505f23044642801304de2df408a8e550599064e0c98c72825f317c63f812f18f5064e18881c103ba064c0f941f5866a04c20eec0d302ea226c0ee81f3866a079e188813083830cd418881310382004c44d82f918fe079c63c41c1838207720f4c3731581079e63e8c8316fa0fdc0a441dd8026005c63c81d798fe2f0c09f8b7c832708d40c981fd0402004c0e8c3950bb6185c1a88a4b0735064e11a84ed032608020e0c08d02ea0fac00b81410146264424c8e0a826331dc62f8131004e05ee642852b18f904c6098817b1926152c20b417b82f604c20afc32d02bd060e5e18181886237a41fc85c1048d05ee63d8c5f065a10c40e984350dca1c44323815f85a60c5a09fc373048d04c662f813118f504b61a9812c826331fc0978c74811b0d841f5808d0e2904be0c1832d08de31f2095c32d0e0904a619685028217001463c800502163324002801917ba0bb41058d1e8217059c085412384c228da085c387000b0054002410983062cea077c035167903b60cc8c5e81af047463b40ab97ca2f7c0ed8bc2812b00c459a4041873a106a002c0d70082035c0558009000a025407680ef1a8e00246c38d7f020f14ac1be40ef801202540028d7700322fec4678d8481db02ac002801917b60024113846101da0ba2055c0ab01af01a412b84d107b502fe10b80d6816711841be40ab800a006c6634081835a14bc1314041800a31da012c4a10869001619a80050102010400c80ab02460fac0128df507720f5c04f837707c201641dd80ff0ace18d41004041866a01040558001004a37d41a9845707261b02055c081003202aa040c33501020fac0128df507720f5c42a8365094500160028019016602ae28680ab07d637d41eb809f0146100c53782eb1c1502ce0408004814b1cf409f83da800b0cd4002809588e2105400c8e0107ae11cc23d83e3017e07a419782c903ba188409482e30b91001600c800500820cd404a802501de0d4c064800d02122e0a04ac00d00162caa002c041000a00345e140058082001404a80a5001a32346488c8f06e206b41a589e8814b0294095821f016503be1f5870d10aa1df41eb40b387d60f5c1f8812f0865029612880ee812b0254052801b18c1025600280a50256025400d8c70812b025400d8c6e812b088c00d8c6b18da18242368c68800b01040598095001a32446478005191102562a5800d020e2a6c6608cbf1966047404a4107843e14cc06bc3b318f502ce052801b18bd02960068041820e02cc0048b7d008202cc08380090651010608383350166029427e80c9024a00e42218e0502be042c02040a58072041c08580b300120cd4098841507a6006406480a5178a2f34249853106e206b406b873b07bd029619a83d3019200e40048125088638140af80a51919057e01c83711269029619a83d3019200240528c7e8263041c08580b3001200e4098815f17a232ec6d485310495057e0048c73007208840af4131820e042c0598009007204c4113815f81ae31fa098cc8f026232ea085c0b3020e042c0048b7c821702cc00c810700122f0c085800905561aac6418c7b044e284a0aec00918e5042e20a810a800b00141138647142502ce0ae8b7d02ba0cd4059855f06fa041a0aec33508c207c2098c1ad02b904ae2988533197904762998c84816702cc00c8b6d138607c2059c0b30239048e20a8e0107ae11c423983e3061608ba08ec107023a087c1138cf6823b0cd423081f1170e04ac5ca820b16f9046e2998cf882170a941eb409d813a1632083c01b12ae0ebc66640c589fe0312025c031009503a61f181d681c3095408340d381a601da062c11b07d102fe0c4847307aa12dc06d40bd807611941a34095844204ac21584f308da0ba41048205056e132c0c08292809f009c63b4041801231fa019cc790013003400480271a1a01040558032808301040048095004e032401d844b0066057c05e854d009d02f604a8009041634a2027cd2b0516349a020c00903e500ce0208009809e002405e802717b500260048011017a00cc04a8027015603245f2803b081900ce0048011017a00cc5ee40bd812a009c05a88a70d521aec1228095114e1aac337821f02fe121c4678033004e00ec01a80c91a3e2a8c1f880c502460d0408b8b50812b003405e80bf012a009c070832d19d60fac05583d70192) (ReplayFast.packedGroup 6 0x8c08a831102d20d842f58715069e06fc047416980d605d403582a90622044e1f5814101460fac6fa808f132211dc12340e180d60aa4011811501d2034663b8e1100bd01ae0118c79002e008c06880e102e201ac154811317860dbc06b800107f207cc37c80c908ae045c0a9c2c712b1044e0118c7681c303440b882a9004604541b085eb0e2a0d3c2dd838b096208f424740d181a2008c63c40d1802e008c5e182a9004605c403580d118ee0dbc00083f901c206ac29688930df2032422b811712b20b2413c82d481c31cd4111811303621b22035c17101c201ac0a982a9004632844db818682a70aa4011871506d60f0c14e8caa80d703840b882a90046054c00b8c7700720dbc035839917a60fe41e68cb282a70aa4011871506d6321463e8c7b0a560a72070c17100460aa4070815319420dbc01c83991955054e154802306c21c54412836b195605a460c40e182e20344154802301c204541888153194e09740d540e187ee13ec63b40d18552008c08a83610bd6034438a834f09ee0dac22b801f002e368418780e108a21c043fa8bd082e305c401183a083570aa401181150622054c65b41718552008c0b88c79002e2f0c1928c7a8337274c63d4171804627ca08dc4310dca344468a81e91a1503ce00783a7001e00f41b4800f16a103460f0834f06a20e2c17a409b806e30aa04ac47f1a3501062558094804700340118041170d01861fc806080f733e42958cf08083026c02080230552046c0c34041813601ec02082a905322a8a04dc041004601ec0ba8cea80f7008c676807b00460aa41b78039103a1e2a03dc02319e2008c676802319d6008c02082a900f61e2a045c02d083501ee03d823d168501ee018807b0951017e1b7803907123954369402d88621b9432c802c809334ac0f48d26807b2d542958b4c805b0614196802d00be0c5a011c03d004601245ca40878d8612d450c40498ede076c5c7403d85520124020803d010e082c01c80e50622061c15584950a12138429986bd06ae073c12184fb12c20fc414882b115460342043c2a900920dbc01c808a809300f40118049010e082c1fa8d0c810f00c45a3818f008101260118d12807b00f45c6803d0ca200f4154802303562e2a01ec049007a021c105804101ca026c01c82ab092a142427081f10d7a073c299852d12c20ac40cd409b8082012400b808700460aa41888d0b17b605c41fc8d151a1e052468881531a2e17a40dd83dd0325012604382a90046010404d820b01ca0c4402480390556125428484e10d7a073c121896105620a441ab81f10a66034657282dc80932d1c0248d0c8137172c10580e50622026c01c82ab092a142427086bd0e96073c121896105220ac41ab82730d8e18a4367409b84162d1c07c8d0e810f0aa401180871a2600e41b78d1f1a7e269c15140878622347c6898d31055614b416580751a6e054c69e406b88c614cc1a3403f87e20522011c04102ea01ac5c882a90082008c0358b95041614f45cc85e9047a068459684ef09ba10e42a4897b007e034404d884080d701ac68d82a90082008c0358d1f0416102411e81a1169211fc0438439108225ec068809a80d70aa4020806b01e608f45a6406b80d6010411e82a9041603e400b8b2f07f2133c5a540f980620e3a035c2a9008201ac11e8b5080d701246944023891220941af836100d62e545c88b2d09de082c15a802304d2178a035c82506c201ac5a680f380923492035c82506a60d84035820b095203cc17f80bb16a605c400b8b2e81e70b7c5a5406b96a212a46984041801a01046128041170e010403582a919d60dbc20e4071865a0d72035c04100d633b401b82a90e2e0aa40388cf301d233e426f8cf080e30dcc1cc8cee80d70aa401b87d70e5a33bc196818505160fd420d85250a720cda024c32d00910106006804116f201040358b8b10ae2e542248dcb07822e3a035c2a9008201c45ca820b01e603a45c8806b172501c65c68071172903ce5cc826f09362e3a038c20b17220f1c5968361069e2e3c22b8017065a22645b6406b85be2e3a020c2a90082032407c8037041614240bc87170d7a276410b896108961984035836f02ee005c0d4866300e22f840798514826b005c5f1406b8d4201aa07cc0371a260dbc045c3991a5101ae1e08d0c8083010403582a91866022c0748c37185e14ac0ed8c2c81170c446188c2f026a140a020c06b05520be400b8037087a19f433687170d7a1a84020808b04160f040e58d2c81170be45f28d3f1a6e08bc07c808b1a79010601b804080f714d4421406b855201ac615801717760fe403d820b186501ee2678c2c80d7005c154871700d61a8468f83c11a3101ae01b844b0cc21c5c35e86a105fa082c1e089d9092a142410b819502f205dc0d4807b1696021c0cc806b024a2f8203dc36100f6015217ec03705f901ee03d871485ff34bc2548b4e85fb005c5f283251a510bde196818508dd022e22b808a858f0414163825285e321544f6870c831f045c0c742ef93c207c467d42ed93c200340f842df891a0e9216ac19f13f10b4e16489f9059f067c3d3830285930bcc16f428d88a60cca024c185006201220efc00d0062066414541538c2a005c0f68861051a28640ef8153152903a624180e90bd90ace386844f02dd0126043804885530aa400d8ce88553)))) (q (q (ReplayFast.packedGroup 6 0x1161eb83790b65010602483d88053022c0118025005200b43218203013a010413f80171206118447e845700c20f62020c023004a00a4016803f813a08d4100864303660ab42348300805b008c0128017011600b427e8175007e02f402f8bda807f00946f7803f005a00940ba808b0712345402e8294807f008c016802502ea13f4230402d805a005c01f8bbb006e0034094841a805b00fc01680c908c21274218402d807e022c0118025001a00b41f883fd07ae0f6c61a8d4107ba115c25081a50e2e1d3413481ff040634f42c885d1086100b60458023007e00340168c35117a08e4372826506d61c54020402d806e00b201fc025011637bc01f800d09f500fe17c8d151a2613146864029802e00a45f1802901160094011804509fa00fc48680a907e20f6c22b8bdb0072011a01fc48507b6005c5f183f107de1b9401f4045804a00a40458045014a0322054c40b07dd029609a801703ae2f6a022c0251bde00940458029026a0be41f786e5002e00fe0a58be8805b072410b81fd040213b410182870a120b140bc81768053008c012802d011a0fc401f80b5008a00a2046c23504020f6c1278a90808b008c01286430406022c0228039011a133c693408d80460abc22b8076808b080c13f4029804a001401f81c3004600b43218203046a02d4045899f01920c0401b812507e21df40468d1106de0034434804500521422046c00d040900fe0118025005a02d401f848500ed00fe321823505f2146c10081b302b6295a016c08b00460094016803f011a13f468a839300bd0236012803f005a022c0648d3903ae345201fc02d01160094046848507b634e401f8d32811b00946f78025011600b40028d39186a0dcc01b808d0aba003c5a9402d811600941fe802d066a0dbc38c86e30cda02941fe82510711029600281c307fa02d401184fd04fa02940648673024a2334491891f042e165c0fe893f124100b60548d0f0116009417c817507fa0014046802d059a34ba016cd9b005a31645b5800f094102a6054808b04323442054c02505f205d40458023004a001404683fd0152036c1668c3081b7052462d40a987fa02a45aa82cd169d02a6007851301f1027611a82010366190c0ba82ad15b5026e27c84288117026c0118025066a022c00282ec81370094002809b02ea33ea04dc023004a022c0028c27000a3424680849d09bd022e27e82f9019200dc15280051a0214b41b3407787b2190c030c8c1009302a406d402d8dce1172012c00d005a0094011804900c22e341e1808b1a310186481801717ba348468c84c71a3d0126016802500c2342c68e8d1b00923462030c02d171a00940168061004601dc00b8bdc80ef01dc11a86430a36080c2db89b91a36347c204809c80ef347469082191a350186188802301a6055400b8b8d17ba026c12d82050e0a0cb46c44049865a0614291402d804a008c024806100ee005c481802d17162db45cc8b8f065a118c44c402d8046240c230801703e22f6c68683f9005a04aa03bc0250092018403b876f03562e5a03bc0250092018403b81471a2a071c69540bd93862f6a03bc01700ee00e41b7852d030d01de68a8d0d057a344a030c02300ee005c11a81fd040601845c78b6d07f2133a030c023046a07f41018903002e018400b818117be09841d2406180c204a203bc077172e2e3c15e8b9480ef046c011843508621b9439f80bd00ee01641b58ac1053a34aa02cc351069a13d41ad80588237008c08d8061002e04a65f4852b17c101861fc8061006221f401e411b81a6005c05e80370e7e01843978be717be01c45f240bd986a30b415e8c3280930094024811b058604a4011801717262e2c5b6836d017a272c064814f173104a608d82c30251046e09f8023002e2db41fc811b0a2e2e3a09fc023023604a600b813f17c22f7c0948be2827f0fe40d8813f005a349a0d8c20504ed055611a81fd03a2080208dc235062207f410081d104910126012804902362e5c69c81551a29046e08d82c3172608345c541ab86462e3a08dc2c307ee046a0c3c81d17c1046e1c4811a828f0fdc1c4850b00bb0cb46864049804a01245cb805d083600b4695405d9a6614a469c404980920094317801703020c8c5b84049804a017412484310dca0c8c024405d8046005c0a383f700ba05245f0414781a6019c12b818080cf1cfc260405d98160af46024025801a009400d8b88804b006c67e801b00ba00940338023046a005c0fe8201040634241348cff17b234041d2822d03be1a846138b45055633ec1b085eb069e03fc2dd40678036009400b8066824734245a28d0113ce048a033c2ef1a122f644f38d0707f610cc0338de106c222c202ec05d003600940118cfd13ba09346e58cff046a0c7202ec01b004a341c68489dd00b9019e20d80311689017621786d10836340c2908cff1a0218242ab8067028d0096012801b056d009601180d3004a005c47080d5002e240c2a5842701a633fc683805d19fa34145ec85b907f604940d1806b924e085c55485c48083010420d402580d6008c069801b004a309a035c06b00363402035c01b111d008e011806b18e505c61c5899480d7008c0358b7c82d301d464140878c2a021c1ec40e198ee00e463b8c8503aa31e2047ce1118ed01ae04780e100d6008c15480d700be31da047c06b0552) (q (ReplayFast.packedGroup 6 0x12c222809b0665012e187817307c21bea01fc001003a00fc017c3eb028200440ba802b005e00f61b081c50e2900be17580a30242097c058401d805a000401e801d0a0213e401f818f034d007601e8001005a0fac0b3802f015a00fc0c7811f003a0f5c6fa8413092100fe230805c807b000401683eb000a05040ba803d06b60c3c6f681c5064e0fc438a803f02fa048a01fc3190dce36c4217807b0a7a22f40798492807b05d40a083eb005e037405780a305e61e9c1b08a92805f0fac002828d1bda0c3c2518df4803b001400e402b87d603744c88e0a8007099c060400180ca000401780031a363404692803d19e200ac01f8b4d00962e440088be1119e34c201fc24919e234940bf83610e2a0d3c2f5836b0716115c00f8d311b42367c3fa830f045234cc1f8812901d6085c22885b2805733c4692817f0056074c217835904c6194c6e5871113ae00fa01ec065000634940008d011a3634d40178d31007a05fc19683071a66038c27383f107f216dc11b8128807b05fc0e983591b96085c01e8b4d001e01e201ecd310122115c1a4400381020194000806901160224295807b007a34b4007819902fe03d43a4821f0d4204a40018066811300ac21a864703a61c446e5865302fa022413182e9146e0ae45a18ab3039901a66848cfd0a5609346e58068810301940458081078634645a4809503a605fc3784081811601940008081020e05f46968d3f16aa003419680e3060e066407a84e707e215646a0408b805e0d8438a834f01260822040c1071a11019e008853c805f118403384350c8e074c3888dcb0ca600ac0008065005e33f468c8ced12aa05fc5598e23007f08740e6402f80ce0004032846103a6372c0348081011600bc67583c11a2500be0e98dcb010205f40b5842f1b6210d432381d30e22372c3298323065a003406589d302be00bc1f9803f19e5022e67c83c11a7d02060be836701161092034cd0519d2082c1d140018002035400a806500d205f412481d304c6372c0468a370e920c2469a80811a5d02365a781ad165901a6000806502ce005406a81bd049201a41b085bb031a05f416c80611a36102468e8191128501760be81d30112372c02e800f0a7d01765a181db16a10006033846100ca074c0008dcb1a4a0cdc1d2400180ca10cc3b684350c8e074c6e5817d00ba00ac1b3800102c6058400c816d04c60a5c0cb82b90116023445380aa811b33ac67c8cf5156224ac23182710ec9022e694820b19dd022669283051695019e230806502fa074c1748dcb042e019c00080799bce058a033c36700cb00b4033801100ca31e40bd818318e901de08a871b1b4a36c40af8bca80cf31dc0328c8501ae00b40088c790866378463a840f1785019600a802c806b00d4408405d800a042a02cc00500c9013e00282068093004c011403f830a0b5a016cb7d00b200b401f8c750092013c708805d0092009c03c80c908ca01dc01c80670da501e608b801903ba01e203bc049004e01dc06480890a9610c421a8433003219bc6f486470ea6320c0938bc28113012401380c908ca00e4043c6d30d821bf41b5835307ba23b418740778092006403b8079822e0b4a03bc0bf1c9d01ae14080e680930124642406786e231fa024c067023a01240358039041e0dac23184310cfe156c1ee801909e2043408b8c1101ee04945e1406b823a017601c805c80cf31dc02480d51136018406a889b13e60172030c3610e2a09141a7404998ea00fe030803f0046089c0118c5f0046018401381e70092023c0b44049804601840f38027022a0c440f683f100910186188802300b207d463b836f0072083c642405998f200fe01f8292808b0114088850706b602da022c3e3061a02da01fc0d1066a00140118130805b008c62f40298906021a011c02516fa009400d824b004600b4014801b002e0094481817b18f231d45e1818101c100b60128005049600140128023008a00fc63a801719062f0c02c80e902f600b202ccc8307fa31dc024c08f0711011600284fd02ea05ec63a8c7706de0a7463d404184720ff403c402d88621b94132836b00b100a60128b7d004a31e40148025190500a600d8025004600a401680450082035c03a8c76808b006c0148025004600b40bd8025075a31d2016c0d30ebe393c140808f13660112014c025051e012400d80b5084e00941c88029004601840648acf05760494492813d05c60b94118802c80c30124014802502f601841b0871514d605c41a74061846601761d0841a8093006c05a84270046009405a88e100ba0124064808f03e6142c1968ca28093008c01280b511c201741c88049075901761c88c15192e327409281a30b7201aa024cc11024a01241b0871514d60d3c48d836b097a115c49487f50a763262024c125034223e42a083a100cd011610b828501cd01060128c748053009408a8644804b008c012805d0c8608d4022805d004a008c32180890052104411a820100920102014c02300ba00a401f80248053008c012805d046a0804044808d005201dc024c3d1009100a602e8023046a0094100802903d6190c385808c8053009401482f9019200145c98b89171600ec120405d80ba00a4328405d804a00a402e8029172e2e542638b8e80bb00145c4404981fe027a016c1b715d500a60118025005a08d4321802907e2) (ReplayFast.packedGroup 6 0x40248ccd000e01240098cd118be234c004800700922cf41aa80ef026e10ea004ccc7003e04b44c14007802200040038049000a334c6628bd50082332a003c001003a0024010800700b1008620283e4800f004c1c18099007a0d9402a8021036a0794041800701f615b407e826a803b012400e4013800a004c00dc0490035004e08a8013009200a40008cce8053000417b8ccc802700a40008013199500a66938b8f047e3492012c025170900766618001003a018462f401d805e016c00e8001001a00ac077803b0047000c611401f807e331a00ec00118bd005e00b8cc680330fe4233807680070064021821b0046007c00e800302de011c3d18283014200a41718e528053000c021821b022e011c0118019003e1e8c14180a10022094a001c01f0032000c0218023003a1ce4256818909b61e8c0a6829f04290076159801d0007007c00c8002803b0074021801f0e720d84110401f809a00a424080430046006400f81c104f20bc2026c043004600a42408019003e064a014c117020a011c021802900860c3439c40478086008c39c821b0e1a05bc15984b3031204ec09c80a105e6382a014c85504be00a2021c019022e010c023804d009e1544028404f809e014c00c821480a70134028c0c702dd013600e8049022e041422b8001009a1c341ee8069199101363d182a1009a013e179819e809b00643d182a10429011e0088019022e010a00ec019022e007417c8485021e054a021c2c9059d000e4ac829f000500761f5801c8047086c1de8738803b1c3442a825f022e007410d873900520ef4082847b08e626440c4401d803201ec0118afb00321c34153800308ae00140008cc7170a333428a8cc48033012400c82e105d6084c08182750c62031c00e4029818e045c10d80731026382c17288b88033006402481170002331c1b08056803300a400c816f022e07f4261827b04b2055a014c01903fa0bcc0b78117019a384a00cc1170422084c13d815700a60b940408089066a045c00c84f701be010c0a28015012e01340f2807d0ad600a2021c4f709fe393447f402980020124027820300ca18f402340198112029c00c8117020a045c043401986a6115c0a1808b097e136c26c87a303f20cd40408089014e0124000820303de045c07281d9016a004400c8029005a019c37586e90cc2372c0218051008f06543a84043970a0cd4014808500860174036806f057e04cc0318cc90d221a5403a86c50f02011c1158dfd13a9022e25683650311020604480a70101022610981170112015e02b8053033d0226186885480a7045c02981e30e71021e06381d881031c341eb80cf0ef901ee386885504be0bc470e829f0381018659e88d3001e012c0b2820b19a100c603c8bd48017002c00a8030802f005c030405f802e017a03cc017030101de00b828880eb005c03a406b802e1e12034c0170df9019e00b834480cb005c21a4031970a00c40154063872e336202ec05d19ae0dc466c405d86e60dbc670404f822a318a020c0170081012e6e58037802e074a019c017086100ae00b841a8053255c663401b8002331200bc0170052224400d8029000223d466640298056005c00080d50092331200bc0170092000466a852b1999005e00080290066005c66540338052005c0158001199a14a4667804b199200a46688033001a06141838cd3020211ac05d8b851986308c01b82d080970be4015402980560be4014802b000201240198ccd19962f546648cc3065a0fe444c82e7099e115c076820b069e0d845a04029805200e60008032805300ac0698001001a01246668ccb17aa308c294832d199e00e40148cc90dbe22640c580f0805300a4241804e805700ac02580130edd00ae000802b00b70004663404b80b6008a01fc2f919a900e630c82248067012462f402b8a5a3332013c039198d00860cf87a7054207fa00ec23b03f5002646084f709aa0c82001c117149e2562000c0010012000c17c800507d60f5c1f8808f085e36c40cd8c7480070004004802d002a000c000800918e9000e001801100020024015816703ce05740198009022a0074708842f1b6219ac6d2871b00ee219c0af87850042030c658401d804e002430a808f00d62454004861500d60074608403d86ca02e2015c001001231e400180110002009c004808f000200242178431086601dc6f4821f07f206ba00ec465010d000e00080090059000600083eb07b20f5c26a800300560074008859b0f42027a00ec02b00020074001846107d60f5c1ec80650986004404f80ff14ea08040ff82170c6a080c1ec847307ae0fc426a8457000a059c1d58131025e00f4193806303720ccc17d8083077e06a42b3819d04aa325c4658c98807b0c3c0b98353077a0ec41a28933010500ae001801d016600b2001c00107d60f5c1ec84d5028205d401780a3005626440018150805f050401e402b800205d40028112803b00041f58005003a00bc01f801100560bac17882c106e900fe000801d005e0fac0028ded00ca0044062804b00020074017801100560bac002803f01ae10bc6d88ded07e20fac2028df5013e29d4033830f064e0172033c45701ae0d4c24f8377010606a4131810904da31da032cded07d6001416080650826101c6fa83a90922056418740659bda0fac002811907b1017618c8c748097))) (q (ReplayFast.packedGroup 3 0x3c4698ccf000e006c664804b00660594372820300f22f5414d801119a607a45c24009800a001c00d8cc9001200c4032863d006600440098c230006234c4d88cca802703c422d4009800e006c01986e5198e002466a800b17aa00440028cc7003633245c280750e3207dc669400b800a3324006806a80130014003801b1992118c28c8035004a2cf4008800317aa00646114007800e002c59e4007800a332401986ef000e333c0118015170a036400b4007802a2e1406a802708b500160008049000a331402480130012001c5c2805f008a331a004c0050092331402480091996334c66880370e2201c2004c02d000f) (q (ReplayFast.packedGroup 1 0x2466780070036002c5ea801112ae003403f4003800a001c00d8cc9001e00cc6f4809108ae000c61182db17aa0044009400f800a00240308cc3167a) (ReplayFast.packedGroup 0 0x39009200046668003198e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23051 : (runProg 6 (evenMask 217) (s23051,get4 s23051 0) p23051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h57 h67 h74 h85 h98 h114 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have good : Claims4 f s23051 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5792,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2214,(R Z7378 u118 118),Z2214,Z2214⟩,(R Z3207 u122 122)⟩,⟨⟨Z346,Z5015,Z346,Z346⟩,⟨Z1511,(R Z6330 u118 118),Z1511,Z1511⟩,⟨Z2337,(R (R (R (R Z7509 u21 21) u82 82) u85 85) u122 122),Z2337,Z2337⟩,Z3451⟩,⟨⟨Z660,Z5242,Z660,Z660⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6606 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2478 112),(R (R (R Z7655 u21 21) u85 85) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3708⟩,⟨⟨Z996,Z5454,Z996,Z996⟩,⟨Z2009,(R (R Z7092 u82 82) u122 122),Z2009,Z2009⟩,⟨(R Z2890 u118 118),(R Z7811 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4775,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1375,Z5872,Z1375,Z1375⟩,⟨Z2236,(R Z7410 u82 82),Z2236,Z2236⟩,Z3261⟩,⟨⟨(R Z404 u68 68),Z5070,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1547 96),(R (R Z6404 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),(R Z7539 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3495⟩,⟨⟨Z721,Z5289,Z721,Z721⟩,⟨(R u67 Z1800 67),(R Z6686 u118 118),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7671 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3769⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5506,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2032 48),Z7137,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3023 u51 51) u57 57),Z4147⟩⟩,⟨⟨⟨Z261,Z4811,Z261,Z261⟩,⟨(R u32 Z1414 32),Z6134,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2261 48),Z7440,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3325⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5137,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z6464 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R Z7566 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3566⟩,⟨⟨Z773,Z5337,Z773,Z773⟩,⟨Z1892,(R Z6968 u122 122),Z1892,Z1892⟩,⟨Z2754,(R (R Z7687 u21 21) u85 85),Z2754,Z2754⟩,Z3829⟩,⟨⟨Z1199,Z5597,Z1199,Z1199⟩,⟨(R u112 Z2074 112),(R Z7302 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3078,Z4315⟩⟩,⟨⟨⟨Z308,Z4916,Z308,Z308⟩,⟨(R u96 Z1452 96),(R Z6276 u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2311,(R Z7490 u82 82),Z2311,Z2311⟩,Z3384⟩,⟨⟨(R u74 Z607 74),Z5184,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1643 96),(R (R Z6488 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z7608,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3645⟩,⟨⟨(R Z906 u50 50),Z5417,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u98 Z1957 98),Z7014,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2822,(R Z7787 u118 118),Z2822,Z2822⟩,Z3862⟩,⟨⟨(R u96 Z1238 96),Z5707,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2162 u10 10) u34 34),(R (R (R Z7338 u21 21) u85 85) u118 118),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,(R Z3155 u117 117),Z4565⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z4742,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1314,Z5832,Z1314,Z1314⟩,⟨Z2223,(R Z7390 u118 118),Z2223,Z2223⟩,Z3222⟩,⟨⟨Z356,Z5058,Z356,Z356⟩,⟨(R Z1517 u85 85),(R Z6350 u82 82),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2341,(R (R Z7516 u82 82) u116 116),Z2341,Z2341⟩,Z3456⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5257,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R Z6620 u122 122),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u112 Z2482 112),(R (R Z7659 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3733⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5468,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2016,(R (R Z7109 u21 21) u85 85),Z2016,Z2016⟩,⟨Z2962,(R Z7819 u116 116),Z2962,Z2962⟩,Z3991⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4785,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1383,(R (R Z6054 u21 21) u85 85),Z1383,Z1383⟩,⟨Z2240,(R (R Z7426 u21 21) u85 85),Z2240,Z2240⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u74 Z504 74),Z5089,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1557 96),Z6446,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),(R Z7545 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3503⟩,⟨⟨Z737,Z5301,Z737,Z737⟩,⟨Z1824,Z6712,Z1824,Z1824⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7675 u21 21) u85 85) u116 116) u122 122),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩,⟨⟨Z1148,Z5537,Z1148,Z1148⟩,⟨(R u48 Z2045 48),(R Z7152 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3035,Z4213⟩⟩,⟨⟨⟨Z269,Z4854,Z269,Z269⟩,⟨(R u32 Z1424 32),Z6156,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2275 112),(R Z7458 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3331⟩,⟨⟨Z544,Z5143,Z544,Z544⟩,⟨(R u96 Z1602 96),(R (R (R Z6469 u21 21) u85 85) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),(R (R Z7571 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3591⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5362,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1899,(R (R Z6975 u21 21) u85 85),Z1899,Z1899⟩,⟨(R Z2759 u50 50),(R Z7719 u116 116),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3842⟩,⟨⟨(R u32 Z1206 32),Z5657,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2105 u9 9),(R Z7312 u82 82),(R Z2105 u9 9),(R Z2105 u9 9)⟩,(R (R Z3104 u116 116) u122 122),Z4345⟩⟩,⟨⟨⟨Z320,Z4929,Z320,Z320⟩,⟨Z1466,Z6288,Z1466,Z1466⟩,⟨Z2315,(R (R Z7495 u82 82) u116 116),Z2315,Z2315⟩,Z3422⟩,⟨⟨Z622,Z5193,Z622,Z622⟩,⟨(R u96 Z1647 96),Z6498,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2456 48),(R (R Z7634 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3661⟩,⟨⟨(R Z958 u51 51),Z5432,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1974 u118 118),(R (R Z7024 u116 116) u122 122),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7797 u116 116),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3868⟩,⟨⟨(R u96 Z1245 96),Z5731,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2169 74),(R (R Z7342 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3163,Z4639⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4754,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u74 Z1336 74),Z5837,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2227,(R (R (R Z7399 u21 21) u82 82) u85 85),Z2227,Z2227⟩,Z3235⟩,⟨⟨(R u4 Z366 4),Z5062,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R u32 Z1521 32),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2345,(R Z7521 u82 82),Z2345,Z2345⟩,Z3463⟩,⟨⟨(R Z694 u10 10),Z5263,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1765,Z6646,Z1765,Z1765⟩,⟨(R u112 Z2487 112),(R (R Z7663 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3759⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5480,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z2020,(R (R (R Z7113 u21 21) u85 85) u118 118),Z2020,Z2020⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7824 u118 118) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4023⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1397,(R Z6092 u122 122),Z1397,Z1397⟩,⟨(R u48 Z2247 48),(R (R Z7430 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5104,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1573 32),(R (R Z6451 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),(R (R Z7555 u82 82) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3536⟩,⟨⟨Z746,Z5306,Z746,Z746⟩,⟨(R u98 Z1846 98),Z6924,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2693 49),(R (R (R (R Z7679 u21 21) u85 85) u118 118) u122 122),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3810⟩,⟨⟨Z1173,Z5547,Z1173,Z1173⟩,⟨(R u112 Z2058 112),(R (R Z7160 u116 116) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3048 u121 121),Z4247⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4877,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),Z6244,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2285 112),(R (R Z7476 u116 116) u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3339⟩,⟨⟨Z548,Z5147,Z548,Z548⟩,⟨(R u96 Z1607 96),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7575 u21 21) u85 85) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3615⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5380,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z6979 u21 21) u85 85) u122 122),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2796,(R Z7773 u122 122),Z2796,Z2796⟩,Z3854⟩,⟨⟨(R u32 Z1215 32),Z5671,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R Z7318 u82 82),Z2110,Z2110⟩,Z3114,Z4367⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4938,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1487 u21 21),(R (R Z6301 u21 21) u85 85),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2327,(R Z7500 u82 82),Z2327,Z2327⟩,Z3430⟩,⟨⟨Z633,Z5203,Z633,Z633⟩,⟨(R u96 Z1651 96),Z6532,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z7638 u21 21) u85 85) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3672⟩,⟨⟨Z967,Z5436,Z967,Z967⟩,⟨Z1993,(R Z7062 u116 116),Z1993,Z1993⟩,⟨Z2840,Z7802,Z2840,Z2840⟩,Z3875⟩,⟨⟨Z1255,Z5745,Z1255,Z1255⟩,⟨Z2189,Z7370,Z2189,Z2189⟩,Z3176,Z4677⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4763,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1362,Z5865,Z1362,Z1362⟩,⟨Z2231,(R Z7404 u82 82),Z2231,Z2231⟩,Z3251⟩,⟨⟨Z383,Z5066,Z383,Z383⟩,⟨(R u32 Z1533 32),(R (R Z6380 u82 82) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),(R (R Z7534 u82 82) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3488⟩,⟨⟨(R u74 Z703 74),Z5267,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6664 u116 116) u122 122),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2645,(R (R (R Z7667 u21 21) u85 85) u116 116),Z2645,Z2645⟩,Z3763⟩,⟨⟨Z1114,Z5492,Z1114,Z1114⟩,⟨Z2027,(R (R Z7117 u21 21) u85 85),Z2027,Z2027⟩,⟨Z3009,(R (R Z7837 u116 116) u122 122),Z3009,Z3009⟩,Z4081⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4807,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1406,(R (R Z6121 u21 21) u85 85),Z1406,Z1406⟩,⟨(R u48 Z2254 48),Z7435,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3319⟩,⟨⟨Z519,Z5116,Z519,Z519⟩,⟨(R u32 Z1577 32),(R (R Z6460 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),(R (R Z7560 u82 82) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3555⟩,⟨⟨Z763,Z5328,Z763,Z763⟩,⟨Z1885,(R Z6952 u82 82),Z1885,Z1885⟩,⟨Z2738,(R (R Z7683 u21 21) u85 85),Z2738,Z2738⟩,Z3823⟩,⟨⟨(R Z1195 u85 85),Z5581,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2067 112),(R Z7293 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3054,Z4299⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4905,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1445 96),Z6252,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2302,(R Z7482 u118 118),Z2302,Z2302⟩,Z3357⟩,⟨⟨(R Z561 u73 73),Z5167,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1629 32),(R (R (R Z6481 u21 21) u85 85) u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),Z7601,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5399,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1950 u34 34),Z7002,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2809 u51 51),(R Z7777 u118 118),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3858⟩,⟨⟨(R u96 Z1229 96),Z5697,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7334 u21 21) u85 85),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3134,Z4459⟩⟩,⟨⟨⟨Z335,Z4957,Z335,Z335⟩,⟨Z1502,Z6307,Z1502,Z1502⟩,⟨Z2333,(R (R (R Z7505 u21 21) u82 82) u85 85),Z2333,Z2333⟩,Z3439⟩,⟨⟨(R Z644 u9 9),Z5216,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1655 96),Z6594,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),(R (R Z7642 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3701⟩,⟨⟨Z989,Z5440,Z989,Z989⟩,⟨Z2002,(R (R Z7070 u21 21) u85 85),Z2002,Z2002⟩,⟨Z2866,(R Z7807 u116 116),Z2866,Z2866⟩,Z3881⟩,⟨⟨Z1281,Z5764,Z1281,Z1281⟩,⟨Z2204,(R Z7374 u122 122),Z2204,Z2204⟩,Z3184,Z4711⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1307,Z5794,Z1307,Z1307⟩,⟨Z2217,Z7379,Z2217,Z2217⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z350 u69 69),Z5053,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1513 u85 85),Z6333,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2338,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2338,Z2338⟩,Z3452⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5247,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6608 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2479 112),(R (R Z7656 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3710⟩,⟨⟨(R u4 Z999 4),Z5460,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z2013,(R Z7094 u82 82),Z2013,Z2013⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7812 u122 122),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4778,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1376,Z6030,Z1376,Z1376⟩,⟨Z2237,(R (R Z7411 u21 21) u85 85),Z2237,Z2237⟩,Z3262⟩,⟨⟨(R Z405 u68 68),Z5071,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1548 96),Z6408,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),(R (R Z7540 u82 82) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3496⟩,⟨⟨Z724,Z5291,Z724,Z724⟩,⟨(R u67 Z1809 67),Z6696,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7672 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3771⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5521,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2035 48),Z7145,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3025 u51 51) u57 57),Z4197⟩⟩,⟨⟨⟨Z262,Z4820,Z262,Z262⟩,⟨(R u32 Z1418 32),Z6142,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2269 112),(R Z7441 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3326⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5138,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),(R (R Z6465 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R (R Z7567 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3572⟩,⟨⟨Z774,Z5338,Z774,Z774⟩,⟨Z1893,(R (R Z6971 u21 21) u85 85),Z1893,Z1893⟩,⟨(R Z2755 u50 50),(R Z7706 u116 116),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3830⟩,⟨⟨(R Z1200 u85 85),Z5603,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2076 112),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3099 u116 116) u122 122),Z4323⟩⟩,⟨⟨⟨Z309,Z4921,Z309,Z309⟩,⟨(R u96 Z1456 96),Z6278,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,(R Z7492 u82 82),Z2312,Z2312⟩,Z3385⟩,⟨⟨(R Z616 u68 68),Z5185,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1644 96),(R (R Z6490 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),(R Z7612 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3647⟩,⟨⟨(R Z907 u50 50),Z5418,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1959,(R Z7016 u116 116),Z1959,Z1959⟩,⟨Z2823,(R Z7789 u118 118),Z2823,Z2823⟩,Z3863⟩,⟨⟨(R u96 Z1241 96),Z5720,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2164 98),(R (R Z7339 u21 21) u85 85),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R (R Z3156 u117 117) u121 121),Z4575⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4743,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1316,Z5833,Z1316,Z1316⟩,⟨Z2224,(R Z7392 u122 122),Z2224,Z2224⟩,Z3226⟩,⟨⟨(R u4 Z359 4),Z5059,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R Z1518 u85 85),(R (R (R Z6353 u21 21) u82 82) u85 85),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2342,(R (R Z7517 u82 82) u118 118),Z2342,Z2342⟩,Z3458⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5258,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z6622,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u112 Z2483 112),(R (R Z7660 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3735⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5469,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2017,(R (R Z7110 u21 21) u85 85),Z2017,Z2017⟩,⟨Z2965,(R (R Z7820 u116 116) u122 122),Z2965,Z2965⟩,Z3993⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4787,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1386,(R (R Z6055 u21 21) u85 85),Z1386,Z1386⟩,⟨Z2241,(R (R Z7427 u21 21) u85 85),Z2241,Z2241⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5091,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1558 96),Z6448,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),(R (R Z7546 u82 82) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3505⟩,⟨⟨Z739,Z5303,Z739,Z739⟩,⟨Z1826,(R Z6887 u82 82),Z1826,Z1826⟩,⟨(R u49 Z2686 49),(R (R (R Z7676 u21 21) u85 85) u116 116),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3794⟩,⟨⟨Z1165,Z5538,Z1165,Z1165⟩,⟨(R u48 Z2047 48),(R Z7153 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3044,Z4221⟩⟩,⟨⟨⟨Z270,Z4862,Z270,Z270⟩,⟨(R u32 Z1425 32),(R Z6160 u122 122),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),Z7470,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3333⟩,⟨⟨Z545,Z5144,Z545,Z545⟩,⟨(R u96 Z1604 96),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7572 u21 21) u85 85) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3594⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5368,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R (R Z6976 u21 21) u85 85) u116 116),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2787,Z7769,Z2787,Z2787⟩,Z3848⟩,⟨⟨(R u32 Z1209 32),Z5658,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7314 u82 82) u116 116),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3105,Z4355⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4931,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1476,Z6290,Z1476,Z1476⟩,⟨Z2318,(R Z7497 u82 82),Z2318,Z2318⟩,Z3424⟩,⟨⟨Z627,Z5196,Z627,Z627⟩,⟨(R u96 Z1648 96),Z6504,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),(R (R Z7635 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3663⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5433,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1977,(R Z7030 u118 118),Z1977,Z1977⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7798 u118 118),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3869⟩,⟨⟨(R u96 Z1247 96),Z5738,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z7345,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3165,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4757,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u74 Z1339 74),Z5849,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2228,(R Z7400 u82 82),Z2228,Z2228⟩,Z3236⟩,⟨⟨(R u4 Z372 4),Z5063,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u32 Z1522 32),(R Z6360 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2346,(R Z7531 u82 82),Z2346,Z2346⟩,Z3464⟩,⟨⟨Z695,Z5264,Z695,Z695⟩,⟨Z1770,Z6652,Z1770,Z1770⟩,⟨(R u49 Z2500 49),(R (R (R Z7664 u21 21) u85 85) u122 122),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3760⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5483,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨Z2024,(R (R Z7114 u21 21) u85 85),Z2024,Z2024⟩,⟨Z2999,(R Z7825 u118 118),Z2999,Z2999⟩,Z4035⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4802,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1400,Z6094,Z1400,Z1400⟩,⟨(R u48 Z2248 48),(R (R (R Z7431 u21 21) u85 85) u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5107,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1574 32),(R (R Z6452 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R (R Z7556 u82 82) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3540⟩,⟨⟨Z747,Z5309,Z747,Z747⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z6932 u82 82),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u49 Z2698 49),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3813⟩,⟨⟨Z1181,Z5548,Z1181,Z1181⟩,⟨(R u112 Z2061 112),(R Z7161 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3049 u115 115) u121 121),Z4249⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4900,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1432 32),(R (R Z6245 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2286 112),(R Z7478 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3351⟩,⟨⟨(R u67 Z555 67),Z5152,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1608 96),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),(R (R Z7576 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5381,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1924,(R (R Z6980 u21 21) u85 85),Z1924,Z1924⟩,⟨Z2797,Z7774,Z2797,Z2797⟩,Z3855⟩,⟨⟨(R u32 Z1216 32),Z5679,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7319 u82 82),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3115,Z4389⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4940,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R Z1490 u21 21),(R (R Z6302 u21 21) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2328,(R (R (R Z7501 u21 21) u82 82) u85 85),Z2328,Z2328⟩,Z3433⟩,⟨⟨Z634,Z5209,Z634,Z634⟩,⟨(R u96 Z1652 96),Z6570,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),(R (R Z7639 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3675⟩,⟨⟨(R u67 Z968 67),Z5437,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1996,(R Z7065 u122 122),Z1996,Z1996⟩,⟨Z2841,(R (R Z7803 u116 116) u118 118),Z2841,Z2841⟩,Z3878⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5746,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2191,(R Z7371 u116 116),Z2191,Z2191⟩,Z3180,Z4681⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4768,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1368,Z5869,Z1368,Z1368⟩,⟨Z2232,(R (R Z7405 u82 82) u116 116),Z2232,Z2232⟩,Z3254⟩,⟨⟨(R Z400 u68 68),Z5067,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1534 32),(R Z6397 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),(R Z7535 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3489⟩,⟨⟨(R u74 Z704 74),Z5279,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6670 u116 116),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2646,(R (R (R Z7668 u21 21) u85 85) u118 118),Z2646,Z2646⟩,Z3764⟩,⟨⟨(R Z1119 u21 21),Z5499,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2028,(R Z7122 u116 116),Z2028,Z2028⟩,⟨Z3018,(R Z7845 u118 118),Z3018,Z3018⟩,Z4107⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4808,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1407,(R (R Z6122 u21 21) u85 85),Z1407,Z1407⟩,⟨(R u48 Z2255 48),Z7437,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3321⟩,⟨⟨Z522,Z5122,Z522,Z522⟩,⟨(R u32 Z1578 32),(R (R Z6461 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R Z7562 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3559⟩,⟨⟨Z765,Z5330,Z765,Z765⟩,⟨Z1886,(R (R Z6953 u82 82) u116 116),Z1886,Z1886⟩,⟨Z2742,(R (R Z7684 u21 21) u85 85),Z2742,Z2742⟩,Z3825⟩,⟨⟨(R Z1196 u85 85),Z5582,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2070 112),(R (R Z7295 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3067,Z4303⟩⟩,⟨⟨⟨Z300,Z4906,Z300,Z300⟩,⟨(R u96 Z1446 96),(R Z6270 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2305,Z7485,Z2305,Z2305⟩,Z3359⟩,⟨⟨Z565,Z5173,Z565,Z565⟩,⟨(R u32 Z1631 32),(R (R (R Z6484 u21 21) u85 85) u122 122),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2431 112),Z7605,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5412,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1951 98),Z7009,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2810 u51 51),(R Z7783 u116 116),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3859⟩,⟨⟨(R u96 Z1232 96),Z5702,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7335 u21 21) u85 85),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3147,Z4473⟩⟩,⟨⟨⟨Z336,Z4967,Z336,Z336⟩,⟨Z1504,Z6314,Z1504,Z1504⟩,⟨Z2334,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z2334,Z2334⟩,Z3443⟩,⟨⟨Z647,Z5217,Z647,Z647⟩,⟨(R u96 Z1656 96),Z6600,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),(R (R Z7652 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3703⟩,⟨⟨Z990,Z5441,Z990,Z990⟩,⟨Z2004,Z7075,Z2004,Z2004⟩,⟨Z2876,(R Z7808 u118 118),Z2876,Z2876⟩,Z3882⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5765,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2205,Z7375,Z2205,Z2205⟩,Z3194,Z4713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4736,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1311,Z5813,Z1311,Z1311⟩,⟨Z2218,(R Z7384 u116 116),Z2218,Z2218⟩,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨Z353,Z5056,Z353,Z353⟩,⟨(R Z1514 u85 85),(R Z6340 u122 122),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2339,(R (R (R Z7511 u21 21) u82 82) u85 85),Z2339,Z2339⟩,Z3454⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5248,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6612 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2480 112),(R (R (R Z7657 u21 21) u85 85) u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3716⟩,⟨⟨(R u4 Z1005 4),Z5463,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z2014,(R (R Z7095 u21 21) u85 85),Z2014,Z2014⟩,⟨Z2958,(R Z7815 u122 122),Z2958,Z2958⟩,Z3981⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4779,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1377,Z6040,Z1377,Z1377⟩,⟨Z2238,(R (R Z7423 u21 21) u85 85),Z2238,Z2238⟩,Z3264⟩,⟨⟨(R u74 Z498 74),Z5072,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1549 96),(R Z6426 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),(R (R Z7543 u82 82) u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3500⟩,⟨⟨Z735,Z5298,Z735,Z735⟩,⟨(R (R Z1812 u97 97) u115 115),Z6698,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R (R Z7673 u21 21) u85 85) u116 116) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3773⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5522,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2039 48),(R Z7147 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3031,Z4205⟩⟩,⟨⟨⟨Z263,Z4839,Z263,Z263⟩,⟨(R u32 Z1419 32),(R Z6146 u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2273 112),Z7443,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3327⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5140,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),(R (R Z6466 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R (R Z7569 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3575⟩,⟨⟨Z775,Z5348,Z775,Z775⟩,⟨Z1896,(R (R Z6973 u21 21) u85 85),Z1896,Z1896⟩,⟨(R Z2756 u50 50),Z7708,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3831⟩,⟨⟨Z1201,Z5647,Z1201,Z1201⟩,⟨Z2083,(R Z7309 u82 82),Z2083,Z2083⟩,(R (R Z3100 u116 116) u122 122),Z4331⟩⟩,⟨⟨⟨Z310,Z4925,Z310,Z310⟩,⟨(R u96 Z1457 96),(R Z6282 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,(R Z7493 u82 82),Z2313,Z2313⟩,Z3394⟩,⟨⟨Z618,Z5186,Z618,Z618⟩,⟨(R u96 Z1645 96),(R (R Z6491 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R Z7613 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3649⟩,⟨⟨(R Z908 u50 50),Z5425,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u98 Z1963 98),(R Z7017 u118 118),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2833,(R Z7791 u122 122),Z2833,Z2833⟩,Z3864⟩,⟨⟨(R u96 Z1242 96),Z5721,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2166 74),(R (R (R Z7340 u21 21) u85 85) u122 122),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R Z3157 u117 117) u121 121),Z4579⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4751,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1325,Z5834,Z1325,Z1325⟩,⟨Z2225,Z7394,Z2225,Z2225⟩,Z3232⟩,⟨⟨(R u4 Z360 4),Z5060,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨Z1519,(R (R (R Z6354 u21 21) u82 82) u85 85),Z1519,Z1519⟩,⟨Z2343,(R Z7518 u82 82),Z2343,Z2343⟩,Z3460⟩,⟨⟨Z671,Z5260,Z671,Z671⟩,⟨(R u114 (R u98 Z1755 98) 114),Z6624,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u112 Z2484 112),(R (R (R Z7661 u21 21) u85 85) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3756⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5470,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z2018,(R (R Z7111 u21 21) u85 85),Z2018,Z2018⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7821 u116 116),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3999⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4794,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1388,Z6066,Z1388,Z1388⟩,⟨Z2242,(R (R (R Z7428 u21 21) u85 85) u116 116),Z2242,Z2242⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5094,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1560 96),(R (R Z6449 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R Z7548 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3506⟩,⟨⟨Z740,Z5304,Z740,Z740⟩,⟨(R u4 Z1828 4),(R (R Z6889 u21 21) u85 85),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2687 49),(R (R (R Z7677 u21 21) u85 85) u116 116),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3799⟩,⟨⟨Z1167,Z5540,Z1167,Z1167⟩,⟨(R u48 Z2048 48),Z7154,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3046 u115 115) u121 121),Z4241⟩⟩,⟨⟨⟨Z288,Z4868,Z288,Z288⟩,⟨(R u32 Z1426 32),Z6162,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),(R Z7471 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3335⟩,⟨⟨(R u67 Z546 67),Z5145,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1605 96),(R (R (R Z6471 u21 21) u85 85) u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5374,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z6977 u21 21) u85 85) u118 118),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2789,(R Z7770 u116 116),Z2789,Z2789⟩,Z3849⟩,⟨⟨(R u32 Z1210 32),Z5659,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7316 u82 82),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3108,Z4359⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4932,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1482,Z6292,Z1482,Z1482⟩,⟨Z2319,(R (R Z7498 u82 82) u122 122),Z2319,Z2319⟩,Z3427⟩,⟨⟨Z628,Z5197,Z628,Z628⟩,⟨(R u96 Z1649 96),(R Z6524 u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2459 48),(R (R Z7636 u21 21) u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3665⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5434,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1989,(R (R Z7056 u21 21) u85 85),Z1989,Z1989⟩,⟨(R Z2838 u115 115),(R Z7800 u122 122),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3870⟩,⟨⟨Z1250,Z5743,Z1250,Z1250⟩,⟨(R u98 (R u74 Z2177 74) 98),Z7362,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,Z3167,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4760,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R Z1355 u82 82) u122 122),Z5859,(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨Z2229,(R Z7402 u82 82),Z2229,Z2229⟩,Z3248⟩,⟨⟨Z377,Z5064,Z377,Z377⟩,⟨(R u32 Z1523 32),(R Z6372 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2347,(R Z7532 u82 82),Z2347,Z2347⟩,Z3465⟩,⟨⟨(R Z697 u10 10),Z5265,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1787 u3 3),(R (R Z6656 u116 116) u118 118),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u49 Z2501 49),(R (R Z7665 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3761⟩,⟨⟨Z1095,Z5484,Z1095,Z1095⟩,⟨Z2025,(R (R (R Z7115 u21 21) u85 85) u122 122),Z2025,Z2025⟩,⟨Z3005,(R Z7827 u122 122),Z3005,Z3005⟩,Z4039⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4803,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1401,(R Z6116 u82 82),Z1401,Z1401⟩,⟨(R u48 Z2249 48),(R (R Z7432 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z512,Z5109,Z512,Z512⟩,⟨(R u32 Z1575 32),(R (R Z6457 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R (R Z7557 u82 82) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3542⟩,⟨⟨Z748,Z5312,Z748,Z748⟩,⟨Z1871,(R (R Z6934 u21 21) u85 85),Z1871,Z1871⟩,⟨Z2736,(R (R (R Z7681 u21 21) u85 85) u118 118),Z2736,Z2736⟩,Z3820⟩,⟨⟨Z1184,Z5563,Z1184,Z1184⟩,⟨(R u112 Z2064 112),(R Z7166 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3051 u115 115) u121 121),Z4255⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4903,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1440 96),(R (R Z6246 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),(R Z7479 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3352⟩,⟨⟨Z557,Z5157,Z557,Z557⟩,⟨(R u32 Z1627 32),(R (R Z6478 u21 21) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),(R (R Z7577 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5393,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1934,(R (R Z6981 u21 21) u85 85),Z1934,Z1934⟩,⟨Z2807,Z7775,Z2807,Z2807⟩,Z3856⟩,⟨⟨(R u32 Z1218 32),Z5686,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7320 u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3121,Z4415⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4946,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1498,(R (R Z6304 u21 21) u85 85),Z1498,Z1498⟩,⟨Z2329,(R (R (R Z7503 u21 21) u82 82) u85 85),Z2329,Z2329⟩,Z3434⟩,⟨⟨Z638,Z5211,Z638,Z638⟩,⟨(R u96 Z1653 96),Z6574,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7640 u21 21) u85 85) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3680⟩,⟨⟨(R u67 Z979 67),Z5438,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1998,Z7066,Z1998,Z1998⟩,⟨Z2864,(R (R Z7805 u116 116) u122 122),Z2864,Z2864⟩,Z3879⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5748,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2192,(R Z7372 u118 118),Z2192,Z2192⟩,Z3181,Z4685⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z4769,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨Z1371,Z5870,Z1371,Z1371⟩,⟨Z2233,(R Z7407 u82 82),Z2233,Z2233⟩,Z3258⟩,⟨⟨(R Z401 u68 68),Z5068,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u32 Z1535 32),(R (R Z6401 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),(R (R Z7536 u82 82) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3491⟩,⟨⟨(R u74 Z714 74),Z5280,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1796,(R Z6672 u116 116),Z1796,Z1796⟩,⟨Z2647,(R (R Z7669 u21 21) u85 85),Z2647,Z2647⟩,Z3765⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5503,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2029,Z7124,Z2029,Z2029⟩,(R (R Z3020 u51 51) u57 57),Z4109⟩⟩,⟨⟨⟨Z247,Z4809,Z247,Z247⟩,⟨Z1408,(R (R Z6123 u21 21) u85 85),Z1408,Z1408⟩,⟨(R u48 Z2259 48),(R Z7438 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3322⟩,⟨⟨Z531,Z5127,Z531,Z531⟩,⟨(R u32 Z1579 32),(R (R Z6462 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),(R Z7563 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3560⟩,⟨⟨Z771,Z5332,Z771,Z771⟩,⟨Z1887,(R (R Z6959 u21 21) u85 85),Z1887,Z1887⟩,⟨Z2748,(R (R (R Z7685 u21 21) u85 85) u122 122),Z2748,Z2748⟩,Z3827⟩,⟨⟨(R Z1197 u85 85),Z5585,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2071 112),Z7298,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3075,Z4307⟩⟩,⟨⟨⟨Z303,Z4910,Z303,Z303⟩,⟨(R u96 Z1450 96),(R Z6272 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2306,(R Z7487 u122 122),Z2306,Z2306⟩,Z3375⟩,⟨⟨(R Z588 u10 10),Z5178,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1636 32),(R (R Z6485 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2432 112),(R Z7606 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5414,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1954,(R Z7010 u116 116),Z1954,Z1954⟩,⟨(R Z2813 u51 51),(R (R Z7784 u116 116) u122 122),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3860⟩,⟨⟨(R u96 Z1235 96),Z5704,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,(R (R Z7336 u21 21) u85 85),Z2136,Z2136⟩,(R (R Z3152 u117 117) u121 121),Z4501⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5001,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1505,Z6318,Z1505,Z1505⟩,⟨Z2335,(R (R (R (R Z7507 u21 21) u82 82) u85 85) u118 118),Z2335,Z2335⟩,Z3446⟩,⟨⟨Z648,Z5230,Z648,Z648⟩,⟨(R u96 Z1657 96),Z6602,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2476 112),(R (R Z7653 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3704⟩,⟨⟨(R u4 Z992 4),Z5442,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z2006,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2006,Z2006⟩,⟨(R (R Z2887 u116 116) u118 118),(R (R Z7809 u118 118) u122 122),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩,Z3883⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5785,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2209,Z7376,Z2209,Z2209⟩,(R (R Z3205 u118 118) u122 122),Z4723⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1312,Z5816,Z1312,Z1312⟩,⟨Z2219,(R Z7386 u116 116),Z2219,Z2219⟩,Z3211⟩,⟨⟨(R u4 Z354 4),Z5057,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R Z1516 u85 85),Z6342,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2340,(R Z7515 u82 82),Z2340,Z2340⟩,Z3455⟩,⟨⟨(R Z668 u69 69),Z5253,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u98 Z1749 98),(R Z6618 u122 122),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2481 112),(R (R Z7658 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3719⟩,⟨⟨(R u4 Z1009 4),Z5467,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨Z2015,(R (R Z7107 u21 21) u85 85),Z2015,Z2015⟩,⟨Z2959,Z7817,Z2959,Z2959⟩,Z3987⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4784,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1380,(R (R Z6053 u21 21) u85 85),Z1380,Z1380⟩,⟨Z2239,(R (R Z7425 u21 21) u85 85),Z2239,Z2239⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 Z501 74),Z5077,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1556 96),Z6444,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),(R Z7544 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3501⟩,⟨⟨Z736,Z5300,Z736,Z736⟩,⟨Z1818,(R Z6704 u122 122),Z1818,Z1818⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7674 u21 21) u85 85) u116 116),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3774⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5534,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u48 Z2041 48),Z7151,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3032,Z4211⟩⟩,⟨⟨⟨Z267,Z4848,Z267,Z267⟩,⟨(R u32 Z1420 32),(R Z6148 u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2274 112),(R Z7456 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3328⟩,⟨⟨(R u67 Z543 67),Z5142,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1601 96),(R (R Z6468 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R (R Z7570 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3589⟩,⟨⟨Z777,Z5357,Z777,Z777⟩,⟨Z1897,(R (R Z6974 u21 21) u85 85),Z1897,Z1897⟩,⟨(R Z2757 u50 50),Z7710,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3832⟩,⟨⟨(R u32 Z1203 32),Z5649,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,(R Z7311 u82 82),Z2084,Z2084⟩,(R Z3101 u122 122),Z4339⟩⟩,⟨⟨⟨Z316,Z4926,Z316,Z316⟩,⟨(R u96 Z1458 96),(R Z6284 u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,(R Z7494 u82 82),Z2314,Z2314⟩,Z3395⟩,⟨⟨Z621,Z5189,Z621,Z621⟩,⟨(R u96 Z1646 96),(R (R Z6492 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),Z7614,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3651⟩,⟨⟨Z936,Z5431,Z936,Z936⟩,⟨(R u98 Z1968 98),Z7018,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2834 u115 115) u117 117),Z7793,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3866⟩,⟨⟨(R u96 Z1244 96),Z5728,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2167 98),(R (R Z7341 u21 21) u85 85),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3158,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4752,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1333 u10 10),Z5836,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2226,(R Z7398 u82 82),Z2226,Z2226⟩,Z3234⟩,⟨⟨(R u4 Z365 4),Z5061,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨(R u32 Z1520 32),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2344,(R Z7520 u82 82),Z2344,Z2344⟩,Z3462⟩,⟨⟨(R Z692 u10 10),Z5262,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6628,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2485 112),(R (R (R Z7662 u21 21) u85 85) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3758⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5473,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨Z2019,(R (R (R Z7112 u21 21) u85 85) u116 116),Z2019,Z2019⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7822 u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4017⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z4799,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1390,Z6074,Z1390,Z1390⟩,⟨(R u48 Z2243 48),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5100,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1561 96),(R (R Z6450 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R Z7551 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3531⟩,⟨⟨Z743,Z5305,Z743,Z743⟩,⟨(R u98 Z1845 98),(R (R Z6920 u21 21) u85 85),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2692 49),(R (R (R Z7678 u21 21) u85 85) u118 118),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3800⟩,⟨⟨(R Z1172 u21 21),Z5541,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2050 48),(R Z7159 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3047 u115 115) u121 121),Z4243⟩⟩,⟨⟨⟨Z289,Z4870,Z289,Z289⟩,⟨(R u32 Z1430 32),Z6168,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),(R (R Z7474 u116 116) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3337⟩,⟨⟨(R u67 Z547 67),Z5146,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1606 96),(R (R (R Z6472 u21 21) u85 85) u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),(R (R Z7574 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5376,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6978 u21 21) u85 85),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2795,(R Z7771 u118 118),Z2795,Z2795⟩,Z3852⟩,⟨⟨(R u32 Z1212 32),Z5660,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7317 u82 82) u122 122),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3109,Z4363⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4937,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1485,Z6300,Z1485,Z1485⟩,⟨Z2326,(R Z7499 u82 82),Z2326,Z2326⟩,Z3428⟩,⟨⟨Z632,Z5202,Z632,Z632⟩,⟨(R u96 Z1650 96),Z6528,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2463 48),(R (R (R Z7637 u21 21) u85 85) u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3668⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5435,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1990,Z7057,Z1990,Z1990⟩,⟨(R (R Z2839 u115 115) u117 117),Z7801,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3874⟩,⟨⟨Z1254,Z5744,Z1254,Z1254⟩,⟨(R u98 (R u74 Z2180 74) 98),(R Z7364 u116 116),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3175,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4762,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1360,Z5862,Z1360,Z1360⟩,⟨Z2230,(R Z7403 u82 82),Z2230,Z2230⟩,Z3249⟩,⟨⟨Z382,Z5065,Z382,Z382⟩,⟨(R u32 Z1530 32),(R (R Z6378 u82 82) u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2348,(R (R Z7533 u82 82) u116 116),Z2348,Z2348⟩,Z3467⟩,⟨⟨(R u74 Z702 74),Z5266,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6658 u116 116),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7666 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3762⟩,⟨⟨Z1108,Z5491,Z1108,Z1108⟩,⟨Z2026,(R (R Z7116 u21 21) u85 85),Z2026,Z2026⟩,⟨Z3006,Z7828,Z3006,Z3006⟩,Z4043⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4805,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1402,Z6120,Z1402,Z1402⟩,⟨(R u48 Z2253 48),(R (R Z7433 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3317⟩,⟨⟨Z518,Z5110,Z518,Z518⟩,⟨(R u32 Z1576 32),(R (R Z6458 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R (R Z7559 u82 82) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3553⟩,⟨⟨Z749,Z5314,Z749,Z749⟩,⟨Z1873,(R (R (R Z6947 u21 21) u82 82) u85 85),Z1873,Z1873⟩,⟨Z2737,(R (R (R Z7682 u21 21) u85 85) u122 122),Z2737,Z2737⟩,Z3821⟩,⟨⟨Z1192,Z5564,Z1192,Z1192⟩,⟨(R u112 Z2065 112),(R Z7167 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3052,Z4275⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4904,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1444 96),(R (R Z6248 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,(R (R Z7480 u118 118) u122 122),Z2295,Z2295⟩,Z3355⟩,⟨⟨(R u67 Z558 67),Z5160,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1628 32),(R (R Z6480 u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),Z7597,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5394,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1946 u34 34),Z7001,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2808 u51 51),(R Z7776 u116 116),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3857⟩,⟨⟨(R u32 Z1221 32),Z5692,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7332 u21 21) u85 85),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R Z3130 u57 57),Z4457⟩⟩,⟨⟨⟨Z334,Z4953,Z334,Z334⟩,⟨Z1499,Z6305,Z1499,Z1499⟩,⟨Z2332,(R (R (R Z7504 u21 21) u82 82) u85 85),Z2332,Z2332⟩,Z3437⟩,⟨⟨(R Z640 u9 9),Z5213,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1654 96),(R Z6582 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),(R (R Z7641 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3699⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5439,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1999,(R Z7068 u82 82),Z1999,Z1999⟩,⟨Z2865,(R Z7806 u116 116),Z2865,Z2865⟩,Z3880⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5749,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2203,Z7373,Z2203,Z2203⟩,Z3182,Z4709⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z4773,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1374,Z5871,Z1374,Z1374⟩,⟨Z2235,(R (R Z7408 u82 82) u122 122),Z2235,Z2235⟩,Z3260⟩,⟨⟨Z403,Z5069,Z403,Z403⟩,⟨(R u96 Z1546 96),(R (R Z6402 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2359 48),(R Z7537 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3493⟩,⟨⟨(R u74 Z715 74),Z5286,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u67 Z1798 67),(R (R Z6680 u118 118) u122 122),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨Z2648,(R (R (R Z7670 u21 21) u85 85) u122 122),Z2648,Z2648⟩,Z3767⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5505,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2030,Z7126,Z2030,Z2030⟩,(R (R Z3021 u51 51) u57 57),Z4115⟩⟩,⟨⟨⟨Z251,Z4810,Z251,Z251⟩,⟨Z1411,(R (R Z6124 u21 21) u85 85),Z1411,Z1411⟩,⟨(R u48 Z2260 48),(R Z7439 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3323⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5133,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z6463 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,(R (R Z7565 u82 82) u122 122),Z2401,Z2401⟩,Z3561⟩,⟨⟨Z772,Z5336,Z772,Z772⟩,⟨Z1891,Z6963,Z1891,Z1891⟩,⟨Z2749,(R (R (R Z7686 u21 21) u85 85) u122 122),Z2749,Z2749⟩,Z3828⟩,⟨⟨(R Z1198 u85 85),Z5586,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2073 112),(R Z7301 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3077,Z4311⟩⟩,⟨⟨⟨Z304,Z4912,Z304,Z304⟩,⟨(R u96 Z1451 96),(R Z6274 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2308,(R (R (R Z7489 u21 21) u82 82) u85 85),Z2308,Z2308⟩,Z3378⟩,⟨⟨(R u74 Z595 74),Z5183,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1642 32),(R (R Z6486 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),(R Z7607 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3644⟩,⟨⟨Z897,Z5416,Z897,Z897⟩,⟨(R u98 Z1955 98),(R Z7013 u122 122),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2821,(R Z7785 u116 116),Z2821,Z2821⟩,Z3861⟩,⟨⟨(R u96 Z1236 96),Z5706,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2158 u10 10) u34 34),(R (R (R Z7337 u21 21) u85 85) u116 116),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,(R (R Z3153 u117 117) u121 121),Z4507⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5007,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1508,Z6322,Z1508,Z1508⟩,⟨Z2336,(R (R (R Z7508 u21 21) u82 82) u85 85),Z2336,Z2336⟩,Z3447⟩,⟨⟨Z654,Z5236,Z654,Z654⟩,⟨(R u96 Z1658 96),Z6604,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7654 u21 21) u85 85) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3706⟩,⟨⟨Z993,Z5453,Z993,Z993⟩,⟨Z2007,(R Z7088 u82 82),Z2007,Z2007⟩,⟨(R (R Z2888 u116 116) u118 118),(R Z7810 u118 118),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩,Z3884⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5788,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2212,(R Z7377 u116 116),Z2212,Z2212⟩,(R (R Z3206 u118 118) u122 122),Z4727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23051 ok23051)
