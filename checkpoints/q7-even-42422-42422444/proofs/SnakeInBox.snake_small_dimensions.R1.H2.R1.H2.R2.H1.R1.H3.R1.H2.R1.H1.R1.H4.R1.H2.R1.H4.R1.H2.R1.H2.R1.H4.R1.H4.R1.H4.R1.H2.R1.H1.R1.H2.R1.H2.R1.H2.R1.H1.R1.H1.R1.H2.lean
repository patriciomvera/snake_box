import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s10142 : Store4 := (node (node (node (node (node (lf 57349) (lf 9445732885817342951584) (lf 57349) (lf 57349)) (node (lf 119859250970780) (lf 9445872510601273245884) (lf 119859250970780) (lf 119859250970780)) (node (lf 12416622745) (lf 639585920856735752) (lf 12416622745) (lf 12416622745)) (node (lf 14027448519) (lf 675618016410648590) (lf 14027448519) (lf 14027448519))) (node (node (lf 1006706695) (lf 1941739) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 3178773) (lf 1384489) (lf 1384489)) (node (lf 4228341807) (lf 9076897037348888281096) (lf 4228341807) (lf 4228341807)) (node (lf 1089990970819895490) (lf 882786895388786708) (lf 1089990970819895490) (lf 1089990970819895490))) (node (node (lf 5033517067) (lf 16577896691) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 3293509) (lf 25841409253391) (lf 25841409253391)) (node (lf 1613893) (lf 852004) (lf 1613893) (lf 1613893)) (node (lf 9076798002144061571222) (lf 1126007667169984550) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 10182981059645553156100) (lf 136905775538359) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16241868982) (lf 3252619) (lf 16241868982) (lf 16241868982)) (node (lf 114912455614661) (lf 115462277578826) (lf 114912455614661) (lf 114912455614661)) (node (lf 14832853149) (lf 1062958370959196230) (lf 14832853149) (lf 14832853149)))) (node (node (node (lf 1138821) (lf 1990891) (lf 1138821) (lf 1138821)) (node (lf 14832345237) (lf 9445881521099733975230) (lf 14832345237) (lf 14832345237)) (node (lf 1531963) (lf 675614713446580232) (lf 1531963) (lf 1531963)) (node (lf 13893165199) (lf 1098956382188912654) (lf 13893165199) (lf 13893165199))) (node (node (lf 2617368583) (lf 1925323) (lf 2617368583) (lf 2617368583)) (node (lf 11812544648) (lf 3260709) (lf 11812544648) (lf 11812544648)) (node (lf 12819226783) (lf 111060204470286) (lf 12819226783) (lf 12819226783)) (node (lf 46734814781461) (lf 1107966880112754708) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 1400971) (lf 16577880275) (lf 1400971) (lf 1400971)) (node (lf 3288719401) (lf 3293515) (lf 3288719401) (lf 3288719401)) (node (lf 1459212463857246212) (lf 13556596774) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14564384921) (lf 909820590197129258) (lf 14564384921) (lf 14564384921))) (node (node (lf 118209782161559) (lf 1144050111280234678) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058197) (lf 3309947) (lf 12685058197) (lf 12685058197)) (node (lf 1663051) (lf 129756465823826) (lf 1663051) (lf 1663051)) (node (lf 14967070935) (lf 1098989367538286666) (lf 14967070935) (lf 14967070935)))) (node (node (node (lf 2483101701) (lf 16443547845) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627843072142) (lf 2105585) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1532075) (lf 1107960283042988040) (lf 1532075) (lf 1532075)) (node (lf 14027432137) (lf 909805197034340366) (lf 14027432137) (lf 14027432137))) (node (node (lf 110510650499205) (lf 1639378441399271468) (lf 110510650499205) (lf 110510650499205)) (node (lf 1342104577746755594) (lf 3244331) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1564849) (lf 9932423188) (lf 1564849) (lf 1564849)) (node (lf 134704470204565) (lf 82470351716374) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 927828394321764490) (lf 1990867) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879686313) (lf 3277139) (lf 11879686313) (lf 11879686313)) (node (lf 8412670170696942895236) (lf 16375513126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1794139) (lf 1125993373519118378) (lf 1794139) (lf 1794139))) (node (node (lf 13745439023113) (lf 1702428837122097210) (lf 13745439023113) (lf 13745439023113)) (node (lf 16577454263) (lf 1319016) (lf 16577454263) (lf 16577454263)) (node (lf 8043708269824413548682) (lf 16509747304) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 14967038111) (lf 1108000964973756498) (lf 14967038111) (lf 14967038111)))) (node (node (node (lf 4630814725) (lf 974887) (lf 4630814725) (lf 4630814725)) (node (lf 1319057) (lf 3293443) (lf 1319057) (lf 1319057)) (node (lf 4094124085) (lf 9076707886164538376200) (lf 4094124085) (lf 4094124085)) (node (lf 185823237144659) (lf 1098956382189453326) (lf 185823237144659) (lf 185823237144659))) (node (node (lf 900812294652502148) (lf 131957100495022) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1053944578930204810) (lf 3440961) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1614019) (lf 10067181590) (lf 1614019) (lf 1614019)) (node (lf 135804250415303) (lf 909820588183601190) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 936845490254913678) (lf 136905641205941) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12550856885) (lf 3178861) (lf 12550856885) (lf 12550856885)) (node (lf 117661167575234) (lf 115460130095146) (lf 117661167575234) (lf 117661167575234)) (node (lf 16846119123) (lf 9076897070334237114436) (lf 16846119123) (lf 16846119123))) (node (node (lf 7969822190145161576584) (lf 2072701) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639157) (lf 9127116808) (lf 12416639157) (lf 12416639157)) (node (lf 59928551710789) (lf 9076464695083194810382) (lf 59928551710789) (lf 59928551710789)) (lf 1827025)))) (node (node (node (node (lf 90117) (lf 1925349) (lf 90117) (lf 90117)) (node (lf 119859250954378) (lf 2089087) (lf 119859250954378) (lf 119859250954378)) (node (lf 16711622837) (lf 9076437670186895654920) (lf 16711622837) (lf 16711622837)) (node (lf 13893198023) (lf 9224047654872394416142) (lf 13893198023) (lf 13893198023))) (node (node (lf 1543577607) (lf 16846266603) (lf 1543577607) (lf 1543577607)) (node (lf 22542605918217) (lf 3277077) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819325111) (lf 9224479997138087886856) (lf 12819325111) (lf 12819325111)) (node (lf 1089990970954113218) (lf 945837291111497748) (lf 1089990970954113218) (lf 1089990970954113218))) (node (node (lf 1171595) (lf 16846332147) (lf 1171595) (lf 1171595)) (node (lf 11879702699) (lf 3342661) (lf 11879702699) (lf 11879702699)) (node (lf 1459212463857270853) (lf 11408850982) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14564384981) (lf 115455700910118) (lf 14564384981) (lf 14564384981))) (node (node (lf 117110136348821) (lf 1144050661371822294) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 3449251) (lf 1482805) (lf 1482805)) (node (lf 110514274869385) (lf 13556842570) (lf 110514274869385) (lf 110514274869385)) (node (lf 14832804045) (lf 1098987168515031110) (lf 14832804045) (lf 14832804045)))) (node (node (node (lf 13020250244) (lf 133056612303042) (lf 13020250244) (lf 13020250244)) (node (lf 990895282853224596) (lf 2105599) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12685107371) (lf 1107960283042971656) (lf 12685107371) (lf 12685107371)) (node (lf 14027448525) (lf 1107963581577871374) (lf 14027448525) (lf 14027448525))) (node (node (lf 2617434119) (lf 1925291) (lf 2617434119) (lf 2617434119)) (node (lf 12349415560) (lf 3309861) (lf 12349415560) (lf 12349415560)) (node (lf 96718788214909369626001440) (lf 115458251046926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 64327135158293) (lf 9076680871163843870740) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 1663115) (lf 2023667) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 3342667) (lf 11879702701) (lf 11879702701)) (node (lf 112713432342661) (lf 14093533222) (lf 112713432342661) (lf 112713432342661)) (node (lf 14564368585) (lf 945849387216158762) (lf 14564368585) (lf 14564368585))) (node (node (lf 118209782210711) (lf 1153058410315055288) (lf 118209782210711) (lf 118209782210711)) (node (lf 16443154581) (lf 9298140890235679752232) (lf 16443154581) (lf 16443154581)) (node (lf 1486230763086635018) (lf 135254024044626) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 14967070927) (lf 1107996566927245386) (lf 14967070927) (lf 14967070927)))) (node (node (node (lf 4630585349) (lf 974953) (lf 4630585349) (lf 4630585349)) (node (lf 1319071) (lf 3162371) (lf 1319071) (lf 1319071)) (node (lf 16845856939) (lf 765686710423339016) (lf 16845856939) (lf 16845856939)) (node (lf 16174948553) (lf 8707773007988211138574) (lf 16174948553) (lf 16174948553))) (node (node (lf 756688309946753156) (lf 17114685647) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 102816082649227) (lf 3260715) (lf 102816082649227) (lf 102816082649227)) (node (lf 1548473) (lf 9932963860) (lf 1548473) (lf 1548473)) (node (lf 9003002018649834406036) (lf 1107967979624382486) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 927837190414786698) (lf 2007157) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11879686289) (lf 3293523) (lf 11879686289) (lf 11879686289)) (node (lf 1630279) (lf 16509747238) (lf 1630279) (lf 1630279)) (node (lf 67626072694859) (lf 9076689904751377694788) (lf 67626072694859) (lf 67626072694859))) (node (node (lf 84122774184073) (lf 9372081034555501134010) (lf 84122774184073) (lf 84122774184073)) (node (lf 16577388695) (lf 2105448) (lf 16577388695) (lf 16577388695)) (node (lf 8634004080183119200394) (lf 16778215528) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114587343) (lf 1108015258624950376) (lf 17114587343) (lf 17114587343)))) (node (node (node (lf 10000343173) (lf 581671) (lf 10000343173) (lf 10000343173)) (node (lf 1315075283132653572) (lf 3318163) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12685058221) (lf 945830695518486536) (lf 12685058221) (lf 12685058221)) (node (lf 185823505580115) (lf 1107963581578412046) (lf 185823505580115) (lf 185823505580115))) (node (node (lf 1138699) (lf 139653681889454) (lf 1138699) (lf 1138699)) (node (lf 1053944579064422538) (lf 3178821) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1630403) (lf 311332) (lf 1630403) (lf 1630403)) (node (lf 135804116164807) (lf 909834881834975270) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 936845490254913672) (lf 139104664330421) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12483739828) (lf 3285391) (lf 12483739828) (lf 12483739828)) (node (lf 117661570228418) (lf 11409358890) (lf 117661570228418) (lf 117661570228418)) (node (lf 14832853205) (lf 9224480030123436720196) (lf 14832853205) (lf 14832853205))) (node (node (lf 12550643851) (lf 68727732084845) (lf 12550643851) (lf 12550643851)) (node (lf 12416639129) (lf 9127657480) (lf 12416639129) (lf 12416639129)) (node (lf 1062970472298815690) (lf 675618011981463566) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1810649)))) (node (node (node (node (lf 90119) (lf 1990885) (lf 90119) (lf 90119)) (node (lf 119859250970762) (lf 17114816759) (lf 119859250970762) (lf 119859250970762)) (node (lf 12416524441) (lf 666607514191822856) (lf 12416524441) (lf 12416524441)) (node (lf 113813078204559) (lf 909805195020779534) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 2617319431) (lf 15906726059) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 3293461) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292335) (lf 9529769998) (lf 12819292335) (lf 12819292335)) (node (lf 1744981) (lf 81370840088596) (lf 1744981) (lf 1744981))) (node (node (lf 11476787339) (lf 2007283) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 3162443) (lf 11745452175) (lf 11745452175)) (node (lf 1459208065542299652) (lf 13153894438) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14564384969) (lf 882798992432857130) (lf 14564384969) (lf 14564384969))) (node (node (lf 810733705035423876) (lf 1144050661371822262) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 64324987297813) (lf 3187075) (lf 64324987297813) (lf 64324987297813)) (node (lf 119310502125705) (lf 135253487173706) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980353237) (lf 945866979402203210) (lf 16980353237) (lf 16980353237)))) (node (node (node (lf 1089541) (lf 16443613413) (lf 1089541) (lf 1089541)) (node (lf 10671546511) (lf 2105597) (lf 10671546511) (lf 10671546511)) (node (lf 16845873339) (lf 945830694041731080) (lf 16845873339) (lf 16845873339)) (node (lf 14027448521) (lf 765690008958222350) (lf 14027448521) (lf 14027448521))) (node (node (lf 4765048839) (lf 16846250155) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 3326245) (lf 1400875) (lf 1400875)) (node (lf 1564861) (lf 9530310670) (lf 1564861) (lf 1564861)) (node (lf 119311307415701) (lf 1107966880113295380) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 113809185431691) (lf 16846315731) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879702673) (lf 3162451) (lf 11879702673) (lf 11879702673)) (node (lf 7822338331541218279556) (lf 852006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14564368537) (lf 1098971775352242218) (lf 14564368537) (lf 14564368537))) (node (node (lf 117659959230615) (lf 1153058410180837560) (lf 117659959230615) (lf 117659959230615)) (node (lf 1098981675520925844) (lf 1318950) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1486237360156401674) (lf 15838576744) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 14967070879) (lf 9076897073632771997770) (lf 14967070879) (lf 14967070879)))) (node (node (node (lf 2483200005) (lf 860231) (lf 2483200005) (lf 2483200005)) (node (lf 1319069) (lf 3227907) (lf 1319069) (lf 1319069)) (node (lf 2056379) (lf 891787499989942280) (lf 2056379) (lf 2056379)) (node (lf 14027399313) (lf 9076707889463073259534) (lf 14027399313) (lf 14027399313))) (node (node (lf 900803498022609028) (lf 139654084772046) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1053944579064430763) (lf 3309867) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1515697) (lf 135249863294996) (lf 1515697) (lf 1515697)) (node (lf 1761367) (lf 1125982378402299926) (lf 1761367) (lf 1761367))) (node (node (lf 927837191354310794) (lf 1675405039931916340) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11879653521) (lf 3318163) (lf 11879653521) (lf 11879653521)) (node (lf 118211393167559) (lf 16778215462) (lf 118211393167559) (lf 118211393167559)) (node (lf 138003542139091) (lf 909834883848290372) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 101715094462601) (lf 9298289549712696230074) (lf 101715094462601) (lf 101715094462601)) (node (lf 1107989974287310998) (lf 6979633185) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8634058124478159274122) (lf 137455463252086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1827037) (lf 1126029657402867816) (lf 1827037) (lf 1827037)))) (node (node (node (lf 13221568645) (lf 1612353544764571686) (lf 13221568645) (lf 13221568645)) (node (lf 1315079681179164676) (lf 3326211) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 16980091061) (lf 1062924286098735112) (lf 16980091061) (lf 16980091061)) (node (lf 185823505596499) (lf 9224480000436622770190) (lf 185823505596499) (lf 185823505596499))) (node (node (lf 2885804043) (lf 16174948529) (lf 2885804043) (lf 2885804043)) (node (lf 1417261) (lf 3227973) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 13288128548) (lf 1663171) (lf 1663171)) (node (lf 135804653068487) (lf 945863679390810150) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 1220629) (lf 9298262528114529304756) (lf 1220629) (lf 1220629)) (node (lf 16241836212) (lf 3178869) (lf 16241836212) (lf 16241836212)) (node (lf 1646665) (lf 13154189380) (lf 1646665) (lf 1646665)) (node (lf 14832853197) (lf 909835983359918150) (lf 14832853197) (lf 14832853197))) (node (node (lf 14698373277) (lf 139105067180221) (lf 14698373277) (lf 14698373277)) (node (lf 16711622839) (lf 5534662808028219293704) (lf 16711622839) (lf 16711622839)) (node (lf 1695823) (lf 7453160223793056235534) (lf 1695823) (lf 1695823)) (lf 1810641)))) (node (node (node (node (lf 141837671120900) (lf 1876163) (lf 141837671120900) (lf 141837671120900)) (node (lf 1286173) (lf 17114783935) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 9076464691784659927048) (lf 16711622809) (lf 16711622809)) (node (lf 14966972615) (lf 78072305205262) (lf 14966972615) (lf 14966972615))) (node (node (lf 1543626759) (lf 2056427) (lf 1543626759) (lf 1543626759)) (node (lf 12349472937) (lf 3178789) (lf 12349472937) (lf 12349472937)) (node (lf 12819292319) (lf 93468018163726) (lf 12819292319) (lf 12819292319)) (node (lf 64327135158341) (lf 1062930883167961108) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 13624270987) (lf 16846348531) (lf 13624270987) (lf 13624270987)) (node (lf 855780697969082510) (lf 3244363) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1459212463588810756) (lf 13288128550) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16711885015) (lf 891806191687614506) (lf 16711885015) (lf 16711885015))) (node (node (lf 954862087519248516) (lf 1117028513516011702) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416622741) (lf 3277179) (lf 12416622741) (lf 12416622741)) (node (lf 119310502109321) (lf 14093713490) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980353181) (lf 1062960569982451786) (lf 16980353181) (lf 16980353181)))) (node (node (node (lf 1409359877) (lf 15906676933) (lf 1409359877) (lf 1409359877)) (node (lf 14966579343) (lf 2105593) (lf 14966579343) (lf 14966579343)) (node (lf 12819325099) (lf 74773770321928) (lf 12819325099) (lf 12819325099)) (node (lf 14027448465) (lf 9076680867865308987406) (lf 14027448465) (lf 14027448465))) (node (node (lf 1122313) (lf 1941613) (lf 1122313) (lf 1122313)) (node (lf 1342097980676988938) (lf 3162411) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1564857) (lf 135249460641806) (lf 1564857) (lf 1564857)) (node (lf 121510330671253) (lf 945838390623125526) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 113811198828687) (lf 2056435) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686383) (lf 3227987) (lf 16174686383) (lf 16174686383)) (node (lf 8412634141899923931268) (lf 15838576678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711884953) (lf 1107978974741200938) (lf 16711884953) (lf 16711884953))) (node (node (lf 1253401) (lf 1702429936701104218) (lf 1253401) (lf 1253401)) (node (lf 16577405111) (lf 2105382) (lf 16577405111) (lf 16577405111)) (node (lf 1486237360290619402) (lf 16375513192) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 14967038159) (lf 1098993765584797778) (lf 14967038159) (lf 14967038159)))) (node (node (node (lf 4630683653) (lf 860199) (lf 4630683653) (lf 4630683653)) (node (lf 1319065) (lf 3260675) (lf 1319065) (lf 1319065)) (node (lf 16845856939) (lf 909801898499457032) (lf 16845856939) (lf 16845856939)) (node (lf 16174948497) (lf 9076743918260092289038) (lf 16174948497) (lf 16174948497))) (node (node (lf 900812294115631236) (lf 139654084772014) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1053937981860438154) (lf 3350935) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 9445588753034933305504) (lf 10066640918) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 119311441748167) (lf 891795196571336726) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 936836693155233928) (lf 1675407238955171892) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16174686353) (lf 3424615) (lf 16174686353) (lf 16174686353)) (node (lf 113263121064130) (lf 111062083518506) (lf 113263121064130) (lf 113263121064130)) (node (lf 14832853195) (lf 9076707919149887209540) (lf 14832853195) (lf 14832853195))) (node (node (lf 7969822190145161576596) (lf 9372076526007534436538) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825639465) (lf 8657895462) (lf 3825639465) (lf 3825639465)) (node (lf 1679437) (lf 5534689832924518449166) (lf 1679437) (lf 1679437)) (lf 1827033))) (node (node (node (lf 13221666949) (lf 66527500509225) (lf 13221666949) (lf 13221666949)) (node (lf 1315079681447600132) (lf 3350935) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 16980091037) (lf 1107960283043528712) (lf 16980091037) (lf 16980091037)) (node (lf 1089988771796639938) (lf 1107966880112738324) (lf 1089988771796639938) (lf 1089988771796639938))) (node (node (lf 5033287691) (lf 1153054011597390000) (lf 5033287691) (lf 5033287691)) (node (lf 59926403964965) (lf 3260741) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728707) (lf 14093533220) (lf 1728707) (lf 1728707)) (node (lf 135804116066455) (lf 1107993268392067110) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 10182981059645284720644) (lf 2023543) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16241868980) (lf 3309941) (lf 16241868980) (lf 16241868980)) (node (lf 57729259970569) (lf 13288407110) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980353243) (lf 945864780378947654) (lf 16980353243) (lf 16980353243))) (node (node (lf 102265185861770) (lf 9445872513900345131196) (lf 102265185861770) (lf 102265185861770)) (node (lf 12416622761) (lf 639585916427550728) (lf 12416622761) (lf 12416622761)) (node (lf 114912858300615) (lf 7748308128972945932302) (lf 114912858300615) (lf 114912858300615)) (lf 1777873)))))
set_option maxRecDepth 524288 in
private def p10142 : Prog := (q (q (ReplayFast.packedGroup 6 0xea60ae8438845306a411483a583a605f42194291830a056a11fc03d047d09c613c8270846709a4119815a80270a441d240078026001a1c5c03f064908a600b81a90551075e10c83f0817708ac05d417183ae05c204ac22901290e1e0df8424847f00a411f4385840a06fc133429184260ea2057c0bf015d021e0c1815a80c3021c030423f853208fa0a1c1790082050a11ec217068d05960dc8164844b08d4112823d05210dbe1f3820d07d101be00a806e855b08341b7418f81aa063a12bc011070908fe15a8238834710a412b406f81ca0fe202fc06f00bd059e0d68167047d01c600a807101ca06ac052805f03461102082c1ab055900de0828036870b008c153c3fb083d08961018285044a08d2003c1fd0046001a136c43b028d043e1028203021e038409280ba8237042c08d80b88207040c136419f8032067a12ac0f30831087e09280ca836f08140db416582ca05620dbc1b7039604fa094c1290121067e15382bb033e02740a3821f04a90bc6178821904260e1a178c38b042e0e6a176c1db0401025e1c28217072101e608880de80cb019403c8066812b060c049c093012a025a156c297033506ce0c581b2826b084400f81b102a102ae1288174815302ac09a80a88483091c22641cf80920ab2083c107039d07f6009815f028d04160828076831f063c02c41b383fa07fc0c6814f029a08440d940c7824a031a110c221048109de1428276833b06740b642a982ae056c0ae81b504c908e601e842c81a708ac11c405b81a6016a135c159031a056a04fc40b013d0906120843e847f00740a6417b83ba05ea116c0df01f203820d1c1a30551044e11680c502250786178821705d905260d481488007000c11f403983c2022a019c039006607140ca82008397072c0e1815884cb0664204814684c3055c0ad81c1838a070211fc1a70291089611d80cf047d02560ab815b03d202520f8c0490171078e0f18200838f099413481c704d905be0e9816e812b071404a416f82de0676207819c824f089410540fd81fa09ac1368261087d01ae093806b03e202420a4c149089f10240cd444d850a098a225c24f01bd0bbe07e826c839f073c13640cb85de032a04ac2ef0129034617780d084030bbc10042f385aa066a08bc22d022e02e2177c2f3042e0bba221c16f02fa110c0ad44278086109a224c0bf0561111e08880e0888300542204445834e051a221c1b503391106072809c858b0064162443f841a082a21ec221041510e615d8146859f06d414942c78062016a15ec1d30339044e0248112855b044405d426b81fa09aa12dc0cd00b1015602a8051026f033402d40b1858e02c2065c11b019604da0efc27704e6077c21c42438486096c13a416b82f20d120a1c143057a0ab40b5817d059e056a0a1c14302ba0564167c1b5059d10ee0cc82a582ba06d40ac429582f205220a2c295028a0ab415241818302058221cc11d050109360ec824d034110c60ab843102b110de0b18158854b0a940b5443582120202167c199059e0b3415682bb02d60a940a14145800e0512219c16f081e066a14ec227053910c60c381c0885f06ac0cc416182c2055a171c0a305c50b5e00882d6803701cc00d8038800f0aec003442b843210aa216c0c1015d10860108298883f02fc172441d81d60a3a172c0a505c7004404d42dd82de06d40be815a85630a5400382b1054e0a36058809f02120a3216dc157059e05f4156816e85af008c14c42d5880e0aaa15bc18902ad0a960ae817d02ad0a8e00c835c853b04e4121841e8527069c0cc428f849e045406f428d81c6037a145c01d084103fe00e841c81a303fc0684099856e026210ec2d5054905ce171817283470b6c151419f85ca0b720b9c2d70439001e149800681330a74003405b8132016a02bc09900ad053e09c814e80b3026402c4093827a05ca048c0930121053609c814c827f04fc0cf4159827605620abc13b02ad068609f81a082eb04fc0d14097827a05d203bc09700ed05c609e817085030a34140426d851e09b2135c28f04d50a26145828884ff0a3413f4069812e01a2215c213069910a613c8274884f023402844258312056a1ffc04307fd0b9e16d82e687ff023402a419180820ffa04ac19103ba0802045c095011501a603480fb039201da211c01f001510860b18038883f0844105441d82c600da15cc045001504ae15c812a808f011c005441b8036002a14fc01902920b0c14f809e85830b541604419849e045407042d1833a0a5e00382d105b60a5a20bc04300150fde07283f6882b074c0cd407b80f6002a148c291082908fe148823e82a304e40a84415832608fa068c11b01a204da0e6c13b001501e60e6807887ff05ac1ff80b08827083c1054079812e01e2208c19b02da103e15682ce881b08ac10542d3849e0b4a201c22b0227044c05d42d3844e082a11ac285044e08d20adc13b02b50a6e0cd82d304ae0a6c16f42d985ca0b62170c40302dd0a5614a8006858f0ad414cc00705360a62156c2e1058d0a7e14f82ac88170a9c157440985760b321fcc00707f2027a150c2e50541101e16a82d2880b0b6c16842a785ca0a9a201c007058e0b8414a44018032026a162c2c502890ffe15a82c985aa0b22162c2c505770b9415d43fd813a0fee00383f9854e0b9414943f7802a027a158c2e10561) (q (ReplayFast.packedGroup 6 0x85c04f8115049e04f4060821b019e0f840d682270202094c0ef8219050a0fca09ec1c300f20a3c07184190052085c04f803f022a086409e83ce813f0f9c1e4809f0379018e03181bf083200a401f811500f203e409ec28504ee031c0e8823881f3085c0cd40638386018c10d828f01c604541278223045e085c1f283dd035a060c1b783d5034e08641f58285027a09da06cc1390371033e057809f817e027a031c1d904860a3c20c811500c6036407c80ed04fa033a0f2c1c303c3086414d41dd83be037a042c24703cd01ee03d808483af093c0f341d584320e520e1c21b02b606ea0dfc217065906f606082348377085c1af41b9803a002a0dbc20f02c9051e0b18437028e055a0d1c13b0879067e010803f0595056609d8158833300940ea419783520a520bac1b9035903ce0df80f302ea06da0c1c139041e10f20b2c01d086e058c0f0815682b309140f2410f836a0af2052c0290531021600e816302b202940de81c280ff02fc11f4037837e043c0db4035806e00d201cc07f0072021204ac0950775051e0da817d02dd047613182ef04d103361b4811d067d015e0de805680a3105c02183ff00a2033416341358022065a08fc1630269047605f83588217068c0eb83c28207084c18740fd842e0c6a077c04100220a9a05ac0eb04a102561e081d30779024e0ee81e8810f080c11b80d303e60a22036c2050406042c05a404d800e0cec2168007812604740dd8007023a083c0fc8092800f0804049811d044a001c10b80ef0695001e00c820d02a6081c10181a7042e01b40038165020603f4043815d056e05640ab8325036a060c0138199009a0d22043c1a70032051c13282bf023e06d4202809504820d2420a8354800f069c17c819f000e0a4c0da8425064a00fc0438348833f0b3415d821703fa0be208fc03b05860264013811e8207069c10280dd01c6040c0cf8267059a0b3a036c25f066e03cc036404d807e0a5a00dc04d003501ce16084070876051a026c15704e601cc026818e83bb084c0ee42258126085c1128352823b047404942258426024a100c093042e08541a341f9842e0d120ddc20d074901b61068353066e01b41a341a384260daa08ec217069d0366127822704e9033e06c811d019d019e0758066833708641b8410f81e601b2049c10f06be0db4107835d01260d8c0dd83670202069c1a0801901f60d6c020819b03a2074c1b981a304b20b7a0cdc19b059a0ea416d41bb837607a61b88219069906ee08780ef06bd043e10d834c8127080c0c1804b012503be0dd80ee82030ab41b640fb840a080c024810f0171034610280fb0202037205ac0b501a2037a08fc04306490276072809c80bf005421b81b500bd041e0b182b681430284015811e814302841bd802505f90286014802703d1017e0d580e5085e041c16680a10542017c145410788820b54217406d837e0e14083806c83d30084184411f804e008c17f40d7823e035a0dcc2b70312089204ec09d05ae0aaa0d9c17d005606e20b0c217078902960d98160813b0294008809c80ab07e402a407b82c601ea0d8c1ab047502be02080ae80cf06c403341478032051a09fc249027d06e602082e081ab04e42114033806600d202bc1b9040100ce10081c900b2015c06a803283bb085c1a940cb83ba07a410040b9809204440e780cb017106de09d80f3049606dc105424383b209341478115044e090a12cc2c1080e09b211dc2f307ed036e08880da846b00f4057407380e607aa119c011084107ae004803483b70d0c0e5c21706b505fe0bf8160832b05e4162816c831b06340ca805083470814101828f022a038c0d14175840a099c12c80dc80f710dc03d815682b7012c04a40c7844e08d4063823a827f06ec0ba813f02b609ac0f581db039608020dbc2090465062e1a38151842a0d320a7c34d04260d4a03dc1ef029d019e09c801f04a201ec033414f803e053c0a8818b021903be10281b702e9032e06f822d019501e61278049083203bc03c42e3849610f2168c21b0679018e0ec841900c60a3a140c041069109de123822704ed07860f7814f0316070e0f081c2821b078408640ef83c203ba049c1e1012500ce0f080328197078406540d183c20342100c1e10401000e00181a7082106de0f0815b03d609ac09f81b705d9023e079843880ab010c047805484f300740234127841a049a0a4c1d3029108e60be82e0843f005416841e7844604e420941e5841a10f2093c245024d075600880a307f906b609d82d2834300841fd82e4832f009413c412385c6102c11c4117880e0b24221410d835a06bc10040d984fe0a040ea81e50341033e086844a818f033c06340d783ce0a0205dc125024602ea055c19701ad018e06c80ab0342018c0408083008601aa077c0f9022e087c20140e781de039c06e4251848a037a0d0c251034110e612580e084df092c20640d781ae01620f1c1d304dd070e0a8814f0386078a219c1b502ba099204ac1e1012910b610b834088530d0410b833a8837085c17d423d847a0d7a14dc21707d509e61fd82e284e704ec20d413d84e6074413c829a808f04f4023440f830a055a132c01904c90a560e9844f052910260d382a8853300fc14c43f1842e0d9a1f4c21706c50e9610b835085530e9415442dd83a60b2e04c82d105960b72136c1a704d9) (ReplayFast.packedGroup 6 0x642008c03b02a100362148093016200ec17c834d042a0d1c01d819b02b60d2400183430502004400680ef069d003601d8085001902be01d8003015d02c601d809a813f027c057c03b0685027e0b08342813302dc11e821b013101e610d815080a306a4154400382a2000a00bc011002a019c182400d85ba0d52001c34702760124005800d013201441a48079013e000c093835100620e2c074400380a20d2404f8345022201e41aa80d900a20d2404d81d3002e000c1a880b50661027e1a3813b0092002c00e80510692026c03c835503a6003417c819f064a00c41a3409b8696026605b818a80db0c4416b83b280a30544036404b80960142019c1c50065002600480b8811b01340674055825e015203fc09f01cd004e046801280a3055409b403383ee00ca017c15b0691008e0178037069a044c19b801102760104011809905860144125834503060d3a028c01102be1114028402f816e010401b802f0786095c1d7402f806e02fc12f8011005e054c02080df05ee0bd41d880d500460aac15a80b107f2026c057811901ee05cc03f40df806e02fc1178041083e037c12b82ab064a101c0ba8425021e0ed2031c42b077d01360318153012e0132031c06302a20136111822f068e04ec0498247009a082a076c03b01d903e60bc819d054a065202ac24b00a903a61a5834508120d52070c25d021209c200bc01702910356003804105ae0be2064c0d502fe061407440ad868602fc1a7407f824203240954027804e00ac192407b8732085c1c4406d82b60d1a031c06305a100960368031042e00941e8406d805200ac1c1803701c1014609f834e800f014c216802501f200640ad80ad00f6085c10c806300a2001c1b2832f06ea074c0d6400782a6092c196807f000d0146056807b016e04ec1958361005208fc0a280cd00a201b207cc15b015a01ec07c821702a604d405f80930496001a07cc10302b6085c1ae82fb065a10dc01481b501f10096029815b00a610b40128153056e0574081821700c60472012c42d0202014c10b8425036a040c01280f980c603e41ae836306e600ec0e9821f06650406029815b085a014c080810d042e018c0a982b702ba047607c809306c60dcc12581d3032a001a086c21708360adc0b1835c8203040c02940f980820fa2045c1f503da022c04140f1822207c2041c1110092020a073c21904360f4a028c2e306d5010e0218050811b0864073405581e20a1c0e34009801202dc0c482b7084a014402a81c080a3023409d82b703120142079c03f065d03360bc804c8173010c0e6409f8432056c1eb407b80f602e201dc03b012f018c214403b807602dc029408f84de042a01dc09f007501ae01f8134807700ec107813905c603e201dc03b00a7086c0dd403b82b6072c1f8842900a6058c139803b042e10dc0ab81b502fa07bc047818900d5023e1fa816f07cd01ae05f817d02c6007c0c0806b021a04240a6817703220d8a035c163003e06040ab816b086e061c1258057021a02240a6817b00d5014e00f8139082e10a4029808f006e0332047c0f30142085c1fa83e7063a004416e4053885202fc029821704320bc4091831e80a710a402980bf042e025c091831680a710a405f8041042e10a4033815300a6023a079c041007a0e4a05cc0b906ad038610c839c81bf00440d040d9828203ca007c171001d02a607080d880fb04041a2407b807a068a032c0b700f5014e214803f00a6092c08e83d107960f1c1e6803704f601940a3831280cb074c01f801f005e028c0cc80a900ca038c175807d01bd04761258429007e02fc0de8135056a0abc15982c9080e0b641738373029605dc0b683e307be0c5413d82bd02ce078c0da8283023905b61b382bd036a10dc17d414b829605b413d81d307dd03161228211018906ce1088164819f089c1428115019d06b601482ca834f08ac022c24b0089068e020832882e300540088306829702fc118413782fe052c0b8805681d304dc1ff40d7848a0112032c0d704fe03a40324137826e109a0cdc02300420c941c38336832700c4178418d835210ca0b5c163003604f2053c0a701fd04f600e8163016e10dc09e8156827f08841a8413d83de10c40ff8032824b074c08b4113816e0d2a019c1c903f600ca083c03f0655040e05b83f08203006419d40f382d60d3a073c21707590386020834281b30a041dc4081801a002a035c0e100d60202069c1030621003e185800f073d01f603e8064819b085c10c83f2818b04ec20640b9807e010419340b7827e024a036c0ad0199016e096806c80a7092c0734031845600c2022c447017204940e7403182760ae40c482b7008a03140698053016e064c018805a819f093c0ee4051831a0142031c0630226033c06c821700c6086c008835f020e0bea067c0cf0386072c10b8363043600ac020824f0892085c00340d9819e085c10d80d9049e00ac151835b00821124003c35f06da001c0d140d983860d8a067c21b019d035602180d8819f03e410b80cf006e0ce2067c255076d00de0798036818f010c06a4051811a0142060c1a7053d027e02480d4811f04d41804063842e0a3c08a824f00c60a8c0eb8219044e0a740ef828506e1018e031809f042e070c08a841900f20e441c6842b0736023c14282770702031c0e881b2813f070c03c828f01c6))) (q (ReplayFast.packedGroup 5 0x51200bc017013203f400140178006025c00b800d00f2086411e813b003603ec010802306060c8c01f8228804704ec137402184de0c1a00dc079047a03ec0ad8079047a04ec001821904de0c6200bc079002700c411e400983b608ac03c823d008a064c0018429014601140068219042e03c405e840105560794214808907590006008815b0002006c00b800902b20d42004c001010a006c1a4804100260d54004807d0812026a000c003068600041a7820f0692059417c8023029d006e1a480850082004c1aa809b068a005600a8050802f000400683a680270004026834e801300341d040018132015c0008079047a056c00481d1012a045413b8062801302640428057000200341d083bd017e01e411e815b0692010403e81b1022e0d4412280908003002400d8055069202140008351017e02341aa81d30362014a004c079047a004c19282b702c60022009c01b010a01e411e800106a2005c00680210556004c02f823301a50086006800106a2021405f83f70025006e04c808500f208f40008351002e02fc049809900ba042c01b83af003601bc0b182b7004d006e04c830d075e0e8c04e83c2802f006c01e809b06920c94063804304f20cdc19882f900e20d32000c079047a02140008017003600f41a48325008e103c0258290802f084403c823d0002019400b8085017e09140488407006e026c09c82b10142056c16984250692043c1aa400180ce000400a8012800301e411e802f048a000403c823d010a02fc0208091036610ac036400180f200040108324808703241404021808608f2000c001010a00f4122821100f208f405f8165002e0ac2000c099010a00f4122821100f208f409c80bf0002008404881b3061a056c1698349024a0d5202bc003068600341988079047a01cc1aa809b028201f402b4073801a026c05f814100fa093c03c823d066206a40a18349013e0c9401e80730121027e207818d0521024e00683a281230aac15a828c81130054052408580060d0a02bc197005d014e0068330803705a400180a8801b0034003801b0396003600d8343067601541a4804101360034029807d0022015c127824506aa10241a840578022006c029809b00aa015c1a48041001a01f407c811705d20d3c0268355055210240d2835101d602d410680e080af0d240e98355083a0a3c026835101c602b406c80c080ab056c0084053801a0d1400d8007013d007e02283da803708ac02280928023014c0c5400d807600441a38429001a00ec001801f023e10dc0b181b702b60adc056801b0302055c1a480af006604f402b817d030e01540d78089012205340bb80cb086a) (q (ReplayFast.packedGroup 4 0x864024804501ae007c007807f071e0eac1ec81d3005200fc082400f82760202005c1db000600ec008813b012e00c4062800f02ca10dc00e81630302002c0ab80330026005407f828b00b202ac0688077026200dc0434015840a0074001803b00b6063c0f5803500ea01a407680dc8027007409d800b030205941028031018602cc12d822d014d003e0ed80110012000c10b821900620314115803b02b60114078800f017a0eb400182190852004c03d832100d60fb2009c0e503560fdc0d882ab03a208740308082801302640ed8011027603ec047400583b6002400280190851001604c8003012e005c002802d005208f4009800d0432006c2148031004a0e5c00a83788037000c006802d047a00a401580370042006c018837680430264018837e8037000c016823d000a025c21480150049004e0018017005a08f4014802b00aa004c1be803703a9004e0018017005a004a00bc42900aa005c03c823d0036008c01080370006025c0018219001a0cd41ba8015006203ca011c021006e07840014021834e012413980210412008c0968133023603d406d40238132008410481cf0222012401c808b0252013c130402182220124010401b803608f2010c447045a02ec07a401b8132000c10b83e50132000c10c813b06d600c41378107019a) (ReplayFast.packedGroup 1 0x2001c0014001800210a2001c00503b6000c04b8011001608ac0188009001a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10142 : (runProg 5 (evenMask 217) (s10142,get4 s10142 0) p10142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h57 h67 h70 h73 h77 h82 h83 h89 h116 h119
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s10142 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u112 Z2487 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u77 (R Z667 u73 73) 77),Z3210,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1451 96),(R Z6742 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u119 Z2009 119),(R Z7062 u116 116),(R u119 Z2009 119),(R u119 Z2009 119)⟩⟩,⟨⟨(R u1 Z89 1),(R u119 (R u113 Z2708 113) 119),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,Z3412,Z989,Z989⟩,⟨(R u32 Z1574 32),Z6881,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2134 u73 73),(R Z7217 u83 83),(R Z2134 u73 73),(R Z2134 u73 73)⟩⟩,⟨⟨(R u1 Z213 1),(R u113 Z2921 113),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1160,Z3639,Z1160,Z1160⟩,⟨Z1712,(R (R (R (R Z6953 u6 6) u70 70) u82 82) u116 116),Z1712,Z1712⟩,⟨Z2238,(R Z7596 u83 83),Z2238,Z2238⟩⟩,⟨⟨(R Z484 u9 9),Z3029,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z3854,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z1845,(R (R Z7009 u6 6) u70 70),Z1845,Z1845⟩,⟨(R u112 Z2378 112),(R Z7782 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u113 Z2515 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u77 Z704 77),Z3260,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1466,(R Z6766 u83 83),Z1466,Z1466⟩,⟨(R u119 Z2022 119),(R Z7104 u83 83),(R u119 Z2022 119),(R u119 Z2022 119)⟩⟩,⟨⟨(R u1 Z100 1),(R u119 (R u113 Z2719 113) 119),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z3493,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R u96 Z1606 96),(R (R Z6893 u6 6) u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2145,(R Z7225 u83 83),Z2145,Z2145⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R u113 Z2933 113),(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u32 Z1206 32),Z3668,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R (R Z6963 u6 6) u70 70) u83 83),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2275 112),(R Z7661 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨Z548,(R Z3051 u115 115),Z548,Z548⟩,⟨(R u89 Z1339 89),Z3871,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z1871,(R (R Z7017 u6 6) u70 70),Z1871,Z1871⟩,⟨(R u112 Z2428 112),(R Z7805 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u113 Z2556 113),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z775,(R u112 (R u96 Z3310 96) 112),Z775,Z775⟩,⟨(R u89 (R u77 Z1509 77) 89),(R Z6816 u83 83),(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u112 Z2067 112),(R Z7146 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨Z180,(R (R Z2759 u50 50) u53 53),Z180,Z180⟩,⟨(R (R Z1067 u17 17) u53 53),Z3521,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u96 Z1645 96),(R (R (R Z6904 u6 6) u70 70) u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2182,(R (R Z7326 u83 83) u116 116),Z2182,Z2182⟩⟩,⟨⟨(R Z348 u67 67),(R u113 (R u89 Z2939 89) 113),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1238 96),Z3703,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1762,(R (R (R Z6968 u6 6) u70 70) u83 83),Z1762,Z1762⟩,⟨Z2295,(R Z7677 u116 116),Z2295,Z2295⟩⟩,⟨⟨Z567,(R (R Z3130 u53 53) u57 57),Z567,Z567⟩,⟨(R u89 Z1399 89),(R (R (R Z6078 u6 6) u70 70) u116 116),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z1919,(R (R (R Z7025 u6 6) u70 70) u116 116),Z1919,Z1919⟩,⟨(R u112 Z2434 112),(R Z7821 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u51 (R u49 Z2590 49) 51),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z3325,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1520 32),Z6861,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7160 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩⟩,⟨⟨(R Z191 u67 67),(R u119 (R Z2836 u115 115) 119),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1093 u81 81),Z3616,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6926 u6 6) u70 70) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2223,(R Z7570 u83 83),Z2223,Z2223⟩⟩,⟨⟨(R Z403 u70 70),Z2987,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u89 Z1281 89),Z3810,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6975 u6 6) u70 70),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u77 Z2340 77),Z7766,(R u77 Z2340 77),(R u77 Z2340 77)⟩⟩,⟨⟨Z616,Z3158,Z616,Z616⟩,⟨(R u96 Z1440 96),(R (R (R Z6718 u6 6) u70 70) u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z1930,Z7051,Z1930,Z1930⟩,(R u112 Z2474 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2507 113),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u77 (R Z669 u73 73) 77),Z3211,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1452 96),Z6746,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u119 Z2015 119),Z7067,(R u119 Z2015 119),(R u119 Z2015 119)⟩⟩,⟨⟨(R u1 Z90 1),(R u113 Z2712 113),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z992,Z3417,Z992,Z992⟩,⟨(R u96 Z1599 96),Z6883,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2135 u73 73),(R Z7220 u83 83),(R Z2135 u73 73),(R Z2135 u73 73)⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),(R u113 Z2924 113),(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u119 Z1178 119),Z3641,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z6959 u6 6) u70 70) u83 83),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2269 112),(R (R Z7612 u83 83) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z504,(R Z3046 u115 115),Z504,Z504⟩,⟨Z1307,Z3861,Z1307,Z1307⟩,⟨Z1848,(R (R (R Z7010 u6 6) u70 70) u116 116),Z1848,Z1848⟩,⟨(R u112 Z2385 112),(R Z7784 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R Z723 u70 70),(R u112 (R u96 Z3300 96) 112),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u89 Z1497 89),(R Z6804 u82 82),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2058 112),(R Z7105 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩,⟨⟨(R u1 Z102 1),(R u119 (R u113 Z2720 113) 119),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z3495,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R u32 Z1642 32),(R (R Z6894 u6 6) u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2146,Z7255,Z2146,Z2146⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R u113 (R u89 Z2934 89) 113),(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u96 Z1229 96),Z3670,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1751,(R (R (R Z6964 u6 6) u70 70) u83 83),Z1751,Z1751⟩,⟨(R u112 Z2279 112),(R Z7667 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨Z557,(R Z3103 u116 116),Z557,Z557⟩,⟨(R u89 Z1343 89),Z5410,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7020 u6 6) u70 70),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2429 112),(R Z7806 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u51 (R u49 Z2577 49) 51),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z3317,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u89 Z1510 89),(R Z6823 u116 116),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2073 112),Z7147,(R u112 Z2073 112),(R u112 Z2073 112)⟩⟩,⟨⟨(R Z188 u67 67),(R u119 Z2827 119),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1082,Z3522,Z1082,Z1082⟩,⟨(R u96 Z1648 96),(R (R (R Z6911 u6 6) u70 70) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2185,(R Z7330 u83 83),Z2185,Z2185⟩⟩,⟨⟨(R Z349 u67 67),Z2946,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1241 96),Z3704,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1765,(R (R (R Z6969 u6 6) u70 70) u83 83),Z1765,Z1765⟩,⟨Z2312,Z7739,Z2312,Z2312⟩⟩,⟨⟨Z593,Z3153,Z593,Z593⟩,⟨(R u89 Z1402 89),(R (R (R Z6080 u6 6) u70 70) u116 116),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z1920,(R (R (R Z7026 u6 6) u70 70) u116 116),Z1920,Z1920⟩,⟨(R u112 Z2435 112),(R Z7835 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u51 (R u49 Z2591 49) 51),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z906 u17 17) u50 50),Z3326,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1556 96),(R Z6863 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7161 u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩⟩,⟨⟨Z194,(R u119 (R Z2839 u115 115) 119),Z194,Z194⟩,⟨(R Z1094 u81 81),Z3632,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z6946 u6 6) u70 70) u82 82) u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2229,(R Z7589 u83 83),Z2229,Z2229⟩⟩,⟨⟨(R Z405 u70 70),Z2991,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z3823,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R (R Z6976 u6 6) u70 70) u116 116),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2375 112),Z7768,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u77 Z652 77),Z3163,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1445 96),(R (R (R Z6725 u6 6) u70 70) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z1974 u70 70),(R Z7055 u83 83),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R u112 Z2477 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2508 113),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u77 (R Z670 u73 73) 77),(R u119 Z3248 119),(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1456 96),(R Z6751 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2016,(R Z7099 u83 83),Z2016,Z2016⟩⟩,⟨⟨(R u1 Z91 1),(R u113 Z2714 113),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,Z3418,Z1005,Z1005⟩,⟨(R u96 Z1603 96),(R (R (R Z6888 u6 6) u70 70) u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2136,(R (R Z7221 u83 83) u116 116),Z2136,Z2136⟩⟩,⟨⟨(R u65 Z232 65),(R u113 (R u89 Z2928 89) 113),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u119 Z1190 119),Z3661,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R (R Z6961 u6 6) u70 70) u83 83),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2273 112),(R Z7646 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R Z506 u73 73),(R Z3047 u115 115),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1327,Z3866,Z1327,Z1327⟩,⟨Z1853,(R (R Z7014 u6 6) u70 70),Z1853,Z1853⟩,⟨(R u112 Z2386 112),(R Z7797 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩⟩,⟨⟨⟨Z35,(R u113 Z2553 113),Z35,Z35⟩,⟨(R u77 Z761 77),(R u112 (R u96 Z3306 96) 112),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u89 Z1499 89),(R Z6811 u83 83),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2061 112),(R Z7112 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩,⟨⟨(R u1 Z104 1),(R u113 Z2725 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,Z3496,Z1042,Z1042⟩,⟨(R u96 Z1643 96),(R (R (R Z6895 u6 6) u70 70) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2177,(R Z7281 u116 116),Z2177,Z2177⟩⟩,⟨⟨Z330,(R u113 Z2936 113),Z330,Z330⟩,⟨(R u96 Z1235 96),Z3697,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1760,(R (R (R (R Z6965 u6 6) u70 70) u83 83) u116 116),Z1760,Z1760⟩,⟨(R u112 Z2281 112),(R Z7675 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z3104 u116 116),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1359 u82 82),(R (R (R Z6050 u6 6) u70 70) u83 83),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z7022 u6 6) u70 70) u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2431 112),Z7815,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u51 (R u49 Z2578 49) 51),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z3321,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u89 (R u77 Z1511 77) 89),(R Z6850 u116 116),(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u112 Z2074 112),Z7150,(R u112 Z2074 112),(R u112 Z2074 112)⟩⟩,⟨⟨(R Z189 u67 67),(R u119 (R Z2834 u115 115) 119),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1090 u81 81),Z3524,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u96 Z1652 96),(R (R Z6915 u6 6) u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2189,(R Z7331 u83 83),Z2189,Z2189⟩⟩,⟨⟨(R Z352 u67 67),(R (R Z2970 u50 50) u57 57),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1244 96),Z3756,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1796,(R (R (R Z6970 u6 6) u70 70) u83 83),Z1796,Z1796⟩,⟨Z2327,(R Z7742 u116 116),Z2327,Z2327⟩⟩,⟨⟨Z599,Z3156,Z599,Z599⟩,⟨(R Z1411 u83 83),(R (R Z6425 u83 83) u116 116),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z1923,(R (R Z7036 u6 6) u70 70),Z1923,Z1923⟩,⟨(R u112 Z2472 112),(R Z7836 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u51 Z2600 51) u55 55),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z907 u17 17) u50 50),Z3327,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1558 96),(R Z6869 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7172,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩⟩,⟨⟨(R u1 Z206 1),(R u119 Z2876 119),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1095,Z3635,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6950 u6 6) u70 70) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2232,(R Z7590 u83 83),Z2232,Z2232⟩⟩,⟨⟨Z459,Z2997,Z459,Z459⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z3842,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z1818,(R (R (R Z6995 u6 6) u70 70) u116 116),Z1818,Z1818⟩,⟨(R u112 Z2376 112),(R Z7770 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u77 Z654 77),Z3193,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1446 96),Z6732,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z1977,Z7060,Z1977,Z1977⟩,(R u112 Z2478 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u113 Z2509 113),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z671,(R u119 Z3255 119),Z671,Z671⟩,⟨(R u96 Z1458 96),Z6762,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u119 Z2020 119),(R (R Z7101 u83 83) u116 116),(R u119 Z2020 119),(R u119 Z2020 119)⟩⟩,⟨⟨(R u1 Z99 1),(R u119 (R u113 Z2718 113) 119),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z3488,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R u96 Z1604 96),(R (R Z6889 u6 6) u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2144,(R Z7222 u83 83),Z2144,Z2144⟩⟩,⟨⟨(R u65 Z233 65),(R u113 Z2930 113),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1195 u83 83),Z3665,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z6962 u6 6) u70 70) u83 83),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2274 112),(R Z7654 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨(R Z510 u73 73),(R Z3049 u115 115),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1336 89),Z3870,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z1859,(R (R (R Z7016 u6 6) u70 70) u116 116),Z1859,Z1859⟩,⟨(R u112 Z2390 112),(R Z7803 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 Z2554 113),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u77 Z765 77),(R u112 (R u96 Z3309 96) 112),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u89 Z1503 89),(R (R Z6812 u83 83) u116 116),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2065 112),Z7135,(R u112 Z2065 112),(R u112 Z2065 112)⟩⟩,⟨⟨Z141,Z2734,Z141,Z141⟩,⟨(R (R Z1065 u17 17) u53 53),Z3517,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u96 Z1644 96),(R (R Z6899 u6 6) u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2180,(R Z7325 u83 83),Z2180,Z2180⟩⟩,⟨⟨Z346,(R u113 (R u89 Z2937 89) 113),Z346,Z346⟩,⟨(R u96 Z1236 96),Z3701,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1761,(R (R (R Z6966 u6 6) u70 70) u83 83),Z1761,Z1761⟩,⟨(R u112 Z2287 112),(R Z7676 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨Z565,(R (R Z3126 u53 53) u57 57),Z565,Z565⟩,⟨(R u89 Z1390 89),(R (R (R Z6052 u6 6) u70 70) u83 83),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R (R Z7024 u6 6) u70 70) u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2432 112),(R Z7820 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u51 (R u49 Z2579 49) 51),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z3323,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u77 Z1512 77),(R Z6857 u116 116),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2076 112),Z7156,(R u112 Z2076 112),(R u112 Z2076 112)⟩⟩,⟨⟨(R Z190 u67 67),(R u119 (R Z2835 u115 115) 119),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1091 u81 81),Z3613,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u96 Z1658 96),(R (R (R Z6919 u6 6) u70 70) u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2217,(R Z7364 u116 116),Z2217,Z2217⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z2971 u50 50) u57 57),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1247 96),Z3787,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6974 u6 6) u70 70),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u77 Z2330 77),Z7746,(R u77 Z2330 77),(R u77 Z2330 77)⟩⟩,⟨⟨Z614,Z3157,Z614,Z614⟩,⟨(R u32 Z1424 32),(R (R Z6427 u83 83) u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z1924,Z7037,Z1924,Z1924⟩,(R u112 Z2473 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2648,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z908 u17 17) u50 50),Z3328,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1561 96),(R Z6872 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2133 u73 73),(R Z7213 u82 82),(R Z2133 u73 73),(R Z2133 u73 73)⟩⟩,⟨⟨(R u1 Z207 1),(R Z2892 u116 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1102,Z3637,Z1102,Z1102⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6952 u6 6) u70 70) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2235,(R Z7595 u83 83),Z2235,Z2235⟩⟩,⟨⟨(R Z483 u9 9),Z2999,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z3848,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z1834,(R (R (R Z7003 u6 6) u70 70) u116 116),Z1834,Z1834⟩,⟨(R u112 Z2377 112),(R Z7776 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z3206,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1450 96),(R Z6735 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2004,Z7061,Z2004,Z2004⟩,(R u112 Z2481 112)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10142 ok10142)
