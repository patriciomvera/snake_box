import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s13154 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228309023) (lf 3309875) (lf 1071965570347876402)) (node (lf 81605370723237347941498886) (lf 8117504253868195217548) (lf 3391869) (lf 81605370723237347941498886)) (node (lf 85837127663781805736280084) (lf 52232909840411) (lf 8707556834106585333772) (lf 85837127663781805736280084)) (node (lf 129754989961356) (lf 7986667575) (lf 909808494092828692) (lf 129754989961356))) (node (node (lf 1006706695) (lf 13691846853) (lf 3342661) (lf 129750291808306)) (node (lf 114908697059465) (lf 5436448841) (lf 8657715250) (lf 114908697059465)) (node (lf 270365) (lf 6375989279) (lf 1062926485121810444) (lf 270365)) (node (lf 11879702673) (lf 3260675) (lf 882787995840184342) (lf 11879702673))) (node (node (lf 109961364504713) (lf 48933166964805) (lf 3342675) (lf 108859570667590)) (node (lf 954848893111279762) (lf 46734814781461) (lf 666607514997129224) (lf 954848893111279762)) (node (lf 30239724199943) (lf 131957033337000) (lf 1071934784022134798) (lf 30239724199943)) (node (lf 30239992635415) (lf 3178773) (lf 1125984577425915930) (lf 30239992635415))) (node (node (lf 13624254603) (lf 1663051) (lf 3309929) (lf 1071986461069115474)) (node (lf 84628054252200188107210772) (lf 5973401685) (lf 9224254817156718952456) (lf 84628054252200188107210772)) (node (lf 97318121824393) (lf 1144046262788145326) (lf 1071934784559497230) (lf 97318121824393)) (node (lf 4094124059) (lf 3309861) (lf 882796790993535014) (lf 4094124059)))) (node (node (node (lf 1204363) (lf 96718788214909369626001440) (lf 3359035) (lf 1062960569982206002)) (node (lf 113809185431691) (lf 44535523139655) (lf 8855355984270085161004) (lf 113809185431691)) (node (lf 8117288054694580748428) (lf 104576584825608357357961290) (lf 747674507313201164) (lf 8117288054694580748428)) (node (lf 3154436111) (lf 14020102025499227422780) (lf 1071938082557280276) (lf 3154436111))) (node (node (lf 1543626759) (lf 47834058006599) (lf 3260743) (lf 137447141720114)) (node (lf 10134659219) (lf 14027448521) (lf 129751030005842) (lf 10134659219)) (node (lf 1319069) (lf 106390194915959185433296928) (lf 666610813532012558) (lf 1319069)) (node (lf 11879653521) (lf 3350935) (lf 1044917583902031894) (lf 11879653521))) (node (node (lf 1006739467) (lf 48933166964745) (lf 3473749) (lf 1044946171204354122)) (node (lf 10256777031044749778950) (lf 119311307415701) (lf 693629114908885000) (lf 10256777031044749778950)) (node (lf 100067236446375) (lf 1941707) (lf 882783597793673230) (lf 100067236446375)) (node (lf 93696104730989123407855638) (lf 3293463) (lf 5503336484) (lf 93696104730989123407855638))) (node (node (lf 42334217805837) (lf 981897982156300426) (lf 3342701) (lf 1126030756914511954)) (node (lf 7969822190145161576596) (lf 5973385241) (lf 1062924286098554888) (lf 7969822190145161576596)) (node (lf 1044936280432255112) (lf 132507192107241) (lf 693635714394570772) (lf 1044936280432255112)) (node (lf 67623924949019) (lf 3227943) (lf 91267384623142) (lf 67623924949019)))) (node (node (node (lf 2483101701) (lf 46734412161093) (lf 3440961) (lf 127550328815666)) (node (lf 927837190414786698) (lf 43435743043599) (lf 882783600947789838) (lf 927837190414786698)) (node (lf 17044242358287) (lf 6241869909) (lf 76971317280780) (lf 17044242358287)) (node (lf 61027123585063) (lf 1056889) (lf 747680004871340054) (lf 61027123585063))) (node (node (lf 4764917767) (lf 1468216364308684806) (lf 3195211) (lf 1062957271447388228)) (node (lf 1220629) (lf 14027432081) (lf 137447611514962) (lf 1220629)) (node (lf 24741763391493) (lf 1810641) (lf 693632413443768334) (lf 24741763391493)) (node (lf 3959873587) (lf 3178765) (lf 909811792090644506) (lf 3959873587))) (node (node (lf 1812062219) (lf 128106595147973) (lf 3318163) (lf 1126010965704982602)) (node (lf 118209782145171) (lf 14295802005) (lf 891787497708077064) (lf 118209782145171)) (node (lf 1384489) (lf 62129722466349) (lf 909805195557945358) (lf 1384489)) (node (lf 3825639465) (lf 3277083) (lf 7919255588) (lf 3825639465))) (node (node (lf 112709673787531) (lf 59928551710733) (lf 3342703) (lf 112709673787531)) (node (lf 50031738740763) (lf 14564384921) (lf 8781713103371979554824) (lf 50031738740763)) (node (lf 163831125229578) (lf 1007735) (lf 891794094777843732) (lf 163831125229578)) (node (lf 8389107771) (lf 3408169) (lf 1044942872669356082) (lf 8389107771)))) (node (node (node (lf 4630618117) (lf 1459208065542299652) (lf 3178821) (lf 137447141425202)) (node (lf 9346855575561) (lf 122609439662223) (lf 91262820859937) (lf 9346855575561)) (node (lf 122606218076303) (lf 6241755165) (lf 1125976880844259340) (lf 122606218076303)) (node (lf 131403384938639) (lf 3162371) (lf 1044917583901769750) (lf 131403384938639))) (node (node (lf 40134926016521) (lf 14362935495) (lf 3457357) (lf 1126007667170394180)) (node (lf 10182981059645284720644) (lf 6107619411) (lf 9224002615577585745928) (lf 10182981059645284720644)) (node (lf 1315079681447600132) (lf 1621361844068098088) (lf 891790796242960398) (lf 1315079681447600132)) (node (lf 29140480991253) (lf 3211535) (lf 84670314594330) (lf 29140480991253))) (node (node (lf 5033385995) (lf 114912455598217) (lf 3514795) (lf 1062960570653573194)) (node (lf 963870386017198226) (lf 65426780905495) (lf 1071931485487251464) (lf 963870386017198226)) (node (lf 57727112241189) (lf 62129856700463) (lf 1062927584633438222) (lf 57727112241189)) (node (lf 12416622761) (lf 3178789) (lf 111056177938468) (lf 12416622761))) (node (node (lf 918828891648401546) (lf 130305886871749) (lf 3449251) (lf 918828891648401546)) (node (lf 87421711769739) (lf 16711884953) (lf 666609716167868428) (lf 87421711769739)) (node (lf 7315234853) (lf 1007667) (lf 81371779710996) (lf 7315234853)) (node (lf 12685058205) (lf 3244331) (lf 1126007667169984562) (lf 12685058205))))) (node (node (node (node (lf 90117) (lf 12819292319) (lf 3391797) (lf 108859570569266)) (node (lf 81605370723245044522893318) (lf 8707800064226900869260) (lf 3416479) (lf 81605370723245044522893318)) (node (lf 85837127663781805736280076) (lf 50033349713947) (lf 9224065668171392303116) (lf 85837127663781805736280076)) (node (lf 1433647) (lf 13872528070710259286072) (lf 909808496508747796) (lf 1433647))) (node (node (lf 1543577607) (lf 14228717765) (lf 3162439) (lf 1126029657402867762)) (node (lf 7674638256168252850316) (lf 7583965261) (lf 17247649842) (lf 7674638256168252850316)) (node (lf 270361) (lf 14967038159) (lf 1071933684510769164) (lf 270361)) (node (lf 16174686383) (lf 3293443) (lf 909809593604456470) (lf 16174686383))) (node (node (lf 109962438246537) (lf 57729259987013) (lf 3375445) (lf 8781713137456840015942)) (node (lf 954862087250813074) (lf 12544200349672429731860) (lf 666607517144612872) (lf 954862087250813074)) (node (lf 1324083581899038726) (lf 136355079848104) (lf 78073244827662) (lf 1324083581899038726)) (node (lf 65424633258023) (lf 3277077) (lf 1125984577426210842) (lf 65424633258023))) (node (node (lf 10403045515) (lf 1486230763086635018) (lf 3178861) (lf 129750291808338)) (node (lf 84122774184073) (lf 5973401673) (lf 891787498513547272) (lf 84122774184073)) (node (lf 101716168335497) (lf 62129856946281) (lf 675621311321653268) (lf 101716168335497)) (node (lf 4228341787) (lf 3326245) (lf 91264968441894) (lf 4228341787)))) (node (node (node (lf 1196170) (lf 1564857) (lf 3350935) (lf 1071967769371164722)) (node (lf 113811198713999) (lf 44535523106831) (lf 74772293885960) (lf 113811198713999)) (node (lf 8117414157133615939732) (lf 104576584825608357357961242) (lf 882782497342373900) (lf 8117414157133615939732)) (node (lf 7449468967) (lf 16980599021) (lf 81371779973140) (lf 7449468967))) (node (node (lf 2617368583) (lf 43435608825863) (lf 3293511) (lf 891820486278299716)) (node (lf 10403094675) (lf 16174948559) (lf 10805493842) (lf 10403094675)) (node (lf 1319065) (lf 1827037) (lf 7453151216593801478158) (lf 1319065)) (node (lf 16174686377) (lf 3547567) (lf 1071939182068908054) (lf 16174686377))) (node (node (lf 1812045835) (lf 57729259986953) (lf 3539285) (lf 1062960569982271562)) (node (lf 10256777044239291965446) (lf 14564368533) (lf 74770146426888) (lf 10256777044239291965446)) (node (lf 11678318759) (lf 2056431) (lf 882783600209592334) (lf 11678318759)) (node (lf 101717107859607) (lf 3326231) (lf 127550328553508) (lf 101717107859607))) (node (node (lf 81000834017446539126980612) (lf 1679437) (lf 3211631) (lf 137447141720146)) (node (lf 7969822190145161576584) (lf 8120901705) (lf 1071931485487513608) (lf 7969822190145161576584)) (node (lf 3959808045) (lf 9445818464107209818288) (lf 81367216193556) (lf 3959808045)) (node (lf 8254873627) (lf 3260711) (lf 891820483057057842) (lf 8254873627)))) (node (node (node (lf 4630585349) (lf 42336097181701) (lf 3473729) (lf 129749620506674)) (node (lf 927837191354318991) (lf 61028197556239) (lf 81371779571732) (lf 927837191354318991)) (node (lf 34636696870927) (lf 6241869901) (lf 1062926485121548300) (lf 34636696870927)) (node (lf 61026049777679) (lf 1056881) (lf 882787994900512790) (lf 61026049777679))) (node (node (lf 4765048839) (lf 1468220762355195910) (lf 3244363) (lf 1071964470836346948)) (node (lf 29139004497941) (lf 16174948553) (lf 630578717978099720) (lf 29139004497941)) (node (lf 29140078338053) (lf 1777873) (lf 78068681310222) (lf 29140078338053)) (node (lf 1378133375436881971) (lf 3244301) (lf 84667898675226) (lf 1378133375436881971))) (node (node (lf 122891) (lf 110514274869385) (lf 3375457) (lf 8781695125257353756746)) (node (lf 118209782210711) (lf 1761367) (lf 909801896485994504) (lf 118209782210711)) (node (lf 26940786663461) (lf 1639378441600868396) (lf 8560199055398266290190) (lf 26940786663461)) (node (lf 3825639449) (lf 3391773) (lf 137447141163044) (lf 3825639449))) (node (node (lf 112710479093899) (lf 59929625468997) (lf 3457393) (lf 112710479093899)) (node (lf 10404224882845128286218) (lf 14564368585) (lf 1071931486024613896) (lf 10404224882845128286218)) (node (lf 1417261) (lf 974931) (lf 909808493555761172) (lf 1417261)) (node (lf 4094074925) (lf 3424553) (lf 1062957271447273522) (lf 4094074925)))) (node (node (node (lf 2483200005) (lf 1459212463588810756) (lf 3227973) (lf 1062977062656868402)) (node (lf 82209907429036952849055752) (lf 131405532684431) (lf 91268122558502) (lf 82209907429036952849055752)) (node (lf 8191210140627843104918) (lf 14832804045) (lf 882782498282045452) (lf 8191210140627843104918)) (node (lf 3288719405) (lf 3195139) (lf 1062931982679687190) (lf 3288719405))) (node (node (lf 79791760533807327459983364) (lf 14362984647) (lf 3195219) (lf 909835981883523142)) (node (lf 10182981059645553156100) (lf 1522266157846528083) (lf 639585917232857096) (lf 10182981059645553156100)) (node (lf 1368103) (lf 1621357445551554600) (lf 909805195020877838) (lf 1368103)) (node (lf 33538661720085) (lf 3244303) (lf 882790194863439898) (lf 33538661720085))) (node (node (lf 614411) (lf 119310502109321) (lf 3539297) (lf 1126010965705277514)) (node (lf 963870386419851410) (lf 103367511432038939215151126) (lf 74774709944328) (lf 963870386419851410)) (node (lf 57727112241161) (lf 1648386740367253582) (lf 78073245089806) (lf 57727112241161)) (node (lf 12416524441) (lf 3195173) (lf 111058593857572) (lf 12416524441))) (node (node (lf 918828892453707914) (lf 112713566560397) (lf 3539321) (lf 918828892453707914)) (node (lf 8043618172539877081226) (lf 1794139) (lf 666609718583787532) (lf 8043618172539877081226)) (node (lf 7315234829) (lf 679987) (lf 1125981278890770452) (lf 7315234829)) (node (lf 12684992669) (lf 3309867) (lf 909835981346619442) (lf 12684992669))))) (node (node (node (node (lf 90119) (lf 17114325175) (lf 3359031) (lf 111056177938482)) (node (lf 87420906365067) (lf 8707854107422429315212) (lf 3441021) (lf 87420906365067)) (node (lf 86322065875085) (lf 67626072694811) (lf 76969169682444) (lf 86322065875085)) (node (lf 3288719375) (lf 16712016089) (lf 1044916484390404116) (lf 3288719375))) (node (node (lf 2617319431) (lf 14228750533) (lf 3211591) (lf 130849803452466)) (node (lf 7674638256168252850312) (lf 7583965201) (lf 10805493810) (lf 7674638256168252850312)) (node (lf 270353) (lf 17114587351) (lf 76973733462028) (lf 270353)) (node (lf 11879686313) (lf 3318163) (lf 8560199059796312801302) (lf 11879686313))) (node (node (lf 109962438312073) (lf 40136939708425) (lf 3391829) (lf 1062958371630317638)) (node (lf 1237015) (lf 12544200349672429617172) (lf 666607519560531976) (lf 1237015)) (node (lf 1324087979945549830) (lf 1958125) (lf 1125977980355887118) (lf 1324087979945549830)) (node (lf 65424633258007) (lf 3211543) (lf 91262820859940) (lf 65424633258007))) (node (node (lf 13624270987) (lf 1486237360156401674) (lf 3244397) (lf 1126029657402867794)) (node (lf 119307280507029) (lf 5973385289) (lf 909801897023062024) (lf 119307280507029)) (node (lf 128104447402121) (lf 111225898279995991730552880) (lf 675621313469136916) (lf 128104447402121)) (node (lf 3959840795) (lf 3162407) (lf 1062940778772709414) (lf 3959840795)))) (node (node (node (lf 872488965) (lf 1548465) (lf 3375425) (lf 111058593857586)) (node (lf 783713206245908618) (lf 52232104534087) (lf 74775448403976) (lf 783713206245908618)) (node (lf 8117414157133615939724) (lf 122610245001371) (lf 891789696731332620) (lf 8117414157133615939724)) (node (lf 4228243471) (lf 1153061709118423230) (lf 1125981278891032596) (lf 4228243471))) (node (node (lf 4764852231) (lf 47833655336967) (lf 3342663) (lf 909834882371895364)) (node (lf 10403111059) (lf 14027448465) (lf 17247944786) (lf 10403111059)) (node (lf 1319057) (lf 1827025) (lf 666610815679496206) (lf 1319057)) (node (lf 3691421747) (lf 3211529) (lf 82471291600918) (lf 3691421747))) (node (node (lf 106507) (lf 114912455614661) (lf 3424599) (lf 1071967769371230282)) (node (lf 100615582834835) (lf 14832804037) (lf 747672310437429256) (lf 100615582834835)) (node (lf 12215189671) (lf 1958091) (lf 891790797048430606) (lf 12215189671)) (node (lf 105015642742935) (lf 3408153) (lf 129749620244516) (lf 105015642742935))) (node (node (lf 81000834017453136196747268) (lf 59928551710789) (lf 3244399) (lf 1071984262582747240)) (node (lf 1269787) (lf 14564384981) (lf 74774710206472) (lf 1269787)) (node (lf 163830319906826) (lf 9445818464106941382832) (lf 747678905359712276) (lf 163830319906826)) (node (lf 94905178124558541550665754) (lf 3309863) (lf 909834881834975282) (lf 94905178124558541550665754)))) (node (node (node (lf 1409392645) (lf 46734143692805) (lf 3522881) (lf 130849266352178)) (node (lf 927837191354310794) (lf 52232104501263) (lf 81372518465556) (lf 927837191354310794)) (node (lf 86441664369572614550765582) (lf 6241820749) (lf 1071933684510507020) (lf 86441664369572614550765582)) (node (lf 97318524477583) (lf 2105599) (lf 909809593067388950) (lf 97318524477583))) (node (node (lf 1122313) (lf 1468220762757849094) (lf 3293515) (lf 107760059039812)) (node (lf 46732801155093) (lf 16174948497) (lf 630578720125583368) (lf 46732801155093)) (node (lf 1315075283132653572) (lf 9445732885817342951584) (lf 747675606824828942) (lf 1315075283132653572)) (node (lf 1482805) (lf 3293453) (lf 1062934181702942746) (lf 1482805))) (node (node (lf 5033287691) (lf 128106595147913) (lf 3408225) (lf 1044946172144058442)) (node (lf 819742003801809042) (lf 47834326425623) (lf 74772294025224) (lf 819742003801809042)) (node (lf 31338833174565) (lf 1639371844329504812) (lf 909805197973864462) (lf 31338833174565)) (node (lf 12416639145) (lf 3522845) (lf 1126007667169984548) (lf 12416639145))) (node (node (lf 774704907479523466) (lf 59928551661581) (lf 3482023) (lf 774704907479523466)) (node (lf 10404368998033204142090) (lf 14564368537) (lf 639588116256112652) (lf 10404368998033204142090)) (node (lf 4094009381) (lf 974899) (lf 81369363791892) (lf 4094009381)) (node (lf 8389107765) (lf 3162411) (lf 1071964470836232242) (lf 8389107765)))) (node (node (node (lf 4630683653) (lf 1459212463857246212) (lf 3260741) (lf 127551268519986)) (node (lf 79724190736521) (lf 8781650092566125297862) (lf 5503336481) (lf 79724190736521)) (node (lf 8191210140627843104910) (lf 14832738461) (lf 891789697536802828) (lf 8191210140627843104910)) (node (lf 3288719401) (lf 3227907) (lf 1071939182068645910) (lf 3288719401))) (node (node (lf 79791760605869319544422404) (lf 1646665) (lf 3227987) (lf 909835984299442246)) (node (lf 117108257235091) (lf 1744981) (lf 639585919380340744) (lf 117108257235091)) (node (lf 30239724216359) (lf 1621361843598065704) (lf 78070828908558) (lf 30239724216359)) (node (lf 11363464596172608782356) (lf 3293455) (lf 1062934181703204890) (lf 11363464596172608782356))) (node (node (lf 9597722763) (lf 128106595131529) (lf 3178857) (lf 1062977062656868434)) (node (lf 1253401) (lf 122609976533143) (lf 7453367386077380771848) (lf 1253401)) (node (lf 57727112224777) (lf 1648379043718479918) (lf 1044913186795225102) (lf 57727112224777)) (node (lf 16711622809) (lf 3227941) (lf 129749620506660) (lf 16711622809))) (node (node (lf 1171471) (lf 130306960629957) (lf 3187075) (lf 1171471)) (node (lf 15944730714125) (lf 51133398278219) (lf 675616915422625804) (lf 15944730714125)) (node (lf 59926403915789) (lf 16913465524) (lf 882786896328556564) (lf 59926403915789)) (node (lf 4228341807) (lf 3326251) (lf 108857154650162) (lf 4228341807))))) (node (node (node (node (lf 141837671120900) (lf 12819226783) (lf 3506487) (lf 1044946171204288562)) (node (lf 96216999387275) (lf 1695823) (lf 3383707) (lf 96216999387275)) (node (lf 103914386137229) (lf 67626072629275) (lf 76971317166092) (lf 103914386137229)) (node (lf 61026184060967) (lf 2056315) (lf 1062930883168321556) (lf 61026184060967))) (node (node (lf 4764803079) (lf 1630279) (lf 3227975) (lf 1126030756914511922)) (node (lf 7674638256168252833928) (lf 14027448525) (lf 17247944754) (lf 7674638256168252833928)) (node (lf 1319071) (lf 14967038111) (lf 1125976880844521484) (lf 1319071)) (node (lf 11879686289) (lf 3326211) (lf 909809596020375574) (lf 11879686289))) (node (node (lf 1138699) (lf 44535120453641) (lf 3424597) (lf 1071965570885075014)) (node (lf 10256632915856673923078) (lf 14564368581) (lf 675614716399370248) (lf 10256632915856673923078)) (node (lf 1324087980348203014) (lf 2056429) (lf 7453367389375915655182) (lf 1324087980348203014)) (node (lf 65424633159703) (lf 3277079) (lf 107756703334436) (lf 65424633159703))) (node (node (lf 909811796654784651) (lf 1486237360290619402) (lf 3309933) (lf 130849803452498)) (node (lf 119307280490633) (lf 8120901717) (lf 909801899438981128) (lf 119307280490633)) (node (lf 1044936280432255142) (lf 111225898279994892218925104) (lf 693635711978651668) (lf 1044936280432255142)) (node (lf 8254873651) (lf 3211559) (lf 91267384360998) (lf 8254873651)))) (node (node (node (lf 1409359877) (lf 9445588753034933305504) (lf 3408193) (lf 1126010965704917042)) (node (lf 927828394321764490) (lf 61028197556295) (lf 76974471659532) (lf 927828394321764490)) (node (lf 1302559) (lf 1126021967399051418) (lf 909804095509250060) (lf 1302559)) (node (lf 7449468943) (lf 1056893) (lf 693636811490279446) (lf 7449468943))) (node (node (lf 2617434119) (lf 47834057990151) (lf 3162443) (lf 909834884787814468)) (node (lf 84672462880915) (lf 14027432137) (lf 137447141425185) (lf 84672462880915)) (node (lf 29140078370853) (lf 1810649) (lf 7453160223793056235534) (lf 29140078370853)) (node (lf 3959857203) (lf 3326217) (lf 891797393312727066) (lf 3959857203))) (node (node (lf 5033271307) (lf 119310502125765) (lf 3359067) (lf 111058593923146)) (node (lf 118208171532435) (lf 121510330671253) (lf 882780298319118344) (lf 118208171532435)) (node (lf 12215238823) (lf 2056395) (lf 8781541969884674048014) (lf 12215238823)) (node (lf 3825655861) (lf 3244315) (lf 130849266090020) (lf 3825655861))) (node (node (lf 86321394720907) (lf 42336231399437) (lf 3285391) (lf 86321394720907)) (node (lf 50031738724379) (lf 14564384969) (lf 1125974681821265928) (lf 50031738724379)) (node (lf 163831125213194) (lf 9445818463007429755056) (lf 882786895388885012) (lf 163831125213194)) (node (lf 4094124085) (lf 3326247) (lf 107757643006002) (lf 4094124085)))) (node (node (node (lf 2483134469) (lf 46734412128261) (lf 3547567) (lf 7919517746)) (node (lf 1187857) (lf 61028197523471) (lf 82472029798422) (lf 1187857)) (node (lf 87421577519247) (lf 8389369941) (lf 76973733199884) (lf 87421577519247)) (node (lf 105015105872015) (lf 2105585) (lf 82468875419670) (lf 105015105872015))) (node (node (lf 40133315338245) (lf 13826064583) (lf 3342667) (lf 8781713136357328388164)) (node (lf 10182836931263069331460) (lf 6107603027) (lf 8781280757807751200776) (lf 10182836931263069331460)) (node (lf 1315079681179164676) (lf 62129453998121) (lf 882783596854001678) (lf 1315079681179164676)) (node (lf 33538661834789) (lf 3326221) (lf 1071941381091901466) (lf 33538661834789))) (node (node (lf 221195) (lf 128107132035269) (lf 3440993) (lf 8781713139655863271498)) (node (lf 963857191877664914) (lf 65426781003799) (lf 1062924286098292744) (lf 963857191877664914)) (node (lf 22542605918217) (lf 1639378441399271468) (lf 1044913185855520782) (lf 22542605918217)) (node (lf 12416639129) (lf 3490079) (lf 108859570569252) (lf 12416639129))) (node (node (lf 918820095555379338) (lf 100344827939109294114947084) (lf 3252619) (lf 918820095555379338)) (node (lf 10404369013426501148682) (lf 14564270233) (lf 666609714020384780) (lf 10404369013426501148682)) (node (lf 3020201997) (lf 1007699) (lf 1071938082557018132) (lf 3020201997)) (node (lf 4094009373) (lf 3195179) (lf 107760058925106) (lf 4094009373)))) (node (node (node (lf 4630814725) (lf 116561924391109) (lf 3293509) (lf 1071986461069115442)) (node (lf 97316511015053) (lf 8781650092566125297806) (lf 10805198898) (lf 97316511015053)) (node (lf 270367) (lf 6376087639) (lf 909804096046317580) (lf 270367)) (node (lf 7583703057) (lf 3252619) (lf 82471291338774) (lf 7583703057))) (node (node (lf 110512261177481) (lf 44535120453701) (lf 3277139) (lf 1062958370959016006)) (node (lf 810733705035423890) (lf 51132995625029) (lf 639585921796259848) (lf 810733705035423890)) (node (lf 25841275035655) (lf 132506789159081) (lf 1062927584633176078) (lf 25841275035655)) (node (lf 1499191) (lf 3375377) (lf 84670314856474) (lf 1499191))) (node (node (lf 10403029131) (lf 8560262142083443769480) (lf 3211625) (lf 127551268520018)) (node (lf 13745439023113) (lf 122060287959190) (lf 882780299258789896) (lf 13745439023113)) (node (lf 89464347826477860678582280) (lf 132507191861423) (lf 1062927585304739854) (lf 89464347826477860678582280)) (node (lf 1531963) (lf 3260709) (lf 7919517732) (lf 1531963))) (node (node (lf 81605370651179753903570950) (lf 130305886822541) (lf 3219847) (lf 81605370651179753903570950)) (node (lf 33537051025421) (lf 51133398212635) (lf 693631311784656908) (lf 33537051025421)) (node (lf 129754184654988) (lf 8523817079) (lf 891794095583313940) (lf 129754184654988)) (node (lf 4228309039) (lf 3277107) (lf 1062958370958917682) (lf 4228309039))))))
set_option maxRecDepth 524288 in
private def p13154 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa1419882828773099c1dc80828797014c094438d819608d41e5842c864b09b4024420583821cda101c05d013a1bfc03b81e983f6042a069c32503d1024e0498091064e034c1018063023507a6102838c837b100c24081bd03d20e220d3c27f044101ee03d8077034e0292081c1030e0d0cd60818334841f040c1074407805a08c21ebc3d7080d1d0e1ec81348e8300bc38f44a7813a0102035c01100d5128e16c81c707dd121600f821888eb016c242436d80a60202081c4a306e6040a0fbc47506d9040e1bd84a680d304840fb806902051b1602d86c500911cfe0ac81428e1f086420c83f4895b016c38744a3895a0dd4251470f8e1e098a39ec11101051c460ac87108e77064c01581428e7301441d2469b8d360fea024c05b04c50036024800c8e6f0e8c0a243af875e10b239ac04d02d90426084810d03f2030a095c1a30255093e163824f04451cce21282308e630a3c131472f851e1bb2236c481081d0d4623684330cee016c149818f06a205b2396c6bd02dd1cae35e816c8e5309c4136850a8e4f001c20c867a8da31b44185444d805a1132388c02f02890b5e16b87108e4b0aac11b470f8e1e10da1a8c26306a20d72391c3a908e11c86128839a8e3f0e7438c8433089d1c763418134889b0a4422682308e370944110468f8d1e0872227c23d089d1c6634782188e2f0d8c19d4715877a0fea389c25d04451c460e3802f01950ede1db84208e1f0ea40b6424d849a08da386c251046d11760ab845c8e17063c0b64459802211620a3c1890056051a384c25104711c1e111822105da0c6c19a470581c60112347c419000d121e0bc813888ff06240b6447d849608ca23cc02d05221a3c131447780420e9223ac4810711117e0bc845e88df00c4119444f889e08da232c1510269117e0ae845d802204d222cc0230749115e0cc814a80d7053c0a6818302a201aa1cdc287046d01ae1cf816c801b008404c800d073a0e6c035445582da114e0a881830295114607180c0889f0a1c131444d84c610e611e826b0441105e0938679046510460168410882b09c41314411852208d2205c2d104490e3e02f840482030484080438387220e0a04dc1250135038609180e087130e3c1c443d5882e0f521ebc45907ad04a620581288797102c1e543b788160eda1d7c40b075d0f2622883c8876b11441da43f388ea10e21e8c47908990f0e243844e876711bc1e843ad88de0f0a1d3c47708c90e6e23b83b2873311fc22f439788fe0eb21cac47d08b90ca622b832886db1154194412d88a60ca2003c399000d04a61d38006824f0e6c0034115823e0452053c12d014d029609680a4821704a408540a3825a028a084c12902110436094810c8237049c08d436b872e0db2095c39706d503a609580e8823b049c08e438d872a0e32104c15f0412104423c83f28757082419483ab0829103620682088e07082420b84148e030a6c11d46ff80ba027403c46fd800204d236dc0630db519ae37e86ff0c520dec33546ff86ee0de430b46fd86e60dd41b8861887df00cc1f74691805a1a4237dc68d04cd0e861d080068df3007c10d43bd88a20ef237bc01f04391bd633c83f688db11dc23646f380b20c1c13346f1828e0e8e00383a307d9036e056811701b51bbe01882d90ddb08d4212c007084a11fc1cd46db822e0252235c47f08d51b3616982348d7f016c36d46a582f61222242c6cd02dd0eee04180070d4a0eea079c0070d7e03ca1f7c3ef0289104e129822086cf104c1b344058156002a1e9c4870809040e1e9810280cb01940054447890a111a06cc0e301520362375c25d0441120e030800a8903120c24046e98d82051220fc451083d121623c84848d73015413143ef87de1ae411946e780c6002a36fc05f00f10b1619486df05891b9602f800a86df0e5c159836e8dc70e5c1b7440f881e0822370c36306b9116e02f807487570eac22d43d386520f4c24184548dbf1154222c48308890f1623f83c48807120c20143cf88ee0f3a36ec29104611b6e131869902dd03ae09580ea87730ee423f84308db310cc21e46d787ce10c236ac3e908e711dc1dd4409890e10221b2c39306ca104e104847308ea104a369c38f07260d4a368c329089e121c22946cf87ea118e23e84628d9b1a6434f46cb8d420fda364c3eb078f11bc1e3442b88a210aa363c6a704cd0e761ce80068d8b1a640b846c380a606240b846c187b20f9235fc6a5079d0ff608780f687530ea41fe46bd87f60e9600383a3874a0e8a35dc68d04611ae61d4842c8d6f11fc1dc443388ee10ca1fcc01f02710e7e1fc8135073e0f721f1c3a907c51ad613d82248d670f641fa4681800e1a0409c43c188fa0f0221fc46f087d1ac601981448d5f062c0b646ad8152002a355c02b0326051a1ecc47d07b10ec623e83b087ff11bc1ff46a984ca1a9e00384330d4b11dc1ce46a3813a017404846a187ce050a34fc05b04c91a7600f81348d3710d413346898d12086234cc3fb086b114421a469784da099234ac05904cd1a4e147869184ce1a3e11a868d8cf210c2345c265043a1a26217841988fa1062343c02f038e0512342c1370d07001c340c3d908fa0e6233fc0fd00d919f602e800a8cf709b410e467988fe109233bc47707f119d60c5866f028e19ce1fb83e788fe0f9a338c28f046919be02b818b02e1) (ReplayFast.packedGroup 6 0xdec227c375089d1fee3fd880110071edc2f148018ff61ff61ba837b0bd11fee3fd87fd0fea1ffe3e886048ff71ff41b987fb0c191ff61bd83750c9e1fee3e887f48ff3062c0bc805702d9086621084370431113e22785ac8b7f16fc055858a8fef16b4054858a81970144014811101960e823e8c05b0fa1072e02981ca8f67014401481110f660e822bcc5790152167a2dcc5b9015a167a2dbc577015616da3f9c37b06630dcc196c7f30b710c3e1b9862481970f1c065426986620cb4157830f04d11fd63b987928fe702ac2bc47f186f60eda15ac18104aa059415a814b06be0d020ccc01303310ad612a816502960d0402182b502551fbe01284d50fdb0dd427647eb86a6181238fc02f0e3d1d0614d8180843309b402c821886e3183c1b8860c850b015c13687408333008c17740d3853606640698284889f02b42df4219889e08623f4c66906e2199a3f3c5bf06e217023f2c34f0cd515ee2bd83710af119d601781e5038219d23f1c62506e2189a3f0c18b0de300bc0e086f08fbf0fc42fe47dd86f61f6e1ba86408fb30dec31d47c586060164136868a8f0b056401587c4839700ac3c241638396058a3ebc05703ca00ac35e86c28fab0dec3b3435586f60d4e1ba864e84e70d541a9827307111b3e36783548fa709bc29047d18f961e2a3e7c17902d91d1e1ba855e8e2f1d1c38b47c780b209b43de87c68f9b05743ce47cb84da1ef23e4c26b0909112e0c7817087ab0f5422547c787f61c923e2c3a30e750bbe02c82ee8f870dd433147c184da1c7e02d871e8f7f0f843dec41f086a113c24247bb8f4a0dd42c547b983121cfa3dbc3730bcd0ede1b9860c843b05f4025801d04ea03f41db821c8f130e8c39f4785874a1e223b6c0b1015d1a461bd869088331064242846307b21db22d7c7850b5d1ed61b985428d230dcc2dc43f186e6180a0cfc02f0d21057e0cf83f102bd1e16055857081271c0414d8199050a115c01f8785012500fe380829b03320a1422b8093007e08da3d9c3b301ed19be0f2866e8f6300a43a7475b83821aaa392c1790efd1a5e02c83030d2d107602c875a845f106c210841d086610fc1608059060604a415d822f04cd1c7602c82910f061c9237dc595015215ca348c1590e3908d637d82348b630a44348429d8b6202ac2b94203853a09ac10145a1815a16823d7c5a1015215f20d9c1e50365048e2d480a90b0902de0908123016d1dfe02b877e8d7700c4212807884c71aec13147ad886e1cc23d5c17b00d91e7e088879e8f53165c0548574876f0edc03647a7802e01340bb86808ebf05dc3af85b38d020fec2c7c1af02dd159e2cb80ad0b6515962b280ab0152163a2b2c565015a159a366c2870d990f96388815907ca0f643ce47a58aea02ac2d947a384ea05f403647a182b21c1a1b0c15906c21cfa2dac3730af1166e2da80ad0b35071616c81c506311e7e16c80ca8f3b006c0dc81368f3716cc1ba85be8f330de4334479786ea197a3b1c0110ec51e5601387188f2717243c8c3750bbd1e3e2f7878d86ea18d23c5c17907c20fec22ac4550d391e261fd847e8f0f05e423f4753850e1d4a39cc02d0e71121e00d84868e23070438847858352053a16bc6c905ad1e0e016874e8f030144399477f83ca05ba3bec3730c3916762db80ad0b391dee1b986208ef3056435845918b2202a42b641698b3a02a42bb414f8296053c0ea81688eef0dec3bac3730bed1dce1bd877186e617423b2c0270ec91dbe1bd85388edb0d5419b869c8ebb1d741aa476b86ea1572243c1b9090d1da629e876786ea156a2ebc37306f6150a2a2c37706f615121c6c2d50a960af4226838d04d6175a074c09d01d11d96122823081d3129c074804286570b541c6429d86560cc414e476380461a0c22f472b805e1caa3a9c1830d4508d616a803104691cae0c5872a8baf08f410f420786e6175a08dc2070235152e18182bb0ea61102237c54905e30dcc2a5407985aa11ba03ac07500f20c7408542ef84da1c7a037c2f105de030403780408ec305e402b86808ebf00c41d2475d874e0f721c6c031071907a60f4807882c7058c0a6475b860609923acc16500891d560c5873e8ea7016409446a984aa08e2226c30300b21aa21c6c059082d08a61148266837b0154226419f83e206f2092c125033d08ee02a823a840b00bc102431980620e32034c31900d111e602a8478879b0a9c1e64707802e1d52381c0310ea502f617a80bc88f70b44111444580c21c1a1e9c17b0e69076e019814281d3076c07443cd855208821b3c4450799067e0cf82a506cd0f4635e873486530f4c0e442db86520f4416d43838e0611ec1c140bd817a03a23abc749006610b4118475582ee04d223fc05308fd1d4e091811f05aa03223a8c18f06b91d3e02881288e9b0b1c16683348e97015c0944749806604a21dcc29303260ee2063c0010222031a393c05b0e4d1d1e1cc83da8e8b094c11c473780420a4c3634725886e099a383c27b04d11b8e1d683de8d8309441a043618d8204d2045c2ad0115060612a823682ff05fc1068180847700b414886ec81a708ec1b0834b01a50ace159872506d50dbe1b787250dc507360e6814e8a8315043838293052e17ea383c60b052218022a0c5410a720a3c29d408b8342022c051440386c60d52159c2b306d50a160cc814e8507)) (q (ReplayFast.packedGroup 6 0x3d602c80f485fb016c3e741a180a6068217cc04f081d0a76054829c80df0024037421b8056086a125c0ab05f107f6029870a82db016c0b641f180b6099a0edc29b046d01ae0bc806a82b7016c363404983120a440ed86d7009100f6125815b007a11f20cec01f04da05e402d868b0cf60bf420d84210cee0e9c1f1816f02da0d5c34e813903fa06740f8838903a211b223fc7470a7d042e106810a88ef079420a432780b60c9a22dc5690b060c0c2c5444b86ea18aa223c2910e6511160bc8506887b180c16a8616880f0dec2fa43af897e0dd425d436b8a8e00742a840eb81d60daa18bc3750bf9028e18b80a287570c0c2c8439b804e09141478732870b062423f802b0d950c361868444820b041422d4367828619cc0ca433383860512190c0530f9d073612881cc83a70ddc28c411b81c60102048c08f023602420ddc18f0e161c8c37040e1802211da05ac0b503a60b0c1b380e083330a841728315033206ec1d5413782b204da17cc105017d095e181871c839b08e411b8257010d058611c8161046d035607180d4824308f423d40f58242047c07a4197832e073217bc37309b50bb61bd84d885630dec25d40db8db61b3406d42818ede1532021c1650085040e1228794817b0bdc17a8333065e088c14040a38712111c16140878646040a038c6a90e26104c0c082ed06360c8c12b814c8087052c12e87130dd602f402182b10016021c03880a2854f10f4219839b04cd07ee029844a814f1c2438682510646029a0d0c70b052e1bd4203419583161cd2053c22104460a9c0ca403d875e00f2046c08d014e025209bc6e9026d04261bc83750c71030608480c0822b080419081148147068405141dd8526015401486c683330b9410882c481d70e140a6407783ba0be4075405d80ba1bfc0fd807682fb005c0be827106c60662156c15d0e2e117a053c2ad014d120626d837309a90ee60ab801107710f460bb801707a10e7e3ec85fa83d707ac28c81e50a0507ae0f581e709fd0d960bb81790a01035e05480e301ad095e153825704410cd61cf816e850b0a141bb87e6841f0024048410386ca040a0cac3650329075e1b2874c829b0d9419a40cd86ca083a05ec14d0eb203340eb80bc86c300b41b0447585221ae2234c2d10e25117605586e6888309ac226443b85aa1bb2212c18f082b1af40b8440f82ee05b21ebc02d07490f1e0278414877300cc1d181da87270a4c34a41c987ae07220a3c1470d850dbe00f813686cb0d9424f837309490d961ba837b0955051e339814686c3109420343278d3605b2167c18906c10b2e01686dc82bf00940af42c98312076a15fc05b0d4e0122154c18b051e12b214ec0e5059603020cac2c9059e0cd20b0c32305bd04760b081950295029e0d480a681f303e408e40f5860603d2139c25308f509a601587c08287062c0a142658d9e05b2095c2ab06be04aa121c04f04de0992117c27b044108b61b9866c84570aa4134422980aa16c2037c2ed00dd04961c98124843701541dc42178b4216ea10ac09d008503ee08780fa8427027402e87010536023c3518327023506ae0d5836e841308f43e4420782b211d20a6c1650299057e341845c8117060412a81650115007600e815f05dd078e1bd8802803b20243f2837b06e6081c00e860d045e0b04181805703c5081e1bd815f1005078e10d81e30e9608ac11686950db20aea0f1c441086e08a415d415f82be078c00e87f283c7057c1bd87e510120b54018866b0696078c160834706e61834393862083c70a742db805b0e5d057e335834f02be000440482d506f60dcc3068213042a085c0f0c0790d1a10720afc15f0cd60d3c1b981e303c2176a0f1c03105aa11342a58211065507861b9815f006219ac1a3834f070e015c3a583a1000e0e7435d8469078e0f6433b8243048a08fc381865902f21d840b7816d0da61a740f081e3033a0744104840f031612041b2827282bf18a4103866b069e18a41b9843b0c7a0c0c3e2826d0d2e0b0415f844d085e10dc017802307b2118c1d4815e887719ac1a383730c521912119c1c7028d084e18182bb087610f433c84330466084c20e48098c52201e1bd83f0829306fc0a88148846b0164181828f046920161f6873a8d431a8409346298f960dcc1bb813f0c420d1c31446238c460d1c1a4860e8c47188c1a786088d2b0c0c34a480386e615e2045c14b0116010a3fdc37b0f211f2e1bd813f06ea19ac1a3866286d30dd43fb409381260da406947c787461aaa3e0c3a3028d1d760e186aa8e6f00ac1e5471f80b201442a845c386f213ba0a0c14102e1164602a873688eb1ba409a444f8ffa200a20cc2ef089e159a177c37b10010a162e183730fcd04fe3f2813e83331d7409a413f83321f04302871f0fea007c177805904320f8c1d4828502f204d409f816c850b1f040cc87f50fa2178a0ccc71f0f820dcc30683730fea007c3e282c103320a142bc41998fea01643e58467003e1f1415f82c10d2e10bc10c83a907c60c0c2c8819902bf0164136801f02f211d409c816d083204d41ab819d03a2057a2c8c7f50fa216423e0c37b06ea193c38f87c70fe91c7e3fd87c1100a181413687f5003e1c7c2b348058f821fec3fa801f06e62004017832d0c1a0b04393480186e616e23e0c7fb10020dec1ba864f005e1fd400f87c09003) (q (ReplayFast.packedGroup 6 0x30c08f8291031214fc0f2815302e21b1418082ff07ee0fec13583e701ae1bac39f8584823f0d3c0ba801b0226019c00f806f018600040c4853f03ca05c41fb83e70e7e1904038865e818703b42c081e5028e070406185a280df14fc31a4067822605d400884d5069e05d408980670036000c000860500de06240a9830105fe047c2c5406f8226019c1a781750c0a06240a9806f03120a44001800108560ef4208808301e20e040a3411f81ae01be1f683fb00de0b2206bc29108560ef421a841105961294041847505a60a84171810f023e0b6c06b849680df04c40b64067822605d400880ed057213541a7821b018617f4129800b02c2019c03787448437006c2bf8071043616141638586822705d408981550606054e148818902a5076638886c905d105561bd834f076d054e19381f1026210c41f382c882270d2c0ba8011003e03b41a7811302a6026c14e81d905da086c1168159070a0f8a0a9c113003e03b41a7815502a609fc167838502b211f213fc0110746086e129800b034e019a0a9c63d0a7e17ea089c011002e007c1a787f10606086c04d829d02a61c6c038811304fe12da04dc37b0135086e00f877682ab17b429f862e82a706240bc8327050e0dcc323818109e5044e31b84f100e2190a04dc3030022005c00180010726064c149821b0862044408986b707ce11ac040873b0d560d74152815502a6026c1b98329077d0b3e1b9865882eb0b3c3b48175069e0b3c3f583a980660a44076818902b60d9c0788530859f0b3c2eb42a98552194a178c7b90c0d0b3e1a7817504ae1fc20bac2cf02ea1da2167c34f02ea0d1c38f802b031211dc09242b1875208620bac34f08e20d1c15881750a8e0dcc1a5855d035a1582158c34708e20d3c0ba876f05620bc41a5847f04320dcc1d482ce85630ac42734471868e11c223ec37b0c0d11c623e847089cf110438d447d80a200ac1d283fb0f0e01440158129086e0e4c0c484770696187a238c34f00a200ac1d283fb0f0e1824337834b0cad115e1ba865488a30d2c33044258696148a13ec15704f9103e23d857e856301c415843e386f6187a1ddc7850c0e1d7432a43a389a60dfe1ba84e684b3103c2f64201868e192a0e5c3750aa905d61bd853a824b097c30940fd831600ac02981cb06ce1cdc07e81270f0a09640ba820108e2055435b8751024a0db21b3c053005606241dd435f80a61092085c52d02c6155a052c07b021602921adc01f0ee90d0e16a801b00661bb43a9847c865f0d2c31943238696185218ec3730a2d0c5e27587f909d1032e16c80ca85eb0d2c33342f386961892167c5430cde158206cc05701b10ac601282b0858f05641c240ef81de01b2131c53909a2014413142b9803e17ba157c01706ea149211fc6110a2208fc29e42a982b203f214ec6010c8e14fc2a7427d8b421fe2131c15701c2201212fc1790395096e18b8640847f005c0bb82ce843f0a3c10f417d8d221e6a05dc15d02f901a600f8033051e1d5c36381a90d021bb41d08241047e0c7c10880690175087e0ad82b90dd9038e0ab80e283f309bc0bb82a8820f09fc37f40e585a211ec112823d04d6098a060c1790b6501ce23d82d10152002c0618225055e097c19780e5053a0304083807283570f8c21b824281a7076c06981ab08ad075e11182c701d107560c583b8835b016c0bc81668347016c0d1415f82ee057a0d4c7490f59068e1d1875482cf05640c586af07ee0fd41f383d90dfa1cfa095c15901d70e9434283ed0359038e0bb836681b30e8c0a140d58e1a1c24191825102961b041a181a302560d7c15580eb03ae09f410f40c381c61ab405482d1044a114406181f900e50216129811b0e0a02140d481d502cd021600580d901aa0b7404240df848a1be201ec00f01be00f212cc02b0f8d04361ad837f0671033e12d825881230bd4179804080e70c74039810c811f023c04880cf001517760bc81770a25176e13f840a8b6f1a0c3d045b1803a04fc3e586128a6314c420a417180b605c21d6c3210d66117a05dc3ad01751116222852102ee1772222c17b08890e160bc83848abf05e42af45a18ce6050a12cc2590299163e1fd833f876a19fa114c2d50451057e008815e83570cfc0d543d3803209d41e945698f86184a2afc15d0669151e1b9855e8197071c065438980420e221e9c70f07a514c602980570a610e9e1d3845586f61e32223c1b90f4d0f8e0bb804d07c60ea422a440784a2076a02ec09d00b90a9e136835684170c0c15382ba83b3101c31940f980aa0e9205fc02d00aa111a042c0e3023601140d4808502ce082c0ec80f9017d14fe0e181e5028d06b60d681448a0f064c3ad85038daa1292280c7bd02a20fec0a5818305f113fe13787bf0e0d12fe0e0826881fb014c0c486a0802b09c407e80150f5512ee3b8879289571c541b644a580a200a439e43078022005c2594305860a18641838604860b0c0c182860e893f1a041ce86770b1d11f600d846c82c7056400d86830f3903360b180cc88db00bc3c4441b82ee067a207c3750c5d0f4605585ba837705e40dd43cd852606ea1d3c7750bdd09362f9817f05060d8c3948488810f1d14129824d010e08da126c3cd04990e2602683d085d300c43cf403d804e00f20ddc053037502d617480b48207004c08142cf80560b3a134c05304d1) (ReplayFast.packedGroup 6 0x28e02085fc81130224020809b869e0d4a044c34f02fa01040448097068e0d2c269860b04fa182204bc02509c90226020834f005617b404487410c7502261a7817d008200ac33e860b068e015c1c3818b0a1e05dc0ca83fb07ea192c1da841f08c609d41e987a306ae1bdc33f82e501fe028a020c37b0081019e0bb877e808300ac02080170036019c044867d060d0226389867d05a213da033c35b00830d3c0be805700821d2421b83b7038601261b982f280830d3c0be802b0092010405383f080830d2c1a7802b02fa012404b8057008219f4033851502be1362033c30300ce133c06184b280830d3c015817d00920fc4005818104aa1aa414c80890082046c07382de812f17ec0b0805700ce134c005818104aa19f4044850f023605dc39585948093012404b834b0606015c04d80a9004a019c36387210c0102a60e684d0813701c4375867d0c0209ac286841d02ee02a204bc5fb00e2094426981db00ce182a024c0970696012404d84cf00ce17d204dc09b0aee0b043e283470c3d026e03384c105820d1c3e284d680930c0c02485eb0bea060433e818b050e026c28540498606015c33e804904de030c34582c10aed012627b850d05820122061c177048602a634c8194812f0e1c2b985ed058219f4287821d0c45019e012815701b1012612a86a905a6082a015c02b0ed2175c015c06702fa0124055802b00361eec00d87f28057025c015806702fa012405680a900a606241d283ed0e7e16a425f86108153025c033817d00920dec01580ad00a606241d283ed0e7e051a04bc34f00ce05f402480ab012e006c3dd80110036007c05580ad06f615bc2b984c10ac6073437580c30b5d025e1a780a9012e00ac30280f907f61e1c063c3470c2502a61a7806702fa01241bd80a900aa0eda054c01d005602b409483a5085a0fb41fd8787015207341db80f1018e08cc301843d0821031e2ce83450b3502a62c982330bed012606380a90092019c0be86e5055d03c60158053074a0fec3c380fc80db00cc223805b06f61d241d28007086e10841f083b100d902a602480a90ece031e1bd80488153012404bc18900a600ac20a81b104d101b60bb826f04860fe403686f7090a0c440db810105ca0f541614049822a0d3c033817d012e02a400b80c70dca005c024831d047d01261838189002e1bac038826b0a1a012414881310959031e372850e818709ac16a84788153005c00f86e50a15026e0bb8326812f0d1c08a812504be1dea03fc34f00df0edc3024067806a019c1a7806f013602a43ea80f10022006c054803300b20a441bd80f506d20704088871101860fb421583bd07920b2c03f80c7047a025c06e804109d903d614881230186197a078c0a900660164078812b0ed503c63eb80a98152054c08a40a981e214f402c8033073a0f3c1d283ed07c2007407a83730aba05643bc873f0d0a04d40e781ff033603dc19582d5087608f42a5828d089a0af40cc82230921026e1a78067006a01bc02c81750002007c008809b0152153429e810b0a9209cc25e40a98bae026e0ba80110036007c1a78067006a01bc076809b06f60da40628171015e1f6c1a584eb04e618ca04dc17500360d3c033803500de026c30887a902b20c8c14981930a061cea04dc17500360d3c033803500de026c0548159023e04440e382f2823f0d2c0b440a982ea0d3c033803500de026c1b980a8822b1ed429e40f783fe01641ce83cf0606056c0b580f706e6072408a40cb82b20c0c02c83a5073a1a1436383e107da11841e78373026a1cfc0a280f503e606440c38359039e0ce419d839105d60e0a054c34b006a19b2037c11f00de006c065855106d6154c29d852b02b202a429781c105aa0482065c01b03c6032c32485810152168c32781c103b1032e00d837b03c501be08f806f039600cc02880cb0152058a08fc11f0036086c00f801b00220dec2c0863b0c5a09cc272421b8a76078e30386050df60564088860d038f0b5c343411f80de072c08f834b00560aa208fc02b00a20e941f683ba80df047c29d403580ce0d3c01a806f0bae1da20e1c28f0d2901be037801b03860a440e3815306d205c406182f482a7071c148801b0f5204440a98616838f006c181822903c5070e03780110036007c3f885810c5a11a4272406f80de095c1d4406f8fe21faa01ac067006a086c14081cd08dd00d6033821b00de00d40e683a6806b00d43ee834b038501be033834f038e086c116801b00de073412c837b0f5e05c419742598bde026c1a585f480df08b400d825908960dec03784e284b313442f584690ae108b60158059025210dc11681cd08aa133c2f78181050e1a52116c02b0fba13442f585fd08821baa10dc01d04b60d1c2d841c7838e09640e6839e838f007431d813f040107160ab802501d5070e131860082e30a4c28340cb80a200ac09383e702e2032c388865482e316942d381c30ef1058e09383e708ae056419981630b0505861a5860a81e30a44078415385b2071c18c41478b3208cc30e411f80a200ac09383e705e103c6015805103120d9c20a80f10d8d03f614980fc80cf019c08f8768824304841f7411f80ce175a089c3150589035e14880e4818704440e2406f80e209742074067822605d4008806700de14fc276406f80ce044c0ba801b003e000c000834f00de)))) (q (q (ReplayFast.packedGroup 6 0x6ca002c005005f00cc01280410f2d0016012834f000a0d4c0194005807a00140178159006600940158375008a1b9c0be404583ca0cd40bb867d0a4900f6019815900d900be0178033004a0da401e8033004a026a01ec03302b21e741ef83ff07ba19dc1f081b9005e016c1d2841903ca05040d9402f806600bc0e08137036a081c0b983e502b20814062802500560d3c026805b00ae05e40be85810a3e192c082824b0716027403b837c806700940208033064618440d680c6806700941a78604804b0dec012803302aa0244020802b008a1df41b982d5066200f400d802f09b6016c03483430a2d0116019802502aa0244004804100560dcc30e80450036029a022c3730c3a05641b9802f003a17dc1c6801700220114168847b044a08f413581e0808b0c0c16a80c5003a124c24a84c509f6075c11e80790846109c2148395086610fc19d833d0d3e07c415d82a305ce0a340894033809202440aa8025008a00ac0198331003600bc0d14033818a03b43b6837305e600bc062801d06e6032c00b80110bee00cc033827309b5019e26280a109f500ce02c80cb0022005c0b381ad02e602ba012c37b02aa0244020802b004a1df4177803300b60024181880300360252012c15501220104015877d01520dcc2bc860305de006c02d80090606025401284db0036094c20981db04d618940c581ad00ce18840d38516812b05641d283a10d8e0f841f683b3050e04d439f818302d60ff404a40af89a2143408385fe81531df400e834b0bea06b41a385f2814f0b54019815900ae049c236819f08761a141e2818302d60a1c04a810f01e602cc06440a184a6093c074409186f6013a026c04d083501a602685b6809f0d3c1db802b0cfa0c7402d8177008a059c02440458efa010605380410056011400b801b0022013c05c806902fa02b4055809080d3004400d80ed06ea01a43fb80c5069602bc23484ea80d319d43fb404f808a006c00f80a7008202e402783d10af9013e00f801b0f5e19d41974045815200cc05380dd00820024015834f009e02e4071817d015a016c06c83750fda1bac389825d04d60c6c15f82870b5a1bc4102818302a21a8c1078095008a028408c80bd0299013e05480a701ba010401580b901c605f405680ab009e016c06c80e70fc21fb4034832e81cf085c03484c681c7016407840b986f6029a054c041014e0dec05481cd0fb502a61bd87db0f961e32053c0ef0082037407180e70696029c05486150f4a016c147801b0dde185a054c34b005e031402c80ed0c2a02e405740a78082038c15c834b01ba03bc01580e7005e18542f7805b051e06a41cd872b0152029c13584d502e605f404e86de812313e4261809d0e26097404880e881df038c07a80e30bde038c077804081530e7433b83470151039e3d4801b00b60d2c07b80330e9210b421b80e70bde185407ec28f0e6210e411840e78f52006c07b80e70acd03de07785ef01eb07342fe40ef8bfa04fc06340e381ba01041b980e3006603d416a805b01ee006c07782f281ef037402d8033069610ec147862481eb016c07a801b0af103d601985b9025210dc1a581c30c4903be34983030fe5038e1b980e3008203ae1b9801d0bed038e0e6860281bb01fc0aa809a81b716d42ba40d98022055c102803307720e94093818303160fb433c86b1037e036c1a585aa81730a3c072407180b613fa036c05b01d5010601586e7008101a602d80330e920e941ba80eb08420f840a8858b0372121c340817300d2085410486fe80d3123c290806900e1013e019804f017201b4223857c80db03b403640b98bde07e4191404f86f61dd4137804f00661d243478437056e090a051c67d0a21025e33e850a8113129c10a80dd02a202e4371836e80e30d1429140478cfa13e2020c047008200ac008801b002e01c4044867d09690226389867d05a213e2038c01f0f1d019e02c81770b1e0be2023c07100660224020834f02fa00ac023806700b20e941f683fb014603c4191406786961394326805703a9011e01986eb001619f413580470e920e94003843707f60ec403381a90d3e025c21240678a3e019c302409782ee03bc0b74071869e05f401580410112025c03880e301b20094271840709d5036607a8059074a0fec39283470c7e101c06c40f58bfa101c30a40e380b21fbc1d283ed07f6028e0a1866f02ae1352038c05900e21bac33e826b0a3a05dc2fe877f08d20fec19f857e812f18ec03884070cfa025c272864d01c6147a044c08900820d3c0be80a300b203d407885ee81eb0d3c0be80410112028c073c05900660e1c1a380f101ce184a078c033074a10041fd847701d61dfc09e812f0365039e02c8129086e0e9423383fb04da1c940bc8761064a1c6434f84a1093a0a9c0fa828d0512090417f81f681b318543928660815319bc3fc8612814700cc02b8605074a0fec3928200811302a4051808900821e3c020817d06960364012834700b20e9409483fb04321984337861281b30d1c27482b1062d02a6020825a81470224020802b014602a43a081810cfa0a1c319851b02ee062c2568271068e18c2054c0a3089617aa051c02b02fa022402080a30152060433e828703ca0d1c22286bf04da1f4a054c0410fb5028e04480a303020a1c015867d0e820104053c6150a22062c13781770959) (q (ReplayFast.packedGroup 6 0xe642358287021901ae03280678cd6009c1a7807880cb009c01a8065039a021c3358773069e1fc4014877b00b600a41b986250c3a136c156876300d608f42cf80d1047101961bd867d004e1dcc04381cd004e00d4187866b069e0edc1b986210a2e136c05d861c80bb007c04b4057802e004425a40318036004426140278cd60d2c02b80670c2a17f42e480650cd6185c3f2860500b600c41a3802680630a3c2ba87a900621bbc07282b8804f18542fe8605051e184c02d801b0dde165c147807d0a22016c0178435074a1cc4013826b09aa017404640678cd60d2c02b80650fea1f6c3f2866b06ea193c333828f00ce02141a38568810b0794076864f00b605e439286bf07f60fd4135826d086a0f6431a8267090e0894168845a80cf0a3c02d8375083216fc0188093003606e415f80670e6614941d3823d048a084404484ec80af19ac1a588070122019400e83a700ca0dec3fa87e50136015c1b980850c1a08d4312408586e603b431285790c1a1884058801b051e0c0c0e1808f02f2019c193842f004e060c23184db010a1a8c10184028137200401883730c1a1894196805b0036019a04bc01109bd01960328095869619aa049c031002e1d7a032c66b068e0192036c48b091a04b2032c0930fea019403686150bfa1814309828f014601f600b83c7086a00ba036c0930fea01943ed807d0cfa01b41a986e702fa1dfc1fd843506ea15a42928667051e0f1a049c0910cd60d2c1bd87f500ca0edc373817d07e219f4047c3730c4a0dcc0e184350c42145c00b802e811b04740cb80cc8117007c00884dc810b187402184da80f301e42e44019869e0062041c37b00f300142ec4077805a0132034c0fb010500de0c78297009a07940fd83f70cf21adc118803706d9019e094842d086e03f2031c05b057e10e4399405980a60d8201fc2970f0100f60c7838880530dec0024023804203e2002c79100460014008805b06ea07142f4400580520de4002402380b2019c048803f00d21114008805b00d20dd4014807300ee162c0dc86810272008c1ee867702da060c0a5855b0b5a018c01e407788ba156a034c05b01da1b941c781cd00d2116420c40738022008407085b280d300441f0802f0b0e1f3432e406780521fb202cc79100ce05f402c802906f2001400881c50ff90016266800509dd019e1ba85df00ce02440e6817d03ca0dd402c802900d213b2036c179088a19f42ac40698022198c2af865e80cf0dd42ef803f874e02443e887c2807b045c04640358126034a00cc019009e01ba00cc019001619aa00cc087007a006402780ea803300640be803d009e019c031840500d200fc2f0849b093217142b682c106ee067401a4069803205f403386e5007a013c3db804f00f20474159806900da0ddc03885cf0b96174c1a385cd06c605ec03b407184de016c042406d8a0a1f442898377068e1462034c079023a0acc02780970be2171c2fa817706ee17e41a3824c80cf016c00c817d0dca00f402780670bc2126c24c85350b8a14240bb807104de1ef41f083fb07f20be40b781d1030a06340f7840d08120ddc0f64067874e0dcc0488066807b013c01e85ee809f0dec1a98029810e01ca012c3790a4d00660128019076e0dec012c7eb0033021c0148073009e076c01f823d004a1dd400e867d060600642828509000a074a012c029009e076c11e803f00e603b42f785e300d20064012830480d31c0414d80a30a220024109809d05ba023a027c029074e01a400e867d060601cc027807906ee0dcc2f3806d0b9e0014313406d8ba20014045404f80e60e9c034806d0ee200741b9866b009e179a045c0c30a3101b60398029074e01a400e867d06060474159806d0b9e06ac28a406d80e600a400e867d06060254045806c812b0ddc04a83470ba502561a381ab0a3102461a3866a811705fc141808b0b9a141413683630d49022e3e885dd0a2609bc0388019066e1222033c0670ba10216280807080f309540b28215011501de394817f05061222039c37b00d30e9c01ec03d0cd500d61a285e4805300a43354033868e0ad2014c02900661aa412a8181068e0d2c16e829f056a0aac1a08151006a0dec1b985d70ba218841c285e6806b01a401a879280670e9c076803d06f60dcc30e85d10066179c1a38066807b1e4c002803d00d31ff42f1403d868e1f442b44029874e01a41bd83730606175c2e8859f003e00a40ee844d04da00f2034c0690b9214f42cb801f0f620d1c10c861280d30dd42ef85ad0ab6007c3d883470432198a00cc01900d101b630d87d10b9501a613786890485019e3e88620809b07941af404b83ce0d7a024c37906ea196a007c00f098200442b5400f8036003a023c533003e14da022c5d500221382009c045003e004c26540458b8e00442674041831e0eb201ec625068a1882017c17907c20fec09a845305f9005602580148057015c23b400f801e132a005c00b06f6009600580050f21002e00580050ee1002e2e48005805e0014008801b002e007c012802b0066018c00580ed02b2159405680ab098615f427c81d7047a094c2bf84a30b1500ce0be80050022006c00b801f00660094020802b027601140238375007a012431a867d00e613f2024c67d09fa12d4042851a808b006c1ba87f7007b070438883e907d619dc1ff877f0266) (ReplayFast.packedGroup 6 0x1f54003c091001a001400380110bde184c029800e80230e9c02983730c42003e0168026801b0014029802d06f6016c2b44007801a04540068005000e0d141a4806f005a089c2a08062800f00340028007069a00b41a583710522018a003c013001a001c002822700221504008802d0086003c094805500dd003e2168437037a003a008c0110d6a08bc166823d019e0c34143805880270014009800d069205f43c1801480270014006801302fa1e0c0028015886e10b40de806e80270d34002800d005a004413d8221069e08f4142803f0fc5004602983d7002200a430a401187ae0fec1b986250bba07f2007c6070c1206ec305400d8faa00140068055005a04a421b842d037900363ea8005001a0dec007834d06a5003e1bd8353005a08bc1a7823d0fd20a5c0298732801b00341a48354801b0014016837b088a014c24f4007800e00441d78007001a004c007838f060d004e0098021000d004e00280130522001c001800106f603940184013800e004400c8011069e0dfa003c007002614f400980070f69004e0488095000a004c0038055005a120400a821f061d004e009866a802b184c00a8614802701fc003c7d5000a0034009800706f60a4401680ed057e00740ad4007800a0034009838706f603b41a38007005a0a4415f815b06260f2c2168053047602fc18f82e305420c2c1e1806d0eca01cc0bc8630800f00b40298291057e09ac1a3839d070e0d2c20580070b120d442c34007805a0a4415f815b0626014c00383c107ae0f840dc8487016e198427484a90045004e002837b0056004c01783450f3100be0168053024e1adc14b818f06be012c1b08081035e13bc01c868480270dec015805307ae0fec016802f0fd20d3432580130ca100be0c7804b06421992015c05307ae0d2c1a38029069e1932014c3fb031e0c842b44023805a015409386790ce202fc18f8249048e1b4200ec31306f208ec05f84ef096212bc18f824905421b4200cc37b0b85003600680190022120200cc17d001a0454002800d0fca0064182871d00dd00661a580190c16095c30a40198e720fec0c78321068e182412b8612802b05e40fe81a1002a0fd401c8742802b00b414b818f095607f2006c00d002205f400c800d000a0054010801d0046176c1bd8030804700440148291004607940bc87250d7e0fec1358435044a1a541688030805300441bf402386f613a200ac01f069e0054011806104f61ad4117822b05a20b3405281e900f5008e00880170045005602e8377008900363ea8005001a05f439c83fb0e4a00b4026874f086e00a4015801504ae19941a2866880570124014c73907f61c94016804d0052095c1a38450805300b4026837b00d10036002800d00520dec2dd8053005a009c2de8347050900a6002802d00a2049c1cb873908020fec3a78421085a0034130802906f6079439283a7048a037c0818765082e0c5414a828b05c200ac0dc82c3088611241e183f304ee02641bc803b06121ecc05a402b806e060c0154029800a1ce41fd802d06f600bc026834509d50036002802d005200cc01a82d10d6a0894135827906ca014c1ce800d0cee05bc1a781ea806b014416886b5044a09e41bd844500e500ce002802900660dec1bc834f0b8100ce01680510e721004019837b06f200ac0c18035006f06cc0a48684806b06e42c6834b0b1100ce0168036805f1c942744029805e0d34014402f80ee0192014c37b09d5008e1bc84b880430dec02e401d86f6015a00cc37b0979005614886f28027079c0bc872c800b19ac00980050975004e00980050fbd004e0028115068e00140148015069e0d2c00986130ffe17ba009c0330026006401185f309ae187c00e80710042063c1d5851302fa017c1af81df00cd008e0198013005e1f4401184ce8033014c30484d3003217b200ac347000a00a402980150c2618442f781790fa216c4302834d0c2a063c1b1826504ea120c2884015868e00140148015006a1dea00cc021004d00561a3877b00320bdc00a877d075a063c1874029839a0d2c0438347000a00a426a86130c2a01043084029810e0d2c1a38005069e00a43bd817906e618941e6861c8053182430584d302f2063c00881fd075a0fd430383d908ca035200ac34d076d00163ee834f000a00f41a78083069e00a43e5837b002900a61a7804f039a0d2c1a3802906f6139432686490082192a01ec03d069e00161bd80050aa100f6029803d069e013c1bd8005002a01e4272808b00420d1c013864a807b021c1bd8005069e01e4272803d00d30d2c326403d80420044002804d02fa1b9401e851e80cf008402a839d08e6164414982fb00d101961bd84c880b70e940604027874a1e2a004c66b068e002200ac62d000a17ba004c66b004e0d3c00a80090c9600a4309400980b6005400480270cd60d3c3f580050fa217ba02dc067002b016c013801500521dea02dc0270ee6002400a8029006b0dcc3e885f6802b05543354009804e01940e6807d000a01ac3098027010e001401a84d50012016c0028011005e0ed422c87a90ace184405880ed002a117c28883dd0cee0bf40c1814b029e08340d2809f00e900d60138035000a021c33e861509aa144405d861080fb01ac032866b004e00d41a7864b0c9a021c32784e5039a19241b182ad02ba117c11e83db046e))) (q (ReplayFast.packedGroup 2 0x1c00d800300020014007829101ca036a007c00d000e006c00b800f00de004613d834f081615ea007c31d0a210036003800d003e0e9a006c00d000e006c0018001000a0dec1ba858b01ae193a006c007003e0d3c084834f000e006c006827b06f60de4205858c801b0d3c003801706f60092003c007022a) (q (ReplayFast.packedGroup 1 0x1724000877100071fec000c005000e0004001801700360034007804709ea14a4113853d0022151429d80e506961502007c7d5001b001c00f83a7001a) (ReplayFast.packedGroup 0 0x66b0016113c00480010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13154 : (runProg 6 (evenMask 217) (s13154,get4 s13154 0) p13154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h82 h85 h89 h105 h114 h117 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s13154 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1578 32),Z3560,(R Z7701 u89 89)⟩,⟨Z323,Z1972,Z3874,Z323⟩,⟨Z694,Z2310,Z6941,Z694⟩,⟨(R (R Z1146 u82 82) u85 85),(R u57 Z3015 57),(R Z7265 u105 105),(R (R Z1146 u82 82) u85 85)⟩⟩,⟨⟨(R u1 Z89 1),(R (R (R Z1761 u66 66) u97 97) u114 114),Z3641,(R (R Z7725 u89 89) u123 123)⟩,⟨Z386,(R u48 Z2041 48),(R (R Z6507 u89 89) u105 105),Z386⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2410 48),(R Z7017 u105 105),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1235 96),Z3323,(R Z7355 u105 105),(R u96 Z1235 96)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1820,Z3706,(R (R Z7780 u105 105) u123 123)⟩,⟨(R Z507 u66 66),Z2145,(R Z6753 u89 89),(R Z507 u66 66)⟩,⟨Z953,(R (R Z2677 u114 114) u115 115),(R Z7124 u89 89),Z953⟩,⟨Z1374,Z3412,(R Z7473 u105 105),Z1374⟩⟩,⟨⟨(R u65 Z227 65),Z1871,Z3799,(R Z7823 u105 105)⟩,⟨Z588,(R u48 Z2243 48),Z6847,Z588⟩,⟨Z1021,(R Z2838 u115 115),(R Z7168 u123 123),Z1021⟩,⟨(R u21 Z1474 21),Z3495,(R Z7578 u89 89),(R u21 Z1474 21)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1642 32),Z3589,(R Z7707 u89 89)⟩,⟨Z330,Z1978,Z5477,Z330⟩,⟨Z719,Z2316,(R Z6960 u89 89),Z719⟩,⟨(R u21 Z1160 21),(R Z3181 u58 58),(R Z7274 u105 105),(R u21 Z1160 21)⟩⟩,⟨⟨(R u1 Z99 1),Z1770,Z3647,(R (R Z7732 u89 89) u123 123)⟩,⟨(R u65 Z434 65),(R u112 Z2061 112),(R Z6635 u105 105),(R u65 Z434 65)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2471 48),(R Z7042 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1244 96),Z3328,(R Z7377 u105 105),(R u96 Z1244 96)⟩⟩,⟨⟨(R u1 Z195 1),Z1827,Z3712,(R Z7797 u105 105)⟩,⟨(R Z534 u9 9),Z2177,(R Z6786 u105 105),(R Z534 u9 9)⟩,⟨(R (R Z983 u67 67) u81 81),(R u117 (R u113 Z2713 113) 117),(R Z7130 u105 105),(R (R Z983 u67 67) u81 81)⟩,⟨Z1383,Z3428,(R (R (R Z7515 u82 82) u89 89) u105 105),Z1383⟩⟩,⟨⟨Z267,(R Z1919 u97 97),Z3817,(R Z7829 u105 105)⟩,⟨Z614,(R u48 Z2255 48),(R Z6864 u105 105),Z614⟩,⟨(R Z1041 u82 82),Z2867,(R Z7200 u123 123),(R Z1041 u82 82)⟩,⟨Z1485,Z3501,(R (R Z7616 u105 105) u123 123),Z1485⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1723,Z3616,(R (R Z7712 u89 89) u105 105)⟩,⟨(R Z349 u67 67),Z1990,Z6131,(R Z349 u67 67)⟩,⟨Z735,(R u48 Z2349 48),(R (R Z6985 u89 89) u105 105),Z735⟩,⟨Z1166,(R u48 (R u32 Z3283 32) 48),(R Z7321 u89 89),Z1166⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1788 u33 33) u51 51),Z3663,(R Z7749 u105 105)⟩,⟨Z459,(R u112 Z2071 112),(R Z6651 u105 105),Z459⟩,⟨Z895,(R u112 Z2478 112),(R Z7075 u105 105),Z895⟩,⟨(R u57 Z1267 57),Z3372,(R Z7436 u89 89),(R u57 Z1267 57)⟩⟩,⟨⟨(R u1 Z205 1),Z1847,Z3756,(R Z7802 u105 105)⟩,⟨Z554,(R u122 Z2182 122),(R Z6830 u89 89),Z554⟩,⟨Z989,Z2750,(R Z7145 u105 105),Z989⟩,⟨(R u32 Z1424 32),Z3446,(R (R (R Z7520 u82 82) u89 89) u123 123),(R u32 Z1424 32)⟩⟩,⟨⟨Z277,Z1934,Z3825,Z277⟩,⟨Z634,(R u112 Z2275 112),Z6874,Z634⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R u57 (R u49 Z2904 49) 57),(R Z7239 u89 89),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u32 Z1523 32),Z3509,(R Z7691 u89 89),(R u32 Z1523 32)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1735 u33 33) u50 50),Z3632,(R (R Z7717 u89 89) u105 105)⟩,⟨Z354,Z2021,(R Z6405 u89 89),Z354⟩,⟨Z765,(R u48 Z2363 48),(R Z6991 u89 89),Z765⟩,⟨Z1193,Z3317,(R Z7347 u89 89),Z1193⟩⟩,⟨⟨Z160,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3675,(R Z7768 u123 123)⟩,⟨(R Z483 u9 9),(R u57 Z2095 57),Z6730,(R Z483 u9 9)⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z2650 u50 50) u51 51),(R Z7119 u89 89),(R (R Z908 u17 17) u50 50)⟩,⟨Z1315,Z3384,(R (R Z7442 u89 89) u123 123),Z1315⟩⟩,⟨⟨(R u1 Z212 1),Z1857,Z3763,(R Z7810 u123 123)⟩,⟨(R Z562 u67 67),Z2209,(R Z6835 u89 89),(R Z562 u67 67)⟩,⟨Z993,Z2797,(R Z7153 u105 105),Z993⟩,⟨(R u96 Z1450 96),Z3488,(R (R Z7539 u82 82) u105 105),(R u96 Z1450 96)⟩⟩,⟨⟨(R Z296 u66 66),Z1956,Z3861,(R Z296 u66 66)⟩,⟨Z646,(R u112 Z2287 112),(R Z6910 u105 105),Z646⟩,⟨(R u21 Z1102 21),(R u57 (R u49 Z2911 49) 57),(R (R Z7246 u89 89) u123 123),(R u21 Z1102 21)⟩,⟨(R u96 Z1557 96),Z3521,(R Z7696 u89 89),(R u96 Z1557 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u96 Z1604 96),Z3564,(R (R Z7703 u89 89) u123 123)⟩,⟨Z326,Z1973,Z3875,Z326⟩,⟨Z695,Z2313,Z6945,Z695⟩,⟨Z1148,(R Z3075 u58 58),(R Z7270 u123 123),Z1148⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1762 u66 66) u97 97) u114 114),Z3642,(R Z7726 u89 89)⟩,⟨Z403,(R u48 Z2044 48),(R (R Z6508 u89 89) u105 105),Z403⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2432 112),(R Z7018 u105 105),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1236 96),Z3325,(R Z7370 u105 105),(R u96 Z1236 96)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1821,Z3707,Z7787⟩,⟨(R Z509 u66 66),(R Z2159 u58 58),(R Z6757 u105 105),(R Z509 u66 66)⟩,⟨(R (R Z959 u17 17) u51 51),(R (R Z2678 u114 114) u115 115),(R (R Z7126 u89 89) u123 123),(R (R Z959 u17 17) u51 51)⟩,⟨Z1375,Z3417,(R Z7488 u123 123),Z1375⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1894 u33 33) u53 53),Z3810,(R (R Z7825 u105 105) u123 123)⟩,⟨Z593,(R u48 Z2247 48),(R Z6849 u105 105),Z593⟩,⟨Z1023,Z2841,(R Z7177 u89 89),Z1023⟩,⟨(R u21 Z1480 21),Z3496,(R (R Z7581 u89 89) u105 105),(R u21 Z1480 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R u96 Z1644 96),Z3613,(R Z7708 u89 89)⟩,⟨Z336,Z1984,(R Z6001 u105 105),Z336⟩,⟨Z720,Z2318,(R Z6982 u89 89),Z720⟩,⟨(R u21 Z1161 21),(R u122 Z3189 122),(R (R Z7276 u105 105) u123 123),(R u21 Z1161 21)⟩⟩,⟨⟨(R u1 Z100 1),Z1772,Z3649,(R Z7739 u123 123)⟩,⟨(R u65 Z437 65),(R u112 Z2064 112),(R (R Z6646 u105 105) u123 123),(R u65 Z437 65)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2472 112),Z7045,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1245 96),Z3339,(R Z7379 u105 105),(R u96 Z1245 96)⟩⟩,⟨⟨(R u1 Z199 1),Z1828,Z3715,(R Z7798 u105 105)⟩,⟨(R Z538 u9 9),(R u122 Z2178 122),(R (R Z6795 u82 82) u89 89),(R Z538 u9 9)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u117 (R u113 Z2718 113) 117),(R Z7135 u123 123),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1394,Z3430,(R (R Z7516 u82 82) u89 89),Z1394⟩⟩,⟨⟨Z270,Z1924,Z3820,(R (R Z7832 u105 105) u123 123)⟩,⟨Z616,(R u48 Z2259 48),(R Z6865 u105 105),Z616⟩,⟨(R u21 Z1044 21),Z2890,(R (R Z7204 u82 82) u89 89),(R u21 Z1044 21)⟩,⟨(R u21 Z1486 21),Z3503,(R Z7688 u89 89),(R u21 Z1486 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1725,Z3617,(R (R Z7713 u89 89) u105 105)⟩,⟨(R Z351 u67 67),Z1993,(R Z6225 u123 123),(R Z351 u67 67)⟩,⟨Z738,(R u48 Z2350 48),(R Z6987 u89 89),Z738⟩,⟨Z1167,(R u48 (R u32 Z3284 32) 48),(R Z7343 u89 89),Z1167⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1789 u33 33) u51 51),Z3665,(R Z7750 u105 105)⟩,⟨Z471,(R u112 Z2073 112),(R Z6720 u89 89),Z471⟩,⟨Z900,(R u112 Z2481 112),(R (R Z7084 u82 82) u89 89),Z900⟩,⟨(R (R Z1275 u9 9) u17 17),Z3375,(R (R Z7437 u89 89) u105 105),(R (R Z1275 u9 9) u17 17)⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),Z1848,Z3758,Z7804⟩,⟨Z557,Z2189,(R Z6831 u89 89),Z557⟩,⟨Z990,(R (R Z2756 u50 50) u53 53),Z7146,Z990⟩,⟨(R u32 Z1425 32),Z3452,(R (R Z7521 u82 82) u89 89),(R u32 Z1425 32)⟩⟩,⟨⟨Z282,Z1941,Z3829,Z282⟩,⟨(R Z639 u9 9),(R u112 Z2279 112),(R Z6879 u123 123),(R Z639 u9 9)⟩,⟨Z1095,(R u57 (R u49 Z2907 49) 57),(R Z7240 u89 89),Z1095⟩,⟨(R u32 Z1530 32),Z3510,(R Z7692 u89 89),(R u32 Z1530 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1736 u33 33) u50 50),Z3635,(R Z7718 u89 89)⟩,⟨Z379,Z2022,(R Z6407 u89 89),Z379⟩,⟨Z773,(R u112 Z2385 112),(R Z6994 u105 105),Z773⟩,⟨(R u32 Z1203 32),Z3319,(R Z7348 u89 89),(R u32 Z1203 32)⟩⟩,⟨⟨Z163,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3699,(R Z7769 u105 105)⟩,⟨(R Z484 u9 9),(R (R Z2105 u9 9) u33 33),(R Z6737 u89 89),(R Z484 u9 9)⟩,⟨Z936,(R (R Z2651 u50 50) u51 51),(R Z7120 u89 89),Z936⟩,⟨Z1324,Z3385,(R Z7446 u105 105),Z1324⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z1859,Z3764,(R Z7817 u123 123)⟩,⟨(R Z564 u67 67),Z2212,(R (R Z6837 u89 89) u123 123),(R Z564 u67 67)⟩,⟨Z999,(R (R Z2808 u51 51) u53 53),(R (R Z7156 u105 105) u123 123),Z999⟩,⟨(R u96 Z1456 96),Z3489,(R (R Z7544 u82 82) u123 123),(R u96 Z1456 96)⟩⟩,⟨⟨(R Z298 u66 66),Z1957,Z3864,(R Z298 u66 66)⟩,⟨Z670,Z2295,(R Z6915 u123 123),Z670⟩,⟨(R u21 Z1105 21),(R u57 (R u49 Z2913 49) 57),(R Z7247 u89 89),(R u21 Z1105 21)⟩,⟨(R u96 Z1559 96),Z3524,(R Z7697 u89 89),(R u96 Z1559 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u96 Z1605 96),Z3572,(R (R Z7705 u89 89) u105 105)⟩,⟨Z328,Z1975,Z3876,Z328⟩,⟨Z702,Z2314,(R (R Z6948 u82 82) u89 89),Z702⟩,⟨(R u21 Z1151 21),(R u122 Z3092 122),(R Z7272 u105 105),(R u21 Z1151 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3644,(R (R Z7728 u89 89) u123 123)⟩,⟨Z404,(R u48 Z2050 48),(R (R Z6526 u89 89) u123 123),Z404⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2433 112),(R (R Z7020 u105 105) u123 123),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1238 96),Z3326,Z7371,(R u96 Z1238 96)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1822,Z3708,(R Z7789 u123 123)⟩,⟨Z512,(R Z2162 u58 58),(R Z6762 u123 123),Z512⟩,⟨(R (R Z960 u17 17) u51 51),(R u117 (R u113 Z2708 113) 117),(R Z7127 u89 89),(R (R Z960 u17 17) u51 51)⟩,⟨Z1376,Z3424,(R (R Z7490 u82 82) u89 89),Z1376⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1896 u33 33) u53 53),Z3813,(R Z7826 u105 105)⟩,⟨Z595,(R u48 Z2253 48),(R Z6856 u105 105),Z595⟩,⟨Z1025,Z2865,(R Z7181 u105 105),Z1025⟩,⟨(R u21 Z1483 21),Z3498,(R Z7583 u89 89),(R u21 Z1483 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1649 96),Z3614,(R (R Z7710 u89 89) u123 123)⟩,⟨(R Z347 u67 67),Z1988,(R Z6003 u105 105),(R Z347 u67 67)⟩,⟨Z721,Z2336,(R Z6983 u89 89),Z721⟩,⟨(R u21 Z1162 21),(R Z3260 u123 123),(R Z7277 u105 105),(R u21 Z1162 21)⟩⟩,⟨⟨(R u1 Z101 1),Z1774,Z3651,(R Z7741 u105 105)⟩,⟨(R u65 Z443 65),(R u112 Z2065 112),(R (R Z6648 u105 105) u123 123),(R u65 Z443 65)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2474 112),(R Z7046 u105 105),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u57 Z1258 57),Z3352,(R (R Z7381 u105 105) u123 123),(R u57 Z1258 57)⟩⟩,⟨⟨(R u21 (R u1 Z200 1) 21),Z1845,Z3719,(R Z7799 u105 105)⟩,⟨Z541,(R u122 Z2179 122),(R Z6811 u105 105),Z541⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u117 (R u113 Z2719 113) 117),(R Z7138 u105 105),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1403,Z3433,(R (R Z7517 u82 82) u89 89),Z1403⟩⟩,⟨⟨Z272,Z1930,Z3821,(R Z7838 u123 123)⟩,⟨Z618,(R u112 Z2269 112),(R (R Z6867 u105 105) u123 123),Z618⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z2891,(R Z7216 u89 89),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1489,Z3505,(R Z7689 u89 89),Z1489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1727,Z3619,(R (R Z7714 u89 89) u105 105)⟩,⟨(R Z352 u67 67),Z1995,(R Z6227 u123 123),(R Z352 u67 67)⟩,⟨Z749,(R u48 Z2359 48),(R Z6988 u89 89),Z749⟩,⟨Z1180,(R u112 (R u96 Z3300 96) 112),(R Z7345 u89 89),Z1180⟩⟩,⟨⟨Z141,(R (R Z1791 u33 33) u51 51),Z3668,(R (R Z7752 u105 105) u123 123)⟩,⟨Z475,(R u112 Z2076 112),(R Z6724 u105 105),Z475⟩,⟨(R (R Z906 u17 17) u50 50),(R u112 Z2487 112),(R Z7096 u89 89),(R (R Z906 u17 17) u50 50)⟩,⟨Z1307,Z3378,(R Z7439 u89 89),Z1307⟩⟩,⟨⟨(R u1 Z207 1),Z1854,Z3759,(R Z7806 u123 123)⟩,⟨(R Z559 u67 67),Z2204,(R (R Z6832 u89 89) u105 105),(R Z559 u67 67)⟩,⟨Z991,(R (R Z2757 u50 50) u53 53),(R Z7150 u123 123),Z991⟩,⟨(R u96 Z1444 96),Z3458,(R Z7530 u82 82),(R u96 Z1444 96)⟩⟩,⟨⟨(R Z294 u66 66),Z1943,Z3830,(R Z294 u66 66)⟩,⟨(R Z640 u9 9),(R u112 Z2281 112),(R Z6890 u89 89),(R Z640 u9 9)⟩,⟨(R u21 Z1100 21),(R u57 (R u49 Z2908 49) 57),(R (R Z7241 u89 89) u105 105),(R u21 Z1100 21)⟩,⟨(R u32 Z1532 32),Z3517,(R Z7693 u89 89),(R u32 Z1532 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1737 u33 33) u50 50),Z3637,(R (R Z7721 u89 89) u123 123)⟩,⟨Z380,Z2024,(R (R Z6505 u89 89) u105 105),Z380⟩,⟨Z774,(R u112 Z2389 112),(R Z7002 u105 105),Z774⟩,⟨(R u32 Z1206 32),Z3321,(R Z7349 u89 89),(R u32 Z1206 32)⟩⟩,⟨⟨Z165,Z1818,Z3701,(R Z7774 u123 123)⟩,⟨Z489,Z2136,(R Z6741 u105 105),Z489⟩,⟨Z941,(R (R Z2652 u50 50) u51 51),(R (R Z7121 u89 89) u105 105),Z941⟩,⟨(R Z1330 u58 58),Z3388,(R Z7469 u105 105),(R Z1330 u58 58)⟩⟩,⟨⟨(R u65 Z221 65),Z1860,Z3793,(R Z7818 u105 105)⟩,⟨Z565,Z2233,Z6840,Z565⟩,⟨Z1005,(R (R Z2810 u51 51) u53 53),(R Z7161 u123 123),Z1005⟩,⟨(R u96 Z1458 96),Z3491,(R (R Z7547 u82 82) u105 105),(R u96 Z1458 96)⟩⟩,⟨⟨Z300,Z1967,Z3866,Z300⟩,⟨Z676,Z2300,(R Z6925 u105 105),Z676⟩,⟨Z1114,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7250 u105 105),Z1114⟩,⟨(R u32 Z1574 32),Z3525,(R (R Z7698 u89 89) u105 105),(R u32 Z1574 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u96 Z1606 96),Z3578,(R Z7706 u89 89)⟩,⟨Z329,Z1977,Z3881,Z329⟩,⟨Z714,Z2315,(R (R Z6952 u82 82) u105 105),Z714⟩,⟨Z1155,Z3105,(R Z7273 u105 105),Z1155⟩⟩,⟨⟨(R u1 Z92 1),Z1765,Z3645,(R Z7729 u89 89)⟩,⟨Z405,(R u112 Z2058 112),(R (R Z6528 u89 89) u123 123),Z405⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2434 112),(R Z7021 u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1241 96),Z3327,(R Z7375 u123 123),(R u96 Z1241 96)⟩⟩,⟨⟨Z194,Z1825,Z3710,(R Z7792 u123 123)⟩,⟨(R Z533 u9 9),(R u122 Z2176 122),(R Z6772 u105 105),(R Z533 u9 9)⟩,⟨(R (R Z962 u17 17) u51 51),(R u117 (R u113 Z2712 113) 117),Z7129,(R (R Z962 u17 17) u51 51)⟩,⟨Z1380,Z3427,(R (R Z7512 u82 82) u89 89),Z1380⟩⟩,⟨⟨(R Z244 u85 85),(R (R Z1897 u33 33) u53 53),Z3816,(R (R Z7828 u105 105) u123 123)⟩,⟨Z606,(R u48 Z2254 48),(R Z6861 u123 123),Z606⟩,⟨(R Z1037 u82 82),Z2866,(R Z7195 u105 105),(R Z1037 u82 82)⟩,⟨(R u21 Z1484 21),Z3500,(R (R Z7586 u89 89) u123 123),(R u21 Z1484 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1658 96),Z3615,(R Z7711 u89 89)⟩,⟨(R Z348 u67 67),Z1989,(R Z6075 u105 105),(R Z348 u67 67)⟩,⟨Z724,(R Z2344 u105 105),(R Z6984 u89 89),Z724⟩,⟨(R u21 Z1164 21),(R u48 (R u32 Z3280 32) 48),(R Z7300 u105 105),(R u21 Z1164 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1783,Z3661,(R Z7746 u123 123)⟩,⟨(R (R Z455 u89 89) u105 105),(R u112 Z2067 112),(R Z6649 u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z894,(R u112 Z2477 112),Z7060,Z894⟩,⟨(R u57 Z1261 57),Z3359,(R Z7435 u89 89),(R u57 Z1261 57)⟩⟩,⟨⟨(R u1 Z201 1),Z1846,Z3733,(R (R Z7801 u105 105) u123 123)⟩,⟨Z551,Z2180,(R Z6829 u89 89),Z551⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u117 (R u113 Z2724 113) 117),Z7141,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1414 32),Z3445,(R (R Z7518 u82 82) u89 89),(R u32 Z1414 32)⟩⟩,⟨⟨Z275,Z1931,Z3823,Z275⟩,⟨Z628,(R u112 Z2273 112),(R Z6868 u105 105),Z628⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z2892,(R Z7238 u89 89),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u32 Z1520 32),Z3506,(R (R Z7690 u89 89) u105 105),(R u32 Z1520 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1730,Z3620,(R (R (R Z7716 u89 89) u105 105) u123 123)⟩,⟨Z353,Z1996,(R Z6267 u105 105),Z353⟩,⟨Z761,(R u48 Z2360 48),(R (R Z6990 u89 89) u123 123),Z761⟩,⟨Z1191,(R u112 (R u96 Z3310 96) 112),(R (R Z7346 u89 89) u105 105),Z1191⟩⟩,⟨⟨Z154,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3670,Z7759⟩,⟨(R Z480 u9 9),(R u57 Z2089 57),Z6727,(R Z480 u9 9)⟩,⟨(R (R Z907 u17 17) u50 50),Z2647,(R Z7118 u89 89),(R (R Z907 u17 17) u50 50)⟩,⟨Z1312,Z3380,(R Z7440 u89 89),Z1312⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),Z1856,Z3760,Z7808⟩,⟨(R Z560 u67 67),Z2205,(R Z6834 u89 89),(R Z560 u67 67)⟩,⟨Z992,(R (R Z2759 u50 50) u53 53),(R Z7152 u105 105),Z992⟩,⟨(R u96 Z1445 96),Z3465,(R (R Z7537 u82 82) u123 123),(R u96 Z1445 96)⟩⟩,⟨⟨(R Z295 u66 66),Z1948,Z3854,(R Z295 u66 66)⟩,⟨(R Z644 u9 9),(R u112 Z2286 112),(R Z6906 u89 89),(R Z644 u9 9)⟩,⟨(R u21 Z1101 21),(R u57 (R u49 Z2910 49) 57),(R Z7244 u89 89),(R u21 Z1101 21)⟩,⟨(R u32 Z1533 32),Z3519,(R (R Z7695 u89 89) u123 123),(R u32 Z1533 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1759 u97 97) u114 114),Z3639,(R Z7723 u89 89)⟩,⟨Z382,Z2027,(R (R Z6506 u89 89) u105 105),Z382⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2402 48),(R Z7009 u105 105),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1221 32),Z3322,(R (R Z7351 u89 89) u123 123),(R u32 Z1221 32)⟩⟩,⟨⟨Z186,Z1819,Z3703,(R Z7777 u105 105)⟩,⟨(R Z506 u66 66),Z2141,(R Z6746 u123 123),(R Z506 u66 66)⟩,⟨Z942,Z2673,(R Z7123 u89 89),Z942⟩,⟨Z1360,Z3392,(R (R Z7472 u105 105) u123 123),Z1360⟩⟩,⟨⟨(R u65 Z225 65),Z1869,Z3794,(R (R Z7821 u105 105) u123 123)⟩,⟨Z567,(R (R Z2238 u105 105) u123 123),(R Z6841 u105 105),Z567⟩,⟨Z1014,Z2823,(R Z7165 u123 123),Z1014⟩,⟨Z1466,Z3493,(R (R (R Z7550 u82 82) u105 105) u123 123),Z1466⟩⟩,⟨⟨Z322,Z1969,Z3868,Z322⟩,⟨Z679,Z2304,(R Z6935 u89 89),Z679⟩,⟨(R (R Z1144 u82 82) u85 85),(R u57 Z3000 57),(R Z7258 u105 105),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u32 Z1577 32),Z3559,(R Z7700 u89 89),(R u32 Z1577 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13154 ok13154)
