import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s32199 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3539285) (lf 7231925407792333471780) (lf 286731)) (node (lf 11879702673) (lf 7822131141761518780444) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378728590) (lf 7896161326730020814902) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140203773255855) (lf 1071939183813967894) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114908697059469) (lf 3473791) (lf 137454792163436) (lf 114908697059469)) (node (lf 3825655833) (lf 8855364982673246896156) (lf 3825655833) (lf 3825655833)) (node (lf 5839151127) (lf 9298122900026426048596) (lf 5839151127) (lf 5839151127)) (node (lf 69827377979451) (lf 107761535320076) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15944730714125) (lf 6198808649475800924176) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 9371873817837565493278) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 1107963582316724238) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 1107967979624251412) (lf 3187075) (lf 3187075))) (node (node (lf 12282355879) (lf 8855139800492854706200) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 9372026945722454507560) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 14093918290) (lf 1712289) (lf 1712289)) (node (lf 3211559) (lf 9002893895968383074326) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261177481) (lf 3260771) (lf 111061815083046) (lf 110512261177481)) (node (lf 12483723443) (lf 6862963500321660567580) (lf 12483723443) (lf 12483723443)) (node (lf 16174948559) (lf 9371873833230728282170) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 11946491954) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836387863) (lf 927833887449874467) (lf 9076861031641613434930) (lf 47830836387863)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 9298276037806919712880) (lf 5973401685) (lf 5973401685)) (node (lf 139654890217658) (lf 801718802353127438) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 17044242358287) (lf 7895918111459421437968) (lf 17044242358287) (lf 17044242358287)) (node (lf 516153) (lf 7379481348182792060968) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 17248206870) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 882796790993436692) (lf 3178765) (lf 3178765))) (node (node (lf 828759099802157192) (lf 8855193843688383250456) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 120410416455883) (lf 7600896323561772761134) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449976939) (lf 1157560356110778418) (lf 7449976939) (lf 7449976939)) (node (lf 3277107) (lf 8781388854094412939290) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9887797112474236461066) (lf 3506545) (lf 9002956955159259398182) (lf 9887797112474236461066)) (node (lf 9002857885867424759972) (lf 9371729701549977747484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14631469267) (lf 9371873840927309676616) (lf 14631469267) (lf 14631469267)) (node (lf 69827109511223) (lf 1126007668109951044) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107210772) (lf 1144014369366392867) (lf 9076870056433054236754) (lf 84628054252200188107210772)) (node (lf 1126004373065261234) (lf 8043564129339985739806) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564270233) (lf 1319048) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345131228) (lf 9076491716680959082510) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140627843104910) (lf 9297978747454954586128) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548449) (lf 9371765736944066543656) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 1125984577425514522) (lf 8523603999) (lf 8523603999)) (node (lf 3293461) (lf 882803388063301652) (lf 3293461) (lf 3293461))) (node (node (lf 8707709976289488437388) (lf 9371765728147973521432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 9371873826633658515502) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429788191944845393964) (lf 1126030759531855982) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3178821) (lf 135250265948186) (lf 3178821) (lf 3178821)))) (node (node (node (lf 43433863667727) (lf 3187075) (lf 135253084520516) (lf 43433863667727)) (node (lf 101717107859607) (lf 8855274910680699322396) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785989) (lf 9372081008709192351820) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577650871) (lf 82472767504396) (lf 16577650871) (lf 16577650871))) (node (node (lf 50029859659787) (lf 1135039055815114787) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107373) (lf 7896044219945569435678) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 1157555955514064908) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578824415) (lf 8781451897892126474254) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1315079681179164706) (lf 9371900831738748370960) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14295867589) (lf 7896134297435675148328) (lf 14295867589) (lf 14295867589)) (node (lf 729169) (lf 909818394999078950) (lf 729169) (lf 729169)) (node (lf 3293467) (lf 7748326147769501958166) (lf 3293467) (lf 3293467))) (node (node (lf 1071961176731410574) (lf 9371900836136794882072) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8707854109071898083468) (lf 9372026952319524274228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438324303) (lf 82472499068948) (lf 69826438324303) (lf 69826438324303)) (node (lf 3293515) (lf 9224470999834437779482) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1613961) (lf 3391835) (lf 9076680879959936892964) (lf 1613961)) (node (lf 16174686381) (lf 9150296715071022415900) (lf 16174686381) (lf 16174686381)) (node (lf 1071978770998050958) (lf 9298122883533751631926) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192107217) (lf 10335879194) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7674638256168252850316) (lf 783705503086960656) (lf 135256305746036) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 8855392004271011168284) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415315) (lf 9372026969911710318676) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243630683) (lf 130851279847436) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 51129237069837) (lf 7600761199080276983824) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 8043744273325080887326) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 270356) (lf 8389369947) (lf 8389369947)) (node (lf 3252619) (lf 882790193923571732) (lf 3252619) (lf 3252619))) (node (node (lf 31338833174565) (lf 6420178589958019465240) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979623499) (lf 9297978762848117375020) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023663) (lf 17248911468) (lf 2023663) (lf 2023663)) (node (lf 3326247) (lf 8707809041183276679190) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1812045835) (lf 3211625) (lf 134151559610406) (lf 1812045835)) (node (lf 33538661834789) (lf 7895981168451274506268) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 9150566947541339553850) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 15838806124) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1252047979033067543) (lf 1116985074618007587) (lf 8781596042767016542276) (lf 1252047979033067543)) (node (lf 67624193450011) (lf 7895963155152276619294) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901717) (lf 88520216551438) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 1071934784021889038) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 7822176171160722800656) (lf 52228882915343) (lf 52228882915343)) (node (lf 499761) (lf 8043564134837543878696) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 1062938032812687382) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 1071947978161569812) (lf 3211535) (lf 3211535))) (node (node (lf 11068532865974057410572) (lf 7895981166252251250712) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14631403723) (lf 9297996778346138517550) (lf 14631403723) (lf 14631403723)) (node (lf 7449960523) (lf 1126007669787672644) (lf 7449960523) (lf 7449960523)) (node (lf 3424567) (lf 7748380193164053757978) (lf 3424567) (lf 3424567)))) (node (node (node (lf 112710479126669) (lf 3309941) (lf 111062620389426) (lf 112710479126669)) (node (lf 1098981675520925860) (lf 7379517370382741323804) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51132995624981) (lf 8855401035659521736776) (lf 51132995624981) (lf 51132995624981)) (node (lf 1684415537923153974) (lf 1108000966181830738) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 119309428007063) (lf 1144024264971190307) (lf 119309428007063) (lf 119309428007063)) (node (lf 1126004372998078618) (lf 6863008537417445982238) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398278171) (lf 141301338144850) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872510601273245884) (lf 97866064740366) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270365) (lf 7822320286348798918672) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 8855274917277769089064) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 11007172644) (lf 14967070879) (lf 14967070879)) (node (lf 3277079) (lf 1107983372787269652) (lf 3277079) (lf 3277079))) (node (node (lf 61026049777679) (lf 7822320290746845429784) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 8855401021365870575662) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 909804099670196236) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293509) (lf 9076599809669085937690) (lf 3293509) (lf 3293509)))) (node (node (node (lf 95668115996815) (lf 3342715) (lf 130855440597066) (lf 95668115996815)) (node (lf 100617327796375) (lf 7600959364060951412764) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 9150548944137946316878) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131065) (lf 6125012663782550487052) (lf 8121131065) (lf 8121131065))) (node (node (lf 10404368998033204142090) (lf 5829855753602429288464) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685058205) (lf 9297996769550045495326) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 1125988426924900364) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099197104318) (lf 8781532962685419290638) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11611218085) (lf 9372080975723843518480) (lf 11611218085) (lf 11611218085)) (node (lf 179226167328840) (lf 9371873823335123632168) (lf 179226167328840) (lf 179226167328840)) (node (lf 1827033) (lf 11946696754) (lf 1827033) (lf 1827033)) (node (lf 3522845) (lf 7748380190965030502422) (lf 3522845) (lf 3522845))) (node (node (lf 3288719405) (lf 9298239960631389061144) (lf 3288719405) (lf 3288719405)) (node (lf 5302214671) (lf 8855274924974350483510) (lf 5302214671) (lf 5302214671)) (node (lf 13503584177088541573166) (lf 1114132) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3490125) (lf 7231871364596804927524) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 107763146522760) (lf 3440993) (lf 9224281854147646013476) (lf 107763146522760)) (node (lf 1466419) (lf 6862945485923151052828) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 9372080996614564446262) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011731837136) (lf 882795696045457444) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46731190542357) (lf 1143997876691820568) (lf 8781532982476628590642) (lf 46731190542357)) (node (lf 12416639145) (lf 9298122869240100470812) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164759) (lf 9298239994716249522262) (lf 135804116164759) (lf 135804116164759)) (node (lf 13946306041455445885018) (lf 7748434228663000907788) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 103914386186381) (lf 8855139796094808195088) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325179) (lf 9150566932148176764958) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 129753177489428) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 11006148628) (lf 3318163) (lf 3318163))) (node (node (lf 101716168335525) (lf 7822131139562495524888) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081278475) (lf 9371864818334892130348) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121098313) (lf 16375881844) (lf 8121098313) (lf 8121098313)) (node (lf 3506477) (lf 9076861016248450646038) (lf 3506477) (lf 3506477)))) (node (node (node (lf 5033385995) (lf 3244397) (lf 7748434242956652068902) (lf 5033385995)) (node (lf 64324987297813) (lf 9371720694350722990108) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 9372026955618059157562) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 16778330234) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782210711) (lf 1135001672419213347) (lf 9224444001326417690692) (lf 118209782210711)) (node (lf 103916399648923) (lf 6862963501421172195358) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384981) (lf 137449759055994) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419772) (lf 7453160223793056235534) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87421577519247) (lf 6420241635954756255760) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788214909369626001440) (lf 9371729708147047514152) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 738678859909857306) (lf 6376087631) (lf 6376087631)) (node (lf 3440913) (lf 13153894420) (lf 3440913) (lf 3440913))) (node (node (lf 130304812884133) (lf 7895990173451506008088) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 8855337970971087274030) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 1157555959674814538) (lf 68726792478797) (lf 68726792478797)) (node (lf 3350935) (lf 9224119719063502241818) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13758734477) (lf 3277175) (lf 134152364916786) (lf 13758734477)) (node (lf 30239992635415) (lf 9297978754052024352796) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 9150566955237920948296) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204444672215) (lf 6124958620587021942796) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 972878685320454280) (lf 1117005965339246627) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 7896026205547059920926) (lf 8389107771) (lf 8389107771)) (node (lf 52232909840411) (lf 725164211797442572) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186634747998) (lf 129751902421006) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1319069) (lf 7600977371862391160848) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 7896107275837910876200) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 1157555957124677668) (lf 17114587343) (lf 17114587343)) (node (lf 3408153) (lf 1098993765584617492) (lf 3408153) (lf 3408153))) (node (node (lf 131403519221927) (lf 7822347312344609701912) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323589) (lf 8855419035764380090414) (lf 130306155323589) (lf 130306155323589)) (node (lf 138554371571884) (lf 675618018558132238) (lf 138554371571884) (lf 138554371571884)) (node (lf 3227975) (lf 9224254827052323602458) (lf 3227975) (lf 3227975)))) (node (node (node (lf 113261375897743) (lf 3441021) (lf 129756465823826) (lf 113261375897743)) (node (lf 135802505322647) (lf 8855337961075482624028) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098997070630109380) (lf 9371927887421373104206) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153058410315284696) (lf 6567779557548658819084) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 120409073885339) (lf 6715299469142098378768) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091037) (lf 7896107270340352737310) (lf 16980091037) (lf 16980091037)) (node (lf 122610245001371) (lf 747686058359308302) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056893) (lf 8781713106670514438158) (lf 1056893) (lf 1056893))) (node (node (lf 1368103) (lf 6715317487938654404632) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8855401018067335692328) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 13154656324) (lf 1810649) (lf 1810649)) (node (lf 3522847) (lf 115458787917846) (lf 3522847) (lf 3522847))) (node (node (lf 3288703017) (lf 6346391615862070296604) (lf 3288703017) (lf 3288703017)) (node (lf 61029271330831) (lf 9150485880549023481910) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175194319) (lf 134149546344468) (lf 16175194319) (lf 16175194319)) (node (lf 3227987) (lf 107763145932836) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 11342651529) (lf 3539297) (lf 9224471005331995918372) (lf 11342651529)) (node (lf 1378133375436873762) (lf 7895963154052764991516) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436416017) (lf 8043699252721969889338) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011597390000) (lf 11141185574) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1243039680132481045) (lf 927828389891694622) (lf 9002956961756329164850) (lf 1243039680132481045)) (node (lf 12416622745) (lf 9298140883638609985564) (lf 12416622745) (lf 12416622745)) (node (lf 1108004270019068054) (lf 9150666044325327929434) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204713140411) (lf 9224443970540092112908) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 990895282853224602) (lf 6862900443329807499280) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819226783) (lf 9372026940224896368670) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 1157516373765963798) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 1098968476816801812) (lf 3449251) (lf 3449251))) (node (node (lf 828759099802173604) (lf 9297870665461944008728) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12175256455500821782538) (lf 9372080991117006307372) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 197920146980936) (lf 16778215457) (lf 197920146980936) (lf 197920146980936)) (node (lf 3506479) (lf 90170288537626) (lf 3506479) (lf 3506479)))) (node (node (node (lf 24740957921293) (lf 3342703) (lf 9076680881059448520742) (lf 24740957921293)) (node (lf 134702859460787) (lf 7822203199355556839452) (lf 134702859460787) (lf 134702859460787)) (node (lf 185823505596499) (lf 9371864833728054919240) (lf 185823505596499) (lf 185823505596499)) (node (lf 138554908508340) (lf 945863683014803524) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 117659959230615) (lf 1116988373152940067) (lf 9224434997425697816650) (lf 117659959230615)) (node (lf 138001528610995) (lf 6862972508620426952734) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 88521021915162) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245805) (lf 84671925010446) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 122606218043535) (lf 7379481334988652527632) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564833) (lf 7896026211044618059816) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 17248239642) (lf 8523604055) (lf 8523604055)) (node (lf 3178773) (lf 15972810772) (lf 3178773) (lf 3178773))) (node (node (lf 1062952877965025444) (lf 7822239225953552613400) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928551661581) (lf 7896134300734210031662) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 1071986462344200300) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473729) (lf 115459056353306) (lf 3473729) (lf 3473729)))) (node (node (node (lf 25840603766799) (lf 3424633) (lf 115461874925636) (lf 25840603766799)) (node (lf 93696104730989123407757334) (lf 7600896313666168111132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 9372062992111659581512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775308983) (lf 738667307118788620) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 32437539397643) (lf 1117009263874179107) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094009373) (lf 7379535385880762466334) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 882794047046451212) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711701987074490430) (lf 137448483930126) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 319523) (lf 7896134284241535614992) (lf 319523) (lf 319523)) (node (lf 178126521434181) (lf 9298059825442386935848) (lf 178126521434181) (lf 178126521434181)) (node (lf 778329) (lf 1157562554194542628) (lf 778329) (lf 778329)) (node (lf 3522841) (lf 1099008059235991572) (lf 3522841) (lf 3522841))) (node (node (lf 131404458745999) (lf 9371873814539030609944) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 9372080992216517935150) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856929871) (lf 801718808124735502) (lf 62129856929871) (lf 62129856929871)) (node (lf 3162443) (lf 9224434971037418749978) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10035389090458612408334) (lf 3359103) (lf 137453047332946) (lf 10035389090458612408334)) (node (lf 9076653869361651925142) (lf 8043699236229295472668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401683) (lf 9372062995410194464846) (lf 5973401683) (lf 5973401683)) (node (lf 1153058410180837560) (lf 7231871351402665394188) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 981886983952629915) (lf 7822104113566684741648) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341807) (lf 7822347315643144585246) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855771) (lf 909815644944941070) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 882787994900283412) (lf 2105597) (lf 2105597))) (node (node (lf 1324087980348203042) (lf 7600761203478323494936) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 114362699776136) (lf 8855419032465845207080) (lf 114362699776136) (lf 114362699776136)) (node (lf 1777873) (lf 13557047370) (lf 1777873) (lf 1777873)) (node (lf 3260709) (lf 135249997512726) (lf 3260709) (lf 3260709))) (node (node (lf 7583703081) (lf 6862900449926877265948) (lf 7583703081) (lf 7583703081)) (node (lf 122609439694991) (lf 7896134305132256542774) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507191861423) (lf 747680010642702358) (lf 132507191861423) (lf 132507191861423)) (node (lf 3375445) (lf 130852890460196) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 17314365450) (lf 3424599) (lf 7748515306650433257508) (lf 17314365450)) (node (lf 16174686383) (lf 7895918118056491204636) (lf 16174686383) (lf 16174686383)) (node (lf 1071971074416656526) (lf 9371900852629469298742) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1144046262788145326) (lf 1107967980832997398) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 97316511015049) (lf 3506559) (lf 134156391448686) (lf 97316511015049)) (node (lf 3825639465) (lf 9298086840443081441308) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 9371909876321398472788) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732002907) (lf 111060070252556) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 33537051025429) (lf 6420169578360718196752) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341879) (lf 7896161313535881281566) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029609626) (lf 88521021014036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 747682203089190932) (lf 3195139) (lf 3195139))) (node (node (lf 100067236446375) (lf 9297861658262689251352) (lf 100067236446375) (lf 100067236446375)) (node (lf 50033081294923) (lf 9298275998224501112872) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 17248698450) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3227943) (lf 9076680872263355498518) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110512261243017) (lf 3309923) (lf 115459861659686) (lf 110512261243017)) (node (lf 12483739827) (lf 7527046286976412385308) (lf 12483739827) (lf 12483739827)) (node (lf 14027448465) (lf 8043735281518988918842) (lf 14027448465) (lf 14027448465)) (node (lf 1675407239156768852) (lf 13154451524) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 47832447000599) (lf 954855485616750627) (lf 9076897060438632464434) (lf 47832447000599)) (node (lf 67624059232307) (lf 6715371534432717832222) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401673) (lf 9372063014101892137072) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663316666) (lf 882783596853755918) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696870935) (lf 8043492064049366286352) (lf 34636696870935) (lf 34636696870935)) (node (lf 516145) (lf 7600842277067709333544) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 1157522970835828758) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 909818389160312852) (lf 3244301) (lf 3244301))) (node (node (lf 1417261) (lf 9297915701458217795608) (lf 1417261) (lf 1417261)) (node (lf 119860593524939) (lf 8043618181331607306286) (lf 119860593524939) (lf 119860593524939)) (node (lf 8255283307) (lf 1157562555134066738) (lf 8255283307) (lf 8255283307)) (node (lf 3309875) (lf 9224110711864247484442) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9887797121271134789642) (lf 3539313) (lf 9076743931454231822374) (lf 9887797121271134789642)) (node (lf 1098981675520925874) (lf 6862999529118679597084) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14631485651) (lf 7896161336625625464904) (lf 14631485651) (lf 14631485651)) (node (lf 66528440148023) (lf 1071967771116290122) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10330573028833030774806) (lf 1116994970222805027) (lf 9224471030620763357266) (lf 10330573028833030774806)) (node (lf 9224227824150620029082) (lf 9371729702649489375262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 1114241) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131196) (lf 90169483231246) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627843072142) (lf 9371765723749927010320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105533) (lf 7379535391378320605224) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 1125984577896005658) (lf 14967070935) (lf 14967070935)) (node (lf 3326229) (lf 945853783786012692) (lf 3326229) (lf 3326229))) (node (node (lf 1433647) (lf 7379535382582227583000) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 7896161322331974303790) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 1108019659557224564) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195205) (lf 137449289236506) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9961593105864873598986) (lf 3219847) (lf 137452107808836) (lf 9961593105864873598986)) (node (lf 105015642841255) (lf 9150422815860589019164) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206611) (lf 7896161339924160348238) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371592886) (lf 7231799293808627335180) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 50031738740763) (lf 1144046255204073507) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 8043618172535514284062) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 1098966829160628236) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578824383) (lf 9002812826777043746830) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1315079681447600162) (lf 9298122862643030704144) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 116561924391109) (lf 8855364989270316662824) (lf 116561924391109) (lf 116561924391109)) (node (lf 1056857) (lf 1157540564095877158) (lf 1056857) (lf 1056857)) (node (lf 3391773) (lf 9224065673668950442006) (lf 3391773) (lf 3391773))) (node (node (lf 8781505959783715618958) (lf 8855401009271242670104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 9372062981116543303732) (lf 1695823) (lf 1695823)) (node (lf 61030076637231) (lf 84671522357268) (lf 61030076637231) (lf 61030076637231)) (node (lf 3342667) (lf 9224480007033692536858) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1351821) (lf 3318163) (lf 7748542328248197529636) (lf 1351821)) (node (lf 16174686377) (lf 9297870667660967264284) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 9150666024534118629430) (lf 5436465225) (lf 5436465225)) (node (lf 132507192107185) (lf 882790198487318554) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7674638256168252850312) (lf 927820693310300176) (lf 137455329034356) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 9371900838335818137628) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 9372062998708729348180) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827243630651) (lf 134149814779916) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 85837127663781805736280084) (lf 7822122127965194256400) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325111) (lf 9298122870339612098590) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1318932) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 1107970178647539732) (lf 3260675) (lf 3260675))) (node (node (lf 2751782949) (lf 6862900447727854010392) (lf 2751782949) (lf 2751782949)) (node (lf 50032947060747) (lf 9371765739143089799212) (lf 50032947060747) (lf 50032947060747)) (node (lf 1958055) (lf 15972810785) (lf 1958055) (lf 1958055)) (node (lf 3424553) (lf 8781596017478249103382) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5033271307) (lf 3309929) (lf 135251071254566) (lf 5033271307)) (node (lf 29140480991253) (lf 8043555121041219354652) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 9298140900131284402234) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 15973023854) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252047979033116695) (lf 1144006672784883747) (lf 9002956971651933814852) (lf 1252047979033116695)) (node (lf 67623924949019) (lf 8043537107742221467678) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 10805583892) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084845) (lf 1098956382188765198) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 52231030431771) (lf 7895963147455695224848) (lf 52231030431771) (lf 52231030431771)) (node (lf 466993) (lf 8855220874082240544808) (lf 466993) (lf 466993)) (node (lf 16980353181) (lf 1071945232067444758) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 1098969576328445972) (lf 3244303) (lf 3244303))) (node (node (lf 90673421238059478307602444) (lf 7379481339386699038744) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14631420107) (lf 9371783754641110941742) (lf 14631420107) (lf 14631420107)) (node (lf 8255266891) (lf 945866983227408458) (lf 8255266891) (lf 8255266891)) (node (lf 3522871) (lf 8707610884998695272474) (lf 3522871) (lf 3522871)))) (node (node (node (lf 112711552868493) (lf 3342709) (lf 115460666966066) (lf 112711552868493)) (node (lf 1499191) (lf 7822239228152575868956) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 9150548940839411433544) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684412239320891446) (lf 1126015364691345490) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 828750302635278472) (lf 1080976068271767587) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124085) (lf 7379517371482252951582) (lf 4094124085) (lf 4094124085)) (node (lf 51133398212635) (lf 141303082975340) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089087) (lf 107761669537806) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 7896107262643771342864) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 9150422822457658785832) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 11006910500) (lf 14967038159) (lf 14967038159)) (node (lf 3293463) (lf 945863679390810132) (lf 3293463) (lf 3293463))) (node (node (lf 11142328850567662002190) (lf 7896107267041817853976) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130306960629963) (lf 9150548926545760272430) (lf 130306960629963) (lf 130306960629963)) (node (lf 138554573168844) (lf 1062926487001071628) (lf 138554573168844) (lf 138554573168844)) (node (lf 3342661) (lf 9224173762259030786074) (lf 3342661) (lf 3342661)))) (node (node (node (lf 113260302041231) (lf 3375485) (lf 134153975529546) (lf 113260302041231)) (node (lf 135801968418983) (lf 7822320292945868685340) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406084) (lf 9298122896727891165262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445950812216) (lf 84671790792716) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10404369013426501156891) (lf 6198790635077291409424) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16980091061) (lf 9371783745845017919518) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 88520215658510) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881518900173848766) (lf 9076680867865308987406) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12148088997) (lf 5829873772398985314328) (lf 12148088997) (lf 12148088997)) (node (lf 21878128712) (lf 7896161319033439420456) (lf 21878128712) (lf 21878128712)) (node (lf 1827025) (lf 11946434610) (lf 1827025) (lf 1827025)) (node (lf 3359007) (lf 97866601611286) (lf 3359007) (lf 3359007))) (node (node (lf 3288719401) (lf 9372026936926361485336) (lf 3288719401) (lf 3288719401)) (node (lf 52232104534031) (lf 9150422830154240180278) (lf 52232104534031) (lf 52232104534031)) (node (lf 13503521126143666798638) (lf 97865662087188) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3539277) (lf 7748380198661611896868) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 10268844169) (lf 3473761) (lf 9002956954059747770404) (lf 10268844169)) (node (lf 32439284441139) (lf 7379454319987958022172) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965261) (lf 8043681238323460374586) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731837104) (lf 909817293809729572) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 46732801155093) (lf 1116978477548199964) (lf 9076680887656518287410) (lf 46732801155093)) (node (lf 12416639129) (lf 9371909845535072895004) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568621101266) (lf 9372026971011221946454) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13946306041455445884986) (lf 9002812825677532119052) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 121506572230797) (lf 9297861653864642740240) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292335) (lf 9298140884738121613342) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 141303619682324) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 882795691481792532) (lf 3326211) (lf 3326211))) (node (node (lf 92919941079177) (lf 7895918115857467949080) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829174300683) (lf 7896161321232462676012) (lf 58829174300683) (lf 58829174300683)) (node (lf 8121098281) (lf 17248977012) (lf 8121098281) (lf 8121098281)) (node (lf 3522861) (lf 9076870023447705403414) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155085) (lf 3211631) (lf 8707664934791293583398) (lf 1155085)) (node (lf 101716973740197) (lf 6862972507520915324956) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033618231379) (lf 9372062984415078187066) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110105300) (lf 882803392626851890) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 100066162573463) (lf 927837185984806947) (lf 9076897070334237114436) (lf 100066162573463)) (node (lf 138001394393267) (lf 7527046288075924013086) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384969) (lf 141296640524300) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 7748308128972945932302) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 105014032031887) (lf 7600833256674315042832) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564861) (lf 6863008542915004121128) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 747686059164614682) (lf 8523604059) (lf 8523604059)) (node (lf 3457297) (lf 13556596756) (lf 3457297) (lf 3457297))) (node (node (lf 130303739076749) (lf 8855220865286147522584) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 9150485876150976970798) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478765) (lf 1098989370558283850) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375425) (lf 97866870046746) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112711552966797) (lf 3309943) (lf 135251876560946) (lf 112711552966797)) (node (lf 65424633258023) (lf 9371765730346996776988) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995510293) (lf 9298239987019668127816) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204444672183) (lf 78074720927756) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1269787) (lf 1144027563506122787) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 8043600158137004769310) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195803) (lf 9395511308) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634747966) (lf 130851414065166) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1319065) (lf 7896125277042280857616) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 8043681228427855724584) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 1157559255659610148) (lf 14966972575) (lf 14966972575)) (node (lf 3424537) (lf 1108000964973576212) (lf 3424537) (lf 3424537))) (node (node (lf 131403519221903) (lf 7896134288639582126104) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 9150666020136072118318) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399170220) (lf 738668413341433870) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3260743) (lf 9224281848650087874586) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187857) (lf 3473789) (lf 130855977467986) (lf 1187857)) (node (lf 135801968320663) (lf 9298059818845317169180) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364932) (lf 9150666037728258162766) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058410315284664) (lf 7231862344203410636812) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120409073901723) (lf 7379382255796850196496) (lf 120409073901723) (lf 120409073901723)) (node (lf 9298010295745849426076) (lf 8855337962174994251806) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003676356763) (lf 9529729038) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056889) (lf 9003083042754686468110) (lf 1056889) (lf 1056889))) (node (node (lf 30239724216359) (lf 6862891440528599253016) (lf 30239724216359) (lf 30239724216359)) (node (lf 598085) (lf 9150548923247225389096) (lf 598085) (lf 598085)) (node (lf 1810641) (lf 17248583748) (lf 1810641) (lf 1810641)) (node (lf 3178789) (lf 129752439291926) (lf 3178789) (lf 3178789))) (node (node (lf 3288702993) (lf 6420178592157042720796) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967755) (lf 9371846809433940754486) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194287) (lf 135249057988628) (lf 16175194287) (lf 16175194287)) (node (lf 3277139) (lf 111061680865316) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 13490135177) (lf 3162467) (lf 9224480012531250675748) (lf 13490135177)) (node (lf 102816619602099) (lf 8043537106642709839900) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 8043708259921224646714) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 801732002264268838) (lf 2007157) (lf 2007157))) (node (node (lf 1243039680132513813) (lf 1116979577059827742) (lf 9224317890641246437426) (lf 1243039680132513813)) (node (lf 16711622837) (lf 9371927859933582409756) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101206) (lf 9372026973210245202010) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139105067032763) (lf 738668406630416398) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8117414157133615939724) (lf 7379409277394614468624) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325167) (lf 9372062969021915398174) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 10066599958) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 1107975676205760532) (lf 3482023) (lf 3482023))) (node (node (lf 792726454291169416) (lf 9371657641756916432920) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12175328513094859710474) (lf 6863008546213539004462) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 197920146980904) (lf 16778535034) (lf 197920146980904) (lf 197920146980904)) (node (lf 3522863) (lf 7231862351899992031258) (lf 3522863) (lf 3522863)))) (node (node (node (lf 42333143965709) (lf 3375473) (lf 9076707902657212792870) (lf 42333143965709)) (node (lf 134702322573477) (lf 7895990175650529263644) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953392339) (lf 7822347338732888768584) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982617780) (lf 1071964472581406788) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 117659959279767) (lf 1144009971319816227) (lf 9224444004624952574026) (lf 117659959279767)) (node (lf 138001528610971) (lf 7379481342685233922078) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 91270270746662) (lf 16711885013) (lf 16711885013)) (node (lf 139105067180253) (lf 7231817309306648477710) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7010483411371519295630) (lf 7822203192758487072784) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105535) (lf 8855256902879259574312) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 909815645750247450) (lf 6376054815) (lf 6376054815)) (node (lf 3195157) (lf 16375513108) (lf 3195157) (lf 3195157))) (node (node (lf 1062946280693858444) (lf 7896026202248525037592) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947084) (lf 8855364992568851546158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 1157555961956515948) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506497) (lf 129752707727386) (lf 3506497) (lf 3506497)))) (node (node (node (lf 43432789811215) (lf 3449251) (lf 129755526299716) (lf 43432789811215)) (node (lf 101717107957927) (lf 7822257242551085383708) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400518164) (lf 9150566957436944203852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783959) (lf 9395404812) (lf 17114783959) (lf 17114783959))) (node (node (lf 50029725442059) (lf 1117010363385823267) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107757) (lf 7527109338470707314718) (lf 8389107757) (lf 8389107757)) (node (lf 67626072629275) (lf 1157532865769537548) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578889967) (lf 7231925395697705566222) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 417827) (lf 7896161305839299887120) (lf 417827) (lf 417827)) (node (lf 178126521466949) (lf 9371846801737359360040) (lf 178126521466949) (lf 178126521466949)) (node (lf 778321) (lf 11141390374) (lf 778321) (lf 778321)) (node (lf 3162395) (lf 1108019656671526932) (lf 3162395) (lf 3162395))) (node (node (lf 855780697969049742) (lf 7896161310237346398232) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8707854109071898132676) (lf 9371765743541136310324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574799) (lf 882783601417551886) (lf 69826572574799) (lf 69826572574799)) (node (lf 3195211) (lf 9076870025646728658970) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10035389090458612408332) (lf 3383707) (lf 130857722298476) (lf 10035389090458612408332)) (node (lf 9076653869361651826838) (lf 9371864809538799108124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106587159) (lf 9372081009808703979598) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056315) (lf 7748380185467472363532) (lf 2056315) (lf 2056315))) (node (node (lf 119859250954395) (lf 7895891089861657165840) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341791) (lf 7896134291938117009438) (lf 4228341791) (lf 4228341791)) (node (lf 138003407790235) (lf 945844441963970574) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105593) (lf 945838390622994452) (lf 2105593) (lf 2105593))) (node (node (lf 100617059377319) (lf 7822122132363240767512) (lf 100617059377319) (lf 100617059377319)) (node (lf 118760746287240) (lf 9150566937645734903848) (lf 118760746287240) (lf 118760746287240)) (node (lf 2105561) (lf 17248632906) (lf 2105561) (lf 2105561)) (node (lf 3309861) (lf 137449020801046) (lf 3309861) (lf 3309861))) (node (node (lf 7583703057) (lf 7379409283991684235292) (lf 7583703057) (lf 7583703057)) (node (lf 131405532717199) (lf 8855364996966898057270) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718415) (lf 10067443734) (lf 17114718415) (lf 17114718415)) (node (lf 3391829) (lf 134151425392676) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1155209) (lf 3539287) (lf 8781532974780047196196) (lf 1155209)) (node (lf 11879686313) (lf 8043492070646436053020) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297806) (lf 8855401025763917086774) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211053) (lf 738675010411200538) (lf 7584211053) (lf 7584211053))) (node (node (lf 114908697059465) (lf 3539327) (lf 135255903092846) (lf 114908697059465)) (node (lf 3825639449) (lf 7896161312436369653788) (lf 3825639449) (lf 3825639449)) (node (lf 7986667543) (lf 8855419056655101018196) (lf 7986667543) (lf 7986667543)) (node (lf 68727732002875) (lf 115458116829196) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 51129237069845) (lf 6862891436130552741904) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228243487) (lf 8043735266125826129950) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 141297579147284) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 10334978068) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 9371648634557661675544) (lf 1384489) (lf 1384489)) (node (lf 58829174317131) (lf 9372062974519473537064) (lf 58829174317131) (lf 58829174317131)) (node (lf 876579) (lf 15838576673) (lf 876579) (lf 876579)) (node (lf 3260711) (lf 8781559988681230073878) (lf 3260711) (lf 3260711)))) (node (node (node (lf 900812294652559497) (lf 3342691) (lf 129753513033766) (lf 900812294652559497)) (node (lf 1482805) (lf 7600833263271384809500) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 8043744288718243676218) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768820) (lf 13557104714) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 47832447049751) (lf 963862685005709347) (lf 8781560013969997512772) (lf 47832447049751)) (node (lf 67624059232283) (lf 6862945487022662680606) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 9372081028500401651824) (lf 5973401625) (lf 5973401625)) (node (lf 138555311210682) (lf 909805195020632078) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 52228882915351) (lf 7379454313390888255504) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056831) (lf 7822203205952626606120) (lf 1056831) (lf 1056831)) (node (lf 14832803997) (lf 909815645481811990) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 945847186716147732) (lf 3293453) (lf 3293453))) (node (node (lf 59926403915789) (lf 9371702677753190219800) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860593524939) (lf 8855274920576303972398) (lf 119860593524939) (lf 119860593524939)) (node (lf 7315742795) (lf 909834887673495620) (lf 7315742795) (lf 7315742795)) (node (lf 3326259) (lf 91269800181786) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10537279629) (lf 3178869) (lf 9076897053841562697766) (lf 10537279629)) (node (lf 1098979476296319140) (lf 8043591149838238384156) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1744981) (lf 8855392028460266979400) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 1107996568135319626) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330573028833030774804) (lf 963880277192015907) (lf 9224444023316650246252) (lf 10330573028833030774804)) (node (lf 1126004373065261210) (lf 6862999530218191224862) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9150562459341049888920) (lf 141300398620740) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445872513900345000124) (lf 91268994875406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 8043618164838932889616) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 7822257249148155150376) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 1157562553523453978) (lf 14967070927) (lf 14967070927)) (node (lf 3162391) (lf 1062947375842476052) (lf 3162391) (lf 3162391))) (node (node (lf 61026184060967) (lf 8043618169236979400728) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793849541) (lf 9298113871936450363438) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091565) (lf 9396355084) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227973) (lf 7231925402294775332890) (lf 3227973) (lf 3227973)))) (node (node (node (lf 96217938927759) (lf 3244411) (lf 115462277578826) (lf 96217938927759)) (node (lf 105015642841239) (lf 9297996768450533867548) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470319301) (lf 8855392031758801862734) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 7748308127873434304524) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707979) (lf 1144050653250650147) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 8855274911780210950174) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439131) (lf 1157559254048997388) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445881521099734106334) (lf 9076599803072016171022) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1315079681447624741) (lf 9298239956233342550032) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5839118409) (lf 9150512894450206359592) (lf 5839118409) (lf 5839118409)) (node (lf 106390194915959185433296928) (lf 1157560355305472038) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473693) (lf 90170020102166) (lf 3473693) (lf 3473693))) (node (node (lf 1071961176664227982) (lf 9298122867041077215256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465167) (lf 7896044233139708969014) (lf 5436465167) (lf 5436465167)) (node (lf 69826438094895) (lf 90169080578068) (lf 69826438094895) (lf 69826438094895)) (node (lf 3391821) (lf 91270471270436) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1613965) (lf 3375457) (lf 9002920925262728740900) (lf 1613965)) (node (lf 16174686353) (lf 9371657643955939688476) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 9372026953419035902006) (lf 7583965263) (lf 7583965263)) (node (lf 132507191877809) (lf 1071941382837223450) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252833928) (lf 1116971880478433296) (lf 137455463252086) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 8043744272225569259548) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415255) (lf 9372081013107238862932) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243499579) (lf 135249326424076) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280076) (lf 7895909104260166680592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 9371909846634584522782) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 2105364) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 1125984577425457172) (lf 3285391) (lf 3285391))) (node (node (lf 10920724719606218145828) (lf 7379409281792660979736) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 58829040082955) (lf 8043618180232095678508) (lf 58829040082955) (lf 58829040082955)) (node (lf 2023591) (lf 15973228654) (lf 2023591) (lf 2023591)) (node (lf 3391789) (lf 9002956946363166375958) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1812062219) (lf 3342697) (lf 137450094542886) (lf 1812062219)) (node (lf 64324987412517) (lf 8855211860285916020764) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 9371927876426256826426) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 16375677044) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118208171548823) (lf 918828887084204067) (lf 9076743947946906239044) (lf 118208171548823)) (node (lf 94905178124558541550665754) (lf 9150341752166807830558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 1319041) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084797) (lf 82472901722126) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 52231030431767) (lf 9150341744470226436112) (lf 52231030431767) (lf 52231030431767)) (node (lf 1056825) (lf 9150368779262130241576) (lf 1056825) (lf 1056825)) (node (lf 1826911) (lf 1157560354231730198) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 1107976775717404692) (lf 3375377) (lf 3375377))) (node (node (lf 130304007577765) (lf 7600842268271616311320) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 7600959373956556062766) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1062960573539254346) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 8781397861293667696666) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11611119757) (lf 3211639) (lf 129754318340146) (lf 11611119757)) (node (lf 31339772796967) (lf 7896026204447548293148) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 9298122893429356281928) (lf 46734814781461) (lf 46734814781461)) (node (lf 1684415537855774774) (lf 1108016359344619630) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 972878685320454294) (lf 1135019264605519907) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124077) (lf 7600878300367170224158) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978075) (lf 141303619846260) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243729007) (lf 111060204470286) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270353) (lf 8855337954478412857360) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 9371783751342576058408) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 17248321572) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 1107993268392067092) (lf 3326231) (lf 3326231))) (node (node (lf 91277957943850287122137102) (lf 8855337958876459368472) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793849485) (lf 9298122879135705120814) (lf 121509793849485) (lf 121509793849485)) (node (lf 138554573168812) (lf 1071933686255829004) (lf 138554573168812) (lf 138554573168812)) (node (lf 3162439) (lf 8781532969282489057306) (lf 3162439) (lf 3162439)))) (node (node (node (lf 113261375783055) (lf 3391869) (lf 135253487173706) (lf 113261375783055)) (node (lf 135801968418967) (lf 7896107269240841109532) (lf 135801968418967) (lf 135801968418967)) (node (lf 990910679573217476) (lf 9371909873022863589454) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775554777) (lf 8781343810401557757964) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10404369013426366930954) (lf 6346364587667236257808) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12684992669) (lf 7600959365160463040542) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 725164211931660302) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105473) (lf 7748542316153569624078) (lf 2105473) (lf 2105473))) (node (node (lf 12148121765) (lf 6346382606463792283672) (lf 12148121765) (lf 12148121765)) (node (lf 21878194248) (lf 9298113868637915480104) (lf 21878194248) (lf 21878194248)) (node (lf 2105567) (lf 17248436274) (lf 2105567) (lf 2105567)) (node (lf 3440927) (lf 107762206408726) (lf 3440927) (lf 3440927))) (node (node (lf 3288719377) (lf 9372080980121890029592) (lf 3288719377) (lf 3288719377)) (node (lf 61028197556239) (lf 7896107283534492270646) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584176538449985582) (lf 115457848393748) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3162451) (lf 9002758795676143108132) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 11342585993) (lf 3490145) (lf 9076743930354720194596) (lf 11342585993)) (node (lf 1378131176279400482) (lf 7600815248872875294748) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436448785) (lf 8855337977568157040698) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107209818288) (lf 945846090828759076) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1243022086335823893) (lf 783713199668355102) (lf 9224254840246463135794) (lf 1243022086335823893)) (node (lf 16711622839) (lf 8855419025868775440412) (lf 16711622839) (lf 16711622839)) (node (lf 999917878962176150) (lf 9372062999808240975958) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 13946297033705294348346) (lf 7453367388276404027404) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 846764701413228684) (lf 9371648630159615164432) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819292319) (lf 9371927861033094037534) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 135250735710228) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 909817289648668692) (lf 3350935) (lf 3350935))) (node (node (lf 97318121824393) (lf 8043492068447412797464) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829979607051) (lf 9298122878036193493036) (lf 58829979607051) (lf 58829979607051)) (node (lf 7583899689) (lf 16510099574) (lf 7583899689) (lf 7583899689)) (node (lf 3359023) (lf 9224443976037650251798) (lf 3359023) (lf 3359023)))) (node (node (node (lf 24740957888523) (lf 3244399) (lf 7748515307749944885286) (lf 24740957888523)) (node (lf 134702591025331) (lf 7379481341585722294300) (lf 134702591025331) (lf 134702591025331)) (node (lf 185823237144659) (lf 9372080998813587701818) (lf 185823237144659) (lf 185823237144659)) (node (lf 138555110105268) (lf 1098976174741028914) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 117658348617879) (lf 963865983540641827) (lf 9224480030123436720196) (lf 117658348617879)) (node (lf 138001394393243) (lf 8043555122140730982430) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 88520216608782) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 8781325797102559870990) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122606218076303) (lf 7895981161854204739600) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564857) (lf 7379517376979811090472) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 10335035418) (lf 6376087583) (lf 6376087583)) (node (lf 3490065) (lf 14093533204) (lf 3490065) (lf 3490065))) (node (node (lf 130304812884109) (lf 7379517368183718068248) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 9371846805035894243374) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564993069) (lf 1107996569813041226) (lf 59930564993069) (lf 59930564993069)) (node (lf 3408193) (lf 107762474844186) (lf 3408193) (lf 3408193)))) (node (node (node (lf 918828892453732493) (lf 3375481) (lf 137450899849266) (lf 918828892453732493)) (node (lf 65424633258007) (lf 7379535384781250838556) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 9372026963314640552008) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 7231763265011608305676) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437673631771) (lf 963886874261880867) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 9297978755151535980574) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 10805673996) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634616894) (lf 134149948997646) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319057) (lf 9371864802941729341456) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 8855337967672552390696) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 1107975679092113444) (lf 17114587295) (lf 17114587295)) (node (lf 3473689) (lf 1126015363751493652) (lf 3473689) (lf 3473689))) (node (node (lf 105015105872015) (lf 8855364980474223640600) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 9298239972726016966702) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 747675612596191246) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 8781596019677272358938) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10035244966473436872716) (lf 3506557) (lf 134154512400466) (lf 10035244966473436872716)) (node (lf 7010591510958326464662) (lf 9371846795140289593372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269854716100) (lf 9298239990318203011150) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854497302812229816) (lf 9002749775282748817420) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102265185861787) (lf 7526956208386795044880) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564735) (lf 9150485867354883948574) (lf 1564735) (lf 1564735)) (node (lf 138003407855819) (lf 10805690382) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056881) (lf 9076870019049658892302) (lf 1056881) (lf 1056881))) (node (node (lf 1324083581899038754) (lf 7379400274593406222360) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 118761216090308) (lf 9298122875837170237480) (lf 118761216090308) (lf 118761216090308)) (node (lf 2105565) (lf 13556596769) (lf 2105565) (lf 2105565)) (node (lf 3195173) (lf 130851950936086) (lf 3195173) (lf 3195173))) (node (node (lf 7583703085) (lf 6641539521041959993372) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 9371864823832450269238) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735759) (lf 137448081276948) (lf 140203907735759) (lf 140203907735759)) (node (lf 3293523) (lf 115459727441956) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 13490266249) (lf 3195235) (lf 97867675353126) (lf 13490266249)) (node (lf 102266796671155) (lf 9297915703657241051164) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448525) (lf 8855364999165921312826) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 882796795557085222) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 1144001175226703902) (lf 8781713126461723738162) (lf 1237015)) (node (lf 16711622825) (lf 9298239962830412316700) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951382) (lf 9298276025712291807322) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204578660539) (lf 747675606019375118) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 990895282853224588) (lf 7526983229984559317008) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325151) (lf 9372080983420424912926) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 10805755926) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 11140382740) (lf 3514795) (lf 3514795))) (node (node (lf 828755251310133384) (lf 6715371531134182948888) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12175328519691929477130) (lf 7600878309163263246382) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 197919609782312) (lf 17249026170) (lf 197919609782312) (lf 197919609782312)) (node (lf 3162419) (lf 7453223280784909303834) (lf 3162419) (lf 3162419)))) (node (node (node (lf 42334217707533) (lf 3457393) (lf 8707809049979369701414) (lf 42334217707533)) (node (lf 134702591025317) (lf 8043564128240474112028) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130461395) (lf 8855365006862502707272) (lf 119861130461395) (lf 119861130461395)) (node (lf 2023543) (lf 1098986070345678916) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 954863182198259747) (lf 9076897073632771997770) (lf 1253401)) (node (lf 138001260109979) (lf 7822203200455068467230) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564368537) (lf 141298385354790) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180221) (lf 7453178238191565750286) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191075032088930599054) (lf 7822239221555506102288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548473) (lf 9150404808059149271080) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 1071945232335880218) (lf 8523604047) (lf 8523604047)) (node (lf 3227925) (lf 16509747220) (lf 3227925) (lf 3227925))) (node (node (lf 1062952877965025420) (lf 8855256894083166552088) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100344827939109294114897932) (lf 9150512897748741242926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 1126029660020228204) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522881) (lf 130852219371546) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43433863553039) (lf 3506553) (lf 130855037943876) (lf 43433863553039)) (node (lf 101717107957911) (lf 7896044218846057807900) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530437) (lf 9372026965513663807564) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783927) (lf 801717702841499660) (lf 17114783927) (lf 17114783927))) (node (node (lf 50031738724379) (lf 1144031961552699427) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 7600896314765679738910) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357961290) (lf 1062938032141598732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204578889951) (lf 7453286324582622838798) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1351717) (lf 8855391997673941401616) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 9371864816135868874792) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 17248337958) (lf 761945) (lf 761945)) (node (lf 3244315) (lf 84672461881366) (lf 3244315) (lf 3244315))) (node (node (lf 1071961176731410598) (lf 8855392002071987912728) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8117504253868195217548) (lf 8043618184630142189620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574767) (lf 1071934785767456782) (lf 69826572574767) (lf 69826572574767)) (node (lf 3244363) (lf 9224443978236673507354) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79724190736521) (lf 3408255) (lf 134156257230956) (lf 79724190736521)) (node (lf 3825655861) (lf 7896134290838605381660) (lf 3825655861) (lf 3825655861)) (node (lf 6376054867) (lf 8855401042256591503444) (lf 6376054867) (lf 6376054867)) (node (lf 69827377979499) (lf 8707610877302113878028) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 119859250970779) (lf 9297843639466133225488) (lf 119859250970779) (lf 119859250970779)) (node (lf 8523341883) (lf 8043708244528061857822) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675210) (lf 1098966829294845966) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 1071939182068416532) (lf 2105585) (lf 2105585))) (node (node (lf 11745435815) (lf 7895909108658213191704) (lf 11745435815) (lf 11745435815)) (node (lf 118761216090248) (lf 9150666016837537234984) (lf 118761216090248) (lf 118761216090248)) (node (lf 1777825) (lf 14093533217) (lf 1777825) (lf 1777825)) (node (lf 3326245) (lf 7748515298953851863062) (lf 3326245) (lf 3326245))) (node (node (lf 11879702701) (lf 7526983236581629083676) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491791) (lf 9298086854736732602422) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718383) (lf 882787999464062998) (lf 17114718383) (lf 17114718383)) (node (lf 3424597) (lf 135250937036836) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1351817) (lf 3359067) (lf 9002893903664964468772) (lf 1351817)) (node (lf 11879686289) (lf 8855148809891132719132) (lf 11879686289) (lf 11879686289)) (node (lf 1071978771065200782) (lf 9150548930943806783542) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 111225898279995991998988336) (lf 747682209665957914) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114910844559503) (lf 711647908310794256) (lf 137454926381166) (lf 114910844559503)) (node (lf 8120639541) (lf 8043735265026314502172) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 9298239993616737894484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727731871803) (lf 129751768203276) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 33537051025421) (lf 7379400270195359711248) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 8855392005370522796062) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 91270269943828) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 801725399422943252) (lf 3227907) (lf 3227907))) (node (node (lf 26940786663461) (lf 6198817661073102192664) (lf 26940786663461) (lf 26940786663461)) (node (lf 43435877294091) (lf 9372080988917983051816) (lf 43435877294091) (lf 43435877294091)) (node (lf 23757406242) (lf 15839010924) (lf 23757406242) (lf 23757406242)) (node (lf 3309863) (lf 9224281846451064619030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006739467) (lf 3178857) (lf 130853024677926) (lf 1006739467)) (node (lf 31339638579237) (lf 7822194192156302082076) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 8855419042361449857082) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 14093975634) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10256777044239291973655) (lf 1080956277062172707) (lf 9076707919149887209540) (lf 10256777044239291973655)) (node (lf 67624193450035) (lf 7822176178857304195102) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973385289) (lf 88520082333708) (lf 5973385289) (lf 5973385289)) (node (lf 139654822838458) (lf 1062927584632930318) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 34636696870927) (lf 7600815242275805528080) (lf 34636696870927) (lf 34636696870927)) (node (lf 499769) (lf 7895990182247599030312) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 1157540563022135318) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 1062940778772611092) (lf 3326221) (lf 3326221))) (node (node (lf 59927477723149) (lf 7527046284777389129752) (lf 59927477723149) (lf 59927477723149)) (node (lf 13826097355) (lf 9150422825756193669166) (lf 13826097355) (lf 13826097355)) (node (lf 8255299691) (lf 1157555959272161348) (lf 8255299691) (lf 8255299691)) (node (lf 3359031) (lf 7231871359099246788634) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13758505101) (lf 3277173) (lf 107764085456946) (lf 13758505101)) (node (lf 1098981675319574692) (lf 6863008536317934354460) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48933972369429) (lf 9298113886230101524552) (lf 48933972369429) (lf 48933972369429)) (node (lf 1684415537923154006) (lf 1071972169162801234) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 119307280507017) (lf 1117002666804314147) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126003273486450842) (lf 8043591150937750011934) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794139) (lf 111061480046666) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 7453232281387094294542) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270367) (lf 7600959357463881646096) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 8043618178033072422952) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 11006148641) (lf 17114587355) (lf 17114587355)) (node (lf 3211543) (lf 1098976173398310932) (lf 3211543) (lf 3211543))) (node (node (lf 61027123585063) (lf 7600959361861928157208) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886871749) (lf 9371900848231422787630) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 882782501905924108) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260741) (lf 9002812833374113513498) (lf 3260741) (lf 3260741)))) (node (node (node (lf 113811198828687) (lf 3277179) (lf 129755928952906) (lf 113811198828687)) (node (lf 135802505322675) (lf 9371783744745506291740) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771141) (lf 8855401038958056620110) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147509) (lf 9076473701182937939980) (lf 8121147509) (lf 8121147509))) (node (node (lf 10404224882845128286218) (lf 5756068777307456864272) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058221) (lf 9150422816960100646942) (lf 12685058221) (lf 12685058221)) (node (lf 121510733373595) (lf 1107974028415385612) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445881521099733975230) (lf 7453367389375915655182) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413531813) (lf 9372026932528314974224) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167328840) (lf 9298086847040151207976) (lf 179226167328840) (lf 179226167328840)) (node (lf 1827037) (lf 11945787425) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 91269531746326) (lf 3490077) (lf 3490077))) (node (node (lf 1450033) (lf 9371909843336049639448) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 8043618185729653817398) (lf 7449731147) (lf 7449731147)) (node (lf 13503584177088541573198) (lf 91268592222228) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3457357) (lf 6567788577942053109796) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1613989) (lf 3408225) (lf 9076707901557701165092) (lf 1613989)) (node (lf 8855234388183685070992) (lf 6715371533333206204444) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465169) (lf 9372062982216054931510) (lf 5436465169) (lf 5436465169)) (node (lf 132507057660081) (lf 11006967844) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29139004497941) (lf 1116976278524944408) (lf 7748515314347014651954) (lf 29139004497941)) (node (lf 12416639157) (lf 8855401011470265925660) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 9150666042126304673878) (lf 122609976631447) (lf 122609976631447)) (node (lf 67627146502203) (lf 137448349712396) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 85837127663781805736230924) (lf 8043483056850111528976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325087) (lf 8855419026968287068190) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 111061479538708) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 747687700647411732) (lf 3293443) (lf 3293443))) (node (node (lf 97318121824421) (lf 7600770210677578252312) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829979639883) (lf 7600977387255553949740) (lf 58829979639883) (lf 58829979639883)) (node (lf 16510730406) (lf 17248927854) (lf 16510730406) (lf 16510730406)) (node (lf 3457325) (lf 9076743922658138800150) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5033287691) (lf 3178861) (lf 7231925408891845099558) (lf 5033287691)) (node (lf 64324987412501) (lf 9297933718055750565916) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 9150666026733141884986) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 16509894774) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782161559) (lf 1080958476085461027) (lf 9003083072441500418116) (lf 118209782161559)) (node (lf 11585104751533025091610) (lf 9297915704756752678942) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901657) (lf 111061479989322) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419804) (lf 7231799294908138962958) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86441664369572614550765582) (lf 9297915697060171284496) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056817) (lf 9297942731852075089960) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 1125988427595989014) (lf 6376087639) (lf 6376087639)) (node (lf 3408145) (lf 11945787412) (lf 3408145) (lf 3408145))) (node (node (lf 130304007577741) (lf 7822203197156533583896) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 7822320302841473335342) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 1071967772794011722) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473723) (lf 9076545766473557393434) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13758603405) (lf 3252619) (lf 130853829984306) (lf 13758603405)) (node (lf 34638307680295) (lf 8043600157037493141532) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158293) (lf 9371909869724328706120) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114800375) (lf 1108019657879502964) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969822190145161576584) (lf 1080977167783411747) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 7822239229252087496734) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905947) (lf 725157614727577612) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243663423) (lf 115458251046926) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1319071) (lf 9150485859658302554128) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 7600959370658021179432) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 909817295487451172) (lf 14967038111) (lf 14967038111)) (node (lf 3375385) (lf 1071972167417741332) (lf 3375385) (lf 3375385))) (node (node (lf 97318524477583) (lf 9298059816646293913624) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871693) (lf 9371909855430677545006) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957301805228) (lf 78074452541454) (lf 131957301805228) (lf 131957301805228)) (node (lf 3211591) (lf 9076680874462378754074) (lf 3211591) (lf 3211591)))) (node (node (node (lf 927837191354318991) (lf 3416479) (lf 137452510462026) (lf 927837191354318991)) (node (lf 105015642742935) (lf 8043681221830785957916) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269854716114) (lf 9298140911126400680014) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641107641) (lf 90169349013516) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10404369013426501148682) (lf 6420151563962208682000) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091053) (lf 7822320294045380313118) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 738678859104550926) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 9076743918260092289038) (lf 1056895) (lf 1056895))) (node (node (lf 98967590600869) (lf 6420169582758764707864) (lf 98967590600869) (lf 98967590600869)) (node (lf 21878194254) (lf 9371900844932887904296) (lf 21878194254) (lf 21878194254)) (node (lf 1826977) (lf 13153894433) (lf 1826977) (lf 1826977)) (node (lf 3490079) (lf 111060741341206) (lf 3490079) (lf 3490079))) (node (node (lf 7583703087) (lf 6198817663272125448220) (lf 7583703087) (lf 7583703087)) (node (lf 7449731087) (lf 8855337975369133785142) (lf 7449731087) (lf 7449731087)) (node (lf 17114734831) (lf 130851011411988) (lf 17114734831) (lf 17114734831)) (node (lf 3195219) (lf 97867541135396) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 13490069641) (lf 3514795) (lf 9224317882944665042980) (lf 13490069641)) (node (lf 1378133375302656034) (lf 7822176177757792567324) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965257) (lf 9150485882748046737466) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011731607728) (lf 1107975677414391844) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1243039678521868309) (lf 819741997224189982) (lf 8707809056576439468082) (lf 1243039678521868309)) (node (lf 12416622761) (lf 9150566931048665137180) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 9372081014206750490710) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13946306040904549089338) (lf 9076743917160580661260) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 990879889489084556) (lf 6346391609265000529936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325175) (lf 9298239963929923944478) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 137449758998548) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 945846087204503572) (lf 3416479) (lf 3416479))) (node (node (lf 101716168335497) (lf 8855148807692109463576) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328519692063703115) (lf 9372026947921477763116) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 8120770601) (lf 17248993398) (lf 8120770601) (lf 8120770601)) (node (lf 3457327) (lf 6125057707475405668378) (lf 3457327) (lf 3457327)))) (node (node (node (lf 42334217674763) (lf 3285391) (lf 9002893904764476096550) (lf 42334217674763)) (node (lf 103915996995749) (lf 7600842270470639566876) (lf 103915996995749) (lf 103915996995749)) (node (lf 185823505580115) (lf 7600977402648716738632) (lf 185823505580115) (lf 185823505580115)) (node (lf 136355885252788) (lf 909834885995774020) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 963870386419859607) (lf 1080959575597105187) (lf 8781713139655863271498) (lf 963870386419859607)) (node (lf 105015911276699) (lf 9297933719155262193694) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384921) (lf 17248092180) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 6125012664882062114830) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 105014031999119) (lf 9371720687753653223440) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564849) (lf 7822239234749645635624) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 10805788698) (lf 6376054863) (lf 6376054863)) (node (lf 3522833) (lf 15838576660) (lf 3522833) (lf 3522833))) (node (node (lf 846773498580074636) (lf 7600878297068635340824) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132458639373) (lf 7822347324439237607470) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930637) (lf 1108000967859552338) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440961) (lf 111061009776666) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1171471) (lf 3408249) (lf 111063828348996) (lf 1171471)) (node (lf 65424633159703) (lf 7527109337371195686940) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 9298276015816687157320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130743) (lf 9076437672385918910476) (lf 16712130743) (lf 16712130743))) (node (node (lf 50029859676187) (lf 1080980466318344227) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107765) (lf 9371765731446508404766) (lf 8389107765) (lf 8389107765)) (node (lf 50033349713947) (lf 17248124940) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186097745982) (lf 135249460641806) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 303139) (lf 7822347307946563190800) (lf 303139) (lf 303139)) (node (lf 178125984563269) (lf 9150485872852442087464) (lf 178125984563269) (lf 178125984563269)) (node (lf 778333) (lf 1125990077601628196) (lf 778333) (lf 778333)) (node (lf 3490073) (lf 1071986461069115412) (lf 3490073) (lf 3490073))) (node (node (lf 131403384938639) (lf 9298086838244058185752) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 9372026949020989390894) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574827) (lf 9530572814) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342663) (lf 9076743924857162055706) (lf 3342663) (lf 3342663)))) (node (node (node (lf 82209907429036952849072140) (lf 3539325) (lf 135254024044626) (lf 82209907429036952849072140)) (node (lf 9076653869361651925158) (lf 7600977378459460927516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9372026966613175435342) (lf 1761367) (lf 1761367)) (node (lf 1153058410315055288) (lf 91268860657676) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 119857371906203) (lf 7600743184681767469072) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228341815) (lf 8043699237328807100446) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 17248141326) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 10066509844) (lf 2105599) (lf 2105599))) (node (node (lf 1324087979945549858) (lf 7526974227183351070744) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 972891882211803272) (lf 9371909852132142661672) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1810593) (lf 13557309514) (lf 1810593) (lf 1810593)) (node (lf 3227941) (lf 134150485868566) (lf 3227941) (lf 3227941))) (node (node (lf 3288670225) (lf 6715326497336932417564) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967695) (lf 7822347328837284118582) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735727) (lf 738672811387944982) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342675) (lf 129753378816036) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 110511187435657) (lf 3228003) (lf 107763280150566) (lf 110511187435657)) (node (lf 12215287987) (lf 9371702679952213475356) (lf 12215287987) (lf 12215287987)) (node (lf 14027448521) (lf 9298086856935755857978) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 945847190340386854) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650343447) (lf 783718697226534947) (lf 9003074055346641010738) (lf 30238650343447)) (node (lf 16711622809) (lf 9372026939125384740892) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 9372081016405773746266) (lf 1777753) (lf 1777753)) (node (lf 139654890217690) (lf 9529622542) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1302559) (lf 7822131135164449013776) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 6715398561528040243240) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 10067386390) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 801731996492808212) (lf 3547567) (lf 3547567))) (node (node (lf 828759099802173576) (lf 7895963151853741735960) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12175328519692063694858) (lf 7822239238048180518958) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 197920146653224) (lf 1157559256599134258) (lf 197920146653224) (lf 197920146653224)) (node (lf 3195187) (lf 7748371185964799000602) (lf 3195187) (lf 3195187)))) (node (node (node (lf 42334217805837) (lf 3482023) (lf 8781596026274342125606) (lf 42334217805837)) (node (lf 846777897163571364) (lf 9297942725255005323292) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14363033811) (lf 9150512912042392404040) (lf 14363033811) (lf 14363033811)) (node (lf 69827109511255) (lf 1107993269600436292) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 31337759301653) (lf 1080963973643681827) (lf 9076861049233799479378) (lf 31337759301653)) (node (lf 855787295844221082) (lf 7895990176750040891422) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711885001) (lf 1114145) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527037) (lf 8781343811501069385742) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627843104918) (lf 7896026197850478526480) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548465) (lf 9297978760649094119464) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 1107974029354909722) (lf 6375989279) (lf 6375989279)) (node (lf 3277077) (lf 16778215444) (lf 3277077) (lf 3277077))) (node (node (lf 1062952877763625100) (lf 9297978751853001097240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082885) (lf 9298086850338686091310) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429734148749316948012) (lf 1157560360137310318) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3547567) (lf 134150754304026) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43433863536651) (lf 3539321) (lf 134153572876356) (lf 43433863536651)) (node (lf 135802102669491) (lf 8043618171436002656284) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771155) (lf 9372062994310682837068) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310192311) (lf 1098955282677137420) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673615371) (lf 1117024657037197347) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107381) (lf 7822257243650597011486) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357895706) (lf 1157554856002420748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578889919) (lf 8707664921597154050062) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1315075283132653602) (lf 9298113855443775946768) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 13758963909) (lf 7822347321140702724136) (lf 13758963909) (lf 13758963909)) (node (lf 761937) (lf 1157522971909570598) (lf 761937) (lf 761937)) (node (lf 3277083) (lf 7231817313704694988822) (lf 3277083) (lf 3277083))) (node (node (lf 1071953480082833550) (lf 9298113859841822457880) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8707854109071898132620) (lf 8855364995867386429492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856700463) (lf 1107963582786486286) (lf 62129856700463) (lf 62129856700463)) (node (lf 3260747) (lf 9076897047244492931098) (lf 3260747) (lf 3260747)))) (node (node (node (lf 97316511015053) (lf 3441023) (lf 135255768875116) (lf 97316511015053)) (node (lf 3825655849) (lf 8043708243428550230044) (lf 3825655849) (lf 3825655849)) (node (lf 7986667603) (lf 9150548947436481200212) (lf 7986667603) (lf 7986667603)) (node (lf 69827377979483) (lf 97865930522636) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1286173) (lf 5829873768000938803216) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 9150512888952648220702) (lf 4228309039) (lf 4228309039)) (node (lf 8191345281055680184474) (lf 1107974028549603342) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 1098960780235292692) (lf 3162371) (lf 3162371))) (node (node (lf 12282306727) (lf 8043483061248158040088) (lf 12282306727) (lf 12282306727)) (node (lf 972891882211803272) (lf 9298239969427482083368) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105553) (lf 14094180434) (lf 2105553) (lf 2105553)) (node (lf 3162407) (lf 8781532967083465801750) (lf 3162407) (lf 3162407))) (node (node (lf 11879702697) (lf 7600770212876601507868) (lf 11879702697) (lf 11879702697)) (node (lf 1071978771065200842) (lf 9371873831031705026614) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16040714415) (lf 945838394247364630) (lf 16040714415) (lf 16040714415)) (node (lf 3490133) (lf 137449960325156) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p32199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc439987170e321c6c3b1878d0ea61ee440980c3021a294c0298b8b0b720b6c0d4410d813a1be437b8c110dda15b41a7833b0a2e0b742b2810d066204b4069813f15ad46be1b68359235b43ac3e651ab85160a345a08023138146a60fc81fb168200844a151a785ae1ada8d2c86f10d9468e3bd87c990161f228d0c4c708ee110a6a9c6f70df6303c37e8c0d0df215fc2bd859117e6354c8ccc5cb0c66367e1ae83749aa7468437b86fb181e1be460886fd181a164c5a083490b9a09048cc8bda9a27187c6cf8d131aa5468637b86fd181a1bec607859117e6164c5a0821f0dfa1be41a683490b9a059c00ec01d0341467e42d8870a31f1be437b8c110df6463c607519d82ce09223acc71f0eb1466e0b38198a333187c6c9519786ae46562c387c12327218440d5191836e17328c7cc030c3a364a8c6c6fd0df217328c5c575069e0d0c08e4d138456344a8c4c2bd04453266017839a98b71bf437d8c5b0b6e32628c3c6fd0df2172a8c2c4390e17000c3f988370e15460e15e80f4a30304c407b517fa24e05e28bec045023945363c4914d06d945ee1188162945f45ec16882cd145d45ee51082db14c9216642c87b6a2f30cec2b681408233054408c51778aca1b5443c880ca2eb10fc27f517380ba016c4c44cdb83fa06f266cccd919b60d428b8c35d0a420f7230cc6fd0c3145be4c7805913591ed63da8330a2db02944db4aed87420f7a55dcaed00ba016c55d4aed95da01645d65163a2c60cc28b5c71f1031216638c8858963f2d041838b1ea2d321bc3c6411b82a214a4029811aa2cf21bc3fd48158e3a20542b2516585b6144c2de81ab077a1e443f4c8170fd1458e3d9887990f621e28b0c3a109fd1d1e4318746a023405c26b90108ebb213c3ae515f8572098c1114d59840a0b9c0b381b69aaf355c6ac8350819f054c067857b06a109060b382e704814576173820506a1032e0a980caa2b7149c36451599ada35a41a851579ab635741a84d0d9a1634341a840cf82a6033a8aac30d058904ee0a7830f0275454616e912e8f5b21ec3d646d98dde1b62897c6f10a2e0cc408787b5224721bc3b14c9f866220f441f87b8986b1fc45abc84f10c920be430882e9697449c0ba4b49903a161a3c2c7850e9320dc3a44b438dfa1be437b8c7b0bba31d2347c57f0aea002400283e08d131be437b86890d0a1a2c3478c9e8fb71bf437d8b4b168616445a446898df21bdc3448c2d0d0630d2344c6890cfa30aa384c80b0fa91c1669c87090b121c146cb470d8c86165c1b64705a2461c2437c86f70d421bf438286030386056434f84c70542454437d870d0fb6199c6c990ff0c6a3534866822502ea0584884877e8fb705c437d857f0af60d341a4800d06ea35cc0058373219a06645ab470d9af600c466b8d0d225e000c383875c8e0b1be437b869f098e1a84150915107c635ec01891530fb61f7c382870d0f9e1d7c1b583731ae60034686912f19ad454e37e86f9073e0e642d283ad0b9636228a8c7090b121be437b869f098e05642bd856d09ea124c8a891531b2e11fc21c87ef0e0a1e043e7817506da451e37e86fb228d454e37e86f70386180c1f191451b2d454637c86f70d3e13d46c147158e2a1e228a7c78906de453638a87d6a2971c143e7836e8e53218c39447a18f421c348a4c70b0005302e37e86fb0b2a165c60551478b2a165c647514588fe450e1b79141887244fe3e788630fdd44f642787dc8e131be437b87090d3d44ee014913986b6443e3e087010dff1bfc00150cb82b2443a3bec7150ef91c263848d830df2448c2ba856d0e1213fc26386fd0df615ec1a68343219618cc31a90ff088a0894236800d036e17340ac8d4d086e335c6c487ed034a1c043b98162a197363c6c984c702b244e4865858710421c343f98437089e343289cc6fd0df2172c1d683c71ae6112c89bc437226b0d6c899d0eb0fd9439600190e502c51ce64308738a26300a4897c10101d92fee2f285dd17f544760ac911ca25b447c21b47f590161fd2895c587086e2084894c8370fe5449e2c3878110c62072892c3c70b95448e37c86f706860cec15f86a0a24310e410c911f8fea202c3d1511d839205e2384c4f50e11446e0c58176a233056412990fb8b0e43ec10c51178b960eb487a51158202026a889d0d10f3d34b61288d2ca2231194319510f84a60862886c8210b0d442e3ce910990c21dca883d10321f6161a882c6fb0df20d241a1823f0c69440e11682168e43218439050d3a1a61f72880c22f0b0e085c87dc82121c320dc3d04707909e1c1a384c7091b1d207e03e806c8e13131c37e86f921f6172c38485a91af51c261d684c722021c2440f90e0a2031f7469c8d7b00620e7287fc6fb0df208ec31a50fda1e20e7a87dd0cb02b234e46bd80310b0e0f9c411839f21f3202c3f050f78dfa1bec37b8b8516fa177459650f5873a1f7438490f38e0e000a878d0d70fb943be86c87daa1db1f64875c8610f81437686e87808e23161c411870f8e221c3c00150e98b0e208c388870f02b2000a873c00321cb1dcc43086fea1c7040402150e182b2161a86fc36f0f9e437638287038e06000a86dc81d21b3218c3e750d78e12435640f8586a1a7213c40f50d190c61e02867c1591ab943360c58d4ca19716846c450c982b205e210ac15b0429431e2bf857b06e9) (ReplayFast.packedGroup 6 0xa2e38e84a902920a34048828a8383070401086fd0dee0b0c64d84f70af615d4004846c83831bf437b81c1069a15fc1a78377011a259c01082c3193613dc6598cc9007610dc4aa87ed0ff61c0466287c106b50b0e263802101fe03ec263802101a6006c04e83770dfa1bdc37c857b0aea0d3c1a6834906860b0c61880cd171627ac0488c89075232dc1e3847521fe464265bc3770afe15d41d487fb07c130c61a1833b05812e2e00d809d0dfa1bdc2bd834f069203345c589ea84eb0d2419d82750b1a09e2161c4c70df21bdc34f40218036027437e86f90dee15b41a7833b027e2c640108c9b01ae31dc4f5809f00462e2c0478be105861a7c6a242c38df21bdc37e8ca506860cec33d86871862086c1614b8b8dee1bec37e8ca3051a12bc37c8ca505ba145c3b1c1490517042c3b187170ea20312010c01b013a1bdc37e857b069e0d2438e86f70dfa00841458c8901223412010c6f70dfa0cec2b6801b013a0d3c09f8b190686049406a8c311716322463b89eb0122008433d82c498ef006c04e8ce497171bdc37e801b013a0d3c2bd834916370a2c38ec0cd13d50a2e37b86fd067615b400d809d069e04fc58c857b0142027c64980230876198424b40218df21bdc37e8ca505ba145c0a483770df6328c376857f069e0d3430e84a90d6621b443888750e2e1c6438e8751101e1ff43b3856508b631841da8955074231dc207840b12ce31540468021003e2e044f5828b01891fee37e86f700120d8464481c1a1b632da00dc6f90dee1bf465282dd0a2e1bec65186ed06920d0c00d871710da1fec0e085ad18221adc58d8be083830ddc66b8b8b0dee1bf41bb8343069a1fec0e08b97034a35325c5c6f70dfa1fec00d871710da1be465282dd0a2e1bec65186ed18221adc5c58be0a2230ddc37e86f7069a0d0c01f9110a31f06f45ae47fb800e1fea888c1bd172d1fee37e86f700361c5c3fd8c890afe0d341a78377011a259c2bd8cb722220dfc1ae918b803a00ec65951118dee1bf41a783490af603444f5808f17c215fc1a68377011a259c607911102ce00e45cb47fb8dee1bf42bf834d069e0ddc046896710da1fec3b186f9194a0b7428b81490df6328c37685750c3a12a435b85ad21b6318422d803b06a60f844aa50db8dfa1bdc2bd834f0692024486d511186ee32ca86dc0d113d5006e37b86fd02921bec6518751003627ac257828d0185006e37b86fd0df6328c2bd834f0692034400d801916b5434e0a58517011e31825edc14b17b5431e37d86f92221368619880c30f6e1d4e42d875286ef002c1a68349000a068400680050afe15ec1bb4d658f6e0cc21bbc377181d216642c83309aa7052c062807b0e631d4c42d87308fff1c743ff47ab8e3e1eaa3d3c87b0f4d34b62bd834f069200140684ce5869e0d242bd80cc8eaf205c3ab4ccb86e635ca645c36519252ed65da8bc106ca2f3a630c2dd021d304630f91a696b71bf437b8b5b0b2230425adc6fd0dee2d6c62a4c5f8ed6203262ec5650e671d4c42d88108e371c6c399476b90f61daa61cd19f0ff92f6e0628bdb021d2e663cf884d90c621325aec6fd0df21bdc5ae8b99194930462cb8b8096b7164c5ad4b998b762e625aec6fd0dee2d72607c6fd0df61bdc6518b810b2e31525facda11a5a35925aec5b70b7a2e5a53dc35b2346058239bc71f0e6d007653d86f70df6317c37e8c5d069a0d242c88593187200745ae436786ce2e4686d858694f7002c4aad187069a0d0c0de86f70df6317c37e8c5d0b2230e42c98b5d004225548c386f918c215d41a78343172216e466f803914f500862bf834f069a00840464a7b823a29ea40dc81b0b0d2fce2c390d307352f6e3b1886f0ea120f638d883c97170d241a18b1b8c360922086c023013e1bf437d86f716362e2c04e8023014615ec2b6834f067604fc0868bf317b643fc11180f3181e2fd424d8442981f15b437e86fb0df21bdc2bd834d0686198c24a846517c600140db85cd1b112f6e1a4834317b608fa5fac6fd0df61bdc2bd856d092e324c2c88c9497e71bec37c863497170d241a18b8b17b609225f1c37319892f6e0b68007231a332a5c5cb8b17b61bec37b85911916024c5f14bdb8dfa1bdc2ba834f06920d0c644809301222f8454f8249001604725c5c57b0aea2e2c23a4b1b9632164458d4b8b8dfa1bdc1a6834917b616442cb8b8b17012f6e37e86fb0dee0d341a48ca30b2a2e145c5c00f001206825a0c34d12870d243c6c199000e067a011c6fd0df61bdc6068c0f004616445f9412d82ce06e2086c6fb0df218ca011cd530dee1bec60786fd181a1be4608857f0af60d341a485931682008c665837f034216e42db8b8b17ea059c1ae8bdb0c76187c66640238dee1bf460686fb181e164c5a086f9182246a401180211382250c0a5841b021a2fd428985b7025a00cc03d872f0e2e1f941de8353218d04b637b86fd181a1be460885b71aa6337c01d8ce4821b1bdc37e8c0d0df6303c2c98b410042250c01189c1235646a46a9857f0aea04341f0835d025a1e345c5803919cb462c529478d8dee1bf460686fb181e164c5a08d530df20d341a181c1231e059c31d412d8df21bdc60886fb181e300c30e8d530dfa30341a6834319be33942dc863b1716059c0e0410d8dee1bf4606841b0df6303c257814b0df23044019807b0e5e)) (q (ReplayFast.packedGroup 6 0x5e60bc87870f12202c3d887d510720dac2f585910b2a43da593c6fd0df62c9a5d3c5930b2a2eca594c6f90dee2cc4597867f16512cae5e98b2b0b2e2ec25d2c4f708852e860988c7700d12e6e09880ba96771bec37b801b192a164c5bb4b2797962c9c2c98bc89667303c37e86f7183a177461048258dfa1bec37b8ba117562e9c5d28b9b0c82176c6df47cf8d1215ec2b6858b0b1233dc1fd83ab104a13dc3e7849318b62d040798b3b180d209637e86f707f6180c0e183a7069a0cec1a4858b0686455c6ce90cf0df20b1459982210446092c0bc87890f6220942c385a31b1217341e78b3d82da06da599c34306760b142c48d97069a0d242c5915722b209dc0e0825316652cee1a7857f069a02d40358d2d0026023240ec6fd0df620746058bef0b262fc2599c58b0dfa1bec5f48beb0b262d045994b3597ea094c12b8d22903b1bf437d8b3b167a164459a4781a24e05da344c6fd0df61be437b857f0af61a2467b8d9d1af616ac3c08d8f103a16346198d9707ce1b3400d8c790c0a16443338d89188246646c9481d9b1e35ec37e86fb0afe15b41a6833b03ba0ffc1f38b41168632745d640239a421bf41a6834906860cec8ac827504a2008c5fd8b9c8f030d341a483430676162c2c49157219e1e040e185ff1682301c098806b18ee092c8bf47cf9b2e0d3419d83490686455c6ce82c122b209dc1298c9317c91e061a6833b06920d0c2c591570b12433c37e86f70c060f8c5a08c07026201a463b824b0b0e207443187cf0f020dac0bb8373219a003c6b94c77869e15ec1a480b300260342603cd97069a0cec1a4834322ae1bf437d857b0ada348424d827b04ae12146028b390b26301a604c13118ee01a25f2c0231b2e1be42bd856d1a42126c2428be50d02302264ecc710bba2d8c639859718792d965b18b650b222d3a5c2c6fb0dee2d6c5c24c9b8d9a17b2649c13100d631de2ba834301ea01144364bad8dfa1bec5de8bbb0b222eb2638c6fb0dee2d6c63c4c6f98da17746334c61826201c2419c86310652dce2c88b7298b70d3c2ba834906860cec111827b0262316c0354c5f904a161a62dd17d01e9307e6508b7f0b2e314a5a1c57f0af61f861ba870d80120df2344c5750ada0d0c19d82c50a062d0c6ce8d7b1a721a2426d80310e1a363c6bd86f90dee15fc2b683ff07ce307c638868118dd1c3637e86f9069a0d241a1833b0b1616248ab90cf1b2e1c3488b8d888e1b1bec37c8587103a208c431880b0f9e1e043f0817902ea0e7438683ad18b632725a1c5750ada140c1a1833b058a070c6ce8d7b1a721a2426d8c5f1b1e303c6308b43183531862bf856d07fd2d0e60786f716861a046384c5f80621bf437b858b0c06433c1f190f122a5307e37c86f71836308433f8c1e986715fc2b6858b07fd30c62bf856d172e1012616cce1076636ea607c5e50bbe006a5a5c15916952f8602d805d15812e5e2bf856d08022c6a5c5cbad1882177461e4b5d87de363a5a6c6671b251cae55d89468e0f048403180030e0e1caa58dc6fd0dee0d3419d86030b16076a54fc14901220a240624a9b85da21b208ec57d0ae20ba408e4a678a8e1baa1bdc26504460c3c059437986f215e41bd4967884a146c2c140ad82a602b40a149558c62148c36249378df20a6c316867490db054408e4857840e06f23fdc351046606da38ec2dd0d6902be05782930e391f06259854b083e160a3b8c35508220ef23b3c56518be04ba3b1c14d00761454087473582920b6401c810e8e670a34257871f8aca1ccc060471d896e033238cd14d02ed1c5e40b87348e0307ec20d80768ddb163424d43778a2e31841bb86b68ba715fc2ba918d07c1042e28b82dd0d6e042c1bbc8750587205c3b340cf819e2a6c53380e31419033e0678aeb01ae30b2145c35d07c1070669c8d9d055635b2010c71f0ee1007637e86f9003a174c5ae8020821b006c37d86f71866164c5a640cf81ba035458a40218dee0d341a18cdf037a008448a803f126d008601d803d1461006e37e86f70aea0d3c1a183770036047454f401b86ee1bdc37e857f069e0d34086808d12ce462c37b86fb0dfa328c1a68343069204342bf834f06ee02344b380210df2329400d80cf0c3a187c6448be122e2303c6598039233a2e5a067c01b021a333200dc57f06ee00842ba83dd07be16b437b86fb0dfa328c1a6833b06860d2400d809d021a033c4f5828d095e1be465282dd0a2e1bb42bd856d0c36431c35b886d0e2e215c335863d092e324c2418cc8821b008400d809d0df21bdc37e8ca505ba145c1bb86fb19461bb42bf857506920cec0e08c89051631dc4f584af051a1d8c380861b058625548b883df18aa16b408686b710da2d6c38b88570cd618f40bf827a8e031bdc37e81c1191215ec2ba800908e90b0e1bb83ad05861c048c391108e030eb48c38cde85870d0c1bb834d0b5a463a145c01b013a1bf437b857b0ada0d3c1a4833b01a604fc58c80d71636326a0e0c0210036027437c86f70dfa329416e85170df6328c376857b0aea15b41a783490676187425481c101a604fc58c80d71936140c27f867b08621acc43887190ffa1164048871c83831bdc37d86fd19461be4652801b013a0b7428b857b069e0d2414540218036027437c86f70dfa329416e85170df6328c2bd834f0692008406981c11912) (ReplayFast.packedGroup 6 0x363a024c343067606e402482c10ada15fc00a805704ea162c203802302fe05f42c681c1015a20921a7cad100b624fa0dcc023030a005402b86fd0df61be42bf856d069a0d241a181b904ea05f40bf8b43080e087c112816b0342002400282490c6611140db85cd0ba60e9c53d834f19961f721a7cdb1185a20d213ac34d1286008a0dcc023069a0d242c5878c821b00b438340ad9666363a011c023168615b42bf801500ae162c2038b5d1655012600d86f90dee0d0c19d86a10d3e13e415f402380360d3419d801500ae076c2bf856d004601242038af516762c82024c0490b12365a011c34d0676005402b81db00462bd45a04023802a015c5cb8aad0045012631e833b069206e413b834d002a015c0ed801b0ada163c5cb8b29155a04340e08ba509ee0ea407e80fb168602b40248b5b04ea24b40128cbc821b005402b863d0b1e2e5c55681b916520cec1a482770df604345a1881d0fb636743208b790b2a305a0dcc63d002a015c0dc8b1b0b1d06e600a805718622ab400d863d0af615d42b6834300462e9427b849b075236740dc80b101ee013c43641b980362d0c5ad84f70752110437e86f9043e2074320834f03720d842e6868f17c50d3e37d86f918ae19fc6284023869a0cec00a805703b60d3c1a19179058a2d0c6ce808b04ea1bec5bc80230b2216543e7402396f22d6c37d86f90046253a0dcc16d0371022e1a7857f069a022c00280888047008c2c9868116b12d36333864a96571bf45958b4d0b2e164c61e4b4d8dfa1bec6398595187d2d065a18274967729ec59ac4f707552c9e5ce86fb0dee2f043208bbc955b006c37c86f709ea1a7a496c6fd0df61be440e817304a619045c18b7d164e19fc6d148c786de192c3e98851906e2142433c8a90b2a231a0b1c15702c5219641b88668f9f2ab402c892c80371f3c2c68865069a1f3c2c5833b002a015c0f0857b0ada1634249857f080e2d742c6858b0dfa1bec37b8c6718da31a400d8dbf0c82164c5fc817f16c12cb61a48343047e1bf437d86f918e631d46898bde9243017403089208f9f00543e7858915ea015c19d834d03c62d0c5a082758df609d2595c6fd0df62d92432c8651b2d2ca637c86f706860cec16082bf09f61a7a011c6fb00461f6a590c6fd0df62eec5de8593164529ee1f78a7a8f9f1f3c6cb427584ea2e9c596859116412c9e5bd859116a52bd66ae81c91b1d1f3e2bd856d09262d0c5a087cf10cb11fc6c147cf8df61f3c4324049869e15fc1a68049011106e637e86f9069a0d0c0dc81b7079e172a3e7c6fb0f9e451c5b9494f95ea2ecc02c894e94f70fa46d8421982b60862432c7cf1896164c5a8477382c6161c8c98772906b35446d3815714f520861b785eb0faa1f423f9d14f21911f7637e86f717151f5642788348f1343443e146978d9a1a5a382c69721ae21922ebc15b21f509d637e86fb165505960c5816482f305648bf40238b26305a00dc6fd0dee31bc5dc40158df21bdc1a1833b02f21a8434f84c719ee008c2c68d9704ea0afc00a8d8308fe10e43f98837104216346cb8d8308fe15ec2b684930b16363c37d8b430f12006c0c0817d0faa20742eb864111b6161a00ac2751a720cec1a186f70df21a8415f80230b1a365c2c58d8f0d3e131c37d84f5186635ec5a180150b520f9c018818102fa31c48a9881d0fba190442788d121a909d6011858d1b2e162c6c786f70df21a7c350857b0ada13ec07984f91866360c249807108fe060459340238dee1be434f834d06760d241a191570e0a13ec6bd86a1057a15fc2b682750b1207746c783ff07ce318401142758dee1be4350834d06760d241a191570e0a0af413a401b8df61bdc00d8c950b22313a593c6fb00e205f459d87d50bb62fe43208c688fab1bf437d8c8f0c8230123c4c78904d205fc3ea8b5b164e17743e747d588fe121469347cf8dfa2e123c4c6fb0df215ec2ba834d06920d0c10f818302d61f52344c269017500561a7856d069a0d2419d807100da04fc134821f030605ac00a81a084eb1bdc37c869f0d4215ec2b6834906860cec13b82bf01e613e45a18b410926207405d8b351a322fd412a8d5e82f31a243e78cf71b3a363c2d386fb0dee0d341a4834306762d342c690cf03ba455c13a8b290cc6092c1368d2102f2360c24086fd16862d043c48b5b0bba2e120bcd0cf0b4e0d0c19d8ba516862d041628b5b16f2176c2ee817896f32d6c37e86fb16f21a043ed8c2f0b2e30525bcc6fd0df61be460f4b298b1a169c37d857b0ada0d0c19d84770cc2088c1628ba1092a2d0c5a084f716b620741d583e306de1f44427883516f22ca45d385ea96f31bf437c81730bba2dfc33f8b7884eb0d3419d834906862d342c681dd219e36746c785a70df61bdc16091591792198c12582751812070487d4bc98cc20d341a1834906764564160858d22ae2d0c5a08b5b103a094469084911812360c1a1833b0582367437e85750ada34e428081c109b2309c2ee8ba2969b363c6ce86fd0df61be437b857f0af60d341a18d970d9a006c3028d890b9617341e383cf1ae60dd40db837316b6059c62c863516992ed6384836e970b2dc48a38c4896b71bec37b801b16b62e142ca8c58975b1a5c61a84388fab0684004846d0c6609223c4cb270dfa1bdc3c4817907c60d945da85db17611e2668c84811ac5))) (q (q (ReplayFast.packedGroup 6 0x11141ac43678c7e0d9a413c255104d346631e86d496cb1b3432345c196ca1702689c18b02e9341611881608fe70f8c3f94cf7a25a085a672c24b044a087a670c15719792206440860699bf253c1b74cdb88fe10e266bc6670c8d33368d1816299971c241b54cc9839205d2662c02d0e1d32f68ca8358996f05b41104017802e0232659d1a50e25328e07a804500d132860ad8586993b135421c4c9b90a2443264ac2510bad324e0af8c8f8eea43440bb4c79a1ba05da440c83d110131de1e783a696bb0dcc5ae4c73a35a0daa5aec36b16ba1f32367c373232d19a60fd841b05ba145c0a4887510821ad435b86070cd21b3c1984c718c021b9a637c2950ced31a60a6878b0ee61c6c3a9807906560312633c5190a05316e3028b650b7d316627c844098af199c2cd4c5180e2313e0358c4b84020232620c3e7073530fe23f836e986f008c10a4c35851e09e2393c7270fc530ce25b80d0986346943da4b7b875e2dea617c445185b131c2204c2184a605da60fc25702ed307623b8c17888a10fa608c477088a10f2607c4f90885302e1f1836e98130cfc1a28242980f095410c4c0585ce07f41a84b918d4e1a8428e8b9097f7199c2cf4bf98c621a925fac44b0c512fc612982148c4b199c3124bef892602d25f5c44b1e552fa61d983af1cf12f9611b893e97c712f40664bdf816612dc2494bd3849605da5e5c47f06d92f268b186d6977b44f41ce4bbb8476087a5d9c45510392e9e23b836e965b11dc5964ba5a1ce057a5d0c54d0dcd2e7635286a1062e1bda5cbc6a70d3e0b943644b9185d61b225c2c2950ce92e0e1b9835696fb070c8644b7b873a131c220844506b52de627184eb0b052dce03f806c96cb20bc40d4b6188ca10fa5aed0eb06ad2d6e88783568e4b0fa45da4111822203d2021c72500852d4e1b8836296871c241b6411381ee054408985829683113c21a4b3b84aa2bd2599cb91165b0f9c1b74b2b87ce0da2594c25721912c9e3b78330901721444054817902e214a590cb9106d92c6e263843895eb08b410a4ad18c96165c0bb4aad86e60db254fc8250dad2a6e333862694f7205c2c34a6787d20e6c877836e92ab0db44a7d13f0869250e3d18214927f0acc110452b856a14aa496c215012610d243dc22f042914ae15d835085e314ac178886c90df1e543ce486387d2437a430c2250c6d216e225844f1e25213e803844d1e31211e1259188908b07bc6b2483f8fea1dea41bc435223e085241ac2152216058a418c269044520a61349188904f2d24426864a904b20544414823847620623cbc7970e0920761d7835a90330af411048178fea10d2409c3b30735204626b8438901f0fa41b7480d8c0e20f43c5480b8c9a10e436584c70d4d1fee17387fa9013056c880473382961cca1bbc14906ed201e0a4912e821705240854803a2e645ba3fec14922a11f9e2558a9e8ee314343b8471d8de21c723dfc6f318211ec614b915c821f052408746d58dde1b5236bc6ef0dad1b4637786d08da71bbc3694075829a01d2335c6f30cd51ac637886b082bf055c0af416182ae058203dc14d00f501de0a68076818b052c06240c182960302061c14b01851ace37886b28d6f1bc435b46af8de21aba35ac6f10d69181e37a86068f371efc3cd47938f7e1e4a3b4c7bf0ed11dbe40b876e80071ec400147a58f621e923a6c7b10e991d0e3d887428e4f1ec4393476190161d823a5c80b0e951d0640587408e4b202c39247e5907e1f9a3cbc83f0f2d1e3e41f878e8fbb216c40147db90b61ff23d4c85b0f511f3e43788088f7b21bc3f247bb90f6201a3dcc837108d1d7e41b875e8e7f20dc39f47b7909e20c2391c84f0e451ece43188288f2b2184422478d90c2209a2c3c8230b0d159640c85648f17204c2b2477390221592389c80f0ac91c1e406856486631eec19847058f720cc2001c713000501e60a680788e03056c881421782b6085a0bbc15902ed05d60ac8174825f051c09743438b4e0d0a026c04d15351bde37b8a668df31be44aa46fd85c2336a37dc14d0e011bae0ab917a8dd31be48ad4241852e0902046c155011902260aa8088822f054408b411582a204520a1c14f028504fe0a7813e8c2f1bf430b46158dfa1852309c6fd0c25184637e861081a3054c06840cd82a60332364c6f90d9119e637d86788dcf1bdc37546778df619da33ac6fb0ce919ce37d86728ce31bec338413d829e04f20a0c14f02811b9637b86e88d8f1bdc37346c58dee1b92361c6f90d8d1b0637c86c48d1f1be436145d38df21b02057c153015d046e176811a8aff0cc43db885b0f1515ee35486a48aeb0cc42b2916b0f7915b63d9833088130cc43df87bc880704c4035434d826203f21a4c15922350d0e2d0908082d311fc0b441e5881215ac20141df83be0cdc0f2433b8b4e326a13ac87b0f29070686c87748373056438c417d82b644820b4c4d5228502b61d580f300e1022e1f791448093169c3668704804743643cf401d82ae1dca00dc48506dd0056011801b002a015c37e86f90afe15d42b682750b1605f42038049166a2d0c53d801d032605a4007800b0b9a2f8c1ee87dd186e30b46d8401d8ada15fc00a805704ea162c203802302fe05f400d8049166a29ec2c681b91b2e2c9c0458575069a0d241a191050342002400283dd165a06dc436801d0bba) (ReplayFast.packedGroup 6 0x20940fd9214904b054452f8577068219ec3618c2b0a2e0b740a78ae30a820c2437781450b020d2c4128409110a1b6431e9213242b18646135213828a054c4e28155128a15f41a3841b0aea12bc33b8c28904b053c57185410612054c4e28155128a1bbc2be8347028a0a04146828517ce30a45ee9211184e106c33b91ff0c7a196461186d9184a128441252118b020d2c30c4ba98aee0d0433d86c3029e0544067920d2372297c61582dd15c615041848155128a1bbc2c0834b0baa185461385dd03f6106c5d48153138a05544a2814f15c605141a5833903ba078402b8b2717ce05ec5a38289241f01e438d8704964f027c1408b27025d48360a781510d1a1a0486651b9829e054433f90c7a18e2ba210ec2b323720bac10e520b8446088418b9209851e09ea903c47f168146468fb87d706d5216e18d85fd2322078a427c85b109d1c2e385843685630ac411052058eba03a2590c3731641480e14c84bd01a112a6254861d0cd54806058854f027d014e02988cca3ff0a6c3178678a3fb081c04651fb805a000a234c46708d20b228fcc3c7075147de0ac8002a3cf16a401791e6a3eb055c37582310b0e16ce2d98628a3e70bbc0fe81b6a3e30ea420e83aaa3df1ae435251ed8f661dd28f5c5f123d3108430b51e787da43f28f2c7e3073d448620e89670886448422051e386ae0e141b551df889a10da8eec5a11035474e15c82670445352639f877899ef43dc2a283a88003131c2bb856f23a610c400084ff09fa4734006814f02a2002c07a82a1057a35c46a48d6919ee342a8a5d14b0fdd000600083e323a6131c8ef814f02a6477405a51e1834a057a8efd143090234728eec477228533de115844d19ed33468ee8027005a33428eecccf005233b2000d1db074e0eb400091dd001a31dc6b88cf5005a34dc6c384fb1b36168c3674c5b8b42316a0bec48302f92eb62d38baca3bb33540138cf4a3b705540a7806aa3b315f40aa858102a600940048374a3af1aac22a82310c51474e8e98d7f09ee34dc8eac0292381474e8df91cca3a308ac10b51cf9aee00c469b51cd99aa472e0158d769aa316ac6a851c9847618e28e3c6ab0b8147163a98d64a3870b7435951c199aa46fe0028cc08ddb15f42b786eca37b027c68e47a18f4208628ddc091011e36c28dcc2b30d4146de26c8438a36b04c41a691b381ea349628f886c837f358412b8d24837706ec19f81bea3630fbc8d5c37306d531062d48c408e630a3425780c3093b1cc403c4499893a15a424c51a98966124a8d3c059060a04ba0ffc29103fe05ec0cf519f851a19aa09dd19f044604ec1878141091e46628cfc31522e205048ccc5490885465e0d881ad058d44ce21a913306b1465618b854d0cbe1b9a37cc2eb0df1464e3e4882aa2ff45fc003815b1c4146462c686e6a31f0fec1d3518d890210d2459c7430f9522662108610912b0c742aa81409117147436148898cce231a443c88911322254443488991662224030888a9167016444a88b291771b0c31c48b79176463445b85e5119d46362ee85db1165234e2a3869d0d8d22ee46988e30bbe22ea8c5c31b18e1461e30285be912b017402d88949b7f32cc35948e189aa10da466c52910d9232e292886c916336fc54d48af8856185a3d7c78f0f5d22b645788cb115a16e446648af915e16ec2db88b0915f22bc2de88e0a2ff055c0ad8feea2fb12d433c4c718aa231c245fc8bf11c6190446f512f8cce44bc2cf517b86e60d622bfc4f5088506360ab8159051215fc0c6517987da0e7a8bbc51b07b945ce17180f1023145c618a80b10a9e050a8b7c45506b145ae0ab8d491a67001c6604d079a6604046834d6d829e054c6b65163875a0d6a8aec18506e200928adc4812285456616080f4a2a717342e782eb0a4e1b028a8d1470842185c1ff81e5041a154c0345147884217e41018616a27f0dcc2ce836b225f1c24415512d8ba217342138616a24f153c09e474d81560dbc3a687d6a24312c42a582c8a2370c3c2a480f3027d445e2d584db073d444686890d906da190c0bb510f82b2094463c4b858cae2e12885c6591709441625a8676a207124421f429d853a19e2880d169035143fe143861f0cd543ee2a683170cbe1b1a87bc3c7074d43c6106808c898312cc26080b8a1cf130c0664c05800a21b25bcc4f50751259e28d85210881005600a8c048227005408947fb802a2de2295c0150a551f0600a89668f6300543e04583802a1fea1a8c0150f610b2600a8582858f00541a84247858e0ccc1644245848e0cf412250db88fe0da286bc3ad219f0f8c1d350cd9ae62c4a863c0d714c92eae013870e97532ea45d5867f17453c663e488489e2718a421b8dbf8fea21226ddc83f086d36c61ac91a302c1369e2a0830922ed368e18486d69b3b150418485749b07360c1ad4d979406027c4be497193ee02844b84d9390f21b5a6c7ca7915ee035460c4ab589f203da558c9f1156a03745584d898e361d9205fc0bf0ae9360e0ab91948f0305643c04d7b85a215d238cc159090a095c38c4d739856035454c482f905e1f626b6c2690165358e88481609abf135c21b4d5d80620e7a6a8d0f1072d326e225835896cb326c5b24d4da21a351687082149a7316540af4bad8d9a2eb2696c4f70751349e5708ac90146262a575c67f15d5348e23b83689a43)) (q (ReplayFast.packedGroup 6 0x54452f814f15c60a942be8347028a0cc43da8757234a2c445a387e7184611ac33c4b1181b2309454c824102aa251415292111622106c6134c25829e2b8c0a883090602033c3298be69533054406c8a5f029e2b8c1a0857705aa0b745ee8a991ae52c460a989c502a2297c0a78ae30afa051419887b50eae469414e846b1846144425580910aea049406048058eae1c5c25687dc88d7186c3158d730a2e1aca120c155128a07ec9088c2681b30a940aa814f028a05444ca824101aa0b3c49180d90ab2158c2ae84ab094a12bc5828b09162212a432880cf0b721ab423584088d5b15f40a78289050a2aac563862f053916e62be8347029e221443b86d50c7a19d430d862b0b7119462be83470ca219da254c14f02a20bdc17e8ad30ca6033a06cc14f048203540aa8923059e2654152814502a2036455581f7051212a40678805161e1bd420d85b705ee2b4c3298593162116de14481f7066216dc38b86ac900b05540a78923028a16041a586150bea201457e806f1582103c5f082f91952483a254c995051205540a780d5124607dc16781450b020d2c37782fd0b6e10241988101110a1c5c03d855b08361b5c58785d50c2903660a7824101aa05544918995054a05140a883410aee12a406c832105020a341428ad316222b1c9088b0f0836194c0678a970c7a196458485390daa220c40a8ba9153318b43644a978afa0d1c33b46538afa0d1c329867681b3090406a814f02a2036417c82f705fa2b04569885f019d29be1a5833903b9217e2b783390bfa209632e86e6900b16041a585f70c29036612080d502aa053c49180d908d707ec23540d984820354254814f059e0a942be8145081221dc4028ac701b22c4414e861b0c5a2ea42dcc6b31625036612080d5029e2014563899502aa248c0a284a9059e35943a983310e2e1f749088b0f05861024400887701b245ac1a085770b721b2430d8631160a14443b14805828a090406a84a9059e35943a98995011e03123b1c0910ec62d6c22d45b984820b3c06a82a5029e05441a0834b17522c4c38e86b30c3e16e4563812d15611f7620c86d3818a1ab6080807a8953053c37a846ba4222c3a120c99502aa053c0a28151068215dc502890f05f6090454c86c908d618b43158a45150e0b2c1428093095632ac9088a9503f612a22dbc1f709534714062446b8aee0d040a8824115321b240a78a0505f626542c0834b152e186454a846b09520b341658a2b148a16dc2c98a1a8b6f0d041a5812c895305440aa890f03f612bc14686f30c36053c502856f028a0ce4204856d10be09d48cf863d0dce12a402c805b147a31c453f44a98baa05440e585fd147911ae0a88241153215dc1a083258d4e1b0a120c14f02a2281417d899505a20c9454b828d095e15ec378815102aa243c0a78a05054a15bc0a2858106960ce46de82410d8e033c2a08619152a07ec3028bc8848318f41528dbd0de205440aa890f0afa053c0a285810aee0d2c30c8a950c0a07ec2c885930b6e16e42048a6f1436363c515888510be1b4c33584a921fe033c30d8a87148a09041ae846b09a7088c32f8442864b0b4437886a9029e054450282fb02aa243c4ca82a50afa0d1c0a2858106960c9435180cf1b7a186433b8679152a18f430d860503f61b4c43e8885234a102435982850a1e2914243c62f150d0c96354856f06720c9435286c6864b053c0a88a05132a054c3298651149e02dc8de42a58ade053c0a8833902a619ec41286c7054a194c32880b7064a121c4ca84d301aa2a3452780a51a39134e0a78153016e2b4c58480a31a39121e0a781530aee0d0433d86c302aa05140a8858106962b8c4a28c2b14be27146128be70de2145c16e84a50a760a041808619184e07ec20d8574864b19ec2b783390d8e18f4372857706821b0c0a7814502a6133426c84d3064a25cc86386f10d5a035c90b8d2715c212943b987dd090d1ab60a7815113f2291c52e809f0502129424388050eb2030a192c14f02a21ab2152c8250aee0d0433d86c3029e054415283250d5b038c06e868714150c9633d856f06721b1c31e86e502aa054453183250d5a485c06b89050836103c53085f514b11ab64b984af051a15dc1a0867b0d86431c37884d3099a05540a281510b020d2c40a885d0c3219ac35685752436035c48281fb14c1486e0aa814f123207ec57243258aee0d0433d86c3218e25cc2b783390dca1754363863d24360c92531c14f02a22b9c06b8a62a18f053c0a890c6a43705540a8921701ae0c144828a33083617dc530521782aa053c48c841b081e2b942fa8adc92e7053c0a8815312e6035c4c5432586460c8419284d3099a053c0a281510b020d2c257881510ba210430c866b0d56181c57280d714c10a9633d856f0672209437285d50d8e18f42bb83410d8605540a781450b020d2c0a9861924360a945718945185627146148c270de20b7414684af03f6106c90b87370eb21024093812324331bec08080c0854b05540a78145054a0aa44ca80d516222c4c4919219161d486e0aa814502a2054c52f8a99152e243c4bf8a95054a0aa490cc6f1051a12bc0fd841b0812485e42f88430cd61aac3035213952e03545884ba981aa145c5894995829e05440a9899501aa25fa412c577068219ec3618155029e05442c0834b019e48348dc89451752) (q (ReplayFast.packedGroup 6 0x47bc30d85ad029e054442d80cf15d618ac3168a5b14861414255828501262c3e68b84d908b220043ac80c495d7053c0a889f9061214d42be8347218e46e42848aeb0d5d2b2606c91ef0c36036c2d6857d068e053c0a880dd01c6216c067868d0a660bf45648a0b05a21ac4575c86b10f22ba636a863d0ced2b260a7815302a225ac315862d140227d40498d16952b053c0a88a9501aa2c3a54cc14f02a2286c06a8aaa94cb2a5c52ec5810696291e2c4861690b715bc19c864f0d8d1e6606d8799185121561a3857d0682090c221910b0445203606d814f02a24332403d11302ed1f7688a87390dfd1e660a7815124251d8e06d814f02a22f9c56480d7148d1bb63ca86288da3053c0a980b48d671a9c2b783390b1a162c373468787f60eaa334c34b0672076c2c581e08c3307ec30345ff829e2b8c1a5833900ae016c02c8c1b174617fc0f045e983f6106c40644c98446110c13486ec895b1b34326446b879e0ea2192cd8900f50c7e41985e8854b11fc66f42418b46471a070c0e10d0e1a0458a40e195d62b8a06dc14f02a203e469b40d9829e054407c8d370afa0d1c0aa814f028a05441a0857702a60a9406c80db01c603744b588ff2422281c37a841b01c209042ea831f019e1a9c17e86c30dae282c43e88790a120b448d287070d6612bc30d867914110c7e120815101b2036c071814f01ba484450380e502a205540a788ff22d615f41a3858b0b1217f42fd867713e601bc4ff8a0900ba33fc67885910b2644443814241829e054406c80db01c603749088a0702a625ac2b7833904821b9c32d865d016e280c4fb80a3153109060a880d901b6038c0a780dd2422281c15286a708d504b635286e481c3036406d80e302a2053c06e856f067214bc2998a03019e0a2c0a880d901b60374071814f0a6227fc29985fb019d036e0aa814f0b020d2c07089190992484406c897301b6298c2578145029e054407089f90a1604b425680cf0a66205443a8883054a0d042bb82410baa1a9c36b86d10d860c7c33386b3218d09060a7815501c2246406c897302a227e406d8a63095e04b42858145095a033c2998ae5102a0a941a08577064a053c0a880cf218e1a8c1208668895b16041a58619029e038409680d912e6036c53184af02a227e42858145095a159414681551232486c369c7590e6e1b4a256c0d9029e0384297853115c22b7416bc5fb0ade0ce4145c65b0dcd036e096814f01c203640a887630516036c297853315c21944067412d829e03842c0834b0dea04b2145c14f01c205444fc80d912e615f41a384ab094a12b456f8ae115b21944067921124360a2c33b867923fe19643158ac51592431c16b808f050a0c0c403428b829e055448c815113f216042bb803300760a2c56d4763829e055448c85810696132620d812c81b703640a7815101c227e428581450b020d2c40a87130aca21d489191670e6e1d6406d812d8c322b9206dc0d9029e054407089f901b6142c0aa891912e60a942be834703f604b430d8678825b053c0aa891902a227e48b583410aee470c57486c90c5618b456f8ac5050a0b543ee876281c30d042bb80e1064a04b40a880d901ae484453080e1054a1a8c235cdbd048318146e0412d82aa054406c80d7120a4844530841b029e038406786ef048214d44b982a50afa0d1c0a283410aee175436b88830d4e1b0c8638509102a12bc53186790c3621f48d28883028a054428486b3102a0b5c2558a430c5e296a070c15101b2035c2c0834b01c211ac53040e18482054406c80d712e60a942be8347029e054c42d812d01c2298c3298651148e02dc04f8d2f0db619da070c5d502aa054406b89051466016420d81fb0dea038429a897322d6051425784c9102a1c1c3cc876b039a469c2c9809f18f113260a8857d02aa053c1a085810aee142428284c914ca296c36485fb00de33ec2c8846506ea2952096c0d901ae054442d8a3302aa241429a89730ade0d042bb83390dce2c4431e8a63095e04b42848a650d92186c8cf865b0cba215452e8a470ed602948d3485b8482036429a80d712e615bc0a883410aee0d2c19c85fd0dce18f45888a63095e04b42848a650d92186c8cf865b10b6197442a8a5d00ae291c3b580a5025d04b606c8973095e0a340aa815101ae241420d81fb0dea090429a8145068215dc1a58575102a164c42e8a110cd6186c36490c7145e0b5c0968a429623054406b8973029e054c3298651148e02dc04f8a999a521814695424182a2036406b814f06120c1418080cf1466217c52340d981b216041a58241242918562a08da28483054c06c89c5048230a4257828d0c2a054452f8155128a053c571814503f6106c54c87330206041c6a94a9982a627140aa8945029e2b8c093c12702461cc2399c733083607ec2ba8331020a042438b87570df60484060473383f61cca14ec1fb095e0a3416e829d0e6704ac094812506621c5c3ab9218853b0b7428b841b03f612bc14685750aca049c09187370df6040439942418c2a03640a989c502a205544a2814f15c60a942be8a9904820a241408285168e2f9c5ee92110ca6309c067841b0a820a740a989c502a2297c0a78ae3028a186c317862d184635cc28884ab1b7d185606c814f02a216041a586f50dde309c067846b8bde1852120c0d9184a2a641208153138a) (ReplayFast.packedGroup 6 0x1b4c0618101081e043403a407781b6040c4ca80d501c2043c08284a90f3212bc0a7815105fa033c17c8ac105ee2b4c0aa8923059e03642d6856f028a16040938a95083604ac55885c915ee00ec28a812d10821c5c3f4881500ee0eec1f5805707022bf43008404825b05540a7892308360d2c19c86190b261754555817b03b904ae20d803903521e4438b807a824f053c0aa892302a2170c2e28af700aa00ec66a410f82aa053c06d810301aa248c06c81510dea1bc454a8b130b86171457b80550076329a070c155029e036c08180d5124603642b78151067207cc0f681fb15622b0454a85c501c217dc09640e182aa053c06d810301aa248c0fd8a9501b205440f98ab10b8a203435180e11b3504160a780db020603541678995028a05441a08577020a15642ae84a5095612bc5848b050f32194435680cf081216e433d920d0c561b02082c14f01b6040c06a899501b216b40a8810505020a341428ad30f322b1c32980cf021220345d4920d0e3a21ac43c810f0a722c2432c8a96821f1b5431e8a9682130d042bb862d020f1a9c360410582aa053c06d810301aa248c1678995028a1c1420487b506621e3c3f2883d10ee448c3ab8805020e16dc084810f0aea0414062410f81b6040c06a814f02aa248c16780d90b5a16041a58557021e181c54a8617024e203435a80e10bea17dc5f08afc824f05540a780db0206035449182cf132a03642d681510b8a170c5588af7007206ac39a91bb0779043e02b814f01b6040c06a856f0b0217541f8840715f904260a28103059e1ed4083840910ee1c1441e871b02aa053c06d80d5124603642d6856f02a20ce408480770aae00e401d8ab11b1e17242e3880d152a1ad430c867b01c21754372410782aa053c06d810301aa248c16780d90b5a054420a841b1b1e2a542e38ab100724402081c0db01b205540a7814502a20d2c0a98ae3138a2514081812b04861e6437984af020e47bc58880cf06121ccc613810f23d6306a087c14501b6053c5718155128a054c4e282430f321bcc257812b0206054406c810723de2c4406783090e66309c2a0810f0b5a103c02d810903e62e342e2880d0a2e205443a86b682131c142ba871b021201da083c153138a090c3cc84af0de604ac0818155128a053c57180db028a041c61381fb0836049c3994107829e2b8c06d81510b020d2c0838309060a033c5d1829d8bee185a083c2430f321bcc095810f020605544a280d90b5a05140a885810696185c0838409053a21dc5c6803919c601542e1880d0587145c35b410782a627141218799095e1bcc087810302aa25140a78ae301b603642d6814502a207cc0f68b8d1746041c2e385f7101a306406785170d6e10542a08cb2848715f41a3867901b63094095810f020605544a28153138a053c57180d90b5a05140a891ef1622033c3778a65184e07ec39984090aba12ac43b8c230d6e18ac615412b821e040c0aa894502a627140a78ae301b603642d6814502a20cb4140828d050a1d8c3cc8bdd0ca6033c2a0812b0c5a18bc4068c230a2e12ac04886b706ee21d401c803b102a2e346c7841b0b8e309a095c153138a0a343cc82810ec615f45c2410f82a627142be861b021e0a041468763170a1e62087c0d9068215dc30d810f18561b040aa894505aa2e3401c81f30206054c4e2814f15c6036c2d6857d0ade0d1c0a2833905860414048808f18462f742378249048621540ae82230f32110c35381ab0de612bc33091690dce1ed42ea85fd0bde04ac18285e917a10b0e0aa894505aa2e340f9810302a6271406d81450bfe158c2ae84af0e6a1e641618c25066117fe0aa894505aa2e3401c81f302a627142ff855f1aa517fe0aa894502a6271416a8b8d0072040c5ed410f8bfe1e6430e8c230c3e2f740a989c5051a043c0aa894505aa2e3401c81f30c36040c06d80d90b5a15f41a383410aee092423a815d06ba06ac60988050f2117fe30d84d38afa0d1c33c410f8c3615f41a38c19021e05544a2841505aa2e3401c81f30c3615f41a383410aee187c30e8bdd1846092423a815d06a6459216ac61b02aa25142be83470682041c406829d03ee2d1c33c87990c3e46745ee429d820e203428b8155128a053c57180d90b5a15bc2c0829d184e171c60c841500760b5438d87e500ee0eec02b805900b60e045d18c1b0bf2101216ac155128a0364083880d053a309c2e38c190076054c4e2834706821d948698bdd049206cc66a429d8de205544a28153138a053c57180db0afa0d1c0a2829d021f19e43cc4107820605544a28153138a03641a085770b8a17243608c27183207ec20d803b0a2a041c3b2810f0122308c16a808f17b90b562bb857d08de05544a28153138a0d1c1a082430d4e215426484d30bfe1e64905809d0e61041e0aa8945083607ec06c85ad0ade160438d87e5107a1bec1dd860700ae0fb41c085d5080a306a081c0db01b20c9c19482d9020e0b5408182dd171a2f7461585c5184e05544a2841b02a627142be8d53095612bc61191ff0f312f9e35b841519652c560a88155121e297c06d80d903e607ec51585c515292c462b78339161f1b942c486c695d7170c8dc47bd882a00ec38987bd07752b260a780db01b247bc564885b01ae142c4b9861b0c5618b456f8ac5095602441428b0e90b7036c564897301b2))))) (q (q (q (ReplayFast.packedGroup 6 0x37e03a80db0206035c0a88155120a023c4b9828d0de603640a78415081e295c52c85c71442037c0f980cf0612043c083407781b2036c03a80d7024e05540a889050a6a023c4b9828d095e1bcc2b7814f028a0ce40708415081e295c52c85c3218e04a433d867f00ed04a606b815102aa24140a289730a6a049c070841514ae170c86385c7145e07dc2d681070d6a048c43887530185049e0a885090a0e431c2e18a5681c307dc03cc0e10aca1cdc03c410782aa054448285ad028a157c20a8a570b8e170c51790c7081221dc35a4103829e055448c80db01b205442c0834b0206486c0f981ed15622ae42e38adb082a0a74083410380ea053c0a889f90a16055448c808f01b625cc14686f301b216b40a28103019e043c08384150836103c56d8ae515ba171c2e191471562431c55c82d90d6a0c1c618410781b601d40a78151019e043c29989f90a16023c4b984af0de603642d68145068215dc40a88750e3a041c863410f868215dc33d86c12371042620c8108820701d40a7815113f2142c04780db12e60a3425786f30206053c0a889f902aa24640a285810696043c5728617242e0422087c145021b106c084c6d30ac9040e0a780db00ea25cc04780d90b5a15bc19c855b0a6214bc56e8ae101be2b94145814f02a227e40aa8919051a12bc2ea86190da6210a06fc581069617d430b408f80ea036c2be8347029e037c06b80dd15ce19e403a80db01be035c0a780dd15ce142c06c85ad02a216041a5861b23de2c4456480cf218e14cc8dc82dd0d6e21ac43c808f0646486c36b85d50c2d023e30d80df01b601d406e80d7029e2b9c56490c705ba142c06c85ad0d6e21ac43c815123de2c4406791b90a6615f41a3808f06422ba2047c61b01be036c03a80dd01ae053c5738ac9218e0b7428580d90b5a1adc43b815123de2c4406786ef011e0514204810306061d8a081c6ef029e15f41a3814506960ce42048307157219dc0bd858903b9023e03a80db01be035c0a780dd15ce054c4c5850b01b216b40a88aa50206186c8f78b111592033c86391b905ba1adc43887530fce2b7c3178ac5011e345a081c0db00ea037c06e814f01ae134c57340df80ea036c06f885b09a5037e0a7815114c6038c504407581b615f41a3815502a201d452f890f01be07ec54a81030f32041652e8676820701d406f815102aa243c0fb8a1b03da28f4195814f140a054c4bf8347067212bc08180c3013a027c0508a4f151a05ec330827a820701d406f8b15101a05440aa890f03e628ac06c80db14be07ec54a85c714f2144c19485ad0ea2469408286b481c304840948c5d0185037e0a7815100ea28140a9897f02aa243c52f80db0206038402b812100b2016c51e8a7f024e043419382cb148a04243cc84af018603640a880750206038402b814f140a05544878059147a016c53f812714be04341658a4502121e6406d82cd1456171454a80cf01be04a417d874f10f2043c2c98a98821b053c0a880db00ea040c0708057140a05544878059147a016c53f8127019e1bbc06f81290242297c17d815312fe15f41a3814502561e64086856d1aca21e43a986d5018618f425586750c562a1a095c4af051a3682093c34b067218040f0410f82a20d2c19c86d50dae19042ea8a4f02f6078a06fc15100ea053c50280db14be037c8b5810e81c3054403a8a5f01b6053c50280df22d60384087c67b1622033c345871081c3040c070815100ea297c0a78a0505f6055448780d90afa0d1c0a280790e2e043c09387990cea043449b91ef148a32c41658330824f05440aa8075121e03840a78a0502a625fc2be856f068e0ce4398809d013e02845278a8d04f209ec2648496821f05440aa8075121e038403c872d10f21c5c52f814f140a0bec0a9897f01b618f408787990e62027c0508125149e2a3436a865f019d043e081815100ea297c0a78a0505f60514086810f06620b2c522864f0211043e0a880db029e1bbc32780ce821b054c0a8807512fe0a041428a4f148a194c084410381c2054403a8a5f01b6053c50282fb02aa243c0818557020a0434067810f00f21cb409388791a31049e082815100ea297c40682d10de2053c50282fb02a625fc06c85ad0afa0d1c0a2872f0e2e469419886b1051a186c33a8798821f053c0a88075140a0554487856f0b02015c02d8a7f080e01d40a8814f140a0554487805b14fe016451e80db021a033c08280e114be03642d685d50bf218544408a94821b05440a78075140a0554487856f0672043c53f810d00b228f43008a6f0d661b92086c07502a22034081814f0aae297c16886f101c2281417d815312fe055448781450219043e0a88075101a040c0a7855714be0b4437880e1140a0bec0a9897f02aa243c0a2805b021b2c9c52786530f320a349074103901a040c082c67b0ade0ce40a7815101b6203403a8a5f0d022c3c067410382a201d452f82d10de203840a78a0505f6054c4bf80db01b216b42be8347028a1ad4435887510ee21e42048281051a0a145278799148a194c06785410daa205431e84ab090e19d2070c15100ea297c0aa890f01b60d2c20d840f152a47ac53f4077819e17d4372407581b603642d6916b02aa053c081899501aa248c070810f020a0c8415482f909521e642578077101a2ea438e887110e621dc3a9871b018a) (ReplayFast.packedGroup 6 0x3b32316c4b108e918ae0c281608c3f0b1411142fb828e0bea30ec7b70eed0fae1b98cbc879b09b48c44377879a0ddc1f54619a23e10d2300cccd06b517fe5cc8b4c8bfb1f5c1b645f98dee1a821e1c30b058d0cae1e1832a8bef170c08945f585c604622f4c69b05ca1b022e3cecd0b523b4a2e2c5670ad211d22e1c5730af211d22dec549027916e675e83e71d7d16de14980cc8acb1594755822b1dc516d66a287788b6714742e945b1880215142a58442836b06d40d782c68aeb1ee43134565845a08c47504563a21243ac3ca816106b2165c313455f90de18a22aec26b043d156e134821e8ab300c438845578542088229ac47f14f50e2e2c38c5f0f9244ac1ad838b000514ce3bd81608a63146429083a88a2b142c3fb88108a2712ec338450b8062000a1f9c3f307860e9a284c48b087d1416263914289bb1c243fa84d386de13361f18b1b075513261b98359235a2f2a257c373095331cc1ac449786e6040a243c4f516f211ce89083aa88e311cc2b8847088df1c243e491e2882b062c1168160880b1e241ac43f1845a0d9e1e6836707d70d6c3e587c70efa1ee42d9816286cf16d42d8816306ce18a21e6c157221a317c6c187b90efa18a42de8162877b16ac76c438387120e3438543778b6a16c40b18bf506cf1ee43bc435d89aa16ac895433183160dcc6d8432b879a0b22194c3a707560eb42639136864f131c191c3ad07510c8622584350fde1fb486c90eb06b6435c1b742fb8dde367216bc15b1a990b560ad88268553169c5b240df8956037a14ec14d0bd10a360ad9184851700bc431428582ae441a0c6c14d0319090e0a38da683f7056c8fd41ed82ae1c3a0f1c02f14cd06ae16e8376833b0f1c67b410b8de2042a0cdc41b0c3105ee0ce83450335059e0189116825b145c38e4077862201da095c3152401014e1768052825312ec8ff4127885e43c2087c29f21cd043618888d2809b1494026410986e6041e888859e8207112c072cbcb08fe253a071c5230d850386227912a81bb12141b640db84da087a06cc51d0d81033e10591ea811f05cc03cc0c304b21e9c3a740778d3a151c3724075829e054406d80e1019e01d403b80e301ba023c03c853113fe14bc16b8a02811f19ec588407981b601d403b80dd01c6053c0a8807901c2033c17b89f705f2217c4f94079829e054406d808f00ea01dc06e815301c625ac25786f301b215f42c08103020e2ac416680790a12141c28280e5141501e643b85ad029e05140a885650d6a01e4505410782a205540a788ff028a041c2b28415083627f42e38a06820f053c0a881088207023c06d807500ee03740a7815302a2038c4b5828d02aa23fc37980d9028a041c5588103021314242838a0b0b9227f2081c0db02a2053c03a807701c6051404786f301ba055447f815312d60a340838ab101c2033c25780d90b5a15bc1a3834b0672040c50580790b8a281c0fd85e90b2615d42ea89ef05961b9c4fa81670b1a0662083c2cd03e61022081c08f01b601d403b80dd029e054c0a880e312d60a34257815511fe1bcc06c85ad028a0b4435a840910ea07ec0f98815140e2ac420a85c713f9038604780db00ea01dc06e814f02a60544071896b051a12bc0aa88ff0de603642d681450d1a14cc17e80e11416142416886b510ea21dc40a8409082a106c0f989fd140e171c55840e180ee01d404780db01ba053c0a880e301b215f42c080e10a0e1414072c9fd1402170c50385911b3e27ea070c0d901b601d403b80dd01c601e417e85330d1a023c0a7815302a225ac25780e50de645ac0a2870710f21eec36b86d50c7a18fc50180e1086213742d4871081c315f42b7849280f305440aa814f11fe105420d89fd0b86281a03bc08f0de601d406d80d90b5a05540a7814502a225cc257828d00ee186c8f7807901ae142c48c8b11019e14cc07084190212040c40a832903e621d435b8ab10b8a431a070c075029e054406d80d900ee47bc03c80d71622033c29981551232142c30d808f12e612bc37985ad22d6051407084150f7a20541c1838910ba0d9c8cf40e180ea036c03c80d7029e2b642be858115b603841a983748207053c0aa8919028a2b9490d810c81c3053c0a880db01b201dc8f7807500f2035c58880cf02aa2464285861b011e25cc14684af068e0d041a5833901be2b7c1ae8da909b646e46d285c908d62ac401c8cd881bf0244062845b22ce1d4203cc14f02a2036c06c807723de2c44067807513f214d40aa89050c36023c4b9828d095e1bcc2d6814501be03845308079065207cc51085c70b8a295c5f390c680f305440a2897302aa24140a789f90a6a0384530830900f210540838aeb14ad03860fd841b00f1037e06d80d900ee47bc03a84cd1b3501de06d807501be040c06b81510a0e295c2828a5b00ee298404781510afa15dc2c8847506ba295206fc15502a201d406d810301ae241403b8a61083607ec29a808f12e60a3425786f3028a01e203bc15502a201d406d810301ae241429a808f12e60a3425786f301b215bc0a781450672049c03b8a1101be159440a873710ea04a451081f3021e295c2e180e1218e28bc33d867f0aea033c18286e50bee28ca094c12702a216b41a383410b8a431c3df919d1485043e0aa8151120a07cc01e807a81c3049c2d681510b8e170c51786b5218d)) (q (ReplayFast.packedGroup 6 0x13547ce44dba022136c26c900a913b098c134813e9137163424c4897912e226c320889c9b4f098c0c14da38a36140a6d0c23b02dd367612d8d9d043d367e111920904410636167818c97d72fac81a9037089e3c825f5cd9f17d63c926cfc455089a41026cec25d053202ca6c7c0f5062a088a4e2c069138a01b26b9c2cb1ae5221621786168f571eac4424d898a4a04626b9c2830ad9359613481828f371e6c4424d5f842a1e7c86c80dc9abb18e431984bf053619da1f5c15707d511ce23983a89aa7146425885430591353601583b1073910ae21585ca9a9319bc26180b9016a0c5413b4d4584563c7269cc2ab205934be82e81c9203d34ae0d28162962b05640138b149a5307248274d2787f60ca268cc0271cdd33de02788cc853b08ac6f440df8a22037a0fbc6f5053906360fb818c84871bbc1214adf87022b7a0d5c6f10355194e017865296f716945bd4ce3909247d266cc4c701f919d619183730d5a1e3c26b8f3286470dcc33a878f0f9a131c87583231705333617082be997b1dfc7994cb18d721a7a649c18b192532ae2d08ed0995300b47624b65889a3c8a41ac215106a1e8c0d187c916c90c9e3fb87cb064d329e35c85d0901b1c2440646b58d6a2c3a647c4c9208931e658783e3089a0a92639cf390b423cda1c7c6a9071d31c619b82be98bb092c0c14c2b8fee1f2c2258326871f068c2e8415b8902056c1c9839522b5056e0ad90df071e0a32315c2250c5530a61129114984f1eb415740978292052c04b461988fe18648654c25961e0f8c22684ae9847168c79b4c1b88fe10d260cc4c708d5304e2d08e9897cf163479e4be18ed604ba0bec25502f92f7624084d507ce450a5e8c3e702d12ef635c85ca8d231b343484adf95be16ac7ee4bad89ae35725d4c02b1cd52e9e2a686c4974b1ae48f786a1225a0cdc37b4ba38b523dd25ccc5a9209d216635c8858971b16a48394b85863a1b9a5b2d1630ba1216631c86350a62216254bc445152d1a5e2d38696968f1afc31d4b3384aa120c41b4ac78b4e2b1a558c6b9156247ba587c44d074e0eac1d684c7161d2c9e35c86389637094c88e4b15a1ba4472589c4d917592c462268f32961f44d48ef4b09876239f2582d02d0b4e409a573c5a71c61218e57388629247248c10a4afda0f2169c8394af7a01616ac80b4aeb806200b47764ae9a0ca16ac83c4ae782b61c3a572d06f0b4e41a2571cae30b5616a48624ae3a172169c85b47a182b61e82570c2ab21012b7e2d485a71fa52b7627383a88f7f08943df863695b7169c7bd4ad995b216ac2d38f8495b33e1c2d48f9490b312ec23645bf8b7e057a335c8590cd51cce399816095a7168485d45b58b6a210a564c02d02422b248a44a4f805a0484527914890c319944304ac98e9202aa563d10d10a212b2562c02b1cd12b060178ec49573168c84340218db204bc010888495631a7c555c3110dcd149e29383e0954b18e43198a998536441254bc2250c712a5635491c88f3b1e74546c7951535299e0ab818b14cd2a1e0c588428c3b0ee40d2861c94ff0a8410c47a184a21e821ecc22f05ad0f4e1e983d894f3115488a4a6f8b52317a531ca6320cd28ae2d28a2a94cf43746644a6589f611aa359c6b306b5298e2d4907a94c3055c3884a5f8b52161a52ec4fb075129663c3817694af055c7884a4f8ebe03ba40bc817169929162418a7a864f0d6c1938436948709542564a3d889e10da519c03107d247ec8f24a2f83162e921c8c4810b0e1c243fa86fb08720e44388459b8dea1bcc2cd4a2b8b4241a2510c44b14f5286e2b1879c942305240a5809494130294077467586e619d2502c3730f1d28062258d5e93f707ec1f487e3193127e622584551e6927de117821690b7048442d49f588aa158a4e2c553027d26560148fb493170f8c5d3477f8f32062c3bf9109108525ce118909e8fbb00a40ab82310fb9253e1dc913a928b00a40014937834a1baa491c7390f391a2e1b9868a8eb31d6443b49198456397a38ec3730e39243e1dc8b82920b08b41158f3a91a7112c8bd488180521c3a437d025034a39da431c7a3042d217e24282550e992176647884290b7121405547bd82ae1ef21b3c45504620d9a42ac4fb0755210e11581609083323c0b04827875a1d5a406c3ad219e0daa402c3730fae1f2c3f4c36b21ae2e0a3e2c4f50ec70eb43b147bf8cca167a2bdc4c70af618a23ded1fb18bd1eee0c581608f6f16842d190b08e0b1c1482d44dd89ba1e1a282c3e30a091e660c5825102ed1e463eb87f709a506e612981b88f1f12048a086748f1302f404c4377889608b41bb4777a23601c23b2c18b1a091c162d0905c8c3b161c86a881b0f921edc884870506ad16fe30e85be8ec70eac3abc3e316b91cde11582d68e67352404c47318556168c142453383da14ca397c83f1a091cb63be8d048e3b11341ac451589021452345c44b0d151c5e2b3857307fd1c2e2d090708e0f006c77d47059a7216fa37dc48106dd1b968758b828a0b120428246d78902452c8c646d38896113479d46b798ee1ad61f184a886330c6409f46b3977a1f12356c44d0d1b0dcc345c359235a19d233cc373221243ac3c6815f170616ec2ce467589020db2338c44d1d3d197e258846c87b30f64164465380623ae2328c3ad1b0518fe78c86268c5f16a459943bd877a) (ReplayFast.packedGroup 6 0x35941048207066e45ac2ed9197067e15742c5858d0306225c0b68221001e0de40c686350626206434d84430d9204ac0368423916e221c769418d831a38ba00cc777031e0cfc19b917f1b4205bc003858b0b1a225c00c8201041a359471588b70d92108c2c846c988861104258854b093516468b5854507fe121c1d080d922a622b471440198eee063c2c5800f001645fc0b780071b42176c2ae916b0032073c034806d0306083c2a99151113a13dc23940198b1a38bc19b863d112e00641018379031b38b4333886711bd006631e8337003245fc6b2818304961fac1bc8e2d031a1b240a191712331063619f84770886199c2c88d25111e22e4449888d1152230c37782f903191b2644483e3110e375a347c68f0d92138c29184408eef1ddc8bf821f044245ac2ed830b058e0b840b7877722fe05fe0bf821e8eef45ac2ed917f046e0b1c1318223061a05ac0c1455d8b2e1574094823b22fa10fa10ecd890bb608742c685978cee441425d843e843b08746c4459191ca23242c8859711c6082c45543138d1e222c23186c2843b055c8bf858d0b163ff47fc821d0442087c2ad824b03023d9424283131d8620841f183e71fe61ddc1d54821a2fe087c1258157118e199c7fd8637088a11942578ff0862712148bf815707de0dbc3a687d3024221447cc84ad10323ffa10ec89122fe08741318dbc843b055c448858d1ffa20847b28485044a162c7fc85db22fe45ac44b83131ff6199c47286cd1ffe227c0c08585043a0b1a44fc1831172092c2f288c6862745fc2c6858b112e0c4c0ab88911ffa20847b28485044a3fe42ed916b04720b1c2c2818304961fac44f88a11ffe1b3425688e510a6165c5a148a182ae3fe45ce86a709d61ae427a849b1fee3fcc2bc860507ce18441ff88ce913f055c21f88dd11b622d45b084450bca165c2548ff0912f1b9c37b854d08850c4e0ab88910b1a3ff44108f65090a08942c585db22fe45ac45488a50cce3fec11c8313058e16140c1889f0fd6225c5d088aa912f055c7fc8ffd0d9a17742f28fff114e22845ce86b911310c4e1898da69123055c4108f650b163fe42c68ffd0bb600648bf916b02fe088c16f8e0f032a0b1c8af8311061e3ffc44b86cd1122027c4604821844a055c2c58ff90b1a3ff42ed801922fe45ac134837b016602e4111854f170a11dc24582df058e16146b28351041622fc45b86051fee173c4b3841d059116160ab858b1ff216347fe81c303fa080c0e7858507de3b0a2edc01922fe45ac0ab8335068a0cf412d821f044608cc14d8235052e3fec2ed8d9d1aca02e4248858b1ffa3fe40f086670262019c16288d1090e0f9c7f945dba2fe08cc0ab82351ff60a6c1a288210b1a07440ab858d0b16126c7fe8ff90ad6152c2a686670c2e234447285db11bd20860ab917f046608d47fd82970536096c1a283350af215a42c6858b03a23ff437386170966199c43388be803345fc00c825b015f0a6410f40198fa2034400c80ae8fa312dc25e843e83a3055c7fe8f651ff6121433388da815f45fc0e8826917c602bc21f41d1a2fe45ac0ab821f0446089416f8dbd058e060c0e1801503a2080c0e7858d1b7e001c7618ff91ffa0fbc2c28477090a110c7b28da9017516160ab858510420dbc30287cd0fa23fdc3ca87d50b9a0cec3548fff0c4a1ae47fd4dbfa40630cc21f4dbd84460c346d34d8982ae3fd468dc0071c4d30d62ad917e94b3002c43647e1883e1f82508c4b10a460b22189c313061a0cd41998223047d04f618a80b90279260e0078470924702e409f47eb843630d23e7c6990d8d137e38987cf09bd1d1e10086028e4f10a41ee4413840e06da1ddc4d701d1029e0538d7d08260eec684467f97562962209c0a71afa00240028d091ade334c04b873f0e861f1c1ad83b1064e35d21ddc44d12fd02c61ce87270081029e05880a71ace342411580071a8d02c612580a71ace34240a5814912460252053c3bb044a34240a58149028e092c508873b0e8e104c33f843f088211dc05784e5014e1fac68d80b112d519fe68483bb044a2844209800519a61cf43918149029a19fc27b8d75005601041d8897f801235ba3f5c2e9180919fe2098d0907760894508873b0e8e086c0a581470496110c23b80a71a36001405880f90beb0ba446544139a120eec1128a110e7a1d740a58149028e34d43a280e9098e110c220812b015e25ac1748d88877705240a3822105420eec69a874501ce1d6c39c84130bea147c33f4745805216ee0028cd2882734241dd85bb0256104a2ddcd09029605240a3896b015e104e21f8445012d0eee11088191b3216ec1dd80f308250eee0a58149028a05340a38443088243ec05784b111ce25ac1dd91710a9e148c04282c88b77342411082b10b76346c0a58147049603c4221844108ee111405387450f271ce404b45bb800a16ec209886d1a4a19fe292844088c7118c22045bb826202c46d484428827052c0a4814d028e25ac00988fe8777052c0a4897f130619fc4c241f58316055c1b98b5d227e16ec1b584a90f9a4364286910902c20b4c8c8803703ea0e345a441f5882607d41dd87eb0f2606a22ddcb5d0b7644fa1e1c28f078536c635c91ef0d42151c28c84fe95a3213486890d908fe094c5688bca837311fc0dc46fda32e1bf26d4c0f30275136e26d8fa31f3e))) (q (q (ReplayFast.packedGroup 6 0x8441a0833900ea0afc53fc14f02a203da2dac22b0b69198623b85fc884729fc211866097430fa440790ef073119863308211068e053c19c81530da202cc248827688471984108814f06820ce40a980b3016a092c23b800f001a2e845d587a31772108a5f1c36108812ee600086849757085410c82a100ea13d45d5822b1a2e0aac6814bab868e0d041a583391aae0aac6984ba18b26334400186850fae1e8c10a8ba1175608ac4078d4e9757203c6874ba199d608ac6774a7f8cc20844510428d851a1a1426387a314fe01d2330cba1029e054c059866101692e862be856f029e054c5f74b9180061fda5adc185004917f600185fc958f053c0a98ac6949f36cc687867f1b4924c60aa814f149e2d6c5c8803f122e01844984b9182aa053c0a8890300c223fa5adc14f02a200f402d803b13e1293e499803b149d24ce0aa8151126600fc4844af195e22fb40508aca95e3028c04f8af0969312042428db6968712146ca49598ade16042008155029e0d2c19c81e114be2bec4ac805917712c8624288249627001c86c8cb5000e203c6634ac987d233c2563c26d016529ee428888894df0dcc6b84a5f87d20fbc6d74a57814220923f9c1c30fe5293e0a78151146e01644ff4a4586d628ce00187d6945f44f4450494f9a66253a4c1c56f068215dc19c89829443053c0a8834106722ad48ac4983858a140c03a494f86960d048df81b6928b0fa41b546278ade15dc281862684e709cc249467f88aa199200cc0190cfd239600c8baa8a6b006429a462f803218ba471c01914410e2e00c838a91bf00644a248dd80322b1a440c0191101236e00c90e886bb00641ae45598032156246cc0191489235e00c8a6e91ab006456448d18032253a467c01914bd232600c8a32918b0064517461d803218721c8c01907211b3e00c86ce9187006487248c18032331245fc01923f5142e00c850a8a2b006428a48bd80322c82070c01901c1090600c8240870700641c145c180321702388c0190e210a2e00c828a917300648f348b7803244aa45ac01923b922b600c90fc9157006453d42a980320aa2454c01921e9229e00c8c5a8093006402448a380322fca381c0190e051bfe00c86fe91430064879489f80324522447c01918bd222600c910c9037006440d4857803243522c3c0190b0d212600c8b488007006400148258032437a3bbc3ef06dd17261a3834b033247621bfc019149d06f61a9856f029e05441a085810aee0d2c19c8051037a06dc1ee85c906fe0e8403a80f7058a0afc0b6821f0d3e17ec41245e7888a19921bfc155029e01ac3bb858106a615f4334837f06e633d40aa814f0bcd205e00c8b5a8eef01441a58341000e06da395c3ad0a251c3e03483fb03b9144e00c85128c4f01d42be856f029e0d042c083390c4d1a1600c870e8ccb006489c462782260b122f3cabb0bce24e4030891a8bcf05540a7872a8b2715bc0aa814f0b0201a403581d707fd161626382a100e9144e1b98b5a88470afc03a4237803235420acc0190f961f1c3e487a50f72161c10b86850c5100660ac80190eed074636685e682af2a6c42487f5240d00668bf842303a22eec00c8431046e055c04e889a82af055c8bf81d11eca156c11a82390b1a3ff42118223054208dc23b801922d6162c7fc8513058e457c15b8fff16263e62289c15722fe3d942ad8225046e11dc2c24237a2fe0744211801922d6055c11b8f650ab61a241118225047208d4187858d058e3ff423f858486f708d410f42378032223c0ab881683a3164c0ab823706f63d9400c888f1ff6113c2c6848103a2144c46a459386f60064218889a86f700644478157046e3fec227842306f602e423b84350fda1e5461a82251112189a1bdd17f06f60a642ad437ba2fe08dc211855b22fe092416f8222846f108c447801922fe19944498857113e08dc226844f001e417a11bc00711b245fc11b8423112645ac450837b058e063c45181830406164c46b48a5986602ca1bdd17f0846088c1bd830f01a212dc34448a18846236445e80190862163471786430932235244fd17f0846087a449c233043d215e2c686728ccb006421889828cbf15cc1be4423803245fc125826904d6224c7bc84231eee11fc3324423a2fe09ac13488931ef2215c2118019086208ec43386350a46003c236865f1eda12e41b9847f1189224e42b842322fe0064449800710ce1114007868d1c45224e00c848110ae001c8bf826b049638b43328e2e90af45fc0ab801904d23d94447881790ae205a448c0091c1d205e00c81571c1e00243468ff08ccb223c00c844f102d108e8bf826b04d2092c447801902ae19942118ffd1eca120c32588530fea10d442bc44d1c1e00247f84423a2fe09ac131825b22d6224411d8423031e19dc16384bb0c721bf61728220884745ac8bf8263112208ec005826b04b6003c6d08cb7232e1bf41708857058e19dc2c582090ae215e42b484bb0dce0f8431c86c3057a1a6c44e83a900d210042114891a2fe09ac12d8672911f295c446c0071bd122260ab858d0cce3ff22c2c15702b23f948bf85851aca06547074887801e407a433c23b0c6d00660ac80190eef055c3bb8fe490430dcc8d74777800e38622edcb910441164615b8d8e843b1f4406640199b1208740038018831b151c22140198eee063c8bf801903fa) (ReplayFast.packedGroup 6 0x1d8e5f984851b66203c67e41a7817e06fc1a7846519aa3644076811317e61c0c86c88a10eba1a143c3834f088a05540a9872b090a037400d867f06e229bc0d38c1f101e2d6c65a472b817e34543ee800f1aa919fe5f980bf02aa053c00d83e300de070c5948009197506fe0df8113822634da1a7c0ed0afa00642b7849b0cfe10f48e781bf81da1c0c86c81bf1b2a2fcc0aa814f00360d1e1f1806a837f03b45f98b49037e33b467d851519f106fe8e7870321b203b42be80190ade126c1a38155029e0ce44ac858b104a203c13d834f037e36d233fc0ed0afa00642b7849b0aee45d22c2d18b0d3d0f6e5158a62837b003c124410597de1bea076c589067216341a580ed03ba29da076c0bf001a334467a8cd51a6e03b407340bf817e00040de40bf820a35c43b180be837b02fc3958d70822700a466a41058b0a04140008113197200c466341059ae2041405f83ad0cfd04160a78151037a0f6c8c181051b210f6e6bb81bd0226000426380bf075a0f6c313c39d0b56366a1edc1bd0226000451741058aee06f40a7815101ea15f41a0833914420b042368104837b15dc2c080bf07ba189c46884451b2204162c08577017e0f6c6b881bd0afa0d1c35c8633020a1732468cd71239e02fc1d686648b0b16042bb80bf000a0f72089c0bf0afa15bc0a785810aee044c1ee447b8b42161a229c477104911462d18586876f0e6c146803b076b00fc476428d82aa05440a9839b12da00f447340e797e6227c3af80e6817f02fc6b840ed8202342a05fc0ed017e297469b91c1005202fc1d383e300061f5c8d541458902209205fc9f1017e472c076867b17e615f40a28577051a0ec41dc83b5076e32bc69d8d0f1b5a253c0918ca7000611d46d987f718b211546d5843523be14ec23d84de851b02fc0768bf3129e0e6c09180a1013e34dc0a78151156a460c6bf828d1ad1048e0918916873705440a9897702aa054c4d3803911e9069e0148bf31a1e33e408080e78242039c2c28d1c824b068c653412382aa053c0a8812313fa00e448e412382aa053c0a8803f007a23fa05fc9f101da253c5048ca7129e2fcc01486ff0e42237c3f1814f028a05440a98cad1aee342c6c383b1020223442d28a2313fa01044bb845108a60e6c0f981a7024a048c20780be9413253c4f8802914120ec46c8867f8cfe342a504c57d0aee11d4014815502a2343c6d98a4f02021154513890a81db03b44f8c15502a22ee466a45e789aa22a2076c03301da27c46bb8d71076247342f384c701da35dc6b883b11b3616ac01991cd1151179e2f3844093e335dc8e68d9b1afe13545d040ed97e6053c0a880ed186635fc07b84c70002340a30fc5a70e2103b650489f123b60f8c678800101da2fcc1a08339058a088c412826b168503b658a8d37005222843ae8cf1098e03b468388810f0e27c430f8b7d14ef05540a780688c3f28241a083390496187a4f8cd37162a2fcc1a08339058a33d403a84c706fd245e0aa814f02a22acc4f8803b122d25460aa815112a22e3c01c8a769a1b05440a9896d0076269a678c341067201d453f82c4974335c46cd8cf119a92c568df82a11412053c0a880f5162a356c69b82a11a2e088c135807504420894000834706820d2c19c8d0d1742335268ec121240a22825d0c0190afa15bc24d843f088a2e8258ad1bf054201d40a7815101ea15bc2bb85030446092c1508075000222843ae817102aa053c1a583391a3a07740348cd519ea2c546c64d1d854201d400084c717e60d1c1a0834b06720e9c1fd8d371a1a335467a8101024203a268bc0750ade053c0a8857701ea1402681c48117d928261a083390582053c0a880f5141133c66bb83b10b5622a2504c34106720b046b480750002131c5f98155029e366c69b82ab06fe33d4035868507c622843d1875d043228244124cc5886e0dac660c44516a532de1b991908213062c0844c5f888a337a62dc77d111d30d602087231141289e01e8a26986713dc53f4bf380323472597c02b0d09204e01585a510252b1e2d28ae292a744246824931889a44ca387c02d23ed17268a690c88847254c0ba42bf87da01562d48bac8033015400c807506820ce453f82bf1ada17246604055803201d40a7815106820ce42118d6d00a9108e003800f0afa053c0a8801901ee0d0403a8339057e253c2b783470aee0d2c0a980b5158e124c2208475033e36820edcb2f16ce0184557405581ee0afa00cc155029e0d2c19c84231ada01543878cf519822fcc498842303b6015427a84f706720d041628223049600040028cd502aa054c00c915d0bf92fce2118d6d1ab524c60a7815312612e8688a87390dfd076e0a9814f0846076c23b80b704da35fc23f8d9492a71a143c34935898e2fb23f9c90d126a00fc4a94055884615bc0a781510aee015427f918309f916c6894888883b700042638bed1afd01566bb894f084635b400084c7029e16041a5833902a61fcc2d881db19ea01545d0893188ee02d202ac15502a20eb4498805519a91fce19c83470682108c6b6834b22ae053c0a980b5016611dc1258155029e01a43f9806a97df43644244423884635a25f6cb9108712eae898875d11412b2623b83710bf929be5648d608e1f1c3c03546d1830201a2211cbab0da211dc211800114de17f24a1c68512852ee64a780549757)) (q (ReplayFast.packedGroup 6 0x2c624580c70171010658a8d6f029205340a38b5b08ee02c469a889f0dfe20943af872107c603a402084c7075a0ec459c40b18f260e246be8b151ade31646cc8441071235f40a4814d098e13dc0588d7496b70e246be8793087d02c61d885ab01611e4e22287931a112d2659a8d74968712cc21f4b39874635d23c9c7930dfd2ca68c0834d05c621b258ac009197d0eee0a48147077525fe6728176880316ac2004389997e0e244bf48c78b560fa420043899a121134463873f0f8e0d6c1d688c70e721fb43a1844d111e10dc1c484c7075235d2463c44d012d188623f88c706de337c3108c36962716947144aed8a86140a55fc3730f092ad612a8d5e95670dcc5e54aa98852173a4c5cc6113162e6a551c27b031e069a0cfc33704c6067a53fc3730bf915de01385769127096c4494a77805e1a12537c02f0b5245e2531c029175504460988a63034e0ce40884a6383a601fc0344a5f8b4e161a060c281014603021dac2df0769295e2a2841d03ad293e1b9916e94572e4421a479d89ae10dc0188b908b6f08bc3ce8bf0897b210c79b421d839e060a057c21d097a16dc0574a27889e10dc3f687f52212338a011c01b0046301a512c4f707920efc1e2845d03ae288c2a98b34944703f407b82e31199288627b83c294230fb42d483b11931282610d8b9c93fb0f1c8c749f988ee305c1ac49f18b4a0ebc36749a787ce332c467499d90aa209c52e47e98e121f243f449878f2a206a4c1c4f5088125de014889e9243006c24287d310a2290a468c3b3048104fe18e813e8a7314e449043258e6a00e4192479b8416291a12cc27f02e6096238fc14b0a22024438f46d989662342010c54100c2179401041cd8db21e6c0e64301860214fc097497388c211024b6c5cb23e6173a4acc03100523a0a386c25310b908f62c486390c6608f433b449d8e1a0d8a197c4b303ad0cb6634832d065e031624e80c492a300ac33242c385ba0b0a4a7c53d0816205249ac1490a2e32cc0964747841a1d1a499c09f0502030a496c147081e016c0a8c53f0ecd049e2bc8571008e05441f081270b9904fe2aa813e9243191436a491d923a24844cf80a51339248604f80a116712476554898701462a8a422c6f510891f3e18887ce922f0c0c36a48f5883a2bb2476c2df061a069a468c41f06f9213e5f78bca8ff712fc20f81d68fe737dc0c58df88f83062c1b98e1c8f63062c6f347a186e638423cfc2ab1c611e165f7836a8ec7212486c88db070e0daa395c4c701f505060b191a306b104f609e81408cff213c801901308aa3c5a334c2311cb9189e823906305563ed22c9c9f920b2160e2278f308b031b4c82f457d8afa08ac4b9457d9e8a08b47ac40cb8532032a2bbc1011a3900f605a80bb097a00f22b7c131016914ae2a4854f088502ae12890c90f0a02aa243c79f0fde24b218fc605063e21220cbc195032e069a239c4731c6a08c46f54473845a08ac6f844698962124a200c4d5115905d68a7817487a7348c21f4001800228421e1c00108e50ede0008d52876b00041e1439b80020f4a1a8c001090d0cae000832a836b00040da434f800211a21a5c001232d0d1e0009120802b000400a434180021fea19cc0010a550b2600087c0858f00043d842938002160a146c00106a1075e00082c8834f00041634155805e000a0a9c26d0445054602591fc829f04d4628412386b6044e875881a81cf135c45440bf82622e6c03ac0b5007b0a4c06840198b5222b2000c0bf001a000434287a300ea053c0a8803d054200648c1800117e635a460387a11b2a16346ad403d80ea053c0a880f48033006401e800100061f8c1d680e7098e189c6bb403d80ea30cc6bf8bf30902000449a80e680770fa464c4019822633d466a811300ea00642be856f06820d2c01d8c33092a00f469981b6807b00045f9812302a6016c52b803c807700642be856f0b02253c20081230076297c02d81530b12126a0a9cbf30246054c050815502a21fca0a9c15502a60e6c1da828c8227044c0aa814f034e0f8c03781c319aa253c0aa815302460edc5f980010d0a1e1c2c9809f2192356a0d3c94f02aa054c66a8123034e0eda01ec39b007a34320d3cbf30002295a01dc15112a224cc01e803b1449044e5f9807523b60f8c6198113090235fa089c0011049039e53f8074800301d40a78151000203da03ac0e700ea260a076cd97149901d60768d9517e634dc05f800d01ce0d0419c848523aa1a1441283e3058a01d426390f70226069c0738d9a834f039c2bb83410d861a140d384511a21069e2b7833901da039c363857d0032126c0a8810117562a4c3408a90822733a42288cdc81cf34dc076857d003215bc24d81a701ce15fc5f980bf02aa0034089814f16920d1c41240e7817e003408980ed01ce03b42be80190ade126c5f981d7024202fc0aa800d0226053c2428825124219a455f41d797e602fc0d3800d022603b42be80190ade126c67f8485000615fc3c88cfa834f02fc00681a6837f169438841a781da2fcc0aa814f0226069c69f8d3b090a2094342870307c60fa41f3878721b233b469e867f03ae01ba073cce719fe345408080e6834f02fc0df81130e0603b41a78465088a069c39585930ec51cae673872b1b851d8e86c8bf3090a1d8c4688ceb199e1f745898cee91a32fcc242880f1aed) (q (ReplayFast.packedGroup 6 0x37845878f5f14c6398a0bec30701da07cc59882d902d7281479841198d7218cc33684b5097e130c24f8ca7021a32c428d84c7164e1a8416f82a100f61734213829b044a16b430d867b17c62df411e83dd02fa13ec1d0809d174a446c2ea860b0be60ed40d3830705ea03b408c823f02d6049c2a0423d801e08fa0bec66d096a329c28d82a10d72173421383dd09f62e942c58d491ed6085c8708f5d113e00a4730412796620b6208cc4310cea05f43c783731e81043665386b90b9a109c3198b270232146c2a381d70cda043208ccca70d721734213829b23de0b7c18881a70c1604643278ab0823315a4370407b8d7218cc03d86a50d42193c086407b964e0b7c35c86330b9a01ec23b8ca7084e0a6c2d6867b0232146c34e9173024e10fc10d82bd0572069c1058203041a14e460b80b70a7608f47b88477123a17c405280a30cee26242c682da847b11dc60b843f0d7218cc2d6867b047a25c42f881d70a5a3cd430a899b137223c44db89bf0dde103c25089348c2b02445da45f1893e12fc183453b8a3615148b045398986043c05d854903ad08f621f8c17016e3dc2093cca7164e1ae431985cd0232131c16f82a100f611dc14d823f019a130c336800f047a182c2f881a7076a0ce418780b7024d116622c874f126626144b786450041116629d88790ed614e4097806114810c1e18380a50146263c4c6896b05f62662183c971060e14ec050899b136a26dc4df86ef0813102c49a4307959a2b2c56a82fb8a6e102c3788934824f15a423b800b000e049c18c843f05f6121477d8e6514c63d8217dceef1f1e0dfc7eb423d8a36109c00583dd09f62e92066cca70a362c9c16f86b90b9a109c0eb823d09e62e9203dcca70d7217342138633164e0a6c2d681190a3601ec52b834103ae151c2a485430d4245cc33b863d0b1a291c3cd865703ce080c106867b017603340f98f3505f602445498a3b14fa293450183071b2e008217dc9b11376267c16dc173204501ee65386b90b9a109c593807b067e0b7c30b85ef0d4101ee59386b90c66173408c86b90c6619b425a84bf0986127c653851b0b9a109c593829b0b5a186c33d810d0d4245cc03d81a723d60ed44768617061e175416d8c8119062e4c5e18c4313b62a146318c0116060b740f4851705f50b6e598861505b22a445498a6d12fa28a451d8a7d149a280c16d81e905f7102c14082fa85b3052404889cb13ce27944e986ef0d5e253c43a407b83ce082c101820d03e62cc403d8b9513ca2dd44b18a91051200e416c809117b501ee37886af10e221cc43b87db0e36116403d897d1452286451d814b05b60a242048307152501ee04889cb135223ec01c841900f507ce6408b1f19062e4c5b58bc313b62a1437882db05120c1c618812c82330a6c65891ef06220b7c0d3860b0c9e19dc2b48ab0803f31345ca89e506fa046400f8a9103e6258a3c5c27f0f152cc6288850f1521185630a84588a832f0c5988c811606320c5b589db172607ac16d854105121e2a30ac7f90ffe21e443a86af1616185464b4ba598e2185a086c6b90b9a04342f78ba498d30fbc2d38c3797de0dba094c5a1230d01de1368491043e110c21f812900ed30ce11a8239034d2fe627c8c5910320af45fc4c178a92248a608c4f50745157e116855f0e010e3e1088919045e08b472c4325864a0e3c6dd86ea901b0dcc367880d0b0d039e01880e680fb01f44e24c098f961df43e190d1180f05dc5f9cce502c1228e01583b111452f8e005823e8f070fbc66481c90f061f542f549c18d7217323e2c7c516f10c66035831900d9266e4e080a513352f265e48eff1f0211347c64bc997923bec22a8f7c9793113c2258ef8977310643894bb58142028c5674bab93c2276c32289b89497292c5428645151519d67a68f531e0219d47854b31828e052c4c84b1f829a05244854961856a1a82370c6dd0dc219dc1a28616927b0c1401047b18f6237923f2c3731b8d1e2e3778bc8853f130c14f86768ee32c7c18182ff1661143628684a70f161f943b8491f9736248a47cc961123e23e449e8307013e00825d0cc0902dd164e2d483ed115916062c9858120e92e467a18f4708963d02060c09101812e3e78b8f51045a3d0a48cce7512323a4a0e6c17303990bf637782fd1b2635ca445c69b11150c2618486d496fb0ba467b44958ad615e424a4b5b970646b4556484b805622a2396c2311536062c396884a9693371459cc02b0e212c561df81d692630dcc498498783162102331c4bb025231bc10f40778446198c2c4807690cf1afc319479388ca11021a7c19d069e0fd487b475d977631bc433474595ce38aa39ec46103ad1cee4c38a9a864b113c1188f1283e707cc192472184d646222ddc41f085a01aa057c47b07de2ed2053c37313f22ab204bc3f5074d02562328be306c5010665f809507c601041c48d7d0e8a34d45a4802b0b75025605383891afa052c0a481471a12025c6b3821f0446089415080950e761cf486c875d06de11dc21f8443098e14648b980eb1a6a03cc05d80af12d5025e02083891afa052c0a4809719e600140038cd31a8e00a4015822b1a6a35d404a84f706a21cfc3438d991b16169c444409780820e246be8027005e00b46698d751a6a0d4427b8d9908d636142d185870e121d041b78c11012d010665f80410b75) (ReplayFast.packedGroup 6 0x2cf2025c4491cae040476040218d72172c593801f05ce18cc14d863d0cda028c02d81a70dbe1a8465882a105760ed4476830f0572131c28d8a570236162401084ff05920e6c0eb9103047a10a432a810f00b205f477b80ed06fe2bc41b98f0880432c9c35c86330536007c2c685cb0cda028c02d919b05ce069c36f86a10576046c658851b14ae0c3c47683b505ea18f42d6861b0cf614b42a1804b011e037c0cc807b0182128401081490a2202940978b1d17b2329403086f5081a0542097c6ef0daa220c3b7881507ca10340978b16814b2ff463d8bbf0daa1eac12c407b8942109443588790ed61e9c36a81cd00f6051c052812f035609641f28bc080f71bc45068b1900f62c020e6c6f117fe294c03d8c0c83330b9c14d81a705ea186c087809d0332109443588790ed61b546368b0d179e01840974199979a2c2c64b893d18d5037e173829b034e0bd406080df04fe066436a8a8b178e323464482dd04b21ea40a48844833321f443f91a50f52096451c812d1789037e6018acf173e24f45fb40c1813a043a047c0c116d62cdc55380a5011d030606086d510fa220c8d2876f084a2dd459f8aaf03b62d9c052830081832ddc5c38b691702287c25086f100f7103449a404b964e1ae4319801f05ce0a6c2e5866d0146016c0d386df19621a8415d85430a5a16348cd811b0a36295c18788ed076a0bd431e85ad0c3619ec025807b011e030436a8b77134a2e1c5b48b81094a052c18340c190fa21fc8d28753084a2dd401089a301822cfa047cb6f154e2c9449e8b5e80f718f433d807b0512037c0cc80c30e9e21e436a8ad7011e2b0a0ccc4a509562c0a06fc28901be0664184887f0ea6030c25284ab18c506661448c6d17822ffc252808e81bf0a2406f819900c204bc3b687530f52030c12c84a5095630020ccca4117b22f1c5eb86f10956103438f40df861224f443f8753018612942558bc280f701ec4b5896f12f224f44c2407b839a01ec4d789e1127a264203dc1490a2201ec0cc80df0942279c49e89b0839b05244eb89d9135a26dc4ea82dd0bba07ac3c54199881a27ac49e89b281bf06ac12189ec80f707bc4c9404b964e1ae4319801f05ce0a6c2e5866d0146016c0d386df19621a8415d85430a5a15ac47685890236146c52b830f076a0bd42c6863d0b5a186c33d8039029201ec02580891ab20f7402b891d06a6037c0cc81cd07ae07be4cc8997131e103421541cd93ce278c4dd89b113a607bc2ef81cc87af029425089b7137e26f4183c40d035506664dc89db014a264206fc28901be2ed404fcb03013e300203dc01f164e0b9c35c86330536069c350830f076a32c428d8a5711da0c1c076816d036e06641eb891d00f6009457883d58f821e82183cb270d7218cc14d86a111da007c17381a7061e0aec08d83b502fb01bc05b81f300b23a7a051c3c10796075c27786dd1961016e00f81fd0b12081c10281ad035e0cdc35c86330cda163431e85cb164e186c183835307aa0f440eb86dd0d4232c42798a570146152408d8ccd00de086c05d853900b23bdc48e803900b63a740c58e9a80b703b40be828901bd0166037845b1d5a03b40be80590122111c02d445b80de00e422d84490b720404729445b88b6274c8b6898e88b718540488c6280b303b40be809113fe242402c8a3680b727cc02d8902889303b4048817c888f03b40be806100ba024447f43078d7218cc183864f0d4110ae25081aa860f007c0d686b90c66172c59382e70536195418382bd047d109628786ae83571bc428781aa860f007c0d786b90c6610fc183864f1961103e2b8857907b90dd635286a10a8e13fc2b885730a3619dc2e586db0637082430b407b80f6109421543078a3613fc2b583dc83e70b9c0d981b5057208fa0d5c713234a1aba08cc14d09462ee2060c4a10181005618d8014821b1a8437186df0c2e15e433b40cd8de2143c3578537081632ca051c51b0a86075a03dc4bf06e9007e653810d1962146c59386b90d420b7c03d85cd084e18cc14d85ad0c3619ec08c867714ae075c31e858d148e1e6c32b86550a5a13cc2a481e70406083403780cd239245cc29c80bb003e028c75680ed02fa052c22384490122008437886af10d621c443a88790ea620540d588ff061224520d5c40f01860a2450a417d82fa06ac57c8059176d06ae02d805d157905f64ab88f9127503b640188f711d2018447740a383e6111c2248039012203b44f389e513a623ec37780a281db266c37780ed014a090c478840f136d03b64748999131e028e2078934807303b44b880a5014625aa00fc67b1dee07cc00f848101d9007e14d86770c7a109c33d851102fa158425084a70956007c4d488fb007206aa0bec1d70a5a0c1c1a9817c83e707cc5da8991014a26e2183c91d06ea00943d840cd821a32c408c86b90c662c9c14d86a105be033411f42db8a1e116c61c86ae80432a0c5508a0b147e2944181802082fb05f459885110a1e282c0528a5082fb116c3fc88010ffe21e43b488750d5e05f416d83070e6a2a8448b8a50860f25a448b894085b72e240528ab682fb2e544b187351521046635c8633096a12fc261849f0ad2329c0868cb10a36131c35082a100f610c42e68b270b5a186c33d811904360af415c892322e614ec27f8c33016e0f3c1e381e70416080c106802502fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67a097c8930ab904b628d88f4824f0e04563411b85ca222a08cc51b14ad043e28e85e8821b15545c2410b871235f2078cb4d1536199c62b862519ae167c20b850f0606129c1b7881b0bb214f433e8a9e81db12541db40df896a075a06bc02b0bcd0336214804707bd03162d884388183069476840b7834a41ea052c2f10ba1028e2178aa8814312cc21681d6803f01ac1fe801e813f327c30340919722113c22a908e811f113429a4089841a221203dc3fb10a9018612885b480bb0e3c48c86691ce1016e19f81dc80b307040af4053984e15b2025c6851941007e1fb81d6802b2c9c00f801504121ae4319829b05ce069c02582b902da08fa025c6b90219010e2a68aaa807332c42a68ab0804328245ce830b04ed005635c85cb164e007c1738633053616b430d867b004219dc14f8a991aba15e42b4849f0096005402c803900b60f3c42a811b00a6010c6ac80cd011e17545c286e7062e02dc48e8ef71cc204047ae40438236010c030814b0b2a01ec04f80890a6e102c0d5805d12c90226540808918e901760a5853703562a745ea851101220174196409f951e3244044c7e70eb204b203dc95d1512321c63e8c6508321bc403d4061813e1064030897b13ba277c4ed89d10dea01ee29b893480c310640a6859513d2278c03d89d48087046c021809f1392273c4e589cd138e05340514053840e02240d3831d00e1010e0a5811b00c2010c029858b170901860a5811b0086014c18e813f112a09dc48f405380a631144a48c431876311c5d78aef0dea145c03040538a220244029894d1892314c61e8bb115e61bc4030c305014224b2029c6f500a624e44a3891b081a0c14030894b029614dc050876680a707e41448abb08360312021c90714e229a45368a73014629aa01cc059164e1ae4319829b003e012c00a80210cee127c2b48d5d15320a7c2e582e70b5a186c33d843f2392014c02183110d3a086c15e81f3051a1b9c49184130baa162c012808f0f6200e40528975120e29c45348a6d14e629ac0a580a3883601ee29b842a807302dc03d80a300721fca051c0910b2a028c63e8e1708fe3852051c5950316321458380d71c0d01ee03780ed1baa062c6e940438d72172c00f8b2700a6472431980211532084402c829b0096005433b849f0ad215e42b88d5d053e0eb417381a3044a16b430d867b0d4a028c1e7912509f606dc6ac8413066e079c01286f70baa162c03d808f0f6203043d0804302021f92021c1630fca1dec0148042818302944ba890714e229a45368a7314d628d452a814b05121bd420d85370a1e0be46bd40a581821bc416180a501e223ca060c9cf0122311a052c87110e61d4c41e819b139a1f9c622408f819a023c4928b5916a22d545a785170149023e04780df08321bc4161893510e620f40cd8b710a6e2d8a047c92b124e0bec497407b804a01ec047810b124a0dcc060408f8f62043c048808e821f382c3008e0480f70094066807b021e1ac421282d114b5043e1ea8a7280f721ac43987ad107a01ec0cd8595120d01ee1ea807a819b28545098901142e286450e8537081605340d540a380a610fc108801505ce16b433d84ff01a6462418b8a09051a06d40d385d50b160f7420981e704f60d4c012809d014603040a6810b142a284c50b8a19019a2872085c0df02160b74161886b10e61eb441e810f033602444d0410f968a2c9417c82ac81bf2db45ba8b6716fe144405240c1920223ac494892f01220b6a051c7b1011e052c06080df0dea03c448489071226242c4868537014503c6048895b12ae257c4a485370811037e488809112b9030614480c30e9e1d443aa87ad234a20f40cd807b01822a041b28a8e818304b40488c8680f730545d8807b14e1023e047809e814b14dc0fb409f91f6239c47b88f305f623f2047c08f13c627a44c089dd13aa2734378850f025a14dc8d28118811f106c303883b0f5a16544e189ab12ea01ee17c82cf0559016602586b900422c9c3198a99053619dc2e5801f00b21a941d0805b087e0dd42fd8b9d2311016e593801f05ce1ae4319829b047a103c0d9823e80b3012c35c8633164e0a6c01086770ad20c442fd86e680971ae43198b270536008433b85790ae22a642e5801f0d4232c403d81f300960e8429d8b6107b9012e59386b90c660a6c00f85cb00422a6433b85710ad21a846588d5d00f6016c263849f053e0eb42d6861b0cf6012c02c833703fa08141038ccd004a10fc10d8c1709fe02dc0379125011e378404f80a5018202440768eb3161e3aba060cdff226e37f2052ca4b018202943b88a15141e11644f740c19492191453a40a58b2a281c5408a9d028e14fc051c40b0855027e04f812714322a3c2ca8a6c813f2dac621859518f9023e24f85f10072027c59882d9011d027e04f8baa811f05ac6f6404b964e1ae4319829b003e172c0108a990cee1a846588d5d00f6016c14f82e70096023c0d383b5061e02dc7bc408f866e08141038ccd004a086c60b80b71c0501ee65886b90d422c9c00f82e70c660a6c27d82bd067208f40d7840e80b703c408d404b8d721a84658809d223618cc593829b004219dc2bc85711aba2a6414f85cb003e0b9c02c8337035e07f410282070fd6009401c804b09f60af411e83dc809701bc0258df280b31ae43508b27003e0b9c319829b03e6) (ReplayFast.packedGroup 6 0x199c7b187c31fc234840a64053859a014a1c6c6f7070b0e4c1c68b5c86af16a4399410983163f2408483730eea1f0c424835702be0e140fa40bd817a14e2100c201183a16da1e9cfb71f320f4c33685dc8d23062c7da8fb31e0a08ac38f85328cdb19b47d2858b0cfa11ba336cfb30d2216243038fc08cd7095439b460783161c3478243d39f6e0f4c2c4867d1f7a0f9c70486930de10f4e1e985dc81e308c40c5872d183a03c22eecfb5095f002470443d39f323edc25783d288df0dcc2c385f307d61c24222843f08ee2cac371858b0c0e381a1e9c3731f823efc333838f1f4a162c33e8fbd0b0e0fac1f38709088a0f4a1c7c37303160e3c2cf846f105512be7cc8fb70bba3e942c58fbd07ce19ac25783af1f7517761b9818b0cda1772257c015088a12ba399c3e70de11cbe2d58f0c83a30f9c0e847258e4a161a38fc00d17511c6e11682d68dfb08b429946f780061f5c37f90eb06e6478c38846f388fe18ba378c8250ddf468445646ed86e629845228385102d053621f848f02991b9e0178a608dc739b40028e0c8dc329dc2c3469380561a4a36fc24b11b91b761f3840089b708c4461423788623edc7d184db1f420f9c1ae8237134e11141d68b52850315c42b4850305011b562b985028d630f9c08246af805e231a34ec22b04291a4e0028e6a85b3000c16c468f83161a3a348c18b1f7a1a3e1b983e706d607d402c40db844a036a33ec5a91f7919d6222844b002a3efa336c01518123482335c3e716b916d62d585b48cd30e4c66f464f9092223c868877d0c9e195e12983488c9f3f1c3b28f068beb092c10f85f504450256232809516c20d8c2a18da28c9311fc56887ef1939191623f8bec8c8711945b08793085e2bb230cc5ab0189185e894847f1939185622685e88c27062c1c740c588fe0312304c3730ec61b3a303c0050be639a201dc3af007518062d585a51fb117fe7e5870d1e1904263d981088bf70ec45c145f587fa0b1419a82488be70ec44258c2f1b05155e11285568be30ec401585128bd71aa454b45e987160e0c3328395226d179e2d28fba829f10c400a814f088a0a8430c45dd9f760ebc0c58c09170517660c587808b730ec433245b584a61e022d9c445002916c68948c1a8b2b224c1a58da0863b457c18e4575911e206c670877d0f1a11143df81608ac3088410f817d05421aa4349455d986608822aad12f179503c60b087750ef2442486c87b3109a1ee4078423d889e08c4682823d10821de432185748aa308ac22688368a9b326c8c98bfa8a8f0ee4091454184762eec110817d0616046c34d86bf058914fe5fd91ed02c105365528441002a1474281413f84762eec0be813f04d21bf40a6453d88ee111441044e389c6118a29dc47716c1149e1d491f10a4d10160bb8373080914e6115873281bf150c06f40d78b56035a197c543065d14de1f388a2866f0cdc19f82c08a5b0b7c160451fa36603f228bc6f3045a08a4335451184563c1209ec13d0169143e8268ae11f7513fe65885511561130e2e985b312e501e610b82f700f112e617688ca81c70b940714421884243da255c46516c20b1c1b144a78556085a06cd12523f203642e7428987ea0a2206cc2ef01b112968f490f70c25127e24781390079125625c8b42890f13844b9407580ea02ea241c33f225911862248677067a0a6c45d44498c6e1124319445b84460ff48aa445988ba066a224c2eb0d85111e258873c887b10ac1d34433a2124782217caa50a3a1e4a216c54d172d10ae1e28b14814b062c386404d809a029220fc363083e0e9a100c5ff10f5005e630806b0402005a212c4830462113c4588b40883b119400a441b88c2138c22044198dda206a1a0c1d70682123c22142d98fc60b6220bcb0f1e39102e0138dc48813148423643fd84460b7c10f43cb834a3a120cdc4e903350f061e583c103ad0f9622a81228183394c0608ec287bf063c0c881a687bb0dcc3f443d788fe203a093c12715c6168c56943d5805a39421ddc02d0e210ede24288bc840b1b3410243b586e6213a1cdc54b00d50e3e40d888f22120dfe38a8c0686eb10741ee436f8b56223a1b2ca770f0d0cb623b857e863f00bc1f48a44863b30cc16143118d1e0bac49f430f857a206452e84fb16fa03ea184c47f0b0e1fd48db4307832a0872182c441044217d407d430385e203ea180c47f089e28aa0b4c3e902d10bee23f879085eb10cc1cc42dd889a0c9a08bc1170a3e118a16dc43f043e18ec14a86590b2d0b663e58b7a85a30f3c8c742cf8cce29ec32442c987de006a161c93f043e096c0d342ad87ce006a14fc25d043d0a468f883a90796075a144c3f903ad0a0622f84890879008e150802284ef290c429884d0e96121c05442598792463a11ecd05107e2d02102c5a1063d05560aa88d68383094c0e041ed831607b20fec5a5175907b60f6884283f3316c42141f78e5e28f20f9c8330bd5039e2d283b301cd07be22788aa83db07b43bd41e78d0a233a0edc4d714790736129818b0383201c57a41af8b4a223a0d5c1a51185031626a80c4833f34bc765419b89c2075a0ccc445002a16020bec6350c7212ec63741078f66041a0b5ce6b1cfe0aac74741518c12172a0a7cdb1002901e614080788123186c048414d85222a8a0a5c56b029d05262d38690828f00c41dd413f866a)) (q (ReplayFast.packedGroup 6 0xe0c2228355099e10542c48411005a039c6dc850c882b00541b1867f0b121054857467f8b12424217ec0db05fa00b4533858920d10bf633d810b20da0bf482444cf86c6418217ec8c110a61e8c3c3802d08fe191426782fc8b7f135c46444af805a1802216c44720b9039e07380030fc60afc342877b213a062c4218f56878b062c5e9434783161bf217ec253163630848658bf10c9a061c17e40db868e036c21687c51fe10d1e06d84af1fe9036e33f84fb10aa29741a383ad07c612bc06d83c916ba416206dc0db0cfe215427d8a5d068e12bc39a8e850b7e41648fc83c520e22ca40d28f7104a2324a39ac4af0cfe215452e84fb061e0d1c82540db86a212bc06d87351f7229741e49059095e036c4ce8fb88e6b12bc2df867f09f6215452e83471d9e3a1482c8027078e41c40d288c48cff036c25783511f7116fe4ce80db095e1f147dc44af895e16fc52e83c9000a26747114675809e46022dfc67f1f3212bc006873c89bb1cd43a744af895e224425784dd14ba0eb442a83e316ba3fc226ec67f1f3212be33a8751095e13ec52e83c516520f1c42a83e300f613747438e891cc2168408244dd8ea212bc52e83c7078a0eb433a830f09f601ec5948759034a16fc26e88a71ee916fe2df904e8eb3413426e8f72895f12bc3a8462184a618823a8c6750e7a0c3c42a83e309f629743a890471446047c0988f6d04a212043a64751933a1cf639e867f1f6a1d3e782844d0ea23eca39ec67f1f6a1cd639e8f048ceb19d43b68735061e19d43ac47358cfe39ac33ac7a90cea1cd43a780270f6300246eb474f84221a143bd8a5d078e1d3a39ac67514ba0eb442a83e30f521cd40138b5d1d951cd61f1821123220dcc39a47a98cea1ea4004830f1c411ea633a867f0f52009c1878ec88f53000c40287a88ceb19d4257c67f095d1eae00187f70fae19e233ac67f1f6a3ae401380030f9619d44878fba8ceb19d48bd47a99f6a0c3c823479b804e000a33fc67f01b61e6a33fc67f01b639bc014897723ee1a143c791290fae3ff433c8ff708f61ea233fc0db086219fc7f847a98b123fe23d3c58709a71fd4384847f09a519fe73780290cfd1e8623f8955089a3c423cdc0051c1d19fe1a98e6f11be144c1b987cb07720d647fb8445002a19fa3c7d1f705f50496619860b1381036e1a8812501b61d560028e2682eb0f8c0e1817481b70494006812501b6001471187551bd1036e092800d024a1e3c06d81250f23001471140db889a31e435680051c5e388406d8dfa8f1f04943c5c0051bd11dc6300904681b7036c198476f8f9645ea33cc3c723f243dc26383e31989049609286790edb00246e2437f83160bec3be837e8ed747e487b84c707c645123b4c41d20a11d9e11582531285049633c872f00521a143bd8009031637a468281ed0eca057c82883c702491d3e3a78765831607b48f0904c8ec708ac0d5474f8a423cda33cc6791d0219e43a787c51d091d3e33c874f0eb33a0473f8e5b0eab11343a8c22b06611d3e33c8e811cb61cf6226872383160cc467284048cf31cbc33c80290e6a00a436e87228cf31cbc01486790e6b411c399c1ed1e6119e601491f70f961bfc38e8431031619e419381991e6d1c8e014889f0e7e22843918f350e6a41c40cc87330fba41d239ac02907720f2c871473390b20664614472f8052180226ec48109ba1e62216c4f516f210b4220471f889e1f72371c1ed1e7114860c591e0888f1624830442d877e14841e384f50f2615fc21684468dbb13d42208445088611dc412866507c60eb460846938f960054348c44522f516fe0c585be8cfb00a40168e528bcf3ce42f38e9e8cdb0d3c00a4669a3520092327c5a10c3918060c585f58d0a14cc3c3897e8b7f069430285a10b7d179e0168a66846f053c7db85a90c560f9c11b85e709aa2f44467870921f21fd41b5839711c22afc1b883ad088a0d8c32745e79f6216343798fe2846f18ac7db814f046e1a3c7e186dd0e3e3ed211bc5d51f6e0f9c31585a9029e2afc11b8f9a8b6b18047ed858b1f5d053e2fa814f0bfd07067d4858b1fa9053e0848fb70a7217d47cc8fb303163ee42da867d0bce16247e081c1029e3efa2dac84915a216d47e045f59f6e17d431586f31f4a16347e0464f9f4e16347e7462b82123ee22facf991f6e14e446b877d03163ecc4218f048a7314e42fa85fe8c0316342c48fac8bff3e942c58fbc8beb14e42fa858d1f4917d67db81091f721bcc7e045dd88fe317c00a45558b521ac229cc1091f6e3e6429c85550b6b16247de45558316184c7e08fb90b6a3efc2aa83730bb916d67e0847f0bce00542228669145514e67cc8fb70b52184a237d12910150426084858d1f4a11bc1e98fb70212162456f8f990c121a42237c10907a63edc2c48adf0b1a3e642c3861308de3e9c38f868482133edc1e981090a7216ac56f858b1f6114e60848f991f6e11bc2ee438f8ab618ac6b241099f823edc1e98f99071e062c08485ab0bfd04267db83d31f320e3c08486430c9d04260848fe31f9e16ac3044109831604247e885b51f8904260c581090e1a094c39785d8871f3e641e98fb7071e190c0c585391fc63c2c7ef85ab0b6f316c68245398a720dbc38a85f5069114e66a08d431e1a03c47f0438f9f32062c1e98fb70c2616ac3008fe31fa20dcc1c787192222) (ReplayFast.packedGroup 6 0x36c83240d5802a41aa029c0d50372014c02c80570712053401581cb801206fe0068dc48373195c029414d831614cc342822704521dec3c3882b119e057c689817703d2093c0e582750299014e0dc818b00a6035479881f90e1a16a421641b980a610c44f886150549014e02980db042a3a0a029c053005603548fb87030dda235c568842c80a7062c06a82110862036c33d905706e606e483681bf0052014a0dfc711084646442c485e320d103560df823d01b619fc1a9904903160354015839281ab120404e8685104a1e1c1f384af01a919fe20a81bf0caf036c0bd423d837e08f420a80091c4108f60df80db2092016406d8f6f047a1cbc286814e837f19fc32b81bf0d2339fc0028e20837f06fc823467f8cae199606d90488caf195c20ac0db028e105232bc0db20ae036c58887228bdb211c0a745e78f2e072a2dfc5a920b9160e1f384d7006222b22b2c90505ad02465c88091089a4262292c00d072105d6098918107220114034817500d510de0158436872346042928b2882b7056c1c8453d80563982286c00d05d1005e098801689bf414c257c589209d06fe1d8802b0cca06fc222844b209a0054828410b89e604d407b40538216415c82490651af2014c79942e9857a206409891b505d2460a088d18910320a3c132811088fb2c4c38840438d3e010c352443780061f8c1d88d4d185e19921f6c3db14c10e662c1905e872b12047c14393a08e003473f43659bf600147304347a0ae08f60068e8283bf41840068e8c83933ccc3bf8f6e835f009c7414063805e009c74a405980b2018c3d84187872a0e4c8a2417b80123892031c23d01b6018c0bd802f14ee1e1c1cc85891a260724371417b81b608f402c806320da16240f2817120d2077c0c581c907de2c8c004817a80c7018c53b87870cad018e129818b10ba3cca02cc059030e3b2c06d8063029e06bc7678c0f0a7a31620d7c5e9088a112c76a89f1002a3b420c3c34700b3036c11e805920ae00bc399405980b208f406d8063029e0d9401780330cf629dc3d181af0456061a0d7c02f00061f5c17a880f08ee303c79a41878006230c2998943042e06bc0c3824f059a06a43d782ae86cb036c02c8215800a3892029c22b089a08543bd87a31086058c0c4818700a50c7e06d8f32842b1f243fa835b06b210d418f843680a7085410b824f00a50d5608f8cd880b308f41b280db04560164472877b0f750c7e29785070946104426f42f587d200bc2f48003063e0a2c3f1835505e9016674080591d050d9672d80db1e66036c031814f004e000c3f183e90516204c23b8c0f054b3cc479b8f35033217a211ec47d1d9208f423e80db07da412211ec47d1d9211f425780db00c6053c11e83650b12412c8298c59088a0a94828872d1e5d0a9620e82a4847b12bc23e823d0b120d92152c059208d08f6257847d0316414c1529051047a3cba152c015088a0fa415243659a520d9468944cf8d721af412444af81b6412423ec0db00c610560a7918904962064112898687db00bc0df904c870743b41ad434197321c4215fcbef07ad090e27c8bf91032462415e86a5051e092435e831082e70f6c447415189ae00c400cc3e7003105362cd856c80ab0f9c02a413d87da16a464c40e785fa1c2415f406380c6053407380db02a2090c01883570d0a1e1c09e8173068216240048ddc82e70e0c757413d8d0a1dec09e817300061a4a1a3c0db1d990536031815101b6039c766803106ae05341a09103082a16242328346882b162477443418d0a1e1c1a080091bbe195c6ec43419d463b6c3b38eea829b00c400187cb01ce05343489102829b039c0318031027a1a143bd835701a6036c20a814d02e715943dd413d86a604f40c58172857f1c8c60e8aac82a3036c03182be829b138c0a686b9088a117c3328341075a054220acef51d521d9c77043838f323b6a121cea51d621dfc76e41738d0a1dec16c88431dbd04f675182d91d4d03c601e843e81ab414c60f8f6a80c7090c078802d01ce1c0c86883e905161bc423b85a9087e11141c18415027a018c3cc85891df9018e01686850ef61c0c394889f21c21cfc11588430136250c10b80d502e6018a20ac02d073104f6016889f0e7e034c1c183990922440c2c48443088a179c275822b0f1204f21ccc1ed1e790e0e016870321a2195a121c0f101b600b453390690b1200b4799876720d903c607380db095e03c202cc18b07d20dcc0fa8059128903c6016904907d201047978d6b05161bc423b8b990b12414c65b80f1208e2d8482840e781ce3b3c1c1839901b6039c8328aeb0c7a19ec8258589063e0a2c25187030e5247dc41c83e9171a41cc46489fb0392090a1ccc38301b6039c575870321a2412c32b90768487018c2f684110996090a1c1c0db01ce2bac30042fd83161dec3c38c068077169401d40ef84ca069a073c0db01ce3b3401880ef05fa0e0c46d85a90b4a1624778438380621e7446d84450b5200542c483479dc20d1c77942fd81ce036c15fcecd028f00c430040ef8062227c3af81470d0a1e1c3bd91f70fee135c3228d01031618041a48d130a66057c772824d049e07a411482130a2a20442b680ef08fa2f820fec03111b5039e01688c1117e227c3bd87d70fc61d7c25782fd05160fa41eb831f09ae0afc0a385bf08fa07f41b88399075a))) (q (q (ReplayFast.packedGroup 6 0xd5442f48a187ce248244aca4309a6214a449c02d10c5222e2a184fd0ae2124a441c54b0295012e0258ff88e6b1c6439a404b9122012c44183511fe616a41f38abf1fe122162428c689107012c44884cd1fe221fe1b9836d909243641b68c1d0225142622f85088ceb13dc33a83908073110c22080390086148c316487d90ee004243cc4f70882110c258849b0a962cd21c8c391088121de098834d23020b8c02282c1061a01a243ac269144204ec068c6891b3a02cc24580d08ceb13dc33a8d2c80973fe47fa804b11223fc47b286ad1e2121ce42a806710b921c62c68269060e0e6c09b886a80973fd402588911fe21854788480383863172025cff30096200c2c6832e90073ff423f8e0f000a22447378ff110063e640148a7e90072244187880290d730cc10f486182620e6a025ce0f1fe63fbc0028e6f10c23e64014886b1ffa012c26680db0b1a3f92435c8911fe21f6c788486387de2092430c8911c1e3fcc7f88f11089a21842c68fe501b6200e266880290c300147fe847f086a1fbc86c884d0dfe3b0c098839b10ba092c41e8ffe873702cc05d80c700260e6c249485d94ba13ec511484b82622f7c5cd41198852046420148478922110a076c0ed0936153c07b484584d204c45cd8d9d1149194e32983568e2f00ac7374017872204c45118b2906c615cc38b80168db30f1c5bc44598dfa0f1c87b91f901b2108422c83630db210fa420c289075509ce09880d100ea09cc1fc849284e704c405f814b04e602ca41fc7a71ff920f623f84ac907347e406c84e70842129418d833f0d820c7a40ac4f70f251f861c0832e8f433ffc7cc888108a11bfe1f78c3e8dfb0f1c2438814865f3fcc7f287e1065e1bf235ac44d0d690cbe41c832f0dfe1e823edc373089a03923d0cff51fe20dcc2c487a11ff91bfe2d185891fea3fdc3b58ffc8d6f132478d432f81b61adc7ff85a3065e3fc47fb837314423e647f886ff0fb600b41688ec2865f11945b087931fee121c19746b781b63ffc41d88911fe23fec1b98f1114423e647f884550d6e1f6a41dc5a31fed20e67f280db099920ce1e391f9033a14042b885730a621272266cfff0b4e3fe21bdc5870fea1204266810484bf097c1bd4815895643da405c3ad0d9d0cbe1e38415065e0d8a403c3ef005a29123f0c7e11122200e7f88f1106e6200622681128fff312c20147e19fe61f845108ff48ff30f8c61b47e19fe61f847fa47f3805a1f9651991b08fc31f94004800d0fc238123f5c3730dfd1f9e1b9811287830a241e083a68fcb383c3f2880d1f351f960028ff106e61f6a3f0c72f1cdd1f061b987c08fb73fc473787c180521bfa3d7c373005a1bfe37f85fd21d627e23d4c02b1cb51a8e178810d0d451e662d58e308f2f0bbc2e54789805637123b6c02b14c11da626a8d4c8ecf062c2ba476597d22c223afd06d0eb300ac7464751805639da3a7c02b1d010be621483e085ab095416b886105a90b2e165822b05f11cf626f8ff28e6b303c27c8c590c5a1aec02147338ab20422102cf791ef608147b9472f80521c42394c0271cd51c8e0138e768e33303c27c80388e1b163476b46fd81b63ffa0c6cba7031a1b12371c8bf1f651a4e2d38ed88d1f08ac253467f8b4e2982332c22b005a0aac43146578b4e0eea2f3c02d1d9916f61de871085f308bc7f642cb9e1e08b47954283a24e16f4221411382260d620f5c1eb05f20b2c14185e68c0316ac83145e38b5216ac843450d8b56423226fc5ab1ffd0bae12d82630586069c1758a08898700ac0178e52895f13e460782bd23124654353446395821c42217c711085b16ac82a409186a60242211c465085d03661e380d8883f08c44fa43118622130a20ac3bf083d0b0e8af82c2871312cc3f0432580622ea218fc3c70ba103b621d80ec80a7057402942fd889e0c92010c28f00410a961d8895084eb08c422a809a83db0694468417589ca118a0a6c6051459044606d8ff2817b014c7fa40598922440c05c84450f11014e02980bd063d014e0c5811100b2015c06d8053008207b40a6817483db02f413a8ef68393020c0344053817a014c79a414d8062053205ec11101b607b415281c90316210c3ba90d9014a217412580bd08ee12445568e450012429a05ec43f0172111405e41c98222036c0e442a581b6014c83281ed854a04440c588430ef61d04115827500b2036c0f680310056053c27c8c59088a026c07f918106c90a9606d805900a6044413a82a5029e062c4218f710eea434486c885d1a26092c0e1898a854b00c40f642758222036c04e81c90222062c887877f0056051e3c58e5a8223051c7108147022200248234111828e044406d818b06e6412438c868f09bd08f674380051c51089e3c88e80828f036c0a38243029e089c300841500520d1a113c0e7028f014c06d841520c904460a38f6b0222051c1134175829e13e46078c5908ee05d2113c69100b2036c0198227047a00a40c58f2f11021dec3b28d050ed2411a11ec0290cca08a61d88512844f053c0dcc4f9072231620a3c11101ce036c121814f0372051c1a341b981b6090c397814e8223014c82580531ee206e4113805900a6036c83982291d0a04440a3814e8453016402982fd0f9217ec82c850d05fa036c440814e844f1a3c02c805301b64164286800d029e1cbc74241b980a6) (ReplayFast.packedGroup 6 0x2f447ba40f782620d3407b82e305820c2c43041c9839e0722105c13100ba01d41058b29001a21f2082c58b009501762c6858b020a41cc082805d20b241e41b988b0840b193c0f9c7551d0901762c5810515fa01740068fb90e5e3a12082c58b020a07cc842847f20ba24c479c41f3820a162c025820503e6169c846420588fe0b7c23f805d040a0c2414b420588fe3c144988fb483e73cf41399060820b0174419858b03e642142c5810503e707cc02e800d20fe3f04746888108f507ce02e800d00120d0c23f884921b2302c146419583e62122056c3cb20e1017602e826f0b1602b40ca820515fa0b842c6907704f3121413c42e1901a3df2102c05d04de162c0568195040a3dd482e86ad1e71081602e826f0b16012c0568195040a12041bd82df8b4e0a5e79f893120c5081656d858d040a3e0c7808273889a0faa102c47f1eda24c477b41958b1a162c0068009078e43dc41c82f907c60e541b8819515fa1e120cad0f707c614147ba8f7915b62fbc86d40ad8b160174137858d015a065457e8205215243041db8f8a840b162c57e804b0b1a0814002827304f2121485f8e970c9e42b213cc8bd20b109ce7c48f7d0c9e3992102cf710022162c2c68afd0b0e1c2472482050036092c1f183ab074e088c02380f300d506562c580ad00ba09bc139808d0b1a0dec0ca42738b16012c056805d04de0d0c139837b000a0d0c2c687a71f063e4430e8e6684e70d0c2c6837b068637847018535089a3db2056c58b04e641cc2c5805d0b1a09cc57e800d001209bc7b882f90af2161c3848e49003608141f1824b0756088c05680f3189d0816242820484e7162c02e826f04e602341bd8f7484e7002402e826f06860dec6fd426f8b1a08fe134813107362112102c8dd1c9506567c98f7f011e3bf2046cab920f501762c5858d047e012c02e808d209e065413784c7040a3d3c57e90c10cd63e2a137c46b04e60eaa102d05d140a3dd20cac23f026206540028c77079e01d41fc8289109613f41378204832b04c404680110ad6218413781810a5a318403483a101121e5c0ca408d801a00241e390f710720be41a78395097e023211fc58d00ba41cc8428105a0f62ae43d3405d8b1a01740068005020a2b9c2c383dd1129041602e88d10baa04c443b84f1109609841378105079e08160da81958302173c0448068820b21dc278884b04de0014098824b098e060465182a102360b0416f817d0686041447480491c9104164449129087211fc2b290a11e92289c8514091882606dc0ca8024811b18dc433823f066a0a3c14b835f0a590176046809100120174082858d07c6175413984c7040a175457e8abf20b108168ad8adb040909ce1fa856b075204cc17680fb05820b941708482820b0234048858d074e0eb42ea8009020a2bf43679058820b0eac26382050b4e3cfc587906280bb02340488009020a16341fa83e311a20d0c4248587111e43643e4877d00ba0f841d484c7040a41c413983cb02c608ac3838f5280bb139c298856b0752149c09980670a5203ec16082df0c720cf413c8183030a058402e91e10af904161d583a7098e0eb42c688d106860414102c5870fea081208ec3f90512139c1484091811a175400882f90ae215a404883c721ee20e41a783630ff618dc433823f066a0a3c14b811d06bf019c0c1409180220be4048835f074e0f8c1a1801111a241c4424888f079643643be816306d611cc1b8839588ce0d8a1afc3ad11a2041683883cb114d02461a1801105f215c4468809107c61634466888f020a131c3be8e610ad60ea47b5813300ce0d841af8183030a478425e435f849609e42b28295089102462ea85790c220d0c2b4801107560e9c263835f0b1a226c3628091119a23ac2f285df19150da656d858685f30be41fc828908562b7217cc14b087909ce8479097121e3a42102ccdb087223641ca40918b0e1fd421c84810409023646885d5026215ac26384f109ce02342c6800910c2092c130826f0a5a09cc1e080c7023a15bc23b8469220a2d1c17c843915fa1594847809107d50be63f691291112169c2c09055120a418c2b1908a84e7002427384f1098e04c41a1827307c60a244248587018e047486c87f50ade11dc234910506d210e417c863b02360bc407a42f986e6239a139c40305f20e9a046c1310ad613c42c6884b04c209bc139852d07ea0cfc04686d084e716343ff857904e50a361d583a70a3614042a4828c91d7070c5c585e50bbe3152474d09b1eaa0f6486148e79e96423c1ec90aa919b456c8a28f7885db2334178852905da0cfc89683e0912b38fc82c8e411bfa225471948d98b0e1fd445b844d0872120478048d78696173a2b5ca23075114b6160851e89fb098406480b2851b15ac1fc8c508417222c27e8569017d047608e852d01e901d62b38571092601d20d0c29703420a34124820b138123462ea804a9197113446c48c9a3120af440c825b099e2e72463c0db1fc9231635481488fff1ffc630425d866a097245dc03106ad22c63f48a5e915b1214057485f800a1244881813100791bbe01786ef05150d5637e885e868b12d4224402380460d5212ec34504ba21aa452c00305f514168fc850521ed11463428450912b120444a427784aa09da451c0bd1fd51236063848d0add217e87b819d01b210842034355a2b6)) (q (ReplayFast.packedGroup 6 0x73c4e282070112061c2e783ad169a2d6c82f407d8b0e0dec3e487f51eee10e446984c723f23db2033c023002e0154105915f020a20c42ad82b300ce01f40a2806584d216341838197034e060c14c8d9d017204e40328668828b38942d48e2a80fb161c3fa82ec80cf07cc2ad822510620e3c0b181cf11da068c6ce912d00ce1a6c1d54055802e163401181df07b601f4842906d0b0e1ac487c8f7900aa20a429c407d8046005c08281df07b601f444488510b0e1fd423f8171028a0a72176c47f02e220a414ec0f7102214d414e906a80fb206c884915f063a073c17685870fea222423f8171066603dc4088e250e2201f44ac4333a3120af4125846e85db0c740e7838e83bf005c2c6810500460bb4842907f0b420ccc844847b116a0dec3e491091ef2234c2ad81df044a34aa199c58d061e457c18e81cf066627140418e2e866716344388e2e85db0c3c19982ed06820d7c4528029047a16847ba9083084a3ce21afc341066616348af883104d20acc1858009032e0e6c2c087050306019c1944341861e0ccc8af831d039e0d044e2808306150d060f9838e866711fc187858d22be0dec2c3881b0fea442418f831d05860bac11283fd02c206140c18439098e0ea41d586e90b090c7e0e7838f138a020c6fd421d8b1a2322105c58d22be0c7400a86b9067e198c31a8a09060e068410e41f389a61dea0c3d1f90d360c7a0a2d189057a092c32686cb0bb504a63d48f32802f162c00b4037825220bc6204017802e00dc83990650b52051482c853703e5051600b808f8012389a026c3e71025005e2c58017011e2e640268145030e411c828844b0715061e00b808f001a0d040adc02b1cfd05165cc8023002a111429a858d20a5023e00b8037209101362c58017006e4124827904d07ce11ec87c88130d21005e01b820b002e16342c58023029e00c426b80190c8a421200bc58d0b16082c0478105006e008c00b8199009a16fc2d484c92109013629a83eb20c1005e011800d009a24140ad80170b5242148418f39030e0c0200bc00905ae37ec1258145002d013635c8015001a0d840268ca7177a042c10481b715620ccc15a85f8866b1af44b0420b8b1a082a06ac44508960352105c08f006e41b41058022853b113c799420b82f6415c105849720d5082e00a84450991072623f853511c616cc835414589e6212a047c58b0b1a00dc1ed8023011e053c0a2906d0a6a161c0e4800d1622415a0e4c9590d09023e01b83db00460a7404780050b0e1fd487c815b03922ce474441c987ce082c1af84c702620d340e4833904c22182047c009011d0a7601b83db020a008c712888921c238ac19a86b11bf60dac150829d042d0dae098834d194613cc0c0884a866b0f9c2c387f521f2056c10584c706be0d3415085d704960cd21afcf7310263982105c20b08710cd64258883173500fe07d86a301f900de01b904b0b1600dc0258335007d02b62778840807f02b40118f3520b20664115837302820d6471387cb000a1d0c742809b007e00d42894335806e162c02580ad004600348fc83c721ee19b427d83e31e6a3a1483a8fb90052291466087dc85f30c7c18d9124815b02b42c5907320b2081483840ad8b1600340568f350456058c884881b00f31c2c839403785f2163401b904720a61f6c79740378b1a041417c802302e20cd401b8199064e0ca43a187a507c61b5c1b984c922663cf423c822b0d3a01e404c40378b1600dc002830b111244a440583a9098e0cf68ef8de8806f162c0118011006e31cc115844d161e0c9c1f187430efa1e9436b88430d3a0614125818310e6019c176839b222a0d9201bc81b21d600dc38e8e5a806f223c3be833d045611343888163006e360a19ecf370c9e3ce219ac58d020a0be419a833d08d631dc26383e3069f4514830433d8046163419a906108fe4184740801103323cc421a822b0fda2ccc41b87391eda092c88a88611f690cd62c587050b0e134c83042fd8262217217cc58d1122008c004858b05f219b48fc84c7078e1dac84482fd1e790be617c830b9c520c262d08e2a85f3161c2698e2e85db3ef42d08fba85c3234480242df8b164172146c58d20c109e62c68e8c84ef08942ad4273885a4122137c5a720a909562f18ae4847f15140a5420b88fe0f9c3ac839e80bb00ac74440238b1a008c02e817104162ba40e0855920c9070611b81c08417008c02e817101ee162c105906d20de2b94184420b8bc605160a285832109051626b80310c8903de11b85fe80471634011800900ba03dc11f814515d241dc13c8f70828b00242c5826f028a2b94047d06d1e66023c82b4145828a2f7430c908481ef008c004810500ba162c07b820b20ca41dc8399079209622847b8420b84de1204139814509aa2f74146820b04aa421207bc00901ee131c4458b9b0496082c57e8f350e6e412a105c27704163ce479f8bd11e79082e105828d0d3a1e8c3fa8c9d23be0a5e23f9060851b413c5e890528417423482a820b20c509de8368f332092415c105c47f0aa1008e2c5858d00ba008c4228e2704de38940a284d517ba340c79c802b1d121854006905c828b421c79f83e70c2a0514831802b001a3a3a011c05d0416389c137848104e6008c5ee8e2a8047421c846905507ce008a139d06920da41bc7998277209109be7b78f791ef6) (q (ReplayFast.packedGroup 6 0x4192105c3ad16f1072e704820b039502de79c8e89045602dc461421b805a14ec431420b840a082c71181fb0fae46c2105c02d0436082c716421b801a1bf46f48dc50ec638a2105c8c10f4600b438082050f3e0cb443141cb839608162c58e2a83a3162471741cb9c120fbc01688251c4e072623f858d1c5d053e0b8814f1f6e042411b858b0b6a070475f81691fb906e640281b905f638fa0dcc8051c71059e1f48166832b08ac3a187a50136474407f82a10e5622da0c3ca5f20c505ce2d18c128297163438c4141878e2972033c3b107062842032c58d007d01562298b60808b0eb45ad403f8b1601540328017008a001401f832500ce002437b85be80cf0e04399403f800a303c62c84f9037200fc258849b01da0ad42b38c04808b38ac0328381002e015402288bb021101161c08017181e316427c818708ee0f6c03381b9230201143fc840280cf12c424d80ed0a9e152c03580450295015602a806500ce00140ad842e80cf388402ac58b00aa16b403281050bc6161c3e48067028205cc82e85fb02f73a240028e2a82e700247154141911e1df444490e10b0e01041f3814702e600cc0a0822b23a2210c0b182d705460a9c0c2827f03e206a4125916903061ed40e186f5032905ce1f387090d0a46ac3a74147801a00245a440679c620024002806682833cc429b814680ab01942f188570faa223c3be810500aa24140b18161030a05cc0bd907f20f641f479b814110060f620bdc90502c606940e589f1044d05ce84081a51d1e020e0028e3080ab005c03285e30106015483d905b0a6e08f202ac5e302e6215c3ea881b21d60154222881d20ba418430281d08107020c00b4173a10227c4041906282830f9c19d40678bc6421c747853720c5019603280672092162c00b806500ce05cc0bd81c902120504835822d1c4a0014741800920ae3ccc52788b314f1050620e80150d723ccc82b844504560dcc41a8141049638940d183072259072600b806502e6162c0c3cc0f18b213e438c80430962049c35d80ed08ea0034178417b80ca019c7f941738b1605cc0328067009609540bd881b20ae107c799417b80ca019c12a8173002e012c835906f20da41a482b885716ae0fac2228441087e131c4628aa482e70194033817a829b04c407a4067802e0d44033414595b63dd2033c145020a005c510814d0b1607cc033881b0e72411c7d981599c42001473f8f2f020209d20a6c017028a04140ac8a2100ce162c0a6908d039208b444787a5094e3f020a6c22d02e6061c870814d1111061e1168b3b094e3d720b9c22d02e505660828145045a005c033858b0786138427483c10fa2122c05c843f049611140c3871b0b4e417479c8159149d061e11690631e7e286c43d4145802e0514828858b00ce0f0c27084e90782117c21f848b03e6061c82941f384de413a0c3cf6b076e411a0a2c105002e051484480670b160f0c27084e90782117c21f8477030e077e84681c98b4e42120c3c8bd20c10516510858b028a061c84585a72105061e44787a521163efc3478f3a828b019c2c583c3098e138427483c10af2117c21f8477154a037c24586a90c6e08940a28173029b169c7ba814d20b905ce8318f7b029b0dcc55a414590ae0b545ab8f7b02923dd2033c00908b101962c5806500ce012c0b9877d20ce3ccc49b8367068d049e6078c5909f204c40dc848f091614942fb4067802e0d44093904d002e162c093808d10ae2d5c82a9053209e1aac0338148824f162c00b804b0b160234093858b011a28842878284824f08b4447877d0f4a058c0d28a21024e3cfc2538f04824f20241b3816b001a189a032c06520d6162c025812720a104e624286de824f162c00b8351011a005c1a88f3b111e1e9411582171442422c1558fbe80cb04e40a28065024e41220a2c58b00ca049c1ed8065024e05142c387c920ce3894002890f1d0505162c583db111e1df482b90671e6600341158d2b1d0504e60328ff3024f0d4400b40658b16005c02580650272049c02a844507d50156220843f00aa14745524139802e02341e184e100aa111422f82890ca20e9a046c3430119019600b806520ae020e232843f08ca108c1a2846080cb005c51080650c4e418c82e90610092019e26383c280cb11942438055889211843378596804719d443c40178b1601548398023002e163483b806720ca0f9c4678e270e12019400d8f7080cf0154011801700ce082c83a804b061e020c7dc8e27000a3a140cc87dd1e6901968af88310ab60acc0324083804619b41e391f9012e0be435e869b0446088412d824880cf162c033407d82020532033c05520e2012c839808f040a416202ac58b002e163401180550416019c842908900fa3de4240855520da1414190906080fb16348af88310ab60acc0328e2e80cf008c00b8055041616340828067093201f404140f78b7e415a041c47f041605c410e80f7010604e48348f6f20d6199c3459057001a256441286850bc2214c32341398a2a2e8a041c47f0b0e1fd440881c902f6415a03ec4d30b1a11fc03e877b10a604e411281630346020c0e782eb0446061c476912d05361a642c08471190631fc3208c00810708940b08185061e11fc2c6915f0306271412582eb0436020c326846f0fa60c7c71585e10df504e623f830f22be088410f82c30496) (ReplayFast.packedGroup 6 0x163405b808b1dae11fc4988e9e8117018c187808b210a3ef423f802d14fd022e187808b02a31fcc7e0408b88fe022c43180af098e00b40a8846b1f75072e33f908c816f072c82c81cb1d96163405b81cb0b1607ec14b828b10c6429205bc1cb20b2072c765858d0b16072c0ed80b70536001414e82770e21076e05b8063061e072c0ed829710c6417205bc1cb016e0a6c830829da0ba2fbc37f429ba0ba169c83140b780c60c3c0e58297053602dc0a8829c816f1c1463b846b07c6131c05b41cb8012072c71342b398b60e3a0e5c0090b16072a157c50d20d9072e2c681ca853b218c71541cb83960a7476b8155a10a0554836429d853a375a153c28b10c641a214ec47f051638920d4c7250b0e1c240d441cb839638ba13bc0271d19072e157806303960f1c14c85051d5a09a4166806304d200341e38831043e0a7434d82a71ac9072e0e5888f0efa09dc1bd8dd084ef018c00680c104ee058a157c2af05650b362ad86f906c61054260837c85670acc3b5808c8567161c38486ff1c550abe031830f001a054445242a78746033c6ac85ce85471e6471241438a92050a14ec00d078e25b48a383a685370eec7da4299a24a108417c428d89520a261f18328814f1f2c3eb80a684eb1324807425b9fe22acc7fa423d820a3fca105c83b1ffd04162d28ff680c7018c08241a9a0d241b437f9064832b3a0c2d48e88816f0d3c82c4079a0b6168c831406380c63b2405b8063035201e40028ecd098616f203cc58d0b1601e40d48063032a288475c826f111221947698ed91dae0aac1f58c2f0d2d06a62c580b70352018c0ca820b047a316422283510b8e0faa11ec3510b8e00147748e551dce0f9c01586f08417018c12d81a900c60654765823d04161b3a11ec4f5039611ac75c867d0db906560318ec90b1609d403c8063047a3b3c137888f1d3e11340ca42758b16018c05b823d000a09bc75c867d0e2109be3498ed284b7053c2e385590bce1c4211ec07900c608f4767825b002a11142c684c91dad096e1b98ed502061c3211ec063016e01e400281cb1da21874729407983523b2c031c58b00f206a405b8063047a00bc376423d83ce018c00187d7236241a2031c0630d0a03dc2c341fb805e415a03cc58b016e01e413a826f047901e611e8079035202dc12d802703f609fe0028e5a83f7009c13f81fa84b7096c11e427f87de0dcc40684a90b4e11340cc907884b7096c3f28f3884b7000c3e587d706e646c41ac844d20e508f60d480b704b608f4013905d06a2187c831425b84b6000c3eb905920ba1bfc1464279805a3eca03cc0b700f2162c0f383ec83e30fa44094063800a018a03cc079016e07c413ac005144205420f8c0b7035207c4137c003100907c60f8825b804e08f60028e8083e3416c342847b05bd01e605b80790b160f6c38881e7805e009c0028e8280f3162c0d480b703ce01e442490d920b246c483941e783ce009c0f881fb800a3a220f8c1e7004e07c442490d90dfe001413c41f18b42001474341e780061c4438282dd18e5076e0028150839732ac76941c98cfa3ae20d4c009016d054633e8728829741542d1904c816f02dc71040d38b16052a05bcdd701a606a40a880b682cf0fa43774151805e000c02a81511c4501561f4802f00a902de06981a9016e07240b383ef144208f20b3c58b02ce072c51090688397169c6348477088613dc55f8e36839338c41a88e2482cf20545b0846508ee31648378c6902cd06fe27d88550b16163427f41a98352389c01781e70e0643641eb858b0b1a42120d4c1a90b16389c7188e2b039231a20dcd08d0b4641fa0d4c0d3016e06a471280b710aa29741f183ad0e22009c0df81ca835338940d480270371072e5ae8e228373297442a83e309f616342c584ff06120eb47438b5d07921c120d4c00310aa13ec8f8858d0b1606e4203800d0aa62172069cdd7035202dc0698e25005e29dc3d18e2d045a1b843808af5118614cc2d5804105ee07c4166827f055e1eb4661856c835302dc5108dd71c5a076c0e581fb04b600cc713844b008238c46618c2b045a1df43d2816302c21c0457a81f1059a0a9c13f87b522d20fc40d4425b8396388a0edc1cb016e38b40ed81fb14ca38a20fdce231c4e37143cd8c2a83b7388c1bb8e26839702dc51080b71bae072c713800d03b607ec20587108437058c0d28dc483f738c42d181fb0006009c2c58dcc83f71f5c3fb86791c51076e0ed8ae70e22161c01387090fea19e46e541db88f6102c34241cb89f629748fc83c91c5a375c7148dc5045a06ae01381aa816f02dc710413d8b163b4a05bcdd70396053c0ed80b70279059e2c58e42816f02dc0fd81518fae46c410240b783f61f8c05b815102ce418c10d821c816f00b412d826f0b16417420e800d016d09be016835684b7415c10d823c827b076c0e5814f027a389417a8e26847b162c834421d8b16421a0a8d06f0cca3cca09ec21d040a010430d802d113e1cfc0fd87e3100e218c0a88a6f027a128c2088d8120b2134426587131e6a459c006822b08ae4454742421d8b16087483441db8396053c0ed802d1c4a0d5c10241db8396053c0ed81fb0fee38b47138a011c49076e0e5814f0b1607ec3fb81db1e72087601687110b5238920edc21d20e6420c0ed9068843b00b438880f70b520034741906b0e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x389212dc2ed05f2002c1528e5b02520804517825a854b0bb417c800b089a0bec1528e8e85f71134003800b0b56135447087f1227a35346e242f9856e346a176c00f20c6076c00582f920ae043411d82b720b2135411082a123ee1fdc43482ed11c10be615b90590b020d7482b42f78d2e37ba176c445152a1a5215bc00b056e0bb417ac2bd09f20c12176c00f05d901be1fb806e85db0adc51082df10fe001c15142df800e388a15bc00f056d0b7635585a308310ade00382b685ab040421f8443088a131c04d855714c50ade704800b056e1fac71142b780523712037c1d30e8e01ba133c267056e088a0e5c00703950b364ca8e80859305cc8fb42bf84de329a0e5c1cb0567003c71142a7892203c214ece8f00523f0a14bc00f02190a2e29e8f6e821b1d3c82b40f98d4e043407c416d8d7200541378ca7177a05b431a84bb08da15cc28c831b0bde32c2143c00f1d010a0e2c482ae84df103c204425b9e7e1da479941fb9e6a0c8c77b41cb9b8a07ec0e583510be238920e5c1cb0546096c5a48dc884b70a8c59c8e2484033cfc2d58f32839737140fd8e2104021d142c48e2f14423824440879f0395080638880270052375c70484f70cea37ec1288c9505ae1e041508225030a03ec22084b902dd07ee7138de9089a17a46128e2483df0a9471241e79cc22cbc7b741e589ee1a1a0edc60120ad072e3d190ca839338c42d18e2881af0ec406b40a7a3ee029a0e0d05707ce41720d7ce81004e3b2a0d5c373051906a609880b2815b15a4056419380623fca0c3c02911b505ee14c88af067e1b020b9c959064a3eda0b4c4c3035e3b320aac3530ec904fe0c9813e827704ec0e441518212070208cc5790231053e3a89020827b036c1e9413b805a1ca2090c0171fd501960328042807f00fc0214017802e010a088c2870a2d022e761808b1fea010c7f28121022204ec03183e90dc20e0411e85dd1ff90446088808b027a018c7f9814f02a211ac63b84c707c645147fe41519a323ff400187d704b5053e105883e827b018c7f98ffd001a34644524121824204f40458043114504f60218fe50086048406d813d065e018c7fd8fef1ffa11fc1eb87d30cce44a4428864b102217b209ec12102220fa40318ffb0c423ff2090c04b0b12048209dc3e9005e10047ff412180861f84045813b0e7a04847fa847f057e07bc78a413ba02a403c357901a8243403480981692031035637e84650f261054243844901be2d8205bc253040102be11784a681172244021808b118e3fc47f9802f0fd5027659a88271a59022e021808b09be0cba045c04302ce0cba031c5890095010e2c5804b0b1a018c04580af016e010c1218a21077a3b2c76685f31bae001472940438b16018c0578043013a3ab4134822307fa09bc8aa82b28087162c031808b015e027405b813b01aa13d40218eac813b022c04e80af0b16035676686531da502762c580af013a09bc38881c901a300146eb409d816e02bc04e808b09ea15fc36483a308ee0eb45ad8eca816f1ec4057c58b00c6022c05b8243144202bc12a80d108ee1c940d440d184d2088c22180f30d1102be0578f75015e022c03180b70486288456c80d508ee110c26388b91edd010e0218688816f018c04580af0276034405b814e81ab2fbc3bb40b7805a1fac06a8f75016e417206ac02d01aa1a2423b82a681ab0d5c7b740d180c6022c09d80af01a211dc3448f75015e018c045813b01a211dc34483511eba195c7bd40d180c6022c057835101a204f41a887770f9a1c24884836904d2116c1c740d1815e022c06a905d01a23dd206ac7770e12061c0458355011a161a057c58d00c6022c057812101aa090c836825502cd04860458a2101ab02bc06a81512109035604580d508ee110c26380af1f8241840068e8d0aee3cf206ac0af210a224c7e040af81161214057838107d2203c3e9874901aa12142f1872481ab0794242809d00c6090c8af8283029e225c090885b16022bec1258641043e2a6457f40af890a022c05780d5035212140318243029e00b415340d581160d44510848501aa31a409ec7af1f7903562428fc31126421a057c0af01aa41a41f78b2103ce389206ac08b06a2288424280d5027a221482e413d9fa2224c85840d5890a0d5406a8c6920f50356862817b117e3f62057c0af115a41a2057c485013a022c1a8815501aa00b4013813d001a02bc736415589ee110436483a5144a02bc82e40d5890a018c06a800d0f6e1ef409ec0af1f99035624280d508a202bc7ee40d5890a03540b983ba81ab06ac67288d48087110402185230ab618c431640d180c6002443a40b7801209a4068408b816e3b3c2c5808b016e41945c686e6816f03540aa80b70e1a186476c40b7816e055406a808b0e1a162c03185c70ab2053c41486f31d6902de2c680d51dae04f40aa80d5016e16a44658e9e82ab03540458ecc81ab163406a808b0b1605520d4d06f18d241a206ac47f0516162c23f863d011602dc83481a907de09541ed80d519bd022e2c5808b1d9e022c05b8063039641cc1f78afd157d072e1878fb90fe641ca0bdc7d70591022e2c5808b016e05ec2c6826f1dae19c429a417b8b1a072c84288a5004e05ea0e5c08b0396009c0ed847f1d1a001471741db87de02bc63491432102306474741cb8116218c23f81ca8117) (ReplayFast.packedGroup 6 0x12c2ea808b00ae018c7fe825322320b5c3c0884921a207ac86440b781ee040c0298381047a0414081805301ee3fd405b8107871a3fc205bc05301ee10740318f111ff602dc7fe41058206014c07b804b086201e2081c103070203dc39e83850dd9040e2d580e5a0c603160048e3080f3162407280c50206041402980a500f2062c15781f880f3162402f807901ca03140818105014a08ac029818b03f205843bd829f03710416072810500bd040e072805f0206041607b88908207040c072807900be1624029810504e6222482490550c2e414a082c61300a60024151410381ca014c03c805f0b1200340c5810306fe17d402982771dae463c30983c70371040e82987a70ed6052a062c5891e7a0394062805f00f203dc06d8f3f0ed6308c3d340c581ca01e42c4810300a63cfc79e8201018a3cca081c0f71e21039602f858b017b002470c4027804e1eaa047c58b204101e6047805f80f2017c82c407980be02f403c80e500a6418a03cc0e50cf6162405e805f20c2040c82b810500f2041c23f8439098e1a1c23582ec820f062c3f787ed21a22b44884817717e6411a082c84915a2184c82341038b560dbc324877d026e411a072c0e500bf041405e818b00a6040c02f810715d20dcc2ba41078b1202f4081810506e6062c83b81210f76041c3ba4121831608941ee878706923084125821f2095041605e80f71fea040e08280bd01ee16247fe8105017a017c2c4812106e60a3422287e90ef620ac081412180a60abc1b98766820b02f407b805f0b1611fc1da8373156625543e6844522121e34081832f09be005408241038f76062c3df40e5817a03dc7f840bd817a162c072901f0b1616248158c791e39039605e85890b1603bc07280bd0b12162c077805f2056132430c8445205a00544f8902481df162c80f40e5a0762d9426440bd8b16408a02fc5890b1602f4077805f01ca0c9407b832301ee112c35b818b089608b2072c0e501ee0ca408180051c29040e07b827480bf41642c4858b017a03bc081839900bd040e07b8f4d2012055c859405f9e6211fc07b8c1b19be1fbc1f190d10206401c6898a2b0386017c71e881f1d95040e60d87ed0f2a1fbc426847f01ee055c5688a9b169a339480040ef97d603bc81b90391e4240d408192071fd21fb41188a8c81df03bc8218f252082293c3e387b9153608c4005812081df0c846478373149e1f1c8948c1b0bd212a4144903a817b16242c580bd01ee2fac08180ef1e563c9479688d30b621f1a077c58b0b1202f408180f717d603bc82284c9208103be2c58589017a040c07b8beb03ee410c3338373149e044c3e187c721b21ecc3dc80dd0b32167c54d86231ed216bc0c28225045e40f40b79031036206b411980ef043d07de2c580bd020603dc5f580f70b12162c46987c72252306c815410381ee001c70e40bd83ee040c18080e5017a0ca413ac08b056611542c485e904e902f607284550b160ca41b9832f02260e0405e8af6865308c422a833081cb41d42c4844d06e617a435a80e521790c062c48301064b3d6c7a8847f0da62082180c58906020c8e78b8f530316199c1b9859f0a7e20b41128b8f0e2a0f1410f43018b12112c35b844b0b12062c116c30106621014112822d0496087c7a4430183160dcc2a641f79e62417c081858903ee400c85685810e5907de2c4858b03ee39cc804830100560cba0fbc58902af08c4029844f03161cb468281f7216a1de488487b910361a0c31441038b12162c5f581031fd240dc81c8f21206a08c40ab41038b161624191858b0b122fac08190450fb64102081c5890b16040c82181210cce08c431f8a4e820716242c58373020640aa191cf2b1e4a125c796432189923cb201bc02b034a00da18acabf070e1b3a182c709165a2d8217cc2f91d6e009c73442f980520f5215bc18b0b6d05360e98b7281ff03fc150814c8567112c693413783162fcc2ec40bb87fa088c05d8b9b026e0b1214fc7090fea19e206fc687231e0b441f984e909c20cac22f843f01be1122148c3c109c20a4211fc175047d02060028175026203c4247848b03ae020400f423f872204c42768509010b075c042801e823300241c88131047e1394078843b0916075c08c85bb06c5018e02980f700c500f68818491108e127c01e813118cd096e087912c839711543f340f78016072c15b825b062a03dc11d829f001e216214fc00b001e05b207bc00701ee0c1400782b70b0206ac15941ef834e182c46b40f7800e002c007829f056e160407b817305f103de182800f053e0adc2c0825b2312206415e832114120bc407c84c7116e06540f780f68643096c182829f001e0adc2c083cd06420434346828a8643160417cc71100061dbc07b429f8016096c2c4800f056e16040b88e271bd2371414f827b02e60c842dc8322853f05a419085b905f108ce119829e84f70af45f291b504f50c7e7e080291d190c56007831f056e001c7138de9184a388a13dcbe52312206415e851f04660c5413d43238f3a3ed215cc2b904ca088a01bc3b3006d0c86799906b060241b218fc007001638943c4847c861308ec110830917750c6e0148816861305f407186c30ae21d72182c2b71c4d0bee4728e9e84b7001c12d42f9835e417c180906084b737a417c82b3184a096a176c1af0f1d096e12d82a5800e)) (q (ReplayFast.packedGroup 6 0x184a160c02516710ae60128314856f00943b641cb804a072a159c0250c110ac60128436855f00941f24167804a059a151c02506d90a7e012837a853700942ec4113804a044a146c0250a8d0a260128560850b00942f94283804a1cea13ec025157d09de01282ce83f300940fc4275804a3532139c0250f0509ae012884e824700940914263804a0faa12dc0251929095601286b281c30094070423d804a1702119c0251b0508c601282d6845f0094142422d804a22aa114c0251151078e01281e2843b0094444420b804a215a0cec02507390666012839682f7009434a40d9804a446204bc487078e1bf404b82990d820cfc17784a50b9d025e01283c71a5a00348c7819880af0d5437e83c7090e025c0ce80d903ae05ec02b4205804a2002100c0250e3507f6012888e82df11540b741438052033a07ac0fb028603d20fbc02511b507d6012856483e700943c041eb804a2d2a02dc30d00b60b020bcc02502f1077e0128a6083b700940fe41c9804a1b820e0c0250d9d06e60d780ce83630094424419985f21c420cad109030f009440d4177804a118a0b8c0250b0d05be11782dc82af00944064151804a061a09fc02502a23b1407b808b027e3a7c15b8ed482a3010c00781571d8a010c09f8ed5000e05441b98025022611546e7415182ae3b1402180071bb504fe3d8802501ca04bc76280f701160544530412f808604fc5dd823b025e098c11086350c6e0b1435f80e282a303940a88ec502af03dc04580e71d950546021800b027604fe5dd823b056209ac1318309027e16520a5c26917750076012801c828b009415082210446089412586250d020b3a090c02519521c42084c02508aa0faa083c0250ab103960728043001e041c090802502120f9c3178477181e2afc45d8eba82430374774410986a23b32083c58b01c903a601288bc81cb009438880db06a22b0476340dd804a21fa06dc0f700a6022a067c0250e21031e2c6800f007d02b6222801517d5029e007804a813f1c8c342409180ca2114021408d804e4072039c00f002d017e084807880af0f1c22e8362804f03dc06d40018002170c22040018882110c2e28000804b009401380f700a6383c029817101ee0cbc004805301ee041a022c05301ee036c02b8ff2804f009407b802700be011412a873d01ce09cc14180f70e7a0294100404580be009c01280450b1203dc26683730316039c0f987e90ef6210c0394045804a05c42c7805f004e009407b80450416072404e80e7012101162ea80270082009407b85ad008a027c707404580be009c020802501ee023405380450b5a175404fc373031620143f4877d0e2a20ac3dd815f1a2605dc2cd859d04fa07d416981e905fe103404f404581163ff47b2918f090a0112053c0f7000a029c0458e6f231e19d41b983ad06363e62053ca21012302447e086071f65024600280a7063e00a472d80a51cfd02361c0805f004e009407b817101ce0cba02fc05f00f22bf202fc08d004e0d4c02f8c2500e73ce42d38f3e804f01cc013808d80f20952013c073011a1d147188e231c4e168c71483c7001a463c6e280271bad02360048079053501ce039874500120a6a039c073054600240ed4073804a03dc07285a300e6383c7148e23078e1bf46f4918f1a5a38b4006818b046204ec299407380122884798800501ee3fc47da8e81059a25dc870868f0ee1009603980250122162c0464091804a031c039858b06160d440038016804b031c03980ad002e0d440638073015a005c021858b01d21d1414d80650b1a0f0c27084e9078200941d383ad06e62e0c3e190d903be03740a282690161009600b80430786138427483c10fa21254002858b0742024404480cf004902462e585cf05de0242074c00906a21d12056c0730b16031c03980070e8a163407486b9037e005414c8445024214c40568ab109ea38bc71184c91c4d04863a2814b1c9a38ec09084c91c8d052e7118dd70fe63822074c073018e001c3a2858d001e03a43e28e2282431f1471d40e99c5e38b471384971c45031e03980e9018e048400385ab0b52087400b8005086216a412181510b1606543e0800920b904862d48204818f16a4063820481d301cc074858b07b503a6039858d1c4a162c12a906d018e03a47b78007090a09540639069002e12bc0028fb71d0605cc3428b210f82214c2f081c119ae107483540e9800e0ae41348831002e010c18383fd10d6002400281b704b600e2063c00700c901ce0908e19029601e403990250b4602d61a8902c80e701cc7628009203e02d41d68d2d0f5e3e9205ac009203e02d43ab8c76816b01cc7628009203e1c8c28940738012407c8c7868707f60eb420b902309ee13d42748f1d1f4a40b42d1902505a239dc08080b51f4a00a418c8073186902d634384f71f4a0b4473b80291e3a04042748291098e463c1d6848b018e02d408f80e90dca1d6a0a5ce19000a051e810814f1c32002480f82291ced048670c81210012407a090d0270b524084582812106a2408a090cb0508620d4c81385a1204a06642d49021000a0c9c73b81210f363b12090d0270b52408478e8b0f07c6001473b8b0508620d4c2d0902503320c9c36b88df1ece0bf47d24105950e3cd205bc0b7028d040e07b80b702061c440028716820703dc707405780a603dc05b8d4b0082) (ReplayFast.packedGroup 6 0x2c400840d584a60442069c10700bf08dc02f8fac815f40a410e90e10f72034c7938fab015e40ca069c0d31e063c7c3988f0e81a7034c0b791d71fcd034e7d380af205d033622f8637096a10fa065c2af1bcd031669c822e815b000c18840ab800601e2054d06d00623f02049c0930151028e0458687009502862888230810f38b40018e228043008480f407382ba0192035c2ab04b501864a9818680bb358c0c3404581ee3fcc0818fee8043000c814401f845608c200ac8d100f23fe2000c015003e000480f8001002a2674030401b9d8a1c8c067400180a6000402280f71fdd0056000801506a2005c0df806b0b1a299427d801b00e60c0c352401b86a229741d6885507c6007c0e0821d2252006c7be8bc918363e0a00dc1b121b20a7c00d90ac802b007c000806500160084069805d00290086010800100ca002c00f80cf021a160403ac373022501ce005833905760ad413081910b1600840c181e1000e2e6c0d48131019201d4249886d021501ae0d6818f17410186810806100c70ae40674061803e407a02ec00100ca034c0d9801f02d9008600f858b0b1a1cd200ac2bf0029007e000800f00ca007c04a8001001e019401080db1d8a05040e490208043003c2c4800100ca008400a8361194e2ef410491eb011201ac036813303b90086000800f00ca162400f80090096014c8148e1f1c360b2c11782a11e3a061c3ca80e1089e15ea00fc001001e01940a0800318b213e460784450042002400f85890cb6018c02586a70d3e40a415086a90abe386a010c0db02ee408200fc00318b2117420d8c0f024e007c07682b5001a21b2000c00100c2162c25780728003000440c9189051e0c3c15e805d010e133c3508317004202841738293041209245de826f002902862e885cd084e45da010d189057a2064147805d099e1a8418b8001002e028403c8020814320648c4828f036a017405086db024a0cd412440a18002017400b804b00a6019e0028e1880bb002c5f2882301ee000440c9189051e089418782bd00ba099c0a98721034e40840439029015a053c26384f31a4a019c30580a080cf0d2c07b88d70b9a0eb435480668143080c106860f07fe01b407a4067833a0954062903480bb0004411847117ca20648c4828f057a02ac02e858b22be0bac5ce8673000e0d2c1ef84990d760bc4065837901f2131427981d70302183c051820e80bb208c07b80011032089418782bd2312021c8109029015a09ec26380791d8a01743548067018a29bc05040c58fb21f7c3ca9129147a2fd47904067a06a39ec033903e8157000441180f7061e20a41748087204240a40a78ec5098e01e42c980a19e52038481f409580f2163a043c81923120a3c15e91ef0d4a1aec35e824914b20af407d4001857a2fe427c80010d49018603080718486002c17a40619032462415e807900ba462435c86bd10320a3c0de405d8042197435040558016051a016c4810459007e62c8c0f01fa117424d40038012003400183ad018a119400f87891c49007e61682291c49000e001800f00ca2d843c9854308ca0d8c259801f09360314016867b08460e2432180a10806119400680c502d20d8c1b8866116c1007e5b0846506c612cc1b887930a860024006800f018a11dc001910300aa05d425580a1003e01742fe401f9c320184025808b003e01b408f81c301563d92030c5fd0252062c030828a80bb056c824405596c211941b184b30f26150c062802d0cf611943c986d50939000e232843f00aa1634211802d0cf6033411c8aa50d861bf404a84410a86162c00780090122126c2bc83ff0086003469285911866073c03880f30446092c23b8e25000638041828853095a380a001c02d00120034232843f08ee110406680550b1a2a94211867b04721b0c37e858b001e02540488543093612540218d250b2230cc0e7857907fe0d8c038811f01e6088c1258e25075a1d3400183e700b9015600480d50dfa389406a811900aa04fc06684650882003411c8d250dfa02542c88c3302ea10fc2a1858f0912075c1e8808706c612ac1b880e48233015409f80cd08ca110400682391a4a1bf404a8591186605d4263843f0a8600b433d860b0b12074c55286c70232180c3548d9f07c612ac15083ad03321f7c432817a81cb110421f847701ca01b403581c301e6088c12585c9029e17f2072c43f08ee05a42fe40d588ca033411c843f005a19ec18986330caa2a9204ac465088210fc2a18009005a19ec32180950a060a0432f40cd88ca10fc31b821f096a0a5432c8676818b00b433d80d4805b031409e802d019a0724072402d819a0394096846518b23edc01680ce825b11944c140cd801a0d442328c59001e1e4c21f84e309d6033416380a1063201b488182fd204204d456440cd801e0d44232836309c610740668793025a01b462c84eb0632440c17e83ad098e40840b9822885fb00fc0e7831c827b119407b80c518b2009c029813d001210fc0c98ac906c60eb40018e1285f3094c14d400380061f8c616819c8247048c80f41a383460072177d1b11d890bb643781951a8a058a16ec1fd0a160d4481042d783fa1e941a8902d1c321a3c0038fe4812f1b6404b42d382e21f2480f8a4f1e3904de81190290896048a04dc44d013504d60188ac481fb13b409a80fc804b009409b42cf804a))) (q (q (ReplayFast.packedGroup 6 0x7f438a8a2120ae0a6c68981670496070c4c58eca80e701540ae8065007a017e02d804103160a6c0f581fd030e093c0cf877d0f1a0dcc13180e90f76057c2cf84a103d2035202ac15d00ca00f480e901f02e21c2402a80a105de409a02ace1902e20154002805f013e3b1202fd18f075a070202ac00501f500f60048e21007a01541a980391bae072471283c71a5a028a01ece2100aa0d4c00f807f00ea00f400f807f001a01cc02a815d000600e4814807700be46041a6813105e20b8c19b8a23036e174203fc00300b247e2039c07300ab031c01f8097078e03dc045918f009500fe022805501cd00e601c8351000200340664039807200041a8800b019900e601c843100020d44042862a807300e4029800105ba10c41a8862a8073163401f915f0086162c01c833f00fe02c40bf8197034101fe1a88089040e01fc2e789670e4d02c6000803f22be010c01c81cf1aca271201cc58b007e0c7416182eb044a088c0258039021e068c89640858326033a03bd02900ee04c427284ed203a080412581a91736386425b808480ef057402c80d32041017e0ae80c500bd01661c080f3091602dc02c82d1231e162c4fe80b1075a0cbc125843f088a0a6c0914059816e131c079805909160d4433a8077017e02ec125826900960a6c814835100ae0b4a05fc351009641541a8905120a63ecc82781710092082c3a08b5702921aa40ac82990c4d01de05b84c701e60164245835100ee163402b87d1009602e4125829b205240bc0848f1e816f131c079805901ee001c05b80770b1a386a05bc4c709d203cc02c848b0cea03dc005800f000e02dc1a8858f017e1a2444e80ba817f02fc84886272126012484a40bf82e21f2471a8a4f1bd502de1c0918f0b1616241d69029016a05c410e80cb0ec21ee48178fa7207239e479081452261016602c918f0b1627f41d680b701ee001c81480cb203d02de8c783ad13fa0b44058824b04220d4433a817103fa1f243d282191706189a02cc3510cea084402c80750096003c00380b70c4e38ec71f80491c8102de0b8820b03fa1f245ab87a51c5a02dc3cf89f71bea0bdc6f940b7949e378a054c0db019d028602c858e80eb08440ae806500b603c202ec00d0ea1016e02c801f01ee012c02d867505f241b405b82b320c1016e0fb805901ee012c17c80a901ee012c02d81fd0efa062c0ab88431e61016e07b804b06a60024076405981fa01d407b804b00a6016c00f9103088a124402c80bf108e131c0348033000a0a9c0c5811f00a605c410581eb03e601743b08b57038e0714126822b042603ac3fe817b1e7d01a602980a1053a033a02dc01f0b1a1244108885f02622e6c2b782a704e2004c034805b03ba0cfc8da40bf84c63ed202cc01f0006003422e80bf0206054402c81f68207014c108816b045e3a2a03ac58d00ea040c0068e77003e124403a81032206117405f858d02e222047d240bf801202fa03ac01f2206111403a41038b1a407a07ec0fd0b1a409a07ec0f70096062c0fe877d10863ce2050c1fd0f4a05443478e5a80b305c43a0801f1e0a028411580a50496016418f40f181e2019c07dd021056e39da078c01f01e23b1433a8fa505ae3c72078ce19000a1c8c0ef40ed80a6007c01e86750147021c704879f045d00f600f8053007a021c0e68e2e803f084400f80650016033c0768157014600ac108801f054a0192076c211003e019406d8a21052d036e00782cc8147084400f806501ba0a1a035c1cf03aa069a00fc0f103ee03c407680db04a203dc00f800300d613dc0fa80a280d7000c013825101ee01ac84582011ffd01ae013825101fa03ea00fc0f101da009c06d821100d6007c313825a803f094407b84f70146007c798406b81da027407880ed01b6009c12880fb00d603f414e406b804e03ec002806a81f703dc07d8ffe80d7009c128801f1e7e01ac70440fd80d6028207dc0f700d63e62078c0ed01e239dc0fe88df01f328847d240f389d20a42078c0ed02ae003480f40ed81da019c0a380ed81b603b4108804504a2007c3c540ed81b603c407b80ed042203cc02240f184a208440fa804481b737ec1b28211000e01947b380db1ede05447ae8009013a3db205ac0b52041036e06d80071bf5038e222828281b70844032838101ce0adc1b240cd82e6033a047c3e304f901be031800300ee097404780f702962eec0058007047640841328221019a036c078817d0eba148c17287cf03ae069c306806f00e2038c1a581ef1b420dd40ff860280df08ec1108bbb02fa0b9407b800b058a150435c844302aa11dc095806f03c604fa078c52b091e03c206dc0f70006052c80f408f8006162c047901f0006023c7f8861b00a6415c831836f02ce021c06d813e811f03e40478e2503fa036c002816903ed036e0318081000a0b22047c08f01f2018c218808101b503e62c590211fca0a1407ace19000a39da047c167027d02060018081047e0042031c58b01c2023c03180031fe2407c7b6858920c2095c14d40f3800603cc07a82b11cfd03d607a82b11ced03d61588e5b0efe3982079d01f021a07da070c0f70006162c06e901e811f023c00180ed2092162c07040ed9fe63dbc1088065197a4082047c0f7011d00c60fb817300620852073c0451fc903960fb902481c3408419780e720ad036e0ed862a8163) (ReplayFast.packedGroup 6 0x7c8108025204e05c487c804d001a39da00fc023203e00340018025204e008c80f90230b5a057443782ed203a009c00f902d1e3a06540b8821d02c61d2c4288225043e092c41e902b04da3d9c01684810125009e2d6886f006d00960018078804703d401985ad00060ee443781370772007414685eb0479007e0558025003e00a4011401f8006009400b80ab0096025400f808d04be474c619893f034d008e055804b0006009400b801f0006005c0138025001a21bc19f81bb015602341878115004640948138e7700fa3c72011c003002e009c0118fa8803f009c00f4029913218441df83a6804b02ac35c829880470094011902500023e92012c04b011601ec7cb40238b5a3e94187901d003e008680f8c251e39007e00682ec8037185422681ab2041004e0988c610806070c0098179049602ca00cc01b01ee006478880531e7e082c6f484d5227a09d413f401b80063c74446801680333cd4001c021004607f43be800300360a6c6728164800707f40b880191c42007c0018009208e0274371401f800600a41058171227a0064824803b03e20e4a00cc00311ca006200dc0290042069400c80250036007c02180ce804b008c16780208037033c001802f003600145108e248037007c51081688033007c00c8025000a002400d8e81013a05a2012c01f0036001409d401b83ee008a00cc021004600646f480a503a1000e010815d003e006c00180d10181000e0108029003e07f43be813f1d92375c0028e53004a058c7658003120900a600f801b1da2008c00d81c920ce07f4510870f0071008e01f80dd017a407a010c01f011600fc00f80f71d8a006c81280191e3a008481080e12052221c01d90ed1765008607b803f01f203dc00f803f0241007e018802301ee011c00f8e6f00420d4402287a08043008c07b8031003e39bc1608ff2803f008c0fb8021003e008c02380530062006414e8173231e0eb401e81fd0f4a013c0d2802904823efa027ce7f02d61c04745403d859e008a010c031008a00840048dc5007a00ac712403d8042002400f8e2d008e0694010800909b637a2010c045003e008c02980470062008401e8e8120be418c0f69056807b011c018802505b23a0a010c045003e011c018810d004a3a0c74583af055e396a00fc003009e008400f8047004603dc01880190102014401e8fb480a3008c07b80190006013c010801f010200c4034402180620082027c003004600c400c801b00de1a1c8c783fb144213841d683e1085201b40e181d903a630cc2ae886b0236092c16d90c9088a10ec3c387410f920d6c7408f3105aa3ed2023c03100363a1c01f81431f760114833802b01c901160f28018804700c401f801b008a3f944378023000600de01b9028808b003c011c031007e008a018c00b007e019c002800d1c4600c400281cb1bd100c6023804f0062006400f806320a100c6027804700ae001400c8431008a0204018862a808b388402281f504a6393a027c047000a0064037800b001a38b40278e231bd20d9c707404f803638a2023c0190d0e0fcc0cd8351231e13dc27483fb000a011c03683190386122c02780bb049605e401f8e18809f006434383f3033613a41fd84f7231e011c18c848b00da07640e1804f0036002c0a6805106a2037c27085d3048e091417981a7019202e4125817900321a1c27b835101be002c00d8259070200fc05780b480af162400c404384f23b2201fc58b003100f60128e6a806f06543758f1c8047006c812901f004a39da010c01b209a411c0128e7e8033008400c80a68043006402580dd05bd006606e801b02ba008402180650b1a008c00c905b20ba418402c9063044e0d4401b905680330374010800d007a006c0c39109003241ec74489371e7100660c3910902ba019400d80ad001a163401f835122be01c444b817300ae016c00c84c70d3d016e1a88e83126e3cca02bc01b00930024714403f830e1e5400d803f20fe4204333814505524684024403f830e44240048dc5126e37a201ec15d00861634011905f0012021a011c15d0036000c82d905d20c23cc47118227000a00dc0d281bb20ae0d44011818d20c63ed408b86cd020228c2010c03d004200fc02f82cf208d00fe0c5801b0006420c83e860504e63b5402d82cf20a100f600d803d20b6407c0c5818722124784113403d801a00f405e818b003601840c384331e6d00f673b818b00c2396a01cc01b1f7500961dc81c08037006c1b982a3003700f400d8025203e1634830803920c6015c82e86cd007e0164003812f05c2082c0c38b5722120a241128239046a05840358185071e060c09c8f6c80b31b3482f82770cce092c154821f08ee0894071843e80af00f401280ee807f00f406e8e22807b00f401f858b014d00fe01e800d0072162c02b8171007e41a45978e88807f06c486c8171007200f42c580570b1a0024342800d02ba05cc3af809103ce0ab4712403d80123864012c01b030e442401280f71122037407b801b059e3fc200dc0dd0036019401e803f001606e201fc03d00360374032800b007e015608680ce807f0374039801f0036019400586750151006e0398055007e016404580f70016006c02cc01f01421a1c079850900b1015602a8073807a0374823405580aa00f401c801f00e6037403a862701b2111a03ac1710e12)) (q (ReplayFast.packedGroup 4 0x432002c009004200340678005021a07f43a181290c2a08ac741801d006a026a002c0030042057400b80090002007c0118f3103f6001404780128047000c115802102ba005c1088009000207f400880230e861e940028025013603fc10b401f819e0084004800d035e05c4612801e8013002406780271c4a00343c440278042009c0048029001a37a4710822b009207f43be821a80430084014c00302ba005c16780008043000c0ae8017209600040fe877d020900360068020804b000c0ae80170002087489491df089a08cc2838205082208b429784a303fa1d0c0208d1f1ed61dcc0fc822b0ea60624061809880431e2c01280210f21009600187548047000c0ae80170efe000200cc35300320086226826280333ccc00c8f30803f0bec72d4005800a3094782400580a605c4002801f043a44a40fe88df09b2477c72d401f853a1a12002c4dd000a014c0414005800a087489484d9067900460fe80111f6a237c11340118002033c3c881fd0efa057474081af0022148482d401182e20a7c2698f6d20c20044246811d002500060ae80212042034c01480212042008c00f9025203e00040128f1c80530084810805d019d00860148021004500a600f90250046009e10e81b12252436433c4025889a0d7481640238006408a00fc023203e) (q (ReplayFast.packedGroup 2 0xac0058e848013055c003c00900023fc40038e230013003c002c003002a00060048001001a004402a4001800600840088005001a057400b800100a6371471280d71c610046001815d002e00240108157002100160678003001200840ae8017002600440028013004200a46128f2e80270024010800d0032) (ReplayFast.packedGroup 1 0x280f700060024003811300120004003844d04d62f9a004c373000d000e003800100363c72000c0cf000600047fa800920ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32199 : (runProg 6 (evenMask 217) (s32199,get4 s32199 0) p32199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h35 h50 h51 h52 h57 h66 h74 h85 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u116 := (R u52 Z2628 52)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s32199 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3715,Z7512,(R u1 Z13 1)⟩,⟨(R u96 Z1235 96),Z5066,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2025 u99 99),Z5687,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2833,(R Z6775 u4 4),Z2833,Z2833⟩⟩,⟨⟨Z383,Z3884,(R (R Z7681 u21 21) u85 85),Z383⟩,⟨(R u32 Z1419 32),Z5168,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u35 Z2204 35),Z5841,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3109,(R (R Z6972 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z676,Z4752,Z676,Z676⟩,⟨(R u32 Z1578 32),Z5291,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,Z6163,Z2344,Z2344⟩,⟨Z3318,(R Z7186 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u115 Z980 115),Z4917,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1871,Z5414,Z1871,Z1871⟩,⟨(R u112 Z2485 112),(R (R Z6467 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3500,Z7359,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z186,Z3771,(R (R Z7570 u21 21) u85 85),Z186⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5091,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2064 112),Z5731,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,(R (R (R Z6818 u4 4) u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z519,Z4281,Z7725,Z519⟩,⟨Z1466,Z5192,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z5869,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7042 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z735,Z4778,Z735,Z735⟩,⟨(R u32 Z1628 32),Z5330,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,(R Z7217 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R Z1041 u116 116),Z4948,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1899,Z5534,Z1899,Z1899⟩,⟨(R u49 Z2682 49),Z6528,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3559,Z7407,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3831,Z7615,(R Z269 u2 2)⟩,⟨Z1355,Z5114,Z1355,Z1355⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5767,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3006,(R Z6847 u4 4),Z3006,Z3006⟩⟩,⟨⟨Z588,Z4509,Z7828,Z588⟩,⟨(R Z1514 u85 85),Z5230,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2286 112),(R (R (R Z5982 u4 4) u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3205,Z7080,Z3205,Z3205⟩⟩,⟨⟨Z774,Z4847,Z774,Z774⟩,⟨(R u96 Z1650 96),Z5362,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),Z6345,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3418,(R Z7238 u74 74),Z3418,Z3418⟩⟩,⟨⟨Z1147,Z5001,Z1147,Z1147⟩,⟨Z1953,Z5565,Z1953,Z1953⟩,⟨(R Z2759 u50 50),Z6698,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3632,(R (R Z7432 u21 21) u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z320,Z3866,(R (R Z7650 u21 21) u85 85),Z320⟩,⟨Z1394,Z5144,Z1394,Z1394⟩,⟨Z2167,Z5816,Z2167,Z2167⟩,⟨(R u115 Z3045 115),(R (R Z6920 u21 21) u85 85),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z633,Z4713,Z633,Z633⟩,⟨(R u96 Z1547 96),Z5262,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,Z6088,Z2326,Z2326⟩,⟨Z3251,Z7124,Z3251,Z3251⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4888,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u66 Z1756 66),Z5391,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u48 Z2465 48),Z6418,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3447,Z7300,Z3447,Z3447⟩⟩,⟨⟨(R Z1198 u85 85),Z5041,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1976,Z5649,Z1976,Z1976⟩,⟨Z2801,(R (R Z6748 u4 4) u74 74),Z2801,Z2801⟩,⟨Z3668,Z7487,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3735,Z7529,(R u66 (R u65 Z65 65) 66)⟩,⟨(R u96 Z1242 96),Z5070,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2029 u99 99),Z5696,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2869,(R (R (R Z6781 u4 4) u21 21) u85 85),Z2869,Z2869⟩⟩,⟨⟨Z403,Z3993,(R (R Z7685 u21 21) u85 85),Z403⟩,⟨(R u32 Z1430 32),Z5174,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2218,Z5849,Z2218,Z2218⟩,⟨Z3119,(R (R Z6978 u21 21) u85 85),Z3119,Z3119⟩⟩,⟨⟨Z680,Z4760,Z680,Z680⟩,⟨(R u32 Z1582 32),Z5298,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3322,(R Z7192 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z991,Z4923,Z991,Z991⟩,⟨Z1879,Z5452,Z1879,Z1879⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z6476 u21 21) u85 85),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3506,Z7378,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3794,(R (R Z7575 u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z1312,Z5096,Z1312,Z1312⟩,⟨(R u112 Z2071 112),Z5744,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z6824 u4 4) u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4301,Z7750,(R (R Z536 u3 3) u9 9)⟩,⟨Z1482,Z5202,Z1482,Z1482⟩,⟨(R u48 Z2254 48),Z5883,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,(R Z7049 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z739,Z4792,Z739,Z739⟩,⟨(R u32 Z1633 32),Z5335,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),Z6274,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3384,(R Z7223 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R Z1119 u21 21),Z4960,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5540,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2693 49),Z6566,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3575,Z7416,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z288,Z3848,(R (R Z7635 u21 21) u85 85),Z288⟩,⟨(R Z1359 u74 74),Z5128,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2143,Z5775,Z2143,Z2143⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6867 u4 4),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z601,Z4585,Z601,Z601⟩,⟨(R Z1518 u85 85),Z5247,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2302,(R Z6004 u4 4),Z2302,Z2302⟩,⟨Z3210,(R (R Z7107 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4861,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5369,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),(R (R Z6354 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3427,(R Z7246 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z1167,Z5014,Z1167,Z1167⟩,⟨Z1957,Z5573,Z1957,Z1957⟩,⟨Z2780,(R Z6723 u4 4),Z2780,Z2780⟩,⟨Z3639,Z7442,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3872,(R (R Z7663 u21 21) u85 85),(R (R Z347 u67 67) u69 69)⟩,⟨Z1400,Z5149,Z1400,Z1400⟩,⟨Z2179,Z5825,Z2179,Z2179⟩,⟨(R u52 Z3067 52),Z6933,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R Z640 u9 9),Z4734,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1557 96),Z5266,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,Z6098,Z2332,Z2332⟩,⟨Z3261,Z7133,Z3261,Z3261⟩⟩,⟨⟨(R u66 Z921 66),Z4903,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z5396,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u112 Z2473 112),(R (R Z6450 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3458,Z7325,Z3458,Z3458⟩⟩,⟨⟨(R u32 Z1203 32),Z5052,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u35 Z1990 35),Z5659,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R Z2809 u51 51),(R (R (R (R Z6752 u4 4) u21 21) u74 74) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3677,Z7491,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u74 74),Z3760,Z7545,(R (R u66 Z87 66) u74 74)⟩,⟨Z1254,Z5077,Z1254,Z1254⟩,⟨(R u48 Z2041 48),Z5707,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2887 u116 116),(R Z6796 u4 4),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z472,Z4117,Z7693,Z472⟩,⟨(R u96 Z1444 96),Z5181,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2231,Z5858,Z2231,Z2231⟩,⟨(R Z3126 u57 57),Z6985,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z705,Z4764,Z705,Z705⟩,⟨(R u96 Z1602 96),Z5304,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R Z6214 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3326,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z1017,Z4930,Z1017,Z1017⟩,⟨Z1886,Z5480,Z1886,Z1886⟩,⟨(R u52 Z2645 52),(R (R Z6482 u21 21) u85 85),(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3533,Z7390,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3813,Z7581,(R u1 Z212 1)⟩,⟨Z1327,Z5101,Z1327,Z1327⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨Z2991,(R (R (R Z6828 u4 4) u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z557,Z4361,Z7765,Z557⟩,⟨Z1498,Z5211,Z1498,Z1498⟩,⟨(R u112 Z2269 112),Z5951,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3180,Z7060,Z3180,Z3180⟩⟩,⟨⟨Z761,Z4799,Z761,Z761⟩,⟨(R u32 Z1642 32),Z5339,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z6294,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3394,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z1139,Z4973,Z1139,Z1139⟩,⟨Z1931,Z5547,Z1931,Z1931⟩,⟨Z2742,Z6616,Z2742,Z2742⟩,⟨Z3613,Z7422,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3855,(R (R Z7640 u21 21) u85 85),(R u66 Z292 66)⟩,⟨Z1374,Z5136,Z1374,Z1374⟩,⟨Z2151,Z5780,Z2151,Z2151⟩,⟨Z3031,Z6888,Z3031,Z3031⟩⟩,⟨⟨(R Z617 u74 74),Z4637,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1523 32),Z5252,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2310,Z6042,Z2310,Z2310⟩,⟨Z3232,(R (R Z7113 u21 21) u85 85),Z3232,Z3232⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4868,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z5376,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),Z6388,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3433,(R Z7275 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z1181,Z5029,Z1181,Z1181⟩,⟨Z1962,Z5577,Z1962,Z1962⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z6732 u4 4),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3645,Z7452,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3876,(R (R Z7668 u21 21) u85 85),(R (R Z352 u67 67) u69 69)⟩,⟨Z1405,Z5153,Z1405,Z1405⟩,⟨(R Z2186 u74 74),Z5831,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3099 u116 116),Z6948,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z654,Z4739,Z654,Z654⟩,⟨(R u96 Z1561 96),Z5271,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2336,Z6118,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7163,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z936,Z4909,Z936,Z936⟩,⟨Z1818,Z5404,Z1818,Z1818⟩,⟨(R u112 Z2477 112),(R (R Z6454 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3467,(R (R Z7336 u21 21) u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u32 Z1212 32),Z5058,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1997,Z5669,Z1997,Z1997⟩,⟨(R u115 Z2819 115),(R (R Z6761 u4 4) u74 74),(R u115 Z2819 115),(R u115 Z2819 115)⟩,⟨Z3701,(R (R Z7502 u21 21) u85 85),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z181 66),Z3764,Z7565,(R u66 Z181 66)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5082,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2048 48),Z5720,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2892 u116 116),(R (R (R Z6806 u4 4) u21 21) u85 85),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4221,Z7715,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5185,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2239 u99 99),Z5863,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3135,Z7033,Z3135,Z3135⟩⟩,⟨⟨(R Z720 u74 74),Z4773,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1606 96),Z5309,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),Z6244,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,(R Z7212 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R Z1037 u116 116),Z4935,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1893 u33 33),Z5508,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),(R (R Z6489 u21 21) u85 85),(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,⟨Z3542,(R (R Z7399 u21 21) u85 85),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z261,Z3825,Z7595,Z261⟩,⟨Z1340,Z5108,Z1340,Z1340⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5760,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6841 u4 4),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4409,Z7811,(R (R Z562 u67 67) u73 73)⟩,⟨Z1505,Z5224,Z1505,Z1505⟩,⟨(R u112 Z2279 112),(R Z5970 u4 4),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3189,(R (R Z7070 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z768,Z4816,Z768,Z768⟩,⟨(R u96 Z1646 96),Z5357,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3412,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3412,Z3412⟩⟩,⟨⟨(R Z1143 u85 85),Z4995,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1943,Z5560,Z1943,Z1943⟩,⟨Z2749,Z6675,Z2749,Z2749⟩,⟨Z3617,(R (R Z7427 u21 21) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z308,Z3860,(R (R Z7645 u21 21) u85 85),Z308⟩,⟨Z1385,Z5140,Z1385,Z1385⟩,⟨Z2159,Z5787,Z2159,Z2159⟩,⟨Z3035,(R Z6903 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z626,Z4661,Z626,Z626⟩,⟨(R u32 Z1533 32),Z5258,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,Z6062,Z2314,Z2314⟩,⟨Z3236,(R (R Z7117 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4877,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5380,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z6400,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3439,(R Z7284 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z1194,Z5035,Z1194,Z1194⟩,⟨Z1970,Z5586,Z1970,Z1970⟩,⟨Z2790,(R Z6737 u4 4),Z2790,Z2790⟩,⟨Z3661,Z7482,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z3880,(R (R Z7672 u21 21) u85 85),(R Z378 u4 4)⟩,⟨Z1409,Z5160,Z1409,Z1409⟩,⟨(R u35 Z2191 35),Z5836,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R Z3104 u116 116),Z6961,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z668 u69 69),Z4744,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1574 32),Z5285,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2340,Z6138,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7178 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4913,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5408,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u112 Z2481 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3493,(R (R Z7341 u21 21) u85 85),Z3493,Z3493⟩⟩,⟨⟨(R u32 Z1219 32),Z5062,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2018,Z5681,Z2018,Z2018⟩,⟨Z2823,(R Z6766 u4 4),Z2823,Z2823⟩,⟨Z3707,(R (R Z7508 u21 21) u85 85),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3719,Z7524,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u96 Z1236 96),Z5067,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2026 u99 99),Z5692,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R Z2837 u117 117),(R Z6777 u4 4),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z385,Z3885,(R (R Z7682 u21 21) u85 85),Z385⟩,⟨(R u32 Z1424 32),Z5170,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2205,Z5842,Z2205,Z2205⟩,⟨Z3113,(R (R Z6974 u21 21) u85 85),Z3113,Z3113⟩⟩,⟨⟨Z677,Z4754,Z677,Z677⟩,⟨(R u32 Z1579 32),Z5292,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2345,(R Z6174 u74 74),Z2345,Z2345⟩,⟨Z3319,(R Z7189 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4919,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1873,Z5415,Z1873,Z1873⟩,⟨(R u112 Z2487 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3501,Z7360,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z187,Z3773,(R (R Z7571 u21 21) u85 85),Z187⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5093,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2065 112),Z5733,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z6819 u4 4) u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z522,Z4285,Z7730,Z522⟩,⟨Z1473,Z5196,Z1473,Z1473⟩,⟨(R u48 Z2247 48),Z5870,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3155 u117 117),(R Z7043 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z736,Z4779,Z736,Z736⟩,⟨(R u32 Z1629 32),Z5332,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z6252,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3375,(R Z7219 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z1095,Z4950,Z1095,Z1095⟩,⟨(R (R Z1918 u97 97) u117 117),Z5537,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 Z2686 49),Z6532,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3560,Z7410,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3832,Z7616,(R Z272 u2 2)⟩,⟨(R Z1356 u74 74),Z5116,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5768,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3009,(R Z6859 u4 4),Z3009,Z3009⟩⟩,⟨⟨(R Z590 u4 4),Z4541,Z7831,(R Z590 u4 4)⟩,⟨Z1515,Z5234,Z1515,Z1515⟩,⟨(R u112 Z2287 112),(R (R (R Z5983 u4 4) u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3206,(R (R Z7083 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z775,Z4848,Z775,Z775⟩,⟨(R u96 Z1651 96),Z5363,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),Z6347,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3420,(R Z7241 u74 74),Z3420,Z3420⟩⟩,⟨⟨Z1148,Z5002,Z1148,Z1148⟩,⟨Z1954,Z5566,Z1954,Z1954⟩,⟨Z2774,Z6702,Z2774,Z2774⟩,⟨Z3633,(R (R Z7433 u21 21) u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3868,(R (R Z7651 u21 21) u85 85),(R Z326 u3 3)⟩,⟨Z1397,Z5145,Z1397,Z1397⟩,⟨Z2168,Z5817,Z2168,Z2168⟩,⟨(R Z3048 u121 121),Z6922,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z634,Z4717,Z634,Z634⟩,⟨(R u96 Z1548 96),Z5263,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,Z6090,Z2327,Z2327⟩,⟨Z3252,Z7125,Z3252,Z3252⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4892,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5393,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2466 48),Z6424,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3452,Z7306,Z3452,Z3452⟩⟩,⟨⟨Z1199,Z5043,Z1199,Z1199⟩,⟨Z1977,Z5651,Z1977,Z1977⟩,⟨Z2803,(R (R Z6749 u4 4) u74 74),Z2803,Z2803⟩,⟨Z3670,Z7488,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3756,Z7539,(R u66 (R u65 Z67 65) 66)⟩,⟨(R u96 Z1245 96),Z5071,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),Z5702,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2870,(R Z6783 u4 4),Z2870,Z2870⟩⟩,⟨⟨Z404,Z4017,(R (R Z7686 u21 21) u85 85),Z404⟩,⟨(R u32 Z1431 32),Z5177,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2219,Z5851,Z2219,Z2219⟩,⟨Z3120,(R (R Z6979 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨Z694,Z4761,Z694,Z694⟩,⟨(R u96 Z1599 96),Z5301,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3323,(R Z7200 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u52 Z993 52),Z4926,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1880,Z5453,Z1880,Z1880⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R Z6477 u21 21) u85 85),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3510,Z7379,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3799,(R (R Z7576 u21 21) u85 85),(R u1 Z201 1)⟩,⟨Z1315,Z5097,Z1315,Z1315⟩,⟨(R u112 Z2073 112),Z5745,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R (R (R Z6825 u4 4) u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4309,Z7751,(R (R Z538 u3 3) u9 9)⟩,⟨Z1485,Z5203,Z1485,Z1485⟩,⟨(R u48 Z2255 48),(R Z5887 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3163,(R Z7050 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z740,Z4793,Z740,Z740⟩,⟨(R u32 Z1636 32),Z5336,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2390 112),Z6278,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3385,(R Z7224 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z1121,Z4969,Z1121,Z1121⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5541,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2698 49),Z6602,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3579,Z7418,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z289,Z3849,(R (R Z7636 u21 21) u85 85),Z289⟩,⟨Z1360,Z5131,Z1360,Z1360⟩,⟨Z2144,Z5776,Z2144,Z2144⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6868 u4 4),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4605,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1520 32),Z5248,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2304,(R Z6012 u4 4),Z2304,Z2304⟩,⟨Z3211,(R (R Z7108 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4862,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z5370,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R (R Z6355 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3428,(R Z7250 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R Z1172 u21 21),Z5015,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1958,Z5574,Z1958,Z1958⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6726 u4 4),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3641,Z7443,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3873,(R (R Z7664 u21 21) u85 85),(R (R Z348 u67 67) u69 69)⟩,⟨Z1401,Z5150,Z1401,Z1401⟩,⟨Z2183,Z5826,Z2183,Z2183⟩,⟨Z3075,(R (R Z6934 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R Z641 u9 9),Z4735,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1558 96),Z5267,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,(R Z6102 u74 74),Z2333,Z2333⟩,⟨Z3262,Z7135,Z3262,Z3262⟩⟩,⟨⟨(R u66 Z923 66),Z4904,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5397,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2474 112),(R (R Z6451 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3460,(R (R Z7332 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u32 Z1206 32),Z5053,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1992,Z5660,Z1992,Z1992⟩,⟨(R Z2810 u51 51),(R (R Z6753 u4 4) u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3679,Z7494,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z3761,Z7549,(R u66 Z178 66)⟩,⟨Z1255,Z5078,Z1255,Z1255⟩,⟨(R u48 Z2044 48),Z5712,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2888 u116 116),(R Z6798 u4 4),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z475,Z4177,Z7695,Z475⟩,⟨(R u96 Z1445 96),Z5182,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2236 u99 99),Z5859,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3127 u57 57),Z6989,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z706,Z4766,Z706,Z706⟩,⟨(R u96 Z1603 96),Z5305,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R Z6224 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3327,(R Z7205 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z1018,Z4931,Z1018,Z1018⟩,⟨Z1887,Z5488,Z1887,Z1887⟩,⟨(R u52 Z2646 52),(R (R Z6484 u21 21) u85 85),(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3534,Z7393,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z247,Z3820,Z7583,Z247⟩,⟨Z1335,Z5104,Z1335,Z1335⟩,⟨Z2084,Z5751,Z2084,Z2084⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6829 u4 4),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4389,Z7766,(R (R Z559 u67 67) u73 73)⟩,⟨Z1499,Z5213,Z1499,Z1499⟩,⟨(R u112 Z2273 112),(R Z5956 u4 4),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,Z7061,Z3181,Z3181⟩⟩,⟨⟨Z764,Z4805,Z764,Z764⟩,⟨(R u96 Z1643 96),Z5352,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),Z6298,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3395,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z1140,Z4975,Z1140,Z1140⟩,⟨Z1934,Z5548,Z1934,Z1934⟩,⟨Z2743,Z6618,Z2743,Z2743⟩,⟨Z3614,(R (R Z7423 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z293,Z3856,(R (R Z7641 u21 21) u85 85),Z293⟩,⟨Z1375,Z5137,Z1375,Z1375⟩,⟨Z2154,Z5784,Z2154,Z2154⟩,⟨Z3032,(R (R Z6889 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z618,Z4645,Z618,Z618⟩,⟨(R u32 Z1530 32),Z5253,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2311,(R (R Z6053 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3233,(R (R Z7114 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4870,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z5377,Z1712,Z1712⟩,⟨(R u112 Z2436 112),Z6392,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3434,(R Z7276 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z1184,Z5030,Z1184,Z1184⟩,⟨Z1966,Z5581,Z1966,Z1966⟩,⟨(R Z2786 u114 114),(R Z6734 u4 4),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3647,Z7467,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z353,Z3877,(R (R Z7669 u21 21) u85 85),Z353⟩,⟨Z1406,Z5155,Z1406,Z1406⟩,⟨(R Z2187 u74 74),Z5832,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3100 u116 116),Z6949,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z660,Z4741,Z660,Z660⟩,⟨Z1570,Z5273,Z1570,Z1570⟩,⟨Z2337,(R (R Z6121 u21 21) u85 85),Z2337,Z2337⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7167,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z941,Z4910,Z941,Z941⟩,⟨(R u52 (R u35 Z1821 35) 52),Z5405,(R u52 (R u35 Z1821 35) 52),(R u52 (R u35 Z1821 35) 52)⟩,⟨(R u112 Z2478 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3488,(R (R Z7338 u21 21) u85 85),Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1215 32),Z5059,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2006,Z5671,Z2006,Z2006⟩,⟨(R u115 Z2820 115),(R (R Z6762 u4 4) u74 74),(R u115 Z2820 115),(R u115 Z2820 115)⟩,⟨Z3703,(R (R Z7504 u21 21) u85 85),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z182 66),Z3765,Z7566,(R u66 Z182 66)⟩,⟨Z1281,Z5083,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z5727,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,(R Z6807 u4 4),Z2946,Z2946⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4241,Z7717,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5186,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2240 u99 99),Z5865,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3141,(R Z7039 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z721,Z4774,Z721,Z721⟩,⟨(R u96 Z1607 96),Z5311,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,(R Z7213 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R Z1038 u116 116),Z4936,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1894 u33 33),Z5521,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R (R Z6490 u21 21) u85 85),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,⟨Z3543,Z7401,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z262,Z3826,Z7610,Z262⟩,⟨Z1342,Z5109,Z1342,Z1342⟩,⟨Z2110,Z5761,Z2110,Z2110⟩,⟨(R Z2998 u114 114),(R Z6844 u4 4),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4417,Z7814,(R (R Z564 u67 67) u73 73)⟩,⟨Z1508,Z5225,Z1508,Z1508⟩,⟨(R u112 Z2280 112),(R Z5978 u4 4),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3192,Z7072,Z3192,Z3192⟩⟩,⟨⟨Z771,Z4819,Z771,Z771⟩,⟨(R u96 Z1647 96),Z5359,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),Z6318,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3413,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3413,Z3413⟩⟩,⟨⟨(R Z1144 u85 85),Z4996,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1948,Z5562,Z1948,Z1948⟩,⟨Z2750,Z6676,Z2750,Z2750⟩,⟨Z3618,(R (R Z7429 u21 21) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z309,Z3861,(R (R Z7647 u21 21) u85 85),Z309⟩,⟨Z1388,Z5141,Z1388,Z1388⟩,⟨Z2162,Z5808,Z2162,Z2162⟩,⟨(R u115 Z3042 115),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z627,Z4681,Z627,Z627⟩,⟨(R u32 Z1534 32),Z5259,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2315,Z6064,Z2315,Z2315⟩,⟨Z3248,Z7118,Z3248,Z3248⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4883,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5381,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3441,(R Z7290 u74 74),Z3441,Z3441⟩⟩,⟨⟨(R Z1195 u85 85),Z5036,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1971,Z5597,Z1971,Z1971⟩,⟨Z2795,(R Z6738 u4 4),Z2795,Z2795⟩,⟨Z3663,Z7484,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z3881,(R (R Z7678 u21 21) u85 85),(R Z379 u4 4)⟩,⟨Z1411,Z5164,Z1411,Z1411⟩,⟨Z2193,Z5837,Z2193,Z2193⟩,⟨Z3105,Z6964,Z3105,Z3105⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4745,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),Z5286,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2341,Z6142,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7181 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z967,Z4914,Z967,Z967⟩,⟨(R (R Z1868 u99 99) u116 116),Z5409,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u112 Z2482 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3495,(R (R Z7342 u21 21) u85 85),Z3495,Z3495⟩⟩,⟨⟨(R u32 Z1221 32),Z5063,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2019,Z5683,Z2019,Z2019⟩,⟨(R u115 Z2830 115),(R (R (R Z6767 u4 4) u21 21) u85 85),(R u115 Z2830 115),(R u115 Z2830 115)⟩,⟨Z3708,(R (R Z7509 u21 21) u85 85),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3724,Z7527,(R u66 (R u65 Z62 65) 66)⟩,⟨(R u96 Z1238 96),Z5068,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2027,Z5694,Z2027,Z2027⟩,⟨(R u52 Z2841 52),(R Z6779 u4 4),(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨Z386,Z3886,(R (R Z7683 u21 21) u85 85),Z386⟩,⟨(R u32 Z1425 32),Z5172,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u35 Z2209 35),Z5843,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3114,(R (R Z6975 u21 21) u85 85),Z3114,Z3114⟩⟩,⟨⟨Z678,Z4757,Z678,Z678⟩,⟨(R u32 Z1580 32),Z5293,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),(R Z6176 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z989,Z4920,Z989,Z989⟩,⟨Z1874,Z5416,Z1874,Z1874⟩,⟨(R u49 Z2501 49),(R (R Z6473 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3503,Z7373,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3774,(R (R Z7573 u21 21) u85 85),(R Z192 u67 67)⟩,⟨Z1307,Z5094,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z5738,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z6821 u4 4) u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z531,Z4289,Z7744,Z531⟩,⟨Z1476,Z5197,Z1476,Z1476⟩,⟨(R u48 Z2249 48),Z5871,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7045 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z737,Z4789,Z737,Z737⟩,⟨(R u32 Z1631 32),Z5333,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2387 112),Z6262,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3378,(R Z7220 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z1114,Z4951,Z1114,Z1114⟩,⟨(R (R Z1919 u69 69) u97 97),Z5538,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u49 Z2687 49),Z6538,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3561,(R (R Z7411 u21 21) u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3842,Z7630,(R u66 Z284 66)⟩,⟨(R Z1357 u74 74),Z5122,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2136,Z5770,Z2136,Z2136⟩,⟨Z3018,(R Z6861 u4 4),Z3018,Z3018⟩⟩,⟨⟨(R Z591 u4 4),Z4565,Z7845,(R Z591 u4 4)⟩,⟨(R Z1516 u85 85),Z5236,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2292,(R Z5992 u4 4),Z2292,Z2292⟩,⟨Z3207,(R (R Z7095 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z777,Z4854,Z777,Z777⟩,⟨(R u96 Z1652 96),Z5366,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z6348,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3422,(R Z7243 u74 74),Z3422,Z3422⟩⟩,⟨⟨Z1155,Z5007,Z1155,Z1155⟩,⟨Z1955,Z5570,Z1955,Z1955⟩,⟨Z2775,(R (R (R Z6719 u4 4) u21 21) u85 85),Z2775,Z2775⟩,⟨Z3635,Z7434,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z334,Z3869,(R (R Z7660 u21 21) u85 85),Z334⟩,⟨Z1398,Z5146,Z1398,Z1398⟩,⟨Z2170,Z5819,Z2170,Z2170⟩,⟨Z3052,Z6925,Z3052,Z3052⟩⟩,⟨⟨Z638,Z4725,Z638,Z638⟩,⟨(R u96 Z1549 96),Z5264,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2328,Z6092,Z2328,Z2328⟩,⟨Z3258,Z7126,Z3258,Z3258⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4899,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u35 Z1770 35),Z5394,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u48 Z2471 48),Z6444,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3455,(R (R Z7308 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨(R Z1200 u85 85),Z5045,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u35 Z1984 35),Z5657,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2807,(R (R Z6750 u4 4) u74 74),Z2807,Z2807⟩,⟨Z3672,(R (R Z7489 u21 21) u85 85),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3758,Z7543,(R u66 (R u65 Z68 65) 66)⟩,⟨(R u96 Z1247 96),Z5072,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z5704,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2876,(R Z6789 u4 4),Z2876,Z2876⟩⟩,⟨⟨Z405,Z4037,(R (R Z7687 u21 21) u85 85),Z405⟩,⟨(R u32 Z1432 32),Z5178,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2225,Z5852,Z2225,Z2225⟩,⟨Z3121,(R (R Z6980 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z695,Z4762,Z695,Z695⟩,⟨(R u96 Z1600 96),Z5302,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3324,(R Z7201 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R Z1010 u4 4),Z4927,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1881,Z5459,Z1881,Z1881⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z6478 u21 21) u85 85),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3528,Z7380,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3800,(R (R Z7577 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z1316,Z5098,Z1316,Z1316⟩,⟨(R u112 Z2074 112),Z5746,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,(R (R (R Z6826 u4 4) u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z545,Z4333,Z7752,Z545⟩,⟨Z1489,Z5205,Z1489,Z1489⟩,⟨(R u48 Z2260 48),(R (R Z5907 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3165,(R (R Z7056 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z743,Z4796,Z743,Z743⟩,⟨(R u32 Z1638 32),Z5337,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2401,Z6288,Z2401,Z2401⟩,⟨Z3392,(R Z7225 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z1134,Z4971,Z1134,Z1134⟩,⟨Z1924,Z5543,Z1924,Z1924⟩,⟨Z2734,Z6610,Z2734,Z2734⟩,⟨Z3589,Z7419,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3852,(R (R Z7638 u21 21) u85 85),(R u66 Z290 66)⟩,⟨Z1362,Z5132,Z1362,Z1362⟩,⟨Z2145,Z5777,Z2145,Z2145⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6879 u4 4),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4613,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1521 32),Z5250,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2305,(R Z6020 u4 4),Z2305,Z2305⟩,⟨Z3222,(R (R Z7110 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4864,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z5372,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R (R Z6356 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3430,(R Z7255 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z1173,Z5017,Z1173,Z1173⟩,⟨Z1959,Z5575,Z1959,Z1959⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6727 u4 4),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3642,Z7449,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3874,(R (R Z7665 u21 21) u85 85),(R (R Z349 u67 67) u69 69)⟩,⟨Z1402,Z5151,Z1402,Z1402⟩,⟨(R Z2184 u74 74),Z5827,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3081,Z6942,Z3081,Z3081⟩⟩,⟨⟨(R Z643 u9 9),Z4736,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1559 96),Z5269,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2334,Z6110,Z2334,Z2334⟩,⟨Z3264,Z7145,Z3264,Z3264⟩⟩,⟨⟨(R u66 Z926 66),Z4906,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5401,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2475 112),(R (R Z6452 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3463,(R (R Z7333 u21 21) u85 85),Z3463,Z3463⟩⟩,⟨⟨(R u32 Z1209 32),Z5056,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1993,Z5666,Z1993,Z1993⟩,⟨(R Z2813 u51 51),(R (R Z6757 u4 4) u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3697,Z7498,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z3762,Z7550,(R u66 Z179 66)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5080,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2045 48),Z5713,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2890,(R Z6799 u4 4),Z2890,Z2890⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4197,Z7696,(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5183,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2237 u99 99),Z5861,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3130 u57 57),Z6993,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4767,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1604 96),Z5306,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R Z6226 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,(R Z7207 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z1021,Z4932,Z1021,Z1021⟩,⟨Z1891,Z5497,Z1891,Z1891⟩,⟨(R u52 Z2647 52),(R (R Z6486 u21 21) u85 85),(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3536,Z7394,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z255,Z3821,Z7590,Z255⟩,⟨Z1337,Z5105,Z1337,Z1337⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5752,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6836 u4 4),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4397,Z7768,(R (R Z560 u67 67) u73 73)⟩,⟨Z1502,Z5217,Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R Z5958 u4 4),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,Z7064,Z3182,Z3182⟩⟩,⟨⟨Z765,Z4807,Z765,Z765⟩,⟨(R u96 Z1644 96),Z5353,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3397,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z1141,Z4992,Z1141,Z1141⟩,⟨Z1937,Z5550,Z1937,Z1937⟩,⟨Z2744,Z6622,Z2744,Z2744⟩,⟨Z3615,(R (R Z7424 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3858,(R (R Z7642 u21 21) u85 85),(R Z297 u69 69)⟩,⟨Z1376,Z5138,Z1376,Z1376⟩,⟨Z2156,Z5785,Z2156,Z2156⟩,⟨(R u115 Z3033 115),Z6891,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z621,Z4649,Z621,Z621⟩,⟨(R u32 Z1531 32),Z5256,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,(R (R Z6054 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3234,(R (R Z7115 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4875,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z5378,Z1723,Z1723⟩,⟨(R u112 Z2437 112),Z6394,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3436,(R Z7277 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z1191,Z5032,Z1191,Z1191⟩,⟨Z1967,Z5582,Z1967,Z1967⟩,⟨Z2787,(R Z6735 u4 4),Z2787,Z2787⟩,⟨Z3649,Z7470,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z374 u4 4),Z3878,(R (R Z7670 u21 21) u85 85),(R Z374 u4 4)⟩,⟨Z1407,Z5156,Z1407,Z1407⟩,⟨(R Z2188 u74 74),Z5833,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3101,Z6956,Z3101,Z3101⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4742,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1572,Z5274,Z1572,Z1572⟩,⟨Z2338,(R (R Z6122 u21 21) u85 85),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7168,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4911,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1865 u99 99) u116 116),Z5406,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u112 Z2479 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3489,(R (R Z7339 u21 21) u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1216 32),Z5060,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2007,Z5679,Z2007,Z2007⟩,⟨Z2821,(R (R Z6763 u4 4) u74 74),Z2821,Z2821⟩,⟨Z3704,(R (R Z7505 u21 21) u85 85),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z183 66),Z3767,(R (R Z7567 u21 21) u85 85),(R u66 Z183 66)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5086,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2058 112),Z5728,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,(R Z6808 u4 4),Z2958,Z2958⟩⟩,⟨⟨Z512,Z4249,Z7723,Z512⟩,⟨(R u96 Z1457 96),Z5188,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2241 u99 99),Z5866,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3147,(R Z7040 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R Z723 u74 74),Z4775,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1608 96),Z5312,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R Z1039 u116 116),Z4940,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1896 u33 33),Z5524,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R (R Z6492 u21 21) u85 85),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,⟨Z3553,Z7403,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z263,Z3829,Z7613,Z263⟩,⟨Z1348,Z5110,Z1348,Z1348⟩,⟨(R (R Z2130 u97 97) u121 121),Z5764,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2999,(R Z6845 u4 4),Z2999,Z2999⟩⟩,⟨⟨Z565,Z4485,Z7815,Z565⟩,⟨Z1511,Z5228,Z1511,Z1511⟩,⟨(R u112 Z2281 112),(R Z5980 u4 4),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3193,Z7074,Z3193,Z3193⟩⟩,⟨⟨Z772,Z4842,Z772,Z772⟩,⟨(R u96 Z1648 96),Z5360,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),Z6334,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3415,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3415,Z3415⟩⟩,⟨⟨(R Z1145 u85 85),Z4998,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1950,Z5563,Z1950,Z1950⟩,⟨Z2754,Z6686,Z2754,Z2754⟩,⟨Z3619,(R (R Z7430 u21 21) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z310,Z3863,(R (R Z7648 u21 21) u85 85),Z310⟩,⟨Z1389,Z5142,Z1389,Z1389⟩,⟨Z2164,Z5813,Z2164,Z2164⟩,⟨(R u115 Z3043 115),(R Z6906 u74 74),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z628,Z4689,Z628,Z628⟩,⟨(R u32 Z1535 32),Z5260,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2316,Z6082,Z2316,Z2316⟩,⟨Z3249,Z7120,Z3249,Z3249⟩⟩,⟨⟨Z883,Z4885,Z883,Z883⟩,⟨Z1749,Z5389,Z1749,Z1749⟩,⟨(R u48 Z2461 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3445,(R (R Z7295 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R Z1196 u85 85),Z5038,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1972,Z5603,Z1972,Z1972⟩,⟨Z2796,(R Z6744 u4 4),Z2796,Z2796⟩,⟨Z3665,Z7485,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z380,Z3882,(R (R Z7679 u21 21) u85 85),Z380⟩,⟨(R u32 Z1414 32),Z5166,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u35 Z2200 35),Z5839,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3107,Z6966,Z3107,Z3107⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4749,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z5287,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2342,Z6158,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7184 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u115 Z969 115),Z4915,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5412,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u112 Z2483 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3496,Z7355,Z3496,Z3496⟩⟩,⟨⟨(R u96 Z1229 96),Z5064,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2023,Z5685,Z2023,Z2023⟩,⟨(R u115 Z2831 115),(R Z6769 u4 4),(R u115 Z2831 115),(R u115 Z2831 115)⟩,⟨Z3710,(R (R Z7510 u21 21) u85 85),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3733,Z7528,(R u66 (R u65 Z64 65) 66)⟩,⟨(R u96 Z1241 96),Z5069,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2028 u99 99),Z5695,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2864,(R Z6780 u4 4),Z2864,Z2864⟩⟩,⟨⟨Z389,Z3981,(R (R Z7684 u21 21) u85 85),Z389⟩,⟨(R u32 Z1426 32),Z5173,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2212,Z5848,Z2212,Z2212⟩,⟨Z3115,(R (R Z6977 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z679,Z4758,Z679,Z679⟩,⟨(R u32 Z1581 32),Z5294,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R Z6182 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3321,(R Z7191 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z990,Z4921,Z990,Z990⟩,⟨Z1875,Z5417,Z1875,Z1875⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6474 u21 21) u85 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3505,Z7376,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3793,(R (R Z7574 u21 21) u85 85),(R u1 Z195 1)⟩,⟨Z1309,Z5095,Z1309,Z1309⟩,⟨(R u112 Z2070 112),Z5743,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z6822 u4 4) u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z535 u9 9),Z4297,Z7746,(R Z535 u9 9)⟩,⟨Z1479,Z5201,Z1479,Z1479⟩,⟨(R u48 Z2253 48),Z5879,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7048 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z738,Z4791,Z738,Z738⟩,⟨(R u32 Z1632 32),Z5334,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2388 112),Z6268,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3380,(R Z7222 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z1115,Z4957,Z1115,Z1115⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5539,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2692 49),Z6556,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3572,Z7413,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3847,(R (R Z7633 u21 21) u85 85),(R u66 Z286 66)⟩,⟨(R Z1358 u74 74),Z5127,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2140,Z5772,Z2140,Z2140⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6865 u4 4),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z600,Z4577,Z600,Z600⟩,⟨(R Z1517 u85 85),Z5242,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2295,(R Z5998 u4 4),Z2295,Z2295⟩,⟨Z3208,Z7099,Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4860,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z5368,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),(R (R Z6353 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3424,(R Z7245 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z1166,Z5013,Z1166,Z1166⟩,⟨Z1956,Z5571,Z1956,Z1956⟩,⟨Z2776,(R Z6721 u4 4),Z2776,Z2776⟩,⟨Z3637,Z7441,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z346,Z3870,(R (R Z7662 u21 21) u85 85),Z346⟩,⟨Z1399,Z5147,Z1399,Z1399⟩,⟨Z2176,Z5824,Z2176,Z2176⟩,⟨(R u52 Z3054 52),Z6930,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R Z639 u9 9),Z4733,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1556 96),Z5265,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2330,Z6094,Z2330,Z2330⟩,⟨Z3260,Z7129,Z3260,Z3260⟩⟩,⟨⟨Z920,Z4900,Z920,Z920⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5395,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u112 Z2472 112),(R (R Z6449 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3456,(R (R Z7320 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z1201,Z5046,Z1201,Z1201⟩,⟨(R u35 Z1989 35),Z5658,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R Z2808 u51 51),(R (R Z6751 u4 4) u74 74),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3675,Z7490,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3759,Z7544,(R u66 (R u65 Z71 65) 66)⟩,⟨Z1250,Z5076,Z1250,Z1250⟩,⟨(R u48 Z2039 48),Z5706,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2882,(R (R (R Z6794 u4 4) u21 21) u85 85),Z2882,Z2882⟩⟩,⟨⟨Z471,Z4109,Z7690,Z471⟩,⟨(R u96 Z1440 96),Z5179,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,Z5857,Z2228,Z2228⟩,⟨Z3125,(R (R Z6981 u21 21) u85 85),Z3125,Z3125⟩⟩,⟨⟨Z697,Z4763,Z697,Z697⟩,⟨(R u96 Z1601 96),Z5303,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R Z6202 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3325,(R Z7202 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z1016,Z4929,Z1016,Z1016⟩,⟨Z1885,Z5473,Z1885,Z1885⟩,⟨(R (R u115 (R Z2626 u99 99) 115) u116 116),(R (R Z6480 u21 21) u85 85),(R (R u115 (R Z2626 u99 99) 115) u116 116),(R (R u115 (R Z2626 u99 99) 115) u116 116)⟩,⟨Z3531,Z7381,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3810,Z7578,(R u1 Z207 1)⟩,⟨Z1317,Z5100,Z1317,Z1317⟩,⟨(R u112 Z2076 112),Z5747,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,(R (R (R Z6827 u4 4) u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z548,Z4353,Z7763,Z548⟩,⟨(R Z1490 u21 21),Z5206,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2261 48),Z5923,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3179,Z7058,Z3179,Z3179⟩⟩,⟨⟨Z749,Z4797,Z749,Z749⟩,⟨(R u32 Z1640 32),Z5338,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),Z6290,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3393,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z1137,Z4972,Z1137,Z1137⟩,⟨Z1930,Z5544,Z1930,Z1930⟩,⟨Z2736,Z6614,Z2736,Z2736⟩,⟨Z3594,Z7421,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3854,(R (R Z7639 u21 21) u85 85),(R u66 Z291 66)⟩,⟨Z1371,Z5133,Z1371,Z1371⟩,⟨Z2146,Z5778,Z2146,Z2146⟩,⟨(R u115 Z3030 115),(R Z6881 u4 4),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z616,Z4633,Z616,Z616⟩,⟨(R u32 Z1522 32),Z5251,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2308,Z6030,Z2308,Z2308⟩,⟨Z3226,(R (R Z7111 u21 21) u85 85),Z3226,Z3226⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4865,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z5374,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),Z6370,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3432,(R Z7274 u74 74),Z3432,Z3432⟩⟩,⟨⟨Z1180,Z5019,Z1180,Z1180⟩,⟨Z1960,Z5576,Z1960,Z1960⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6731 u4 4) u74 74),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3644,Z7451,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3875,(R (R Z7666 u21 21) u85 85),(R Z350 u69 69)⟩,⟨Z1403,Z5152,Z1403,Z1403⟩,⟨(R Z2185 u74 74),Z5830,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3094,(R (R Z6947 u21 21) u85 85),Z3094,Z3094⟩⟩,⟨⟨(R Z644 u9 9),Z4737,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1560 96),Z5270,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,Z6114,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7156,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4907,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5402,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2476 112),(R (R Z6453 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3465,(R (R Z7335 u21 21) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u32 Z1210 32),Z5057,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u35 Z1996 35),Z5668,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u115 Z2818 115),(R (R Z6760 u4 4) u74 74),(R u115 Z2818 115),(R u115 Z2818 115)⟩,⟨Z3699,(R (R Z7501 u21 21) u85 85),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z180 66),Z3763,Z7551,(R u66 Z180 66)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5081,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2047 48),Z5714,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2891 u116 116),(R Z6804 u4 4),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4205,Z7713,(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5184,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2238,Z5862,Z2238,Z2238⟩,⟨(R Z3131 u57 57),Z7020,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4769,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1605 96),Z5308,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R Z6230 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,(R Z7208 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z1023,Z4933,Z1023,Z1023⟩,⟨(R Z1892 u33 33),Z5505,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u52 Z2648 52),(R (R Z6488 u21 21) u85 85),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3540,Z7398,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z257,Z3823,Z7594,Z257⟩,⟨Z1338,Z5107,Z1338,Z1338⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5753,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6840 u4 4),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z561 u73 73),Z4405,Z7808,(R Z561 u73 73)⟩,⟨Z1504,Z5220,Z1504,Z1504⟩,⟨(R u112 Z2275 112),(R (R Z5964 u4 4) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,Z7069,Z3184,Z3184⟩⟩,⟨⟨Z767,Z4812,Z767,Z767⟩,⟨(R u96 Z1645 96),Z5356,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3399,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R Z1142 u85 85),Z4994,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1942,Z5559,Z1942,Z1942⟩,⟨Z2748,Z6646,Z2748,Z2748⟩,⟨Z3616,(R (R Z7426 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z300,Z3859,(R (R Z7644 u21 21) u85 85),Z300⟩,⟨Z1380,Z5139,Z1380,Z1380⟩,⟨Z2157,Z5786,Z2157,Z2157⟩,⟨(R u115 Z3034 115),Z6899,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z622,Z4657,Z622,Z622⟩,⟨(R u32 Z1532 32),Z5257,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2313,(R (R Z6056 u21 21) u85 85),Z2313,Z2313⟩,⟨Z3235,(R (R Z7116 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4876,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5379,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z6398,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3437,(R Z7283 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z1193,Z5034,Z1193,Z1193⟩,⟨Z1969,Z5583,Z1969,Z1969⟩,⟨Z2789,(R (R (R Z6736 u4 4) u21 21) u85 85),Z2789,Z2789⟩,⟨Z3651,Z7472,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z377,Z3879,(R (R Z7671 u21 21) u85 85),Z377⟩,⟨Z1408,Z5157,Z1408,Z1408⟩,⟨Z2189,Z5834,Z2189,Z2189⟩,⟨(R Z3103 u116 116),(R (R Z6959 u21 21) u85 85),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4743,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z5280,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2339,(R (R Z6124 u21 21) u85 85),Z2339,Z2339⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4912,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1866 u99 99),Z5407,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2480 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3491,(R (R Z7340 u21 21) u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u32 Z1218 32),Z5061,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2013,Z5680,Z2013,Z2013⟩,⟨Z2822,(R Z6765 u4 4),Z2822,Z2822⟩,⟨Z3706,(R (R Z7507 u21 21) u85 85),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3769,(R (R Z7568 u21 21) u85 85),Z185⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5087,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2061 112),Z5730,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,(R Z6811 u4 4),Z2959,Z2959⟩⟩,⟨⟨Z518,Z4257,Z7724,Z518⟩,⟨(R u96 Z1458 96),Z5189,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z724,Z4777,Z724,Z724⟩,⟨(R u32 Z1627 32),Z5328,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),(R (R Z6247 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,(R Z7216 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R Z1040 u116 116),Z4946,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1897 u33 33),Z5525,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z6524,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,⟨Z3555,Z7404,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z267,Z3830,Z7614,Z267⟩,⟨(R Z1354 u74 74),Z5113,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5765,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3005,(R Z6846 u4 4),Z3005,Z3005⟩⟩,⟨⟨Z568,Z4497,Z7825,Z568⟩,⟨(R Z1513 u85 85),Z5229,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2285 112),(R (R (R Z5981 u4 4) u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3202,Z7078,Z3202,Z3202⟩⟩,⟨⟨Z773,Z4843,Z773,Z773⟩,⟨(R u96 Z1649 96),Z5361,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),Z6342,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3417,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3417,Z3417⟩⟩,⟨⟨(R Z1146 u85 85),Z5000,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1951,Z5564,Z1951,Z1951⟩,⟨(R Z2757 u50 50),Z6696,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3620,(R (R Z7431 u21 21) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z316,Z3864,(R (R Z7649 u21 21) u85 85),Z316⟩,⟨Z1390,Z5143,Z1390,Z1390⟩,⟨Z2165,Z5815,Z2165,Z2165⟩,⟨Z3044,(R Z6914 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z632,Z4709,Z632,Z632⟩,⟨(R u96 Z1546 96),Z5261,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2319,Z6084,Z2319,Z2319⟩,⟨Z3250,Z7123,Z3250,Z3250⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4887,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u66 Z1751 66),Z5390,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u48 Z2462 48),Z6408,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3446,Z7297,Z3446,Z3446⟩⟩,⟨⟨(R Z1197 u85 85),Z5040,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1974,Z5628,Z1974,Z1974⟩,⟨Z2797,(R Z6746 u4 4),Z2797,Z2797⟩,⟨Z3666,Z7486,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z382,Z3883,(R (R Z7680 u21 21) u85 85),Z382⟩,⟨(R u32 Z1418 32),Z5167,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u35 Z2203 35),Z5840,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3108,(R (R Z6971 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z671,Z4751,Z671,Z671⟩,⟨(R u32 Z1577 32),Z5289,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2343,Z6162,Z2343,Z2343⟩,⟨Z3317,(R Z7185 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u115 Z971 115),Z4916,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R Z1870 u116 116),Z5413,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2484 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3498,Z7358,Z3498,Z3498⟩⟩,⟨⟨(R u96 Z1232 96),Z5065,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2024 u99 99),Z5686,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u115 Z2832 115),(R Z6772 u4 4),(R u115 Z2832 115),(R u115 Z2832 115)⟩,⟨Z3713,(R (R Z7511 u21 21) u85 85),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32199 ok32199)
