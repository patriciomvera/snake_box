import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s20087 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 882780298319003656) (lf 1589410) (lf 1589410)) (node (lf 12416639145) (lf 111055640870948) (lf 12416639145) (lf 12416639145)) (lf 68727060930605) (lf 756694358065217564)) (node (node (lf 46732801187861) (lf 1125976880844193804) (lf 46732801187861) (lf 46732801187861)) (node (lf 516129) (lf 129749620244522) (lf 516129) (lf 516129)) (lf 1117028513516011702) (lf 1080956280485314600)) (node (node (lf 1368227) (lf 747678908983590932) (lf 1368227) (lf 1368227)) (node (lf 15906480325) (lf 8707809066472044118084) (lf 15906480325) (lf 15906480325)) (lf 3440925) (lf 900827140340645946)) (node (node (lf 3288719405) (lf 945840589646413850) (lf 3288719405) (lf 3288719405)) (lf 67626072694811) (lf 3408241) (lf 6862900443329807499280))) (node (node (node (lf 42333143965709) (lf 882780300735184904) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924949019) (lf 1126010965704917028) (lf 67623924949019) (lf 67623924949019)) (lf 140203907735759) (lf 927848736091652124)) (node (node (lf 10330573015638421438472) (lf 8707773006888699510796) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1613893) (lf 1062964968028782634) (lf 1613893) (lf 1613893)) (lf 140204578660539) (lf 963877534184423468)) (node (node (lf 57727112241189) (lf 1062930883168059412) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965261) (lf 8707809069770579001418) (lf 7583965261) (lf 7583965261)) (lf 3457325) (lf 954873085252239432)) (node (node (lf 16174686377) (lf 7748515301152875118618) (lf 16174686377) (lf 16174686377)) (lf 1794205) (lf 3441021) (lf 7822194193255813709854))) (node (node (node (lf 113810124972175) (lf 7231790286609372577804) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107757) (lf 1098969576328478758) (lf 8389107757) (lf 8389107757)) (lf 16175186096) (lf 878297595452440606)) (node (node (lf 120409073901723) (lf 9224119712466432475150) (lf 120409073901723) (lf 120409073901723)) (node (lf 117661570228418) (lf 909835981346619442) (lf 117661570228418) (lf 117661570228418)) (lf 139104664527037) (lf 1135002774548742190)) (node (node (lf 1417261) (lf 9224281845351552991252) (lf 1417261) (lf 1417261)) (lf 64327135158293) (lf 3260741) (lf 981897981551394894)) (node (node (lf 134702859460757) (lf 945840591123136538) (lf 134702859460757) (lf 134702859460757)) (lf 8523603999) (lf 837759150552727568) (lf 2818867233))) (node (node (node (lf 96766755192968) (lf 945832893064970252) (lf 96766755192968) (lf 96766755192968)) (node (lf 8523341883) (lf 8781541983078813581350) (lf 8523341883) (lf 8523341883)) (lf 139104933028021) (lf 878296496611885096)) (node (node (lf 12684861595) (lf 9002704743684521541652) (lf 12684861595) (lf 12684861595)) (node (lf 181425459019851) (lf 1062964968028782642) (lf 181425459019851) (lf 181425459019851)) (lf 3252619) (lf 1135006073083625524)) (node (node (lf 1433647) (lf 1098962979258662938) (lf 1433647) (lf 1433647)) (lf 135804116164807) (lf 3359063) (lf 1135026965952036954)) (node (node (lf 12819292327) (lf 91262820859940) (lf 12819292327) (lf 12819292327)) (lf 909417) (lf 756694357796782104) (lf 137447141163041)))) (node (node (node (node (lf 40134926082057) (lf 747672308289945608) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416622745) (lf 134148203626532) (lf 12416622745) (lf 12416622745)) (lf 1639378441399271468) (lf 783715955829489692)) (node (node (lf 98966516727957) (lf 76972793675788) (lf 98966516727957) (lf 98966516727957)) (node (lf 96718788214909369626001440) (lf 137447141163050) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 113643749955257345633878072) (lf 783720904101576748)) (node (node (lf 160532187676709) (lf 882786895388819476) (lf 160532187676709) (lf 160532187676709)) (node (lf 43435743043599) (lf 9224317900536851087428) (lf 43435743043599) (lf 43435743043599)) (lf 3359007) (lf 954865386523361338)) (node (node (lf 3288702993) (lf 1107970178647670810) (lf 3288702993) (lf 3288702993)) (lf 14698569931) (lf 3506545) (lf 8043492064049366286352))) (node (node (node (lf 112711552868493) (lf 9002956938666584981512) (lf 112711552868493) (lf 112711552868493)) (node (lf 104466222637210) (lf 1108000964973576228) (lf 104466222637210) (lf 104466222637210)) (lf 139654084813006) (lf 963877533110681628)) (node (node (lf 10268876937) (lf 8707809035685718540300) (lf 10268876937) (lf 10268876937)) (node (lf 178126521466949) (lf 1099008059235991594) (lf 178126521466949) (lf 178126521466949)) (lf 1144052310303523002) (lf 1116987276527599660)) (node (node (lf 89464347826477860678582280) (lf 7453367392674450538516) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965201) (lf 9224434997425697816650) (lf 7583965201) (lf 7583965201)) (lf 3424565) (lf 1080973874818842696)) (node (node (lf 1378133375436881971) (lf 9224254827052323602458) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 2072781) (lf 3359103) (lf 76974471331852))) (node (node (node (lf 113261375783055) (lf 9224038646573628030988) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685107357) (lf 909818389160411174) (lf 12685107357) (lf 12685107357)) (lf 16443662547) (lf 900809546275553310)) (node (node (lf 119859250970779) (lf 945833994053369870) (lf 119859250970779) (lf 119859250970779)) (node (lf 57729259987013) (lf 1071965570347876402) (lf 57729259987013) (lf 57729259987013)) (lf 115457138711704186634616894) (lf 900818892459933748)) (node (node (lf 59926403964965) (lf 9076743921558627172372) (lf 59926403964965) (lf 59926403964965)) (lf 12544308436063486509076) (lf 3162443) (lf 981901277938794580)) (node (node (lf 134153036538004) (lf 9076743924857162055706) (lf 134153036538004) (lf 134153036538004)) (lf 663585) (lf 927848735286345744) (lf 91268122558502))) (node (node (node (lf 679957) (lf 747674507313201164) (lf 679957) (lf 679957)) (node (lf 8523341855) (lf 945847188192903206) (lf 8523341855) (lf 8523341855)) (lf 9298276040563618513076) (lf 878301994170105896)) (node (node (lf 12684861581) (lf 81366679322644) (lf 12684861581) (lf 12684861581)) (node (lf 1679437) (lf 129749620686898) (lf 1679437) (lf 1679437)) (lf 3514795) (lf 837769597188259894)) (node (node (lf 61026049810471) (lf 747682203894595610) (lf 61026049810471) (lf 61026049810471)) (lf 135254360342726) (lf 3318163) (lf 1135039060579942512)) (node (node (lf 1107989974287311014) (lf 1071947978161569828) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 974959) (lf 783715955561054232) (lf 1098993765584617505)))) (node (node (node (node (lf 110511187435657) (lf 74770146476040) (lf 110511187435657) (lf 110511187435657)) (node (lf 16711622809) (lf 107759119400996) (lf 16711622809) (lf 16711622809)) (lf 1135039063399366860) (lf 819744752848519196)) (node (node (lf 12282224793) (lf 7453367388276404027404) (lf 12282224793) (lf 12282224793)) (node (lf 1548473) (lf 1098986069003108394) (lf 1548473) (lf 1548473)) (lf 16712122552) (lf 900814494413422636)) (node (node (lf 100617059377319) (lf 1062930883167993876) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717199) (lf 7748542346939895201862) (lf 131405532717199) (lf 131405532717199)) (lf 3227941) (lf 1080966176089964602)) (node (node (lf 11879702701) (lf 945840589646479386) (lf 11879702701) (lf 11879702701)) (lf 14698504347) (lf 3424633) (lf 6420178589958019465240))) (node (node (node (lf 112161730035853) (lf 1098953083654569992) (lf 112161730035853) (lf 112161730035853)) (node (lf 1548349) (lf 1126029657402867748) (lf 1548349) (lf 1548349)) (lf 1974385) (lf 1116982328255512604)) (node (node (lf 1269787) (lf 9003074034455920082956) (lf 1269787) (lf 1269787)) (node (lf 1026937276696404162) (lf 909834881834975282) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 14020102025499227619388) (lf 810743601377476654)) (node (node (lf 101166882300070) (lf 9224254823753788719124) (lf 101166882300070) (lf 101166882300070)) (node (lf 981902380739748034) (lf 9076861049233799479378) (lf 981902380739748034) (lf 981902380739748034)) (lf 3440961) (lf 981896879892283468)) (node (node (lf 64324987412517) (lf 9076689881661633511450) (lf 64324987412517) (lf 64324987412517)) (lf 6376087639) (lf 734170311808974864) (lf 882786895388745748))) (node (node (node (lf 82208726765350394861289480) (lf 7231817308207136849932) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980091061) (lf 1071947978161668134) (lf 16980091061) (lf 16980091061)) (lf 2007157) (lf 927848736225869854)) (node (node (lf 10478020867438799962132) (lf 6125012668180596998164) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 57729259970569) (lf 945866977925742642) (lf 57729259970569) (lf 57729259970569)) (lf 140204578824383) (lf 927840490224205876)) (node (node (lf 59926403915789) (lf 9224470996535902896148) (lf 59926403915789) (lf 59926403915789)) (lf 134704470319253) (lf 3391821) (lf 1135023665269669972)) (node (node (lf 65425170161715) (lf 1125984577426096154) (lf 65425170161715) (lf 65425170161715)) (lf 1876131) (lf 981891930814890000) (lf 3355787297))) (node (node (node (lf 1220629) (lf 9002758782482003574796) (lf 1220629) (lf 1220629)) (node (lf 17114325179) (lf 9224317884044176670758) (lf 17114325179) (lf 17114325179)) (lf 69826975031351) (lf 918826693899681832)) (node (node (lf 86441664369572614550798350) (lf 945837291111481364) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 59928551710733) (lf 1099008059235991602) (lf 59928551710733) (lf 59928551710733)) (lf 3293455) (lf 954863187500105782)) (node (node (lf 131403519221903) (lf 747682207518474266) (lf 131403519221903) (lf 131403519221903)) (lf 8120901717) (lf 3473761) (lf 5829855753602429288464)) (node (node (lf 8120639543) (lf 111055640805412) (lf 8120639543) (lf 8120639543)) (lf 974887) (lf 837759151089598488) (lf 7748263089678137262088)))) (node (node (node (node (lf 109962438246537) (lf 891787497708077064) (lf 109962438246537) (lf 109962438246537)) (node (lf 34638576050203) (lf 108858631045156) (lf 34638576050203) (lf 34638576050203)) (lf 1135037413527748780) (lf 900827138327379996)) (node (node (lf 14362591384) (lf 9002893890470824935436) (lf 14362591384) (lf 14362591384)) (node (lf 1614019) (lf 1062960569982205994) (lf 1614019) (lf 1614019)) (lf 69827377979451) (lf 927836092177694764)) (node (node (lf 1384489) (lf 891794094777843732) (lf 1384489) (lf 1384489)) (node (lf 5436465229) (lf 8781596043866528170054) (lf 5436465229) (lf 5436465229)) (lf 3162411) (lf 1144016570873266234)) (node (node (lf 11879686313) (lf 1098962979258777626) (lf 11879686313) (lf 11879686313)) (lf 1126020317460381850) (lf 3219847) (lf 9297870665461944008728))) (node (node (node (lf 43433863553039) (lf 666609713080860684) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107771) (lf 891803990382428198) (lf 8389107771) (lf 8389107771)) (lf 111225898279994892218925104) (lf 1144021518205829148)) (node (node (lf 50031738724379) (lf 7748326143371455447054) (lf 50031738724379) (lf 50031738724379)) (node (lf 1468220762757857351) (lf 1071964470836232242) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16980599029) (lf 954858789453594670)) (node (node (lf 32438747504683) (lf 7748542319452104507412) (lf 32438747504683) (lf 32438747504683)) (lf 1744981) (lf 3547567) (lf 1135019267223158860)) (node (node (lf 64325524299813) (lf 8707773014585280905242) (lf 64325524299813) (lf 64325524299813)) (lf 8523604055) (lf 878288798419763216) (lf 84664811528218))) (node (node (node (lf 79724190736521) (lf 76968632811532) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564735) (lf 8707745999584586399782) (lf 1564735) (lf 1564735)) (lf 68727329169461) (lf 981891931754414110)) (node (node (lf 103914386186389) (lf 7453178241490100633620) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 1098989367538040882) (lf 1663051) (lf 1663051)) (lf 1056895) (lf 981883685752750132)) (node (node (lf 103365905588364) (lf 909811792090529818) (lf 103365905588364) (lf 103365905588364)) (lf 134704470204565) (lf 3539279) (lf 1135024766928781398)) (node (node (lf 93696104730989123407855654) (lf 9076897047244492931098) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16443613413) (lf 734172511369134104) (lf 6979665953))) (node (node (node (lf 5704687637) (lf 945832893065019404) (lf 5704687637) (lf 5704687637)) (node (lf 12819226783) (lf 108856349179946) (lf 12819226783) (lf 12819226783)) (lf 140204444672183) (lf 954855490918711336)) (node (node (lf 270367) (lf 747678904822841364) (lf 270367) (lf 270367)) (node (lf 13758980293) (lf 8707773037675025088580) (lf 13758980293) (lf 13758980293)) (lf 3424537) (lf 1135007172595253302)) (node (node (lf 855780697969049742) (lf 9224119719063502241818) (lf 855780697969049742) (lf 855780697969049742)) (lf 52232909905995) (lf 3178861) (lf 6198817656675055681552)) (node (node (lf 3825541145) (lf 134148203560996) (lf 3825541145) (lf 3825541145)) (lf 62129453998121) (lf 981874339165716504) (lf 9002677715489687502856))))) (node (node (node (node (node (lf 1122313) (lf 891787497707962376) (lf 1122313) (lf 1122313)) (node (lf 12416639129) (lf 115454224252964) (lf 12416639129) (lf 12416639129)) (lf 62129722466349) (lf 878294296783290396)) (node (node (lf 99516339658901) (lf 882782497342373900) (lf 99516339658901) (lf 99516339658901)) (node (lf 1056831) (lf 130849266090026) (lf 1056831) (lf 1056831)) (lf 1144050111280234678) (lf 1080971124227833896)) (node (node (lf 29140078370853) (lf 8707610881700160389140) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758931085) (lf 8781596042767016542276) (lf 13758931085) (lf 13758931085)) (lf 3473693) (lf 918836589504331834)) (node (node (lf 3288719401) (lf 84669375004698) (lf 3288719401) (lf 3288719401)) (lf 67626072629275) (lf 3441009) (lf 7526983229984559317008))) (node (node (node (lf 42334217707533) (lf 7748542312855034740744) (lf 42334217707533) (lf 42334217707533)) (node (lf 67623924883483) (lf 115455700910116) (lf 67623924883483) (lf 67623924883483)) (lf 140203907735727) (lf 954852741669879836)) (node (node (lf 10330573028833030774804) (lf 9002920912068589207564) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 46734412161093) (lf 1098993765584617514) (lf 46734412161093) (lf 46734412161093)) (lf 1144052860663513306) (lf 981879287706239020)) (node (node (lf 57727112241161) (lf 1098959680723894292) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448785) (lf 9002956974950468698186) (lf 5436448785) (lf 5436448785)) (lf 3359023) (lf 963880284506996808)) (node (node (lf 16174686353) (lf 8707745992987516633114) (lf 16174686353) (lf 16174686353)) (lf 1745101) (lf 3473789) (lf 7895981169550786134046))) (node (node (node (lf 113811198713999) (lf 7453151215494289850380) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107741) (lf 1125991174495354918) (lf 8389107741) (lf 8389107741)) (lf 16175169712) (lf 810737553727979550)) (node (node (lf 102265185861787) (lf 78072305303566) (lf 102265185861787) (lf 102265185861787)) (node (lf 1646665) (lf 945864778902454322) (lf 1646665) (lf 1646665)) (lf 16980549821) (lf 1135014320159031342)) (node (node (lf 26941055131685) (lf 945837292588253204) (lf 26941055131685) (lf 26941055131685)) (lf 64327403610181) (lf 3293509) (lf 1080977173353726030)) (node (node (lf 103366442524820) (lf 8707809043382299934746) (lf 103366442524820) (lf 103366442524820)) (lf 778329) (lf 878304191582781456) (lf 3355738145))) (node (node (node (lf 96766755176584) (lf 1062926485121433612) (lf 96766755176584) (lf 96766755176584)) (node (lf 4228309039) (lf 7748542329347709157414) (lf 4228309039) (lf 4228309039)) (lf 136905641205973) (lf 783718705078321192)) (node (node (lf 103914386137229) (lf 9076491719979493965844) (lf 103914386137229) (lf 103914386137229)) (node (lf 113263389532354) (lf 1098993765584617522) (lf 113263389532354) (lf 113263389532354)) (lf 3350935) (lf 1135014320561684532)) (node (node (lf 26941189349415) (lf 1107970178647621658) (lf 26941189349415) (lf 26941189349415)) (lf 14430134471) (lf 3424599) (lf 1144034163059310682)) (node (node (lf 135802505322663) (lf 882796790993436708) (lf 135802505322663) (lf 135802505322663)) (lf 974953) (lf 878294296514854936) (lf 945863679390810145)))) (node (node (node (node (lf 1188989886728896521) (lf 747672311913824264) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16711622837) (lf 137447141163044) (lf 16711622837) (lf 16711622837)) (lf 139104396091621) (lf 878297595318222876)) (node (node (lf 116558702772373) (lf 1062926485121548300) (lf 116558702772373) (lf 116558702772373)) (node (lf 1564861) (lf 909834881834975274) (lf 1564861) (lf 1564861)) (lf 16712122612) (lf 810742501865848876)) (node (node (lf 1368103) (lf 909808493555695636) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465414) (lf 9003074065242245660740) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3408159) (lf 963872585778118714)) (node (node (lf 7583703085) (lf 1125984577425588250) (lf 7583703085) (lf 7583703085)) (lf 16846119123) (lf 3277173) (lf 8855148803294062952464))) (node (node (node (lf 112711552966797) (lf 9224317867551502254088) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451705696443) (lf 1126015363751493668) (lf 137451705696443) (lf 137451705696443)) (lf 139654084812974) (lf 981874339434151964)) (node (node (lf 12416393365) (lf 8781596011980690964492) (lf 12416393365) (lf 12416393365)) (node (lf 125908377215173) (lf 1126029657402867754) (lf 125908377215173) (lf 125908377215173)) (lf 2072701) (lf 1135001675037114412)) (node (node (lf 97318121824393) (lf 7748515297854340235284) (lf 97318121824393) (lf 97318121824393)) (node (lf 50033618231379) (lf 1062964968028962898) (lf 50033618231379) (lf 50033618231379)) (lf 3359031) (lf 1135017068199903304)) (node (node (lf 1482805) (lf 7453376403172240179226) (lf 1482805) (lf 1482805)) (lf 1679517) (lf 3383707) (lf 882782497342234636))) (node (node (node (lf 113261375897743) (lf 693631310845132812) (lf 113261375897743) (lf 113261375897743)) (node (lf 16980091067) (lf 945847186716246054) (lf 16980091067) (lf 16980091067)) (lf 16846348531) (lf 900827138461597726)) (node (node (lf 1286173) (lf 8707809036785230168078) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 1098987168514752562) (lf 40136939708425) (lf 40136939708425)) (lf 115457138711704186097745982) (lf 900827139937992756)) (node (node (lf 59926403964941) (lf 1098959680724336660) (lf 59926403964941) (lf 59926403964941)) (lf 14295916741) (lf 3244363) (lf 981901280086278228)) (node (node (lf 1499191) (lf 9224317877447106904090) (lf 1499191) (lf 1499191)) (lf 12987084340326780502048) (lf 954852740864573456) (lf 891803990382395425))) (node (node (node (lf 417819) (lf 7231871351402665394188) (lf 417819) (lf 417819)) (node (lf 12819325111) (lf 8707809049979369701414) (lf 12819325111) (lf 12819325111)) (lf 9298262528114529304756) (lf 837761900606865448)) (node (node (lf 846763051944411276) (lf 81367216193556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535388921925) (lf 130849266532402) (lf 44535388921925) (lf 44535388921925)) (lf 3547567) (lf 900827140072210486)) (node (node (lf 61026049777679) (lf 7305658335394219212826) (lf 61026049777679) (lf 61026049777679)) (lf 5973401685) (lf 3375457) (lf 1135043456478969976)) (node (node (lf 1515577) (lf 1098969576328445988) (lf 1515577) (lf 1515577)) (lf 909383) (lf 878297595049787416) (lf 1108000964973576225)))) (node (node (node (node (lf 110512261177481) (lf 945830694041763848) (lf 110512261177481) (lf 110512261177481)) (node (lf 1531963) (lf 1062957271447273508) (lf 1531963) (lf 1531963)) (lf 1135039063399366828) (lf 837759151358033948)) (node (node (lf 14429708441) (lf 7748515293456293724172) (lf 14429708441) (lf 14429708441)) (node (lf 1548465) (lf 1126007667169984554) (lf 1548465) (lf 1548465)) (lf 16712106168) (lf 900827139401121836)) (node (node (lf 95668787273890) (lf 1098959680723828756) (lf 95668787273890) (lf 95668787273890)) (node (lf 130855776895174) (lf 9224281872839343685702) (lf 130855776895174) (lf 130855776895174)) (lf 3309861) (lf 1116994973108994106)) (node (node (lf 11879702697) (lf 84669375070234) (lf 11879702697) (lf 11879702697)) (lf 16846119067) (lf 3449251) (lf 6641539518842936737816))) (node (node (node (lf 1171471) (lf 8707502790911056789516) (lf 1171471) (lf 1171471)) (node (lf 4094124085) (lf 1126034055449444388) (lf 4094124085) (lf 4094124085)) (lf 111225898279995991999184944) (lf 1134996726765027356)) (node (node (lf 32437673631771) (lf 9224434963340837355532) (lf 32437673631771) (lf 32437673631771)) (node (lf 1026937276964839618) (lf 945863679390810162) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 14020102025499227553852) (lf 837765199141748782)) (node (node (lf 96768366002312) (lf 7748524305053594992660) (lf 96768366002312) (lf 96768366002312)) (node (lf 1089988771796639938) (lf 9076870056433054236754) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3473729) (lf 981896882039767116)) (node (node (lf 64324987412501) (lf 9224263834251578359834) (lf 64324987412501) (lf 64324987412501)) (lf 6376087631) (lf 878285499884830736) (lf 945837291111456788))) (node (node (node (lf 82209907429036952849072140) (lf 7748326142271943819276) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12684992669) (lf 1098969576328544294) (lf 12684992669) (lf 12684992669)) (lf 68727597867093) (lf 954852741804097566)) (node (node (lf 10478020867438799962124) (lf 693635709294297108) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13490503876) (lf 111057654333490) (lf 13490503876) (lf 13490503876)) (lf 140204511772862) (lf 954862087988478004)) (node (node (lf 90673421238059478307651596) (lf 84665214205978) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 16443416773) (lf 3440973) (lf 1135023667417153620)) (node (node (lf 65424633258023) (lf 9003074042152501477402) (lf 65424633258023) (lf 65424633258023)) (lf 1990851) (lf 1134996725959720976) (lf 108856349114401))) (node (node (node (lf 1946361877) (lf 76969169731596) (lf 1946361877) (lf 1946361877)) (node (lf 12819292335) (lf 1071947978162110502) (lf 12819292335) (lf 12819292335)) (lf 136905775538391) (lf 918841537642201128)) (node (node (lf 10551960982613844549646) (lf 1062930883167944724) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 59928551661581) (lf 1126029657402867762) (lf 59928551661581) (lf 59928551661581)) (lf 3408145) (lf 981884785264377910)) (node (node (lf 105015105872015) (lf 8707610884998695272474) (lf 105015105872015) (lf 105015105872015)) (lf 5973385241) (lf 3490145) (lf 6346364587667236257808)) (node (node (lf 3825639465) (lf 115454224187428) (lf 3825639465) (lf 3825639465)) (lf 581671) (lf 878304192119652376) (lf 630578721601978376)))) (node (node (node (node (lf 109962438312073) (lf 74773770420232) (lf 109962438312073) (lf 109962438312073)) (node (lf 67624193450027) (lf 945866977925742628) (lf 67624193450027) (lf 67624193450027)) (lf 1957999) (lf 918823944650850332)) (node (node (lf 14362787992) (lf 9224254819355742208012) (lf 14362787992) (lf 14362787992)) (node (lf 1630403) (lf 1098989367538040874) (lf 1630403) (lf 1630403)) (lf 68727731871803) (lf 954857689941966892)) (node (node (lf 26940786663461) (lf 909808493555761172) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465225) (lf 9076743949046417866822) (lf 5436465225) (lf 5436465225)) (lf 3244331) (lf 918844286085726280)) (node (node (lf 11879686289) (lf 1107970178647736346) (lf 11879686289) (lf 11879686289)) (lf 1794261) (lf 3375485) (lf 9371657641756916432920))) (node (node (node (lf 43433863667727) (lf 6124985642184786214924) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074909) (lf 945847186716180518) (lf 4094074909) (lf 4094074909)) (lf 132507192107185) (lf 774708756708950046)) (node (node (lf 50031738740763) (lf 78068681310222) (lf 50031738740763) (lf 50031738740763)) (node (lf 118211393167559) (lf 1098986069003108402) (lf 118211393167559) (lf 118211393167559)) (lf 139105067245757) (lf 963877534318641198)) (node (node (lf 163830319906859) (lf 909808495569223700) (lf 163830319906859) (lf 163830319906859)) (lf 48933972369477) (lf 3178821) (lf 1135019269370642508)) (node (node (lf 64324987297813) (lf 9002920919765170602010) (lf 64324987297813) (lf 64324987297813)) (lf 6376054815) (lf 756694357259911184) (lf 84671052791834))) (node (node (node (lf 97316511015053) (lf 76969169682444) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341815) (lf 9002893904764476096550) (lf 4228341815) (lf 4228341815)) (lf 1675407238955171892) (lf 1134996726899245086)) (node (node (lf 10537361557) (lf 7748326146669990330388) (lf 10537361557) (lf 10537361557)) (node (lf 50033081294923) (lf 1107996566926999602) (lf 50033081294923) (lf 50033081294923)) (lf 1056893) (lf 981891933230809140)) (node (node (lf 129754989985965) (lf 945840589646364698) (lf 129754989985965) (lf 129754989985965)) (lf 1098995421161226388) (lf 3391829) (lf 1080983768276009050)) (node (node (lf 11437512784544570728486) (lf 9224470999834437779482) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 15906676933) (lf 878287699444989976) (lf 134148203560993))) (node (node (node (lf 29139004497941) (lf 76972793610252) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325167) (lf 111055640870954) (lf 17114325167) (lf 17114325167)) (lf 136905775308983) (lf 954870334661230632)) (node (node (lf 270365) (lf 747678905359712276) (lf 270365) (lf 270365)) (node (lf 112713566560397) (lf 9002920942854914785348) (lf 112713566560397) (lf 112713566560397)) (lf 3490073) (lf 1135014320695902262)) (node (node (lf 1071961176731410598) (lf 84665751126042) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 67626341195859) (lf 3244397) (lf 6346391609265000529936)) (node (node (lf 8120639529) (lf 137447141097508) (lf 8120639529) (lf 8120639529)) (lf 66527500509225) (lf 1134996726496591896) (lf 747672307484622856))))) (node (node (node (node (node (lf 22541666230281) (lf 74773770305544) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622839) (lf 6979731492) (lf 16711622839) (lf 16711622839)) (lf 68726792233005) (lf 774708756574732316)) (node (node (lf 117110136316053) (lf 891789696731332620) (lf 117110136316053) (lf 117110136316053)) (node (lf 466977) (lf 134148203626538) (lf 466977) (lf 466977)) (lf 113643749955258445950943320) (lf 1134999476013858856)) (node (node (lf 160531650773029) (lf 9002758786880050085908) (lf 160531650773029) (lf 160531650773029)) (node (lf 15906480269) (lf 9002956971651933814852) (lf 15906480269) (lf 15906480269)) (lf 3490077) (lf 918841538850160698)) (node (node (lf 7583703087) (lf 1062934181702877210) (lf 7583703087) (lf 7583703087)) (lf 12765696389844703002650) (lf 3457393) (lf 7822131135164449013776))) (node (node (node (lf 42334217805837) (lf 945830695518486536) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001394393243) (lf 1062964968028782628) (lf 138001394393243) (lf 138001394393243)) (lf 132507191861423) (lf 954870333855924252)) (node (node (lf 10330573028833030774792) (lf 9224281840953506480140) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 178125984563269) (lf 1108000964973576234) (lf 178125984563269) (lf 178125984563269)) (lf 1144052860663513274) (lf 981891932693938220)) (node (node (lf 57727112224777) (lf 1107966880112853012) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965257) (lf 9076743951245441122378) (lf 7583965257) (lf 7583965257)) (lf 3162419) (lf 981894680869027912)) (node (node (lf 32439284441139) (lf 9002893898167406329882) (lf 32439284441139) (lf 32439284441139)) (lf 2072789) (lf 3506557) (lf 8043555122140730982430))) (node (node (node (lf 95668115996815) (lf 8707529812508821061644) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107381) (lf 882796790993535014) (lf 12685107381) (lf 12685107381)) (lf 16577896691) (lf 837759151492251678)) (node (node (lf 119857371906203) (lf 1071934784022134798) (lf 119857371906203) (lf 119857371906203)) (node (lf 44535120453701) (lf 108858631045170) (lf 44535120453701) (lf 44535120453701)) (lf 16980484285) (lf 819754099167117364)) (node (node (lf 59926672416811) (lf 8707809040083765051412) (lf 59926672416811) (lf 59926672416811)) (lf 64327135043605) (lf 3342661) (lf 1135020366734786638)) (node (node (lf 134153036562613) (lf 8781596019677272358938) (lf 134153036562613) (lf 134153036562613)) (lf 1056863) (lf 900827137522073616) (lf 107756703219745))) (node (node (node (lf 221205) (lf 1098955282677268492) (lf 221205) (lf 221205)) (node (lf 8523341879) (lf 9002920926362240368678) (lf 8523341879) (lf 8523341879)) (lf 136905641074869) (lf 810740302842593320)) (node (node (lf 10537312397) (lf 9224065672569438814228) (lf 10537312397) (lf 10537312397)) (node (lf 119860459299010) (lf 1108000964973576242) (lf 119860459299010) (lf 119860459299010)) (lf 3449251) (lf 1144013272338382900)) (node (node (lf 34637770743847) (lf 1125984577425539098) (lf 34637770743847) (lf 34637770743847)) (lf 16577650899) (lf 3359067) (lf 1144034165206794330)) (node (node (lf 16577454263) (lf 945847186716147748) (lf 16577454263) (lf 16577454263)) (lf 860231) (lf 774708756306296856) (lf 1098986069003108385)))) (node (node (node (node (lf 1188989886728962057) (lf 8781397851398063046664) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416524441) (lf 909834881834975268) (lf 12416524441) (lf 12416524441)) (lf 139104396091565) (lf 810737553593761820)) (node (node (lf 116560313385109) (lf 1098955282677383180) (lf 116560313385109) (lf 116560313385109)) (node (lf 1564857) (lf 945863679390810154) (lf 1564857) (lf 1564857)) (lf 136905708437688) (lf 878300894926897196)) (node (node (lf 30239724216359) (lf 945837291111530516) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 9224434994127162933316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3178789) (lf 981886984287633466)) (node (node (lf 7583703081) (lf 891797393312727066) (lf 7583703081) (lf 7583703081)) (lf 14698569883) (lf 3252619) (lf 6198817661073102192664))) (node (node (node (lf 94568470151309) (lf 1062924286098735112) (lf 94568470151309) (lf 94568470151309)) (node (lf 137451571470490) (lf 1071986461069115428) (lf 137451571470490) (lf 137451571470490)) (lf 131957436039342) (lf 981891931620196380)) (node (node (lf 101715094446217) (lf 9002956940865608237068) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377247941) (lf 1126034055449444394) (lf 125908377247941) (lf 125908377247941)) (lf 68727732084845) (lf 1135014320024813612)) (node (node (lf 101716168335497) (lf 8707745989688981749780) (lf 101716168335497) (lf 101716168335497)) (node (lf 6107603027) (lf 1071972167417921618) (lf 6107603027) (lf 6107603027)) (lf 3522871) (lf 1135017070347386952)) (node (node (lf 33538661834789) (lf 7748524308352129875994) (lf 33538661834789) (lf 33538661834789)) (lf 2072733) (lf 3441023) (lf 882782501436162060))) (node (node (node (lf 1187857) (lf 693631311247785996) (lf 1187857) (lf 1187857)) (node (lf 12685058221) (lf 91266444836902) (lf 12685058221) (lf 12685058221)) (lf 16577880275) (lf 918823944785068062)) (node (node (lf 15944730714125) (lf 8781713106670514438158) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 1107994367903711282) (lf 57729259986953) (lf 57729259986953)) (lf 115457138711701987074490430) (lf 918833290969448500)) (node (node (lf 26941055082509) (lf 9003074038853966594068) (lf 26941055082509) (lf 26941055082509)) (lf 16443416787) (lf 3293515) (lf 1080980469741125716)) (node (node (lf 31339772796967) (lf 1098962979259219994) (lf 31339772796967) (lf 31339772796967)) (lf 1990885) (lf 963877532305375248) (lf 891803994342080550))) (node (node (node (lf 679963) (lf 7748380185467472363532) (lf 679963) (lf 679963)) (node (lf 12819325103) (lf 8781596026274342125606) (lf 12819325103) (lf 12819325103)) (lf 2023543) (lf 878304193193394216)) (node (node (lf 1302559) (lf 882786895388770324) (lf 1302559) (lf 1302559)) (node (lf 59928551710789) (lf 134148204068914) (lf 59928551710789) (lf 59928551710789)) (lf 3211529) (lf 918834390481076278)) (node (node (lf 91277957943850287122169870) (lf 7453232287984164061210) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 5973401673) (lf 3408225) (lf 1144052854756982908)) (node (node (lf 3825655861) (lf 3355787300) (lf 3825655861) (lf 3825655861)) (lf 909351) (lf 810737553325326360) (lf 1108000965712068690)))) (node (node (node (node (lf 110512261243017) (lf 1098953083654062088) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638576115755) (lf 1098986069003108388) (lf 34638576115755) (lf 34638576115755)) (lf 1080994217999302828) (lf 878304192388087836)) (node (node (lf 14429905049) (lf 8707745985290935238668) (lf 14429905049) (lf 14429905049)) (node (lf 1515697) (lf 945864778902454314) (lf 1515697) (lf 1515697)) (lf 2056315) (lf 918828892922937388)) (node (node (lf 100066833784994) (lf 1125981278890704916) (lf 100066833784994) (lf 100066833784994)) (node (lf 113813011087502) (lf 945864780378947654) (lf 113813011087502) (lf 113813011087502)) (lf 3326245) (lf 1135009371618508858)) (node (node (lf 11879702673) (lf 1062934181702942746) (lf 11879702673) (lf 11879702673)) (lf 138003407855819) (lf 3506553) (lf 6862900447727854010392))) (node (node (node (lf 25840603766799) (lf 8781289767206029213708) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124077) (lf 91262820892710) (lf 4094124077) (lf 4094124077)) (lf 111225898279995991998988336) (lf 1135014318951071772)) (node (node (lf 50029859676187) (lf 9224470992137856385036) (lf 50029859676187) (lf 50029859676187)) (node (lf 1630279) (lf 107759119401010) (lf 1630279) (lf 1630279)) (lf 14020102025498824900668) (lf 900827139535339566)) (node (node (lf 101166412513416) (lf 8781541973183208931348) (lf 101166412513416) (lf 101166412513416)) (node (lf 1089990970819895490) (lf 9076897078030818508882) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3506497) (lf 1080976071694614604)) (node (node (lf 31339638464533) (lf 7748542322750639390746) (lf 31339638464533) (lf 31339638464533)) (lf 6376087583) (lf 734172510832263184) (lf 1098959680723755028))) (node (node (node (lf 82209907429036952849072136) (lf 8707556834106585333772) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091053) (lf 7748515307749944885286) (lf 16980091053) (lf 16980091053)) (lf 68727597867061) (lf 954870333990141982)) (node (node (lf 10478020867438799912972) (lf 693635709831168020) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 110514207752328) (lf 1062960569982206002) (lf 110514207752328) (lf 110514207752328)) (lf 140204511707326) (lf 954870335466537012)) (node (node (lf 130304007577741) (lf 84665751076890) (lf 130304007577741) (lf 130304007577741)) (lf 14295802005) (lf 3457357) (lf 981902377450422358)) (node (node (lf 65425170161703) (lf 9076861018447473901594) (lf 65425170161703) (lf 65425170161703)) (lf 1990819) (lf 1135014318145765392) (lf 115454224187425))) (node (node (node (lf 3557007381) (lf 882782497342308364) (lf 3557007381) (lf 3557007381)) (node (lf 12819292319) (lf 9003074048749571244070) (lf 12819292319) (lf 12819292319)) (lf 136905775538359) (lf 927833893154439208)) (node (node (lf 10671579279) (lf 1098959680723779604) (lf 10671579279) (lf 10671579279)) (node (lf 12249124497688531386380) (lf 1126034055449444402) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3457297) (lf 981891933365026870)) (node (node (lf 131404458746023) (lf 9002758790178584969242) (lf 131404458746023) (lf 131404458746023)) (lf 8120901657) (lf 3514795) (lf 6420151563962208682000)) (node (node (lf 3825639449) (lf 6979665956) (lf 3825639449) (lf 3825639449)) (lf 7047028777) (lf 918823944382414872) (lf 666607514057605128)))) (node (node (node (node (lf 1155085) (lf 1062924286098292744) (lf 1155085) (lf 1155085)) (node (lf 32439015923739) (lf 1062960569982205988) (lf 32439015923739) (lf 32439015923739)) (lf 69826572574767) (lf 918841536836894748)) (node (node (lf 14362787998) (lf 7748524300655548481548) (lf 14362787998) (lf 14362787998)) (node (lf 1663171) (lf 1126010965704917034) (lf 1663171) (lf 1663171)) (lf 69827243499579) (lf 954870334929666092)) (node (node (lf 31338833174565) (lf 945837291111596052) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465169) (lf 9224317901636362715206) (lf 5436465169) (lf 5436465169)) (lf 3309867) (lf 918844288233209928)) (node (node (lf 16174686381) (lf 1125984577425653786) (lf 16174686381) (lf 16174686381)) (lf 1794253) (lf 3391869) (lf 7379472335485979164702))) (node (node (node (lf 1216014783430770703) (lf 666609713483513868) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8389107765) (lf 91266444771366) (lf 8389107765) (lf 8389107765)) (lf 16175186156) (lf 878296495940796446)) (node (node (lf 6107389979) (lf 945833992576598030) (lf 6107389979) (lf 6107389979)) (node (lf 113263121064130) (lf 1107993268392067122) (lf 113263121064130) (lf 113263121064130)) (lf 16980599021) (lf 981880387217866798)) (node (node (lf 163831125213227) (lf 8707773011286746021908) (lf 163831125213227) (lf 163831125213227)) (lf 64327135158341) (lf 3195205) (lf 1144026466477916236)) (node (node (lf 93091568025198314593337364) (lf 9076707896060143026202) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8523604047) (lf 774708755769425936) (lf 1125984577425514522))) (node (node (node (lf 97316510998665) (lf 882782497342259212) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341807) (lf 7748524314949199642662) (lf 4228341807) (lf 4228341807)) (lf 139104933028083) (lf 1135014319085289502)) (node (node (lf 103914386186381) (lf 693635713455046676) (lf 103914386186381) (lf 103914386186381)) (node (lf 181424653697099) (lf 1126010965704917042) (lf 181424653697099) (lf 181424653697099)) (lf 1056889) (lf 1080962877555081268)) (node (node (lf 129754184654988) (lf 84669374955546) (lf 129754184654988) (lf 129754184654988)) (lf 1761367) (lf 3424597) (lf 1117012565295038554)) (node (node (lf 12416639143) (lf 9224480007033692536858) (lf 12416639143) (lf 12416639143)) (lf 16443547845) (lf 734173610880778264) (lf 137447141097505))) (node (node (node (lf 46731190542357) (lf 1062926485121482764) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325151) (lf 115454224252970) (lf 17114325151) (lf 17114325151)) (lf 140204310192311) (lf 981877088682983464)) (node (node (lf 270361) (lf 7231871355800711905300) (lf 270361) (lf 270361)) (node (lf 15906480331) (lf 9224281871739832057924) (lf 15906480331) (lf 15906480331)) (lf 3375389) (lf 1144021519950659638)) (node (node (lf 1071961176731410574) (lf 882790193923702810) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 67626072694859) (lf 3285391) (lf 6420178585559972954128)) (node (node (lf 8120639513) (lf 107756703334436) (lf 8120639513) (lf 8120639513)) (lf 1941613) (lf 734173611149213724) (lf 74769609555976))))) (node (node (node (node (node (lf 40134926016521) (lf 1098953083654012936) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622761) (lf 129749620244516) (lf 12416622761) (lf 12416622761)) (lf 1639371844329504812) (lf 878296495806578716)) (node (node (lf 117110136348821) (lf 909804095509250060) (lf 117110136348821) (lf 117110136348821)) (node (lf 401441) (lf 135247849472042) (lf 401441) (lf 401441)) (lf 113643749955258445950812216) (lf 1135014319756378152)) (node (node (lf 160532187643941) (lf 81367216242708) (lf 160532187643941) (lf 160532187643941)) (node (lf 1695823) (lf 9076743947946906239044) (lf 1695823) (lf 1695823)) (lf 3522845) (lf 927843788759089210)) (node (node (lf 3288703017) (lf 1098962979258712090) (lf 3288703017) (lf 3288703017)) (lf 12765696389844702937114) (lf 3482023) (lf 7895918111459421437968))) (node (node (node (lf 95118293082253) (lf 8707809033486695284744) (lf 95118293082253) (lf 95118293082253)) (node (lf 138001528610971) (lf 1098993765584617508) (lf 138001528610971) (lf 138001528610971)) (lf 140203773255855) (lf 963859940924637212)) (node (node (lf 84628054252200188107194376) (lf 945832894541742092) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 178126521434181) (lf 1126015363751493674) (lf 178126521434181) (lf 178126521434181)) (lf 1135045111048782010) (lf 1080958479508570156)) (node (node (lf 89462576903014139050622984) (lf 1125981278890770452) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5436416017) (lf 9003074068540780544074) (lf 5436416017) (lf 5436416017)) (lf 3227955) (lf 981894683016511560)) (node (node (lf 3959857203) (lf 9076680874462378754074) (lf 3959857203) (lf 3959857203)) (lf 1745053) (lf 3539325) (lf 7527109346167288709164))) (node (node (node (lf 113260302041231) (lf 9002677717688710758412) (lf 113260302041231) (lf 113260302041231)) (node (lf 12685107373) (lf 891803990382493734) (lf 12685107373) (lf 12685107373)) (lf 16846332147) (lf 878304192522305566)) (node (node (lf 119859250954395) (lf 8707745986390446866446) (lf 119859250954395) (lf 119859250954395)) (node (lf 48933166964805) (lf 1062958370958917682) (lf 48933166964805) (lf 48933166964805)) (lf 1139548161054703804) (lf 837768497676632116)) (node (node (lf 24741897609229) (lf 9002956945263654748180) (lf 24741897609229) (lf 24741897609229)) (lf 12544308436063486623764) (lf 3293511) (lf 1135020368882270286)) (node (node (lf 134152768102548) (lf 9002956948562189631514) (lf 134152768102548) (lf 134152768102548)) (lf 778273) (lf 918823943845543952) (lf 91262820859937))) (node (node (node (lf 417813) (lf 1125976880844144652) (lf 417813) (lf 417813)) (node (lf 8523341871) (lf 9224281855247157641254) (lf 8523341871) (lf 8523341871)) (lf 9298276040563618513108) (lf 878300894658461736)) (node (node (lf 12684861589) (lf 747678904554389524) (lf 12684861589) (lf 12684861589)) (node (lf 119860593516738) (lf 1126015363751493682) (lf 119860593516738) (lf 119860593516738)) (lf 3482023) (lf 1144021519816441908)) (node (node (lf 25841409253391) (lf 747682203357724698) (lf 25841409253391) (lf 25841409253391)) (lf 16577650887) (lf 3391835) (lf 1135039058432458864)) (node (node (lf 16577388711) (lf 91266444738596) (lf 16577388711) (lf 16577388711)) (lf 860199) (lf 878296495538143256) (lf 1062964968028782625)))) (node (node (node (node (lf 92919001391241) (lf 9002758780282980319240) (lf 92919001391241) (lf 92919001391241)) (node (lf 16711622825) (lf 945863679390810148) (lf 16711622825) (lf 16711622825)) (lf 132507057627309) (lf 878300893853155356)) (node (node (lf 116560313417877) (lf 1125976880844259340) (lf 116560313417877) (lf 116560313417877)) (node (lf 1564849) (lf 1062957271447273514) (lf 1564849) (lf 1564849)) (lf 136905708437688) (lf 837764099630121004)) (node (node (lf 3691372583) (lf 81370840121364) (lf 3691372583) (lf 3691372583)) (node (lf 113813078204559) (lf 9224471022924181962820) (lf 113813078204559) (lf 113813078204559)) (lf 3195173) (lf 981891933633462330)) (node (node (lf 7583703057) (lf 909811792090644506) (lf 7583703057) (lf 7583703057)) (lf 16846119115) (lf 3408249) (lf 6346391613663047041048))) (node (node (node (lf 112160656195725) (lf 1071931485487693832) (lf 112160656195725) (lf 112160656195725)) (node (lf 137451705688218) (lf 1099008059235991588) (lf 137451705688218) (lf 137451705688218)) (lf 139654017433774) (lf 1080953531236483100)) (node (node (lf 101165338624136) (lf 9076743917160580661260) (lf 101165338624136) (lf 101165338624136)) (node (lf 954875284611965122) (lf 891820483057057842) (lf 954875284611965122) (lf 954875284611965122)) (lf 14020102025499227619436) (lf 1144008874291871788)) (node (node (lf 828759099802173576) (lf 9002893894868871446548) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8929206034056162730178) (lf 9003074072938827055186) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3408193) (lf 954875282128011340)) (node (node (lf 29140480991253) (lf 891797395594592282) (lf 29140480991253) (lf 29140480991253)) (lf 1135026967093543068) (lf 3539327) (lf 81366679298068))) (node (node (node (lf 9346855575561) (lf 693631311784656908) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058205) (lf 1062940778772709414) (lf 12685058205) (lf 12685058205)) (lf 16846315731) (lf 918841536971112478)) (node (node (lf 85835946946058649289785356) (lf 693635708891643924) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 44535120437257) (lf 1126008766681628722) (lf 44535120437257) (lf 44535120437257)) (lf 140204578889967) (lf 918841538447507508)) (node (node (lf 59926672416805) (lf 9224434967738883866644) (lf 59926672416805) (lf 59926672416805)) (lf 14295916693) (lf 3342667) (lf 1117009266760155220)) (node (node (lf 34638307680295) (lf 1107970178648178714) (lf 34638307680295) (lf 34638307680295)) (lf 1876163) (lf 981874338628845584) (lf 945847186716147745))) (node (node (node (lf 679987) (lf 8707610877302113878028) (lf 679987) (lf 679987)) (node (lf 12819325087) (lf 9002956955159259398182) (lf 12819325087) (lf 12819325087)) (lf 66528440148023) (lf 900827139132686376)) (node (node (lf 10551960982613844549658) (lf 909808493555646484) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 42336231399437) (lf 135247849914418) (lf 42336231399437) (lf 42336231399437)) (lf 3293449) (lf 918841538581725238)) (node (node (lf 131403519221927) (lf 7748380193164053757978) (lf 131403519221927) (lf 131403519221927)) (lf 5973385289) (lf 3440993) (lf 1144052856904466556)) (node (node (lf 3825655849) (lf 107756703268900) (lf 3825655849) (lf 3825655849)) (lf 974919) (lf 878301993096364056) (lf 5682227753418909384712)))) (node (node (node (node (lf 92369178460297) (lf 882780298319118344) (lf 92369178460297) (lf 92369178460297)) (node (lf 67624193450035) (lf 945864778902454308) (lf 67624193450035) (lf 67624193450035)) (lf 1135039063399170220) (lf 900809546141335580)) (node (node (lf 12215107736) (lf 8781532961585907662860) (lf 12215107736) (lf 12215107736)) (node (lf 104466222612656) (lf 945866977925742634) (lf 104466222612656) (lf 104466222612656)) (lf 69827377979483) (lf 918841537910636588)) (node (node (lf 100067236438178) (lf 882786895388885012) (lf 100067236438178) (lf 100067236438178)) (node (lf 130855776895118) (lf 8707809067571555745862) (lf 130855776895118) (lf 130855776895118)) (lf 3424553) (lf 1135014320964337722)) (node (node (lf 16174686383) (lf 1071941381091901466) (lf 16174686383) (lf 16174686383)) (lf 138003407790235) (lf 3187075) (lf 8855148807692109463576))) (node (node (node (lf 43432789811215) (lf 5682263784414951669772) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124061) (lf 882796790993469478) (lf 4094124061) (lf 4094124061)) (lf 111225898279995991730552880) (lf 1144003926019784732)) (node (node (lf 6107144219) (lf 693632410759413774) (lf 6107144219) (lf 6107144219)) (node (lf 5302198343) (lf 1062957271447273522) (lf 5302198343) (lf 5302198343)) (lf 139105067245805) (lf 918829992434565166)) (node (node (lf 101166882300040) (lf 9076689878363098628116) (lf 101166882300040) (lf 101166882300040)) (node (lf 1089990970954113218) (lf 9224471044914414518380) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3522881) (lf 1117004868713644108)) (node (node (lf 64325255864357) (lf 909811794104107034) (lf 64325255864357) (lf 64325255864357)) (lf 6376054863) (lf 734173610343907344) (lf 1098959681596850196))) (node (node (node (lf 82209907429036952849055752) (lf 9224065668171392303116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091037) (lf 882796793409601574) (lf 16980091037) (lf 16980091037)) (lf 66528305913909) (lf 981874339568369694)) (node (node (lf 86322065875085) (lf 7231817312605183361044) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490487432) (lf 1071967769371164722) (lf 13490487432) (lf 13490487432)) (lf 140204243271870) (lf 963869287243235380)) (node (node (lf 130304812884109) (lf 882790193923653658) (lf 130304812884109) (lf 130304812884109)) (lf 16443416725) (lf 3359055) (lf 1135024764781297750)) (node (node (lf 11437260579666835947558) (lf 9224434971037418749978) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 133056209371298) (lf 1144021517400522768) (lf 115457378631722))) (node (node (node (lf 5704491029) (lf 909804095509184524) (lf 5704491029) (lf 5704491029)) (node (lf 17114325175) (lf 107756703334442) (lf 17114325175) (lf 17114325175)) (lf 140204444672215) (lf 927848736896958504)) (node (node (lf 104464276209806) (lf 1125981278890655764) (lf 104464276209806) (lf 104464276209806)) (node (lf 12249124497688531337228) (lf 7748542345840383574084) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3408153) (lf 1080971125167358006)) (node (node (lf 131403384938639) (lf 9076545766473557393434) (lf 131403384938639) (lf 131403384938639)) (lf 1794139) (lf 3539297) (lf 6862873421732043227152)) (node (node (lf 8120639541) (lf 129749620178980) (lf 8120639541) (lf 8120639541)) (lf 66528037642281) (lf 954852741401444376) (lf 666607514997129224)))) (node (node (node (node (lf 24740957921293) (lf 1098953083654127624) (lf 24740957921293) (lf 24740957921293)) (node (lf 67623924949035) (lf 1098989367538040868) (lf 67623924949035) (lf 67623924949035)) (lf 62129856700463) (lf 927831143905607708)) (node (node (lf 1253401) (lf 7748542315054057996300) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 115455700910122) (lf 1728707) (lf 1728707)) (lf 140204713140411) (lf 963864889196724268)) (node (node (lf 22542605918217) (lf 81370840186900) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448841) (lf 945866979402203210) (lf 5436448841) (lf 5436448841)) (lf 3326251) (lf 927851487487967304)) (node (node (lf 11879653521) (lf 7453367395972985421850) (lf 11879653521) (lf 11879653521)) (lf 2072795) (lf 3416479) (lf 7527046288075924013086))) (node (node (node (lf 96217938927759) (lf 666609714020384780) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094009373) (lf 1062940778772643878) (lf 4094009373) (lf 4094009373)) (lf 132507124990128) (lf 783715955963707422)) (node (node (lf 102815008792731) (lf 1071934784022020110) (lf 102815008792731) (lf 102815008792731)) (node (lf 117661167575234) (lf 1126007667169984562) (lf 117661167575234) (lf 117661167575234)) (lf 16980549869) (lf 1080959579020197934)) (node (node (lf 163831125229611) (lf 9002920916466635718676) (lf 163831125229611) (lf 163831125229611)) (lf 46734814781461) (lf 3227973) (lf 981897979403911246)) (node (node (lf 134702591025301) (lf 9224281848650087874586) (lf 134702591025301) (lf 134702591025301)) (lf 6375989279) (lf 810737552788455440) (lf 1125984577896005658))) (node (node (node (lf 96766755192972) (lf 909804095509135372) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228341791) (lf 891803992664358950) (lf 4228341791) (lf 4228341791)) (lf 139104933028069) (lf 774711505823563816)) (node (node (lf 10537361549) (lf 8707556838504631844884) (lf 10537361549) (lf 10537361549)) (node (lf 181425459003467) (lf 115455700910130) (lf 181425459003467) (lf 181425459003467)) (lf 1056881) (lf 1116991674574110772)) (node (node (lf 129754989961356) (lf 1062934181702828058) (lf 129754989961356) (lf 129754989961356)) (lf 12618104422856315822162) (lf 3490133) (lf 1135026963804553306)) (node (node (lf 135802102669479) (lf 91262283989028) (lf 135802102669479) (lf 135802102669479)) (lf 134156258156740) (lf 878288798956634136) (lf 130850541649970))) (node (node (node (lf 46732801155093) (lf 1098955282677317644) (lf 46732801155093) (lf 46732801155093)) (node (lf 516153) (lf 6979731498) (lf 516153) (lf 516153)) (lf 1144050661371822262) (lf 981891932425502760)) (node (node (lf 270353) (lf 7748380189865518874644) (lf 270353) (lf 270353)) (node (lf 13758980237) (lf 945863680867319876) (lf 13758980237) (lf 13758980237)) (lf 3391773) (lf 900822190994817082)) (node (node (lf 1450033) (lf 909811792090578970) (lf 1450033) (lf 1450033)) (lf 50033349713947) (lf 3375473) (lf 6641539514444890226704)) (node (node (lf 12416639157) (lf 108856349179940) (lf 12416639157) (lf 12416639157)) (lf 68727060930637) (lf 878288799225069596) (lf 74770146426888))))))
set_option maxRecDepth 524288 in
private def p20087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101c18d83b30ade14c2094c36f03e60bb40a4813d027608cc12e83250306152409482dd05be0b3c1d9853680f312540a482ed00f2144c28885430a9a2cfc2b882a505ba0b7c09e813b080e0c6c1d98185086e15fc2b280bd070901e60a482ed021204140d3851d0a32150c2bc82a505521024203836f00f21164298834709d216220d3c149027a04243e78a57034e294252bc44f02920bb45e282c3057a0c1c16e85490af20e2c5da47cf829204ec09e82ed14da1f3c1928bc50a92295a52fc5430a9a0a9452bcbb905b90cbe1f8832f07de0f8c52f432f865e0d8c5af83f107c629a2197cb5f07e20f8c5348a57089e0e2c1a5832e96bf2dbc5af4bd381ba030a5e8c06911d92f3e037885a89e313c428e453b80da01bc4c6432584ba143429d8579021204141528407046607cc0c1832516a12d7e1f88b5e94c30fbc5304bcd85ba107c2034a6187d229825e5c06f10d12f260d88108978f02a400d4bc585da0a942a5853e976b04f42048213176912ee11384ba978703d40224227844a089a25dc4470952129c26884bb052d089e11382968b1f163c2ce84b097830c0c1594bbf80de2222475c06911d52ef60d0844296df01bc5b783e307de2b125b7c10116dd2eee0bb81128b230bb45ca854b060e14fc15e82c30549152e59f854b0ae204ec16e840702c216425d4c117022a058408c8ba897730b0c18382bc975304ec5d2cb4b02092e8e22384b9094d2e3e289851d171d2d0e5a182dc972b052417682dd172315242a7850d09c7138c5c7c10502762e1e08c816102250f7614c844707b9279e1f189e696fb035c0634b5f80de0f8c5264b5581ae023a2d5c4350adf16142b740cf81f6033a2cfc4db16f9166607d8b908b270dcc5ca458d81f62e3a2adc4db0ab5162e07d8b548b0f0dcc5d4457d89be2e922bdc4db174515a607d8b868a73081c5af448989ba1222242c4dd0909034e07d80d281a303ec06840d581f60352264c4d90991132e26c84ca80a303fc028448789ba121a02bc0ff00ad10ce26f84328873137c21c40a781fa029a050c0fd0141028e07e80a28963136c25844b589b612d2257c4db095d12ce26d84b2886b137c21a45078a72141a277c56909dd15562c385548a43161c29045638b26158a2aec5930ab9159e2cf85668aa3167c2a845658b5615922bbc57d0b1515c62c6857a89db166427643cb8aee0f2a2b7c571079515b62b783ca8ad715b41e545358ad60f2a144c535051114ce2998288976f0a6400040ef81f203ba078c0f901e1015607f8054831b0c940c64b9b847a2e6a029c0ff00a52dce14c8b729677081c5b042e3853a0b8a157c299055d0ace14c82b286670a7c1994331853e0cc2197c29f065d14c626f8b3a857f0a6c15f42bd85360af219ac29f06690b9e14e82e68227040408942e5853a0b9208ac1010229045e0808116825304a414485310a2f164c28b4bb58956129a2c8c431060e10b229bc2890796164429b49e593ca01bc4f04bb3851214e429b4bb180de28925d7c0f5008d148e2d58522866f0a7c19b40c981ea0322278c56909e12eb60a4813c975703d402545478a8e04f25d4c0fb00fa07e4053418d89be06341fc8438974f066c02f443789be10da5d2c18508692e8e12184b289eb0a8c18f82f681e70f2c27a80f2974302ec24d81a513392e7e07d8237017203425cec0fb047e007c06a4b9b89b6116425a4b9988920a7c1a88334972f05945a84b7f96fe0a9a5cac07d1709014e0c7832900a5029607e80a4972705040184b91970e15d425a4b8f848612d406885758b4a14162ba850487bb0f741eb4b4f969e10e25c5c0fb17152e361b880fb03fa01f45c5c0a709fe03425bec24309622df42434b8983ee03ec1ba807b01452e1607e8b848abf0a24052853109f3164c27c452d8a620a22274c4e90abd13ae275852c8a5716ac2954b6d81f602d41da859596da034a27dc5950aea13ea5c3c24301a913d6284856a89cf139c27a45098b5614225bccb790ab92e1605384ff01a92e0e0f3813097030aa45bdcb7b020d2dfe5bd810489ff13fc2cf84f68b0b139c2c24b7d8b1e16762cf859c8ab7114c1b88489068e156c2c74b7b8a26150e2b4854296f3164c2d043f587ea0a9a160c29b05812dae1e58b6b06912dde1e584cd16d215aa2d4c5a90b56166a5bac24904d60a5a59ec295051a2cf25b9c39b073a0aca297c52f05110ac614c82b096e304040974b6f853600022c8c4eb0aed1396272859096db0f2c27f859f0ad9033e5ae80ce96d715b42adc59f0ab515ce274857307952da62d585a8944328ac1bf8a2096cf08844394b65833209340ac45298b2614a25b1c44b07ad2d8612681c496bf09340cc829696bb141414484e90a692d6e135822896930b745a4813c96b30a6414e889096ab090c5aa4b57899e120a266c4d909992d5626d828901aa14bc5a9c59f09fd2d4626f8437169f0a242c285870a6515862d585608aaf16ac2ab45978a3215e62cb85788a8f2d2416f451b8ad2151a270c4e10a35147e054808a89c7138c28f454b8b1a152a28ac4e30a290bee14e82fb05652d360848b4b8a3214362cb850c96872d0c1524b498a3a15362b4854c968f0b7c5a2c2a91687152429dc5970a752d0617682a88a37146c09e4b3f8b1a146a59ec10102f12cee192818d07f210da59cc2bb05a5) (ReplayFast.packedGroup 6 0xd1419f8a6e89d713ac2d748f984e6065c14b42cf91f2040451b82cf146a0d4464d4a378202327c64b8a3b147a0f941b18a3892cf0cfc34d48f98202325216fc2ef05bd15de137822a8a8b03941d7454184ea07a2255c1ff040a11a222dc1c9045609bc06242cf820228d464c8101059e28dc1ea83d106960e12167c101148228d41ea83d100de28ec1678339068a0cd447c839d0716290c1d0839f071a022c04789670392082411081c50e2a09342568c9c859f04044ef8a3514820b3c161806f147606c415385450a8214542bb810908b612ac033834f11f112ae255814102020f541e88335073a1cbc20c8405147d327e0808a3507aa0ccc64c42cf82020b3c51e4c9d883228fa167c101059e0f9451c4c9b80ce23e264cc06f14750b3e08082cf192b325451d4c97820232560378a348d7f1afc34484010d81297e19e8a5e82d7059c0b58a82988b035c62245ab89be16aa0c7c4df031d166626d8598992704042c44c9181ae030a647c2470451323625b84a2809f0b44092804e86770bac19d4c8b82022982644c4b70831321e2ce84b4990b0dfc54e4b1387022c4a641c4b70821320613e84d698ff027c2354c7d833e04c263dc4a3094e09c41144c71896e31c46094c79896e11aa63bc2fd05c931d617781470a8d299e1bf8a668a6f066c626433b867614da639c35708d531c6251827109ad31be23584670416124261cc21d044227ea2cbc1dd1871157e0f7855e880f165c20345758aea2e3a52fc345121915d61768a5e872f15d42bd42a9872e0b9209fc13f055131b602c802e98d712c42ba856895ff09cc0bc443187ca2bfa214c431085131a62ae83468953133c2544af183762bc2633c1e7175115962b284b298cb017c00b4c5f867e317a631c33f067a2532630c19d0885244e0d881af122515962cd8565070d317e19e8912965b0fac1f28b2c98bb06bc4884b8f82922e3a62dc1170402044a62cc0590059315e1f28a4c98ab0b244024c538226045c100813698a3281409189e0989f0d14597413f827e14fa626c24d02b5312e0e2824f01153126105849296f70b440928b7a9773079c5dc4c478526093c1268c4580c200b22b8c20901151446072808a8813042420485710a21310e1828c4181ca00c215bc2b705b930fe0ba8116987b09ac61e4bef83ba2fbc08a4c3d84da045a61dc4cf094530e60968114986f03940474c3583ce0452619c19500c130c62a282a8985f2d04270853e91870f944614c0d82ae055414b48c987ca232223fc3cd03ce133c08a8be508fd2f8e16582a6813f0e6c1d182e4801b027c0064395981a0e525d6c21f169b05245a68bac83fb03f40fe418f81fe063a2d5c0ff0b55157e07f855e87970c6c1e54599848616622c6c24117c510de1e88436826b136c2c64133826a0a540994c0586ea30125abc44b16ad30b613e84d2985708442494c2985a20a9a613c1e7022d30960c881789847064c139811102f1308614a82930385157e11a8189176507f61ba81fd0abd2d3e2d284b4831f063c1948b4e8b57063c19485aa983f112419a4bc5978a015a5ebc3c117ad163e2c784888ac715b42b1835e983b0e745d14c1b983623d419f8a1498370cf41a088ec87970db41db83ca9833066c0314c1783ce2fe260ac24d0385304e22384b7094d30460a582f10a8d303e0ae8694981b113c5ec4429899e10a2187c30f008d2ed65da80d081e30f0413480f09817090c2584c0984ba0a220afc4f9014505760ae829302bd301e14d829d08420c4a602c1fd090d0b8e18782e298070c441714c0183c2045a5ffc20302292ff613e80f680870654021805e97f7065c221404f809e002a5fcc177022d2fde56282cb15692fd6298888697e7003c0574bf1892611fa5f7c20d012d2fb60cc8247052d2fae212819708812ef62158bbd02250e561ca82e497d311ec2a54bdf88022f7a5f3c365089a0cca5f2c20f09252f8e012840517c3034c2ba84b297bf062c21a447d84ee11f42694bdd842202ba5edc1a300c5038e071808889ff13fc0514bd9873a0e8c19a422f806200bc0cd8060845b087c11188d4839308b4145822e838f072414881c696f72dec1534bd784d2132a5eac0d300a62f162738502977305245d444f181ae00c209fc571080d00f609f84f100792ed65da84fc8b2b03ec11f80250b292ed628480ee974b087c09f4b6f879e0f440004b5f87b20f5a536c10116c5298614e800094af2e9409e4a518b3a15aa15fc367057d279e080800091070814248486b84f203da3e7c015041a02ba3e6c19500c51f2e2ce852e864b0bb41924591848a08a22c4c29f000115fe1268191052d15be49980671585152603489188a630bc4176888287bf0cf448242ad85e20bb443542ab86120b72094c06f14a501e61f480790a62113c080829f07ae0ff409483df069a1522094c549055a0aac0944549889e15222a5c205091d15261c583348a6301e45af853116be0f8c51145318a620f8c596453187de13a41f18149162a164457f44e982022eda21bc44f070b0acc1ce8334865f019c41c432585be0ddc192407987e201e2192c33506720aa203cc07913cd0b3e1b182be834f0d3c19a412986960aba03ccb5f02920cbc17683ef07e20f8c03c8a610f9a1f2c2a58bc50a2214fc084810505520dbc094851d0a3215342bc82dd05be)) (q (ReplayFast.packedGroup 6 0x28720eac1c700e20f4420c8031047e07542ef80250e6218f45128a1d0c7f0dfc1be839701a118f60a385f1954217ae0378a8083ab1ce401285de83a30f441d283a308320e9c018839b013e0d5c1a685f103a209145d180c703aa17ac39c875f0e2a009405c88548bd7177c01287310e0617a64ac849b07ef051c55541d5818e18ac31986130936253c03289d683a317c4232835708a20f441d283a308320e9c08081c303d6081c10481ff07ee18cc31886010bb2184426d8241096a061c07e85a10b4e2ecc2728c0503aa074452743f786ae070c10482070be230841a6846508a20f441d283a308320e9c018839b047e18f42ef80250e621cdc2f4867107ee17aa31ec7390bf6009403988448be30d5c61083d1074a0e8c20c85f10e72100c2ffc4430ecd17c61d183a506ae30841e88419080a10042f5c4430e6917a60e1828d03d608242fa83750b1e125424d822b0e05179e31984050c35177e45485dd80de222a2edc3d507a20d4c15983a908cd16465cf80d10d1e02c41378590830b061460445b980ce24f204cc0f5013116de05480988b672c9c0d88a1c8b5b04ac09682968b5316a43ff880703661fd22d4c5a9103e06ec3fb45a9836206bc3fc44a9906220140d8881a8897112c2544583897e11aa030c04101ee0a2c146828f00c115f64e5821f132100f60b3803c80c3018402f80a901ca02240458357038915ae03689f28acf1c6c38e83d688c7079c08a8481041e118c249454f805230622a0c3d91911145e2a782dc8793112c61d43c793e601b44a943b9822a064c08b4387898e0e7c2904331833e018a157c223050b087c4aa4273847e08dc3d341dd8902134a0bec1ed034a06f2075c3b9093213242d484b081c303844d58b13162103860708b1d070626b2070c37f06fa26ca06ec2db0ad6159c1c3408781ba021c07c80fb0bfa17fc00040dd812203ec07e80870bb2176c000408782fa038413a808701fa03740ff824f052e1ebc075819b04e503ae0be80e1049e03f407f80870f5e09d40ff82970a2e150415740dd82fa03f407f80eb020203742d9800081bb037419882490af903761988249052607740be808701fa0374611828481bb05f406e8c6481d705f406e80e107920f1c1e4817d01fa03fc12480eb0afb07740be80e1010e03f401f8284879307740be808701fa0cc4149824915fe0a12198c0e1079207740be80dd04ea021c07e8331052e09ce12b8273032a145e0c98016879305f406e80e1052a0a441008c65078f03d43e04331817e1f02142c25704e709cc1428000855f1dd43b981390eed07760be80dd01c209d41298541052a05620bec09101c10376070809101fa03fc06e805901d50376070827502fa01740ee829701ba03da0eec08701c205f402e87af004e09d407e8257055e000413981dd02f10abe59e82858bca04e42f442738bce04e42f542578be217cc000417d81fa03fc075c5b30b620002070c0f901fa0a141d382570a2e00440be80eb01c20eac15740e1812a0eac1d080e1066209cc143c19b02b109ce07c87a30f3a1e7c3d287b30f41095e28b817d010e0eac1d3825682fb145c075820302fa0f2406e808701f201745ba829704e60a1c32381390c810a1e07c80870002105c09c863e82fb03fc07c802702f903ae07580f9078e145c129819b004e0562075c0eb050e016428bc0ff01f205f2143c3ab074e0a1c04380ff01f205f412bc0f900220abc12b85170afa0a8c326864f000115f632a86530001145e324864b00010a1e07c80fd050b177c2ee800084af1eac0a387c4824f094c0ac40eb824e02a4093828504ae021c075805d050e080c5ba80f9079204e420bc6450c8e00021e4c0f9078f18ec31e8000850f0a14075812700ba0f1c10180f9052e09cc14343c7850a03a407542878c8218fc00040eb81d60a4c02f428581fe03e414283ab0f050a1607f80f9050a15f43c0428584ae049c04380f901fe1dec09c877d18461de41018095050a093c3e1877e850b03e407f878705d21dec47c878b074e0e841d684030f0a0cc43c4841706561f9a12bc0ff01f21f440bec5b70b720002093c0fd01fe03e43b887d101fe03e407e8771010e0f24143828505020f1c001878f0afa1e5409c8791184609cc0ca817d02f21e3420d810b0faa0a5c12b824f0f321e4c08181270a2e1ee42d685830446132c5ef879b08461e5a3eac0f901fa1e3c04381ff0f261f0e08187b9043a1f0a3e8c027174d1f0651080ea8f670a8c19587e28f631ec43f187b3068a1fa23d8c7c10f620d043f247c1867a0cfc3da454184a60a5c0cc85408f5f02fc2bec24916b5021e04387d500de1f422a0c19b002d021e3e885410afa021c3e880a9011a0d443ed81b10f8115f604387d1053e03f403387af015217b400040878fa2021c2a0c0670f5d021e14f80fd01f602a42a080870bb200022a0c0a903fe03f407c8be70b1204042a085dc8a430d3460f4153831614842c2815302d215f251dc2ff188128e61cd8c12946f05d46004407880e04ea510c3a70119256e4ad89a193420dfc1c08afc93432c241c18af692b726a44d0837d133d2566510896512b60df44ac4a2194420e0c1c08a1a946b28d4538896f0706298a51aca3507020df44b64a3594ce25e247fc95f095a25822d7c3df14aa296c1a088fc87bf16bc1ef88fe8b5f) (ReplayFast.packedGroup 6 0x47c3f84055803e008434a4053908621241c188368073014c01c83a9075a12fc07e4053849a010c0e38b61052a082428881588073093402183d507a2119c10581c300a60ddc01c854501b900e61268039189a0c140ac403980aa03ec0658043049a0f541e884670416070c174805300e21144042814103560a3c0bf819b0322066404a830505fe03fc0ea81a709220afc16b87510ece00e426f83290626074421584770ead0b5e2b485030a0a139c2d28c0b092a126c115866b0e221bfc194800700ad07562e985690a0a16946058495093608ac2e041a78086021412683d507a2119c10581c300e2014c0658055033606440cc8095060a03fc17f817f051e03ec1d582e906ee0cd42288141034e15a4281850509ce16946058495093608ac38880c70652057c02b41a787a2010c5e0845103561d443b384df065207443ab8b3900731b043b3842d0e8a012401c841f081222fa07fc3d1178203ec22885990ea21d9c2e986c109be0ca40e8875701fe2ce42168745009200e420f88cc81ff1a142e987670e56006400383f9105902560cc8191033603ec228815d07fa0c042cc87510ece174c34284df065207443ab809516721cac00c800707f21fca04ac6c10ba61d9c2168745009200e420f883480ab032c1d5805306ee1144126809507fa0c1418082fd16ca0a1c0ac828f02fe064402a40958756032c317863309b6010c311824d07aa0f44233820b0386022c029837700e211440ae8c4d178200a41478191033216d42ed86090c0203fc19481d10c4e025430b86090b6a0f540808491167211ec23b861f009218442518039021a230204ac6010b6a18bc08082c3000e0fe400c880b012a043430840cb833a103c626405380a6032c1d5839d0c55032e12683d500860f44233820b038601c42288085056603740728537005e022c311861b07fa069c0ea861680a709341ea804307a2119c10581c300e2114404280cb0116014c3af8751073a2dcc39c80dd0a6e00bc1fe81a70e5607561b782a309ea0d242ae8552834f004416b40dd87a203740ae40538196021412685990ad20ff4281850502ba313427385a50a6e0a3c0cd8191033a302c1ce85cf0d7a1d6c24a8053045600cc01a80c701ee195a042c24d07a200745b2815d050e05641fe828f02fe0a546108191033a07140388451097e10441d5839d06020bf402a80850eb61d7c2e786bd048604d419484b50162168c1148585183a10d420d841d09aa1d8a042c24d003a2d94143815d07fa0564147817f0322067414a81c508a212fc1e8841107560e7418082fd00aa03ec0218c2101160f545ec8071016e04d434287510ba61b043b3832909be021437c810d034e03140e880930ead07461d8832b06d631a42b641a787aa2f640808229183a28d2042c6c10ba602540488757008a031432d832b006a22e202ac62b0c6618042da86090c5e176c19484af0b46139c2c28435031a106c20f86170c3e0b5c18b800300660152021c3d107460e940e88085003a010c0ae824d01bb10440ce8158810b07541cd81a703a20e9c1d283a3013e0f442dc808508321044228835708ca3054126819d051a07ac103820902b200bc06e862b0c66176430086310bb60dd425785a109ca13e424483fb0c2e0b5c00180a481bb114427f87710ed601cc06e477188a201cc2cc44ff8bf217ec12184b50b4a141406980b1017208a412b41d5874e0e8c1fe81d501fb14dc0ae4085838e0214038839b034e0e9c1d283a3013e0f442dc8419082209345b08b3b033a0a340f5820b02b200bc07e823701ba17e42fd85690a0a16942bd8495093608ac12b42378eba1dac2b485050b4a15ec24a849b04561c4a06ec0fb07aa13741ba84ff0e721d7c3428237092a128c25382290162031406e871b0e8908de3af81010456031c38a8959146a08dc08f8b8489ff13fc2b4415f892a040424d8959146a047c33540fd87aa18ac319861b0bb218c426d80fd06ea176c0af85a1096608e43098229045602c406284a301ba187c38dc04108420c5a06ec3b3063203720afc37502bd176e24a849b0456184a212c101084a05ea2dcc3a7074616e429bc02f0a6e00c22dcc39b0bbe069e1ea81a70a42071a0e8c35306aa071a021c1d1074e18141d18695004216f40ea839b0d460f441d28419006204042dc82ef05b62964547869900861a240b388c7008218ec06280b5134516e604f83d1074a0e8c20c81d515aa16e40e3834f00de2c822dcc3d1074a0e8c20c809f03aa2b541ab85b883ab0e9c0e88605074a1aac1d1869507a21064018839b013e06ac1ff86a703aa071c61084650bb60d3421f871b05e60bc44948a0d151603345a6899f0426031a38dc71b055a217a38dc6ab07fe1a9c35183d505da0b6c449869906fa1084251889a855b0f5443b8887175a2d344528213094d07561d381d1074a1aac1cd83a30d2a00c404f81ab06ae0d541a781d50e361aac1ff86a70d460f5408082ad05da0b6c44c8699095a0fb444d88970842128a38dc89f00de221a0eac3d505e60bc45068afb15162d342568213094e2bf20e8c3a7074600c41cd83a5013e07440e38355069e075438d814b02a21c764f9806f13d91c6e38d8bcf10c11c6e0a488790ca701bc43941d587a2106401881d50c3619262ef86478c7a051c320ca9905de2a3a31eca1305de))) (q (q (ReplayFast.packedGroup 6 0x9cc0ff88ff012a0cf425689a2858303dc02080a901260b0439f875505aa0f2c392425b80e204040d385cf003e06245ce85050b4a0c5c18880b30cae02a4048812f0de619f412d81ef0b150c46428833d10a509d60118043038e022c10481c5048a08c4038800500720ebc018827506221194204802502a2052c39c89f9095a27ea204c0d5065214142d2840888cb1c54202870288130e5c39c83f907f7052410f885a87f321d443982ed044221dc1c8884c842f086c10b8872872f12b418b432990ce05244404317896221fc10f888c862309d41e88039000a106402181c7011608240e282930d2a1aac1ff830f88861a9a171c69500420bcc17885bd00be300c57e8ab115162eb4506427587a200e400284190062008c02181c7011608240e28245052609d434a869b0d1e05e401085bd00c6004434882a305af2c34547821f156d09d61e88039000a106401880430046071c0458209038a091414982750e061c2401288b1112a074419e848f17ce22a213ac179003e07c601285c7034f02a403141799166222c10f887c804702ec02181c7011608240e2824505260a2c002803907a2181431586230c260e745b980310832186c2f3818b0046032c1c6839102f1008e058802283170f445b9838b071e05e632388b1112a0cf445440cb81fe257a011c61b0116032c07e86170046191c45982211115032e5868221156d008e30d80cb015217f4080806305aa16d4187802302f220cc01a8608819703dc05482e305a902ee02181c7011608240e2824504620a4c002803907aa04041bb8335075e129c063818b07fa310c63b830112b2256c06586050c66188c30981f109b6126c05d84b30bfa169c0548091025e018c30886010b6a096c2af40cb87aa010c1bb8335041207141228005094e040463b8a3512b200e40e38c4307fa0a4c03881a703aa1a3c0f88c49019507c60c3833d1302051c42941d5817207ec19e8272834f1d443848b9f09360e5a0c5c043038e022c10481c5048a0ddc06383d5000a129c14980390316069c0ea869b0ea21c2405c849b03fd0756104848f038a09141ea800506ee129c0218335007207543558715017209cc0ff832b093a1d5c23b876c83ab082424781c5048a0f540028377094e010c19a803903aa1a3c05b81ff092e23fc38c809508ee12b4385832b138507561ea8377066a02e41968272834f0ddc06383d5094e0cd404581010c0a18cc3118613093607fc05d85fd0152024c09786270c020cac5388a2b023e20aa0c5c043038e022c10481c5048a0ddc0638071000a069c0c586310c66114c311418b8086001412281d107aa0ddc253833504620a4c01c80fb01722e7c28281d50d561dac3a884dd03fe12743b6827306561d5c23e86f903e2096c144818b0bfd09ce2be898083ff275c4b281491315075624d89d712ca262c0a4869b08a61aa20e8c7150e26114c38441a78086071c0458209038a09141bb80c707aa001425383af04620a4c1458039034e0bfc0ea81fb0d1e1c54389870909b60dc40fe8719092e07420fec37705ce1354188842100be03dc38885c10c8a0ca400f8b6c83f702e44ed8987043e26620eac3d506ee129c30286330c26126c0e8cb371466054445a41a786ee031c1ea84a7066a022c0808959146a061c06586050c66184c24d8b3702922ab2065c071020202d405c84170152024c048812f0195061e4dd89c706fa276a065c7150e261c2438586e90cd60cac0f881210ab502564e98149130d00160218251075a00140e380158ae20712002c39f07520b941ea8043066a0eb4128803908a2118425f84b9000a070c038808b012a032c00a80c504de031a00ac28f00620f4415981010392256451a895b034e03fc0c3861301fa02ec30b85fd002a09d413c81bf8c0218440868608830f08fc05c87030e261c240128371030e03520d3c1a70c0903f631182a30c35032e1ea8043073e0cd41d484b9007209441d6845108c212fc00281c300e2022c04a82e50456031c0808a3512b20a5c0bf80310196181431886230c2603fc26e8371046a02ec07e85fd0122024c3088627090207c412d832b08de1fac29640cb8196069e34d86a90d1e0dc45cf818781fa1402065c0cb017203fe07f8151028e261207fc8550292213207ec4e507e20f9c24240cb847e1c0c3898709004a0dc406a85010a061394065866b033e06840c985c10e221acc191840302a5032e0fd812109110256351875d0e921cc4315823f06e2009407d80d50a021414272855d06920a8c39280cb0456025438640cb89ba096414780150cfa061c0fd8288802b00545b8409582020a5c0bf809503f619f400a8132812b13740808289090e096c23681e90de5001601882e507a20acc1ea8335051a0a540f58207041207fc0df822b018e001435185f90e921cc4315807d004a210c422807385da2102002c0310202256451a80050c0a18c430085d90c22184c26e8187023e096c11a81fc800b0f44159895b000a018c0018073010a025439b85f504e61c0c05c8b8c812b009417782f30bca01f449e40858d360094397407380a6021403985f6810b01f419f82570172214a002c101146a256400b80050b7a171c2e585b10b7608fc012811f0b2500161e882b312b6040451a895900aa014c04287090bee19e405c80050fdd021603e833f0bc2) (ReplayFast.packedGroup 6 0xffc35381a305c610fa0f4c10f05ae0bbc0f48a8115562a641108391130907a60f48af315aa088c1c8899483d3087c10e89d707222ca2087c38f0726043c0e88641043a268c17789b883a32adc1778ad4821f0bcc1788a8b156208744cf40638072001402f86ab012a181412180350d1e010c34a83d1083200c41d782b30046114403184951816169428280d301aa043c03883ff18420c3a031c24302f2018c0e680b10722034c28285a50962087c5fa41cd838e223c10e8856838f088c10f884e80c70fe4440405f806a0f4401c8005083202540188043075e0acc02f86330e721c54012806302da0e441c780f10652088c1fc416d829e052443a82ed10ed053e42e82ed10bd03c607f884a80c705e408783930195017e01a83d10072001420c80950062010c011845101e2186c397870302da018c0bc805f029e087c0a38a06829f2a0411080770269018e0b6803501e2025430d8043000a008c228803900620f4420c80630482136c1ea846708021cd40a780550b8e062e0d18442829f1c0c19483fb0e060ca410b861b01f60b3c42c8873029e088407f80d301861414616828908f20734376416d806a03c438180950c36010c002802308a200e401883d108320ebc0318241092a0e2c1c98c0b0b361694291850502da100439a818101aa01c46108442830305440a583c682db032c059864d17fa00cc08780550b8e00fc35b81390302097416783ed02d9043e445821d10f903c61e88039000a106404a803100860ebc159840501e20e2c1c7864881e3008c2288241080a12d42d285050086001404a803900620f4420c83af006a0acc05d80f102f2191c1c880cb0442088c540406384820f542528063080a12d42d285050176043c31b8719004a05e2087c241093203c63098709004a030603b80d48177017c45980250c25018e381873d0932017c1948151029627ea02fc17907ee28c201ac3d10072001420c80950062010c1d782b30202091403181c904560e341c880c104b209c4135826d017600d431986230c3618dc30885fd0c12179c26d8241078203e40c08647112a222c43788a11152073419d403581760914031822b04da09c41478005008602541d781c9018202c41ea83d10046119c10581c300e200e40188451047e034427e8509021e062c3b6865b0d8203c4019803500be174a0c5c4050269043e39e864d0d6e03c4019803500be171a05dc24500c608ac1388259000a010c04a83af0392030405883d507a2008c233820b038601c401c86ab0c0a1abc31d824307822ed2031c24507a200e40028419008602541d7802308a21254250839304520a3c137826d00c61aac30286af0c761a24605859b16d22f5c20d841d087e1a9a031c245000a010c04a83af072608a4136828f04b22d6c1c7849507aa0f4401184670416070c0458039083200c415980bb021e191c30d87390dda1adc07d823f0af6015426d81810b4e171c5d9806303de003c338410f8bce052c01282cf0dda043c35b40bb848a00140218095075e0e4c114826f051e0964250838b092a0f541e8802308ce082c0e180710072106401884510bbe179c11f80d509fa14145b485a50176302c39c40bb880610143b3876d0cb610fc1e0841b099502561ea800500860f4401184670416114401c81ab049e0eac1d081c300e2036c0728083012a08a40e482710945025617283d108320acc1ea84a7012a1c34347870308ca032c32388a1070622ca04ac3d5066a0f4420c82b3012a1aac0f4818a812b0f4420c82e507aa0cd41598095031602ec32385e90e61025611c82e507aa0cd41e882b302021a5435185e50d3628d44ad849b06e60a8c25886910b3616842ab855d068e0cac34f83f307da038415d869907660c6416d830a8047001401c804303560f541e88101038e01c4011824f07560e8406d80e50106071420c833505ca0a340f5820b040e08a425380950d561a8c2f2869b0d1e1aa432f8a3512b2126c1b9823908a604842c7409587aa129c172833507a20acc08081d1031607a404a80bb0b42191c27c872f0e6217d43388a3512b20dcc08f80a683d30b9439c875f0c8e05444ac418b85ca05e4194818b0e721d7c4ac895b05da0ab20c5c405031507461e882b30e0611940e88647116102561728235012a02ec32384b30317126c39840bb85ca054420289590e61025611a8179062e12b41944023838e01c4002803900860f541e88101011608240e2828b052608c4122802301f6025425384a5073a00c420c80bb0d561d4439c8715004a062c06a84030a0a1d9c21f8423099e1b040f481390302097437c82cf0f5221cc0e68288817700e402181c7011608240e2824507aa001404a84a7073a00c4011829300e202ec2d285050ad201540f881a70b7902ee1e88039000a010c0e3808b0412071412283d5012a129c1ce8419094a125401182930af6302c12d86950d360ffc22986a70d5202ec21f425b880a1004397873508a610fc39b80bb899e123a04ac0230176010c0e3808b041207141228231052601c4002803907a202545b98bc105660c043af86a30e1a069c2e7801f173a05e428283290b4a0e5a04ac02301f602ec02181c7011608240e2824504620a4c1458071000a00e41ea827517b20e743af80c70d461d2438684db04b60074182802d01aa141c16086570166)) (q (ReplayFast.packedGroup 6 0x2a840d1819f00ba028408f8812817b00141e88039017a03c420985ea81e3012c01a80230076307412283d5000a010c1e8846704160e742518271052e025401c81a3005a194a05ec04b0ca60b3c0308043012a0f5400283d10046119c105803500763074122839d094609c414b805f007200b40d1819f00ba028408f806f1021028634284010d01018601a83d517b21c740258035004600ec60e824507aa001402183d108ce082c1ce84a304e20a5c5ec80950072018405e8861060a00b402d8a250346065405088bc817b01bc030804b006a008c01d8c1d048a0f54002804307a2119c105839d094609c414b80950072216c182802d00b6281c0d18195117602860b386be80c300d41ea8bd902022792025c043012a0f5400283d10046119c10580350076307412281c3073a128c13882970452017c5ec8039020201840a5814713ca02c4038804b1762281a030c07107aa0f4423380610e39018e03789f280c30b3c05881510be2012e1ea84a308a20f44209843b0346065c0d08c7108f206fc00f81350ba500ee02f8035073a02540218063018e00ec00e80a1017a043c030804b093618ac00f85cf01e2088411180cd016627b4483865702a2022c5fe827d008200fc54084d5034e10ec21640f1806a0e7402180a100c2012c24d8749012a18ac01d8063018e017c1ea8bd90046114413980c107fa0c0409a833f12fa051c4ab40c1803a03c2025c061012a00d41ce805f00c600ec05080bd021e007406383d517b2001402183d10046119c3868613003e1704060804b05fa03c606580ff0296254a025c959028e012a060c70d003a0e0c1c080cd016a105c5fe8c2d04fa00fc020847708f21354173842d013624e40548bda80c3025401a839d00be018c01d80a1017a043c06383d517b20304078870d0c26007c06680b50b82105c5fe80610082051c173895881e3017c04a8035073a018c063803b018203c40358a88821f031c31b87630e3202e424d80c0817b028404a8035073a018c05e8499092e1c3205ec05f0142090426d803b012a00d41ce8063018e0f545ec800500860f4401184670416114425885a7018202f43868613003e033405a85c1082e01840a5814712b20bf45184061954e24541bf806105ce2a7205ec10104c203c416787dd13f6053405e8bb30c56047400f867d18fa173a078c147043a282a050c03b012a00d41ce8063018e017c00286330e2a1d7c05c80a10eda1274060c98b028e2592050c00500861d4401a839d0ebe025403180c707aa2f6438a8633017209cc195875700be00ec00f85d3003a0f440118467041611dc23e84d3185a0a2c1478097034e070a01dc095006a0e7403180c700be0f545ec800500860f440118467007618cc3a887150ebe08fc05c80d304e6028427e837b0656127428487570eda11dc2698c2d04b203bc32d403b812a00d41ce80630086030401d87090e9202e424d80a08183025401a839d00c6031c02f83d517b2184c315849b0142043c18282ff12b203046428aa6818308740a48af28143025401a839d00c6031c02f81ff060a215a01dc05f048200d41ce83d5000a010c1e8802308ce082c06080a10076070c14580f10936126432b876304be02cc26980d308ee13f43aa8509077603ba078c3d5000a010c1e8802308ce082c06080a10076070c145805f0482025401a839d00c61c343228497076a02d438c80d309a613f423684770ac21c2c051c32b06d60d7a01dc095006a0e7403180c700be0f545ec800500860f4401184670416114401c8071038216641fe840100761c3432280b501e228ec4ac8149009725fc1be89808077126c24c875b0cae1d8c05980f1005a068c14b843f04f6108435e804b0e7e04e401d88b68143030404a8035073a018c063805f07aa001402183d10046119c1058451014201c40e0859907fa1004097849b09321d6c0518762825f025401a839d00c6031c1ea800500860f44011846704161c3438884970e32028e5fe827d052e13545fd81a308420122050c0c100be090404a8035073a018c06383d517b2001402183d10046119c10584510072040461081c3051603dc0f480a105fe316409780a309ee2d4c06980d503f207c2051c15f093617e4051867c83f302e411082230bf201f4483415f8e1a095c335815f0b0d0286120810103fa140428280a109f2169400184b5025e0ff407881c704ae19ac051c07d06e607e405141fd81a603540e381f180fa095a050c2410a02141427c85a5096a0ff407881c704ae01f41b980a083d3025401a839d00c6031c1ea800500860f4401184670416070c14580f700be09042288039015e024c62c81e901a603c428283fd169d07a61ea800500860f4401184670416070c1458c210182017c12084db012a00d41ce8063018e2f640e3870d0e16125c1c1838106d61c640fe889e838f071c5b340c180be090401184511816169428280c0821f0734440405f806a0e741ea8bd9012a001401c80430d561a6c02f8039000a1aac04a8605048600d41ce86a307aa010c1e8802308ce082c2288495183a128c605824504e216940e182290a0a01c42c880c480bf017c3478063848a116a02fc6a30c0a084c05c849b018e0cb44e54035812a001401c804303560f4415983af0062106401a805f0d2a1aac302868f00c600842de810f03d2) (q (ReplayFast.packedGroup 6 0x129c00282590516037400e804b00b2136c05e860d0c2618ac11e81af0376126c3f087cb096902f626d800501f6090c297859d16a612d42bd80d30376088c3634059818e001437086330e2a1d7c11d81af01f602e43dd8b5d01a5012e06383d5094e001402586e10c661c543af823b0172033c3df821f0f75012e063800509b6162c30686130c5608f424d84b30b4e2ecc3f0821d0f7900ee01a8005011e00ec02580590cf21b4c09080ab8362247a04ac2590b1501865ad82290de209b408686b880b3012c01d8005011e0f5402c892100be245c19e891d066a0e341c581c9124e08b438a84590d8d017e1e8830105650166025803b000a0f541e8846b006a06c4370860d0cca136c12184530236047408f86df00b21b145f4854b08f21b5c372836b00d603ec00280d1171614142f68289012209a43214059823a046c07d824309b6073c144850500d60342025c03b000a06ec30680770da500ee01a80050076012c3328601010219e2025c121000a019c1ea83d108d62bb2021c101032205ea01dc005011e0f541e8846b006a04043da894d12461edc01c811b023a047c3fc803b0c1a18cc3118103035a2e6c30285a7176609640b282150c12184c6128191048e05641828c6c807700141ea83d108d6047c08e811b0f6e248c4a687b500761b843a88103035a1aac02180d10a02141427c82890b0e09640e78165042a17ec37c86c10e2a080c0c88247181a0562021c0b1043a1c54123822916b609b437c810d0d8100ee035813480731a1430080f10b3202c410e801d028e19ac32f824704520a3c0ac4035800a00e433286850c0200d433c808108b2018201ac00500721994342823d0c02040404f83a3073619c433e8035096a1694282803b035e294c5248353069a291452582ef06fe034a01dc00500721994342823d006a12d42d28505073619f4300810101e201ac5cf805f11f500d61cd83a3020206ec01d81b1008625a401a804a8073001401c805903761b8430680ab00ca0252055c451000a1b4c229807d0dbe30ac2f64095800a1b841ea810107460e6c36c80bd01560e6c1d180050c1a091c06e801d012a03140508576817b0f44080803108321a2c0a3886e8143001436686e104861254112858d0af61a2c2d280dd0a0a0074069405980720f541e8810100b2028419c83a3073602f408181af14a625a45278353018e031420c8411148a084c123826f033a04f4115851d0946150c2208a4d054e108416482c3057a291a05ec00507aa0404370860d0db2090c25a85a50a0a034c00e81470d16037412380ab894e1b1c063849b12f10286038800507aa0f44080846b14ea25d452981af0da602845ec83010b5d028600283d507a211ac08082b3075e0e342d74059807201c400283d507a204040588059035e087430686c7019a072404a846b0da629d4438830517820ebc1c585ae812b07241ea83d102020e8c1cd84a304e208a41238031083221ba02cc071000a0f541e881010f92294c52787c708d611a41a6809f07460e6c5258a49083210441bf819d0c561d7c36c823b019a06d403d84b510d217e42cd85a7005e2f74108852b00b2303412c8bb303ae060c3798aff0d7900e60028101007200ec030806b14a60d5c47d406187aa0f44080846b011e241202fc39b013e00ec080835706aa0d3c52d8a6f14ca0dfc315875f18ea166201dc005020200ec5278903011e0d3c0378a6a807700141e8810100be106401d88fb011e040447d834f00da292a01dc141000a08740d8803b0d8e00740114039800a0f5408080390086012c0ae805f01ba091c030839b094e031c4bc8969043e06c4363406188a200141e88101011e0acc1d788d111f623f41c681b107be1b4a02fc451000a0f5408083a317b20c0404785af11f606c4369404b800a0f44080804b028e1a2c35581b108b2293c34d83a30831012e00283d1020221bc41d84190746023a021c005020200740218973149e240c5aa803b07462e4a021c01d000a0f440808305006210440a08157033a00ec4b488fb16aa02241cd80c5018e09bc0558296807700140d886e10c1a090c06a85050b4a15ec10f813d0a3214345e44039807600e41828031028200141ea83d10202010c48288d108d60d4c19c839b11fa031c109813d0a3a150c1fa890080870014080808f06ae0d3c0948a6e80770014080890314ea0d5c0474039800a0f541e8810100762414468846b07460e6c01c403b800a0f44080808f06ae0e8c1cd89750073106401ac0c70047091c06e400587aa0f44080804300720014011845108ce082c04a803517b20e7402f803b183a128c1228271038608a414b80710162012c03080a1029202f42098305034203c407f8bcb10d903fe0908bbf114d02f6030805f014205240258095006a0e74011803b183a091400283d5094609c402183d108ce082c14b8bd9007202f42ee8039012a0f5401a8bd9004600ec60e8245000a010c1e8846704160e742518271052e012c03080a100be052405e82290162070c0388451020200b40cf805d01e203fc0378a4e81ff047c037881c81e31a1409a8600817b040453588a9005a016c0ca819f00ba232c4138167023e198a050c061009600d4011803b183a09141ea800500860f44233820b073a128c138829700be2f6404a8039059e02f443c8305005a) (ReplayFast.packedGroup 6 0xc2ec807f014d03b6011800b006a0014306839f074a0ea405e808f00621814076814708b6031c0e68612806b0684080804c80170014306802307aa0f440058633006a104420983a317b20e7417e8305033211ac311862b02b2116412384a7018e184c0c3849b043a2bd201ac0050c1a002c011810100760e8c01a8293009b0a44098403b87aa0f44235808f019d00d6002860d001618cc11e862f004600d4044808f06ae08341cd862b0076116c309849b15e606c459b403b8c360c8431983d50202125425384a3096609c401d85a2806b18bc30d8321000a18340058633047a008c1ea83d10202033c228846b08d212d41cd820f0b4600d425384a304e200ee5f68297006218140c981470c12054c43740358736027c22d80c700b200f2005c0050c1a008c1ea83d1073e0e941d4833505ca18ac0478623056603b400580cf0986116c063895b007a06bc19f8ae080170f441d283a905660014047839f0c560b941ea83350c1a046426284bf082a116c0a08199018e05644ad802f01fa041402686170a1e004c276800b0b51008e00283d507a20404011839f074a0ea419a82e5011e0acc019860d0c46180430d862b01da040c0f9860504aa116c0638613146a08cc08d8121006a02f431784df031e00ec2da8585033614cc0ad84bf0f6102f612a840d00a306740ad403b864210e201ac215017900ce1e883a507520acc002808f07aa0e7c19a80510da61b64019828f052600ec25c84bd006a08a424f80c50dca03fc03e85ed0122024c36286d7090611c41958b3081ff24b46318944806b0e7c00286d9074a1b4c1e883a90566023c06386c7017200d201dc39f000a1b641d286d307a20ea4159808f05ca0f5419a845b018e1b1c4ad80b90075014600283a5011e0e7c07680510496116a028c005074a023c076839f018e0142076c4b9097a033e06781af15e1033e49081b1129901461e883a507520acc1cf82e507aa0cd402884bf0142033411680b70e121c340c388d7067a236a066c9270362254205bc22d0e1a0e0c1c08938814306bc0dd808115b22bd44cc83830e91014601e81af01022bcc4ca804b84461c2201ec8df127a253c1c1822d0e1900ce1e883a507520acc002808f073e0b941ea83350da61b6401980c70d8e02e401a895b007715f40ea833f097e237a01ac4b9097a274c4d1834511bd00ce00283a50da6023c1ea839f066a0ea4125845b097212f40ad80310d16051c42288b1068222a2011c00507a200d401d809f07460e6c019821300461b8430686650d9a1b6412180fb0236047408f8121009602840e4845b0162031412380ed083200c434581471142034c16d8503007a1b442738051106601042df40a1800a1b8426d83d50202125425184b304e2168c2d3858517660594358817b0836108c21986dc80970014306828f0526116c01cc22901620282011c03300760e6c1d1809f006a0f44011811b023a0484081803908321aac30286950d46136c11e80fb016e09c4025829308b608a424a80b1096616942d385051766034c0b280210d1206542de40b78d461aac1ea86af0946125c0e48af3016206bc0d88134809708f426d82710096106c05b86a708461084344869902ce05941d9831905b62ecc2ac830c816f106c11e832108662d442c081650b3a1a2425a842703621a6416d8ad48097040421f817b0d4e1a241908169172d00e61ea83d1048e037422d801d005e1254251819b04e2056c1148411016200e40d781b1035a02dc069859909fa1ce43af85570882106c21184210d82012c3a240b787a21044319861b0c5612cc2cd85570882106c21184210c12187c025c167019900e61e884110072186c315844115a6108416d861e80730f4420880fb0476034c2828b530b4a15ec39c875f0072108456982db0e8900e6080817b0d8205a40b287df0a5d008e1ea86850c0208f401c80230086091c22d8495094612cc13885a50452141405880d280870f4420c80311115008e00e81470046197a019c03b073600d400283d5094e031c01986650d0a1804335867d0172126c4ce8039835e06c401c40338736031c1ea84a7074600141e8811b023a00cc20c80310086040c35586050d1e1a8c06780b9093606bc4ce40438d8e1a2c0a381788067047408d839b000a00cc05b86e10c1a1b1c121804b042a010a05bc03307460e6c08d811d018e0f54253809f019e1c54309870d0e0608f407f81b1016e23544c7899d069e0df44c840b7816e184a07fc0fb09b612d42cc81350b4e007401080b51766170420b8165174e00fc35940cf8736031c1ea84a70466010c0d8821d043e276c1ab88e48087031c1ea84a7017a010c26d804b0c56126c25987e10f95012e26d80fb0a5e16745a9857b04460342021c6330ebe03ec05c8b9f0f762d72019c3a30736046c08e804b018e0f54253809f000a00cc37086330e2a1d7c0d781bb0172263c4ce81fb06fa0d344c84033823a046c1cd80c70746001426d805901f6090c01986c70db202e424d857b133a169c10a8bb28067136c090811d023604040d781bb096a166c2d185a70aae16145d98165017a1c3438186b3008630940c8841b006610cc38884250e0e03361d9831905b60c3205ec2190436267202cc39b018e027c002860d0c2618ac0d781bb09362b744ce8af506fe0d34573404b87aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2c440a811f01e1010e011839b074e0e941d1809f0006002c167800507aa0f4402184110832067402b81af0362244c4858469069a243402f80dd003a02841bf837d11a624540638227041e03c4090890e814318ac2cc875e80bf091c063806d11a5015e01180030016241c0dd8a85069a01a453e40238006002c0118043009a244c54281bb120d013600283d507a2160a021cc5d1501008e001800b000a0f541e8808f01ca039c1d583ad01ba11ac20c8a8103622aa2005c00507a2008c005808f01ca039c1d583a1075a037436682b305ca1064320887c8017001401186d307aa0f44021800b08d612fc25c83a9098624441c382b315420cfc5474043800a008c36983d507a2010c19a838507160e340e486c7009a0d1446989150442241a026ca77152608844be4043800a008c369802700be2a841a08910804f297c54683411211008e00283d107460e941d3839b0d9a183400980390d161064018802510f9004e36c860d0dc20f5436384a7018e02e424d898a80170f54554800b15462f640118335074e004a011ca85000a0e2c1c681c9155a261c11086c68027001430683d507a20e941cd84190db200e436384a7018e07ea005caa9000a0f541e8800b013e0e8c1d283a707362a6c20c860d0db20df401c84a71559002e00286d300be317c5484003800a0f541e88003074e0eac1d083ad08d60acc19a82e50016104420c819d024e0074072802701be004c36986d90046010c026833f127e0dfc470404d95f60dfc4d2404395c600ee03389468047000c1d58005074e0e841d683d507a211ac005841908220674093801d01ca009c06f80130d9a16fc19182b302020cd436985af0dc2114c36f8be50cca046c08f812100ae13cc2a882f7067a0d144a1401385ca0f5419a83d10566004c0dd81b1123a245c48d88d506fe0cf43a4401385ca0f5419a80230066004c57181af128d004e1bf8012806723840d78998804724fc0d78ad880271d7c3a487310b9e08f425a83230b46155417b833f00de248a005c00307560e8417283d5074e0cd41e882b3000a0eb4235800b019e036c072815d015606c42d98b2f1162274c0a3837f0d45002e00183ab07420b941ea83a7066a0f441598005075a11ac36986d90016004c07f8c63189d004e00183a107aa0e9c19a800501ca057434581470bbd002e5808b0b15f20d041bf892d01b6268a001c00507a2008c005803300760134021808f0da6000c0cc815d02b62f04148824716e202841ce86cd005e03b400985ed0d9201f4151892c8007001401d8003008701340058033000a00ec3708243013e0e8c1cd86cd0db2028401c868b0062051c0a1804311420b6c36880a50a0614142c285a50af612541be849708b622a4372828b0696135444a841b08420bac21a86dc814b01ac06940a18db21b841ea86c7094e031c05c849b13ad013601d800b00660f4402683a307361064050803987aa091c22d84a304e200e2050c0050076002c019804d07361b64370824307aa1b1c25380c70172126c259899d0b4a141403380d0809b002c019803b004604040528199014201340ac40a1800a1b4c1ea83d108d61b8400e830501da2f9405040a5800a00ec001c6d307aa0f44005803308d61b84011868b00062f940a380a18bda1b7c03e84530b31000e002803b0046023c3e786c9041a02bc00785bf064e000c36983d507a2002c019846b0dc2090c3458be5028e050c36f805708a6321c279407b848e056201ec6d907aa1b1c25380c703aa256a01dc00b0066008c00283d507a201ec01d841108260e8c1ce830505fa06640ac846b048e029c25380c7014100ee00280a50112002c01980230076033c04f83a307360d4c07e80310332056c1238ba3018e01d401e40fd815606bc07e40a580f6002c0198023000a0f541e880a5020a11ac1ab8353013e0e8c20880ed01fb24b449e80fd10890416052807b001600cc0118005014e00ec067809f07460d5407680ab036216cc58588b101fb051c1778c0e81db0834018802f0332003c5b840a7800a0f541e8841108260e8c5ec839d060a0bf40cc8159011e091c25380c7019a08b405b87150e121c3422c8186814b008c106807b001600cc0028071035e02043e780af001e029c05240ab9116051c0e88c0e814f008c106800b0066046400283d507a204040988c2b092206642358353057e104c0168ac711162adc574814705922dfa052c3d507a204042348131019e0664209407b804604040d0807b041a04c203dc02303420404098800b014a00cc2fd807b03ea0014044802307aa0f4408082910402083c37c876b08d20dd406780a7124624140e98b8909f6121a053c37500f607d411d83d10202115c3a883a30832037400e8b85000604ca052c0230342002c019800507aa0f44080813108860a34148820f041a11a404480a70156115422c874f07460e6c20c80a5046d02ae2cc8135124600740a380b1043a0564114868e814f0f440dd807b010217dc1d1839b083213fc052c01d01b901fe03f81af03762bb203fc0ab129500d6123845a8017008c00580ed00fe0e6c31580050c1a18cc11e8035034204040988133051a07ac107820d0006176c31885d909660dd42d084f9014901fe31981a1000a18341ea83d1020211ac3118be5173618c42d081f706e213e40988133041a) (ReplayFast.packedGroup 6 0x52401181af03620ff400283d507a200d402f807300ae0acc2358043125e0bb403b83770a8e087410f80330726033203bc003004606c41ea83fd00be00141e8846b056606bc021892f05da0ebc19a873101be251c1bf803280af01cc00183fd006a017c00e8023035e06b40d883d506720e6c1d38031005e066c0ad8247094e01dc17680570e7231ac30d4077874e0e6c06382d9004606bc03b835306ae0d3449880b711ad01de1d3839b018e0b6401181af036201dc1aa834b12a202dc0194077961e02844d2407380060ff401a805f004606bc0d883d500e60e6c1d3809f006200bc0cd815b048e031c2538077074e0e6c063809f06ae0d3446c80b7128101de03589ba80e7000c1fe803500be008c0d781b1000a0f541e8846b008624fc1728389009701bc4a34043800a30da01ac0030292008c0d781b107fa00141ea83d102ba303c02186ab07fe1a9c0258035056611ac03b82f315f601cc4974077800a228c423807385ca0e84047403587fa303c04f807305420bcc01a8357114501ce1fe815d074e181404f807300aa062c2de4073914622441ac88428097000c1fe815d0292303c01181af00861aac1ff86a7035a06c4002805905da012c1cd83a70d46181416d80d50d3214142d28c0b092a087c24b868f0d5e09c421084d480970f541e882b308d62262021c003000a0f441cf83a5075a0b94159808f006a0164039403590860bcc494402380060ff40028023008600d41d4839f074a0eb402f82e5011e057453d891b0292012a021c02300060ff400283d507a2010c1d483ab074602ac23586d3011e0524345815d05fe0c0c558891b068a2b62021c02300060ff40028043073e017c172815d14f605243454043800a1b34011800307fa0f541e886e107fe101436e868b033a05740ad8253048e183404a839b16e611ac369808f00ee246c48b892300860e24256833d15cd008e00183fd000a008c05380ab0d9a0294178868b10e6101402f86e0815700141ea83d117b20ea41d583a314fa11ac369808f150a0d0448340a78046000c1fe800507aa0f4408081490d16057405282e9073a2f641d483ab074600a4181809508d61b4c0478213048e16bc09e8b4902b6147428c8307032206742a6857900921ac42168bcd02d62312052c3fd02ba00141ea83d10d9a017c17686e107fe1b740ce815b04a6091c04a839b16e611ac369808f122e2aec1a084ad15660e2c55f40958d8e183437083d50db2031c25380b909362672011c00307fa0f4404a802300b221cc0a48c0f0a620acc1a98355111a06ec41f405987fa05441788c0e8047025400183fd00be008c05283a7006200bc0cd815b048e01d402c40a18706028202cc3d50736129c1d380590c65017e1d68031005e095402f40a5812a0f441598003000a0f54011846b03762aec176872f067e0204571861b07420cd204ac00507aa0f445ec83a90746008c23581bb00d22b8a025c69b0102181201ac0230376000c1fe800507aa0f4401a83a317b211ac5718a8515b2052417c82ff157605744b34035804606ec00183fd000a0f541e88035012a00bc018819b02b6091c025846b069a31fc1cd8ad114f6129c0638add131e0e04050c2230e19012e0dd807107a22a1456c809f05f6010c1728abb15ea0e241c88ae300660cfc0254095800a0f541e883a7074211ac1728ad8806b008c0dd800307fa00141ea83d1006a11ac1a98c7f14f62ac4443814905e6303a01ac00307fa0f445428ad9111a052404f8c0f05660bcc55d4023800600141ea83d1004611ac01a808f01ca039c1d583a101ba0acc17280950a622ac41798886812b1ce4397869508b205245424035800a0f541e8802308d6000c1fe89071246052401a84ad08b2033434d815d1782245c021891b012a0bb41ce872e80870bfc1c782e4806b00141ea83d108d6248c1fe87510d5605745e08917067a24745ec83350e720e24176891a8047000c19c809f07460e6c0118035120e246c02b89170696010c48e84ad06fa1d7a02bc14905da2d0439c87310a7e126c2704035892a0e6c1d383a3013e000c1ab8355069e015c25687390ebe028453d8ad102920e04355898f006a031a050c2ed06fa2aca02bcabb15b22b8c176837d0e61008e04f802300ae2b641ab891a80af010c1cd833900060f5404a8357150a2aec02b8af4812b0f544838927122e015e0a4805680870d4c1aa8922804704040dc81b7004623ec1f3891e8047000c011814907360e9c1d1809f06720f541aa834f00862b9c5688ab300af129c1098c2e808704040218a4900ae2b7203dc02f00bf066c0ad405787da2b5c1e483f115b5010e0808043148a2afc1f6807915720f2455e404382920bb40368b41027e186c29f84df01f6034459f8505027a061409d402387360b3c54483f107da2a1c1e48a82800700141e88003059e002c011809f07460e941d3839b008601c41ab8355069e022402b81b1150229ec53b8a7d082210640ce805f06fe0df44bd8a89018e0314113807b041a02b4017822f1022010408f867505b619c202fc3d1083210440ce81b703620b3c315875f0e621154177875d10e62f9410881570cfa0a5c08d809480af01c454d8a911546015c556837d0e620bbc050405787a22aa420c8411033a01c416783d5094e128c123807b04e203b414b8229015a)) (q (ReplayFast.packedGroup 6 0x1ae2014c01d08021a6c014815b0b9606445ea81670d7101d600180590026002c030803300720ebc17f8023060a0014047807307aa0f442358bc100961d4422a874f002204044ac84a304e208a41498291048e123c34d83c9087e05ec3a686b9080205a45164061800a004c047800300b20f541e8846b00722f04025800b00220184384807500fa280c036895480fb06cc10e88ce80eb000c02c80050026023c1ea83d108d600e45e0804b00c21c241ce872f0022002c1c9839100ea01f40d9821f11ed01f65008a0705da27f203ac00b000601640028013011e0f541e8846b00722f040258751047a188c00e80b101a614142d280610e1200441fe857b043e23ac501406180b200e4009839d00620014047807300060f541e8846b1782012c005875108aa1d3c31180fb047a136c00e8011048e2f9433c81f300c202c41c980d30456141412c826d0512058c35c40738016000c08089e10366239a02cc0110016000c1ea8335071a0e2c0e480570e2a11643844039800a004c047807707aa0f44235800b000600e41ce8b7300961d44311808508aa03743a780438522124a01cc011000a004c04783d507a211ac0058003075e00cc01c87510c4608f402183fd05fa0164478863f11dd016603a800a80870014009808f00ee0044005800302ba1a6c039814b0366281a01cc00b000611640258633060202040ae80730d5500ce3af84590e91004e00883d5000a0f44235800b00060eac1d082b305ca0cd40098a0f13fa285450681b311da010c06d80e710ba255c06e821d06fe10643988c110c79004e1ea83a1066a0f441d582b3000a11ac001801300660164025872f0e920bbc01c807b80ee219201cc3a107560b9400183d501d2037c01c40778016000c41c81b310b5016600983d507420cd41d583d10006010c06d80e701ba1064512806d12bd00ce1d083ab05ca0f5400283d108d6002c0018a01143e28740d98411083223bc0ce8043024d004e1ea83a1066a0eac17283d105660014235800b0006004c5008a1f143606cc19e88ef0e5e010c179814e80270f541d0833507a20eac159800508d6002c00182ed0e721cc439784590096289c06d837f12c100461ea800507a211ac005800313da27e40d988e9011e036c1d08953066a15aa005c003000a0f4402c80110016004c1d583a1074e1b3415982e513de0bb44f8401380b2004400580050dc2000c1ea83d1002611ac369808f13f223a4256834100ee27ec4f9843713dd004e02c8011000a0e6c019801280ef01640088003000a0f541e88339068a11ac4fc4059800600141ea83d107520e7c1d283ad05660b9436c83350da6023c02584b9098600d64ac845b018d0046001800507aa0f4401a846b0da600441d583a105660b9436c83350096036c073803998f62562008c005006a1b4c1ea83d108d6000c047803900b200445b9838b0095004601a803900b21254002808f0c1a1b4c1ea83d108d61b8400186d9066a0ebc025830106060ac40ae868b00e601f42f68011018a190c05a80c11095004600180050202024400886c503d6084436f845306e2167c4f581d3141101ce479814b107100460018005015e024c00886d70b7e0cac00f886080b3001404786d307aa0f4423586e10006072402c86d9066a0ebc22d80c500960a2c148830100e623dc5198341145501ce002808f0c1a1b4c00183d5092e1b9403985ed00fa23d425688f280e70244049849303b9016600183d116e60e340254039800a00d404786d307aa0f4423580030d8e00e45b9804b07160e3402bc2af0079012e60d8a0f144e0d14478403d941630e44b24039800a1b1c30686e100060f5436c80c7094e02e424d8964806b000c00283d507360e9c01986c7012a031c253821d043e2592019c005074e18341d1839b0dc20f4401983fd00721062019c005074e18341d186cd0006009c3458031080a0094431402782ba091c03d402387aa031c2538958800700141ea800307fa008c0198035004e0524345815d007a0e6c1d183a7013e1b34017819b02b6091c36380c7094e087410f89bf05da26a41aa806711c900f600183fd0066001401a802702921a2c0ae801d0dc20f541e8810108d61b4c0218bc100961b341ce8bd9075600a417f85af0c1a16fc121803d048e056c1478191033a08a435886dd0162059c5ea404b80060ff40198005006a009c0a4868b0dc20ffc63086dc806b00cc00183fd000a0f441d4839f074a017c36682e505660574345815102d9009e16780330046000c1fe800507aa0f4437080350d9a2f641d583a308d61b4c047807708a6009c36f830317ca0574332868b0242054443d4035800a00cc370800307fa0ffc20286dd18c21a2a019c023000600141ea83d1036200cc0258057006a01cc052846b0086016443f40a580e600cc01181b106ae0d3c03bc06f154501ce02b8033004606bc00283d507a2244c235834d00de243202bc04b0066008c0d7800307fa00141d483a5075a017c04780591079012e0198023035e001402583a9073e0e941d682e5011e242a025c033004606bc0d8800507aa0f4401a804b013e0b9423583a1011e244a025c00507aa0f444858c73153500d60198023000a0f541e883ab0746023c23589128067008c0d781b1000a0f541e8803317b20ea41d583a3011e11ac02540338006) (q (ReplayFast.packedGroup 6 0x112c21e4033853e0a6414d829d12b60b2407040298db61c3c0d286f48027010c011829b05320b4c00980a5003230ac0d1807480270a6414d80128047010c14d829905a603bc38086cb00461bac0d2804b18562f94052866f022a00cc25480290069012e021829b05320b4c07786cb0e02008c37581a50096083c0d080fd088230fc03f404b85360a6416986eb0cde0454019804b00eb12fc221404b8cde065c0d186b500320434404402380860a6c14c82d301de1b2c38082051106124c00d866f004606740cb81a30d26044c35a8019020604e403a89df02461ff2011c2050209006e10281a101fa078c03f4009822a0a6414d80fb004600242f1401180360a6414d85a90096004400485ef034a17ca025c29f05321c84025866e80130a6414d8011001219b40d2866880730a6414d803901f5043e26c8b7681df094407740438006010a082c1e501f903fe0d0813081fb110c260829681f703cc01182d105962862079c8011422048c4f1404d863e0132078c211092101fe1078130807301fc01c880c80ff047c090882e8087010c14a849300fe03c422f8b62808701fc078804316c501fe07880f3088a11cc23a80fa8097012c03f8121022a16ba07dcc2b013503ce07980fb08160f5a07dc4430526131a079c45f07ad03c607883d708ba122a078c45f00860a5424640ef841611840e240ed888e0f6463c40e9888e3232068c44d01a1039e06b808880e7062403940e58152025a06fc3e50fb103760b98c0081b705d45de8277022d02be057809681ab113c14f83d681a703d40698297044e2f4a069c17100b60112068c361019f0cdc1cd8332819b16bc08f804a819712c45bc8346816f0f941f183e7016e019c03780bb14ba2c6c49981e7152a285c5d481410292051c58b889d01830c1427840bb85360006001800081730bbc5a140b780de01ac05ac3e707c60f941f0896f139226b44e28367182e02b60f38c2710d60272055c3310089029e60081e104f2025a052c2d300350286625808c80f7150c03d409f8a86153415b82a4802b035c5aa8c470029025617c82a881270f341b2846317cd02161f28a2280fb0ba4278407b8a9a0c9203bc3e5163d01d609c89f480e72e7400f8bc480c7133c2154061848603bc5da850b00e216741ad84511815017e0f7810d03b5016626484eb03b1015e061829f053a256438786590c5a02cc4b2828512a5015626f84db0ed1014607d8a510af501361b782a316d5010e2058442806f03e418e8037077e03ca01ec06f00da263a01cca73024a27a201ac809101e06c43fd403398a2047c0928a4c805304843ff4027902e0b2440c40239006315440040138022205c40c82c9103500465fb800b859a0b445574005849608aa001c3d1000600441d183a5074e027c00980230062106400580050e721aac0128863004e053a005c011074a0f441d18013004610641d38031013e002c001861b0c0a179c50388630c7a0d4c1aa8a2f036623ca002c011074a0f441d18013004610641d38031013e002c00180050052015401c803313da27c44fb89f905e211540d984ad181e171c39b88e913f61004044834f0e6a08440c081a3044d00ce01c802900220e941e883a30026008c20c800b000600cc5038a2f036623cc1a78bb08067004c0118011013e0e8c0058003029600d434a835505e200ca01cc02900220e941e883a30026008c20c800306a600e44f68035140d00e6008834d0006018c008835700520d4c1d283d10746004c0118419000600d403388f2806b004c0118011013e0e8c001814b0d2a0bcc1788a0c805300441d1801300460e9c018800310b600a44328357065d00a6001801107460e9c00980230062216c03b834f00de2182013c01107460e9c00980230062000c1a9835500f5004e00883a50736000c1ea84a70026009c014803501420e0c4f68c390e1900d6008839b0a420d3c04f800b000600ce50088ef0366287a014c0110736004c290834f07aa0e94253800b0006282c47b81b31465009e008839b002614841a783a7018e002c001895512c206cc46740238022027c1d383a507460e6c00583d507a2009c123845b07fa104406e8495094600740178271045202c406280230e3600a430f86330c360b6c1d9823d0ac900a60118011074a0e8c005823b01a6140c28285550b4a15ec39c874505b60c6417a402380220e9c1d2839b00161d7c315823d17c1004e008809f074e0e941cd800307aa031c25380230e1a015c01e89ed0442254a008c003000a0f541e8801107520e7c1d682b305ca0cd4047801300961d24014869b04aa00d425e805f02b900a600883a900060f441598005075a023c1ea839f066a004c025872f0c460504012803100f5004e1ea8011073e0cd41d482e507a20acc1d6800309720134261805f08b6057406389590c561cc4351870d004a05b406581c7017500460028013011e0f541e8846b0006004447a8067141100461ea800507a211ac00180590026023c01c8bc10096002c3a884550e9e018401983af05fe008c008804308b50046005800300b20014009808f07aa0f4423580391782012c3a8823d0c46007403a80b101a614142d2806100660ebc17f8023060a01cc22a874f01f6136c00884950946089425980290e9a2f9433c81f300a200b434d81a3028a10fc144842302ca) (ReplayFast.packedGroup 6 0xa7c04983d680a71124637839f0669012e4de804b07de26aa028c96d00960fcc4d5404b936a26dc1f1804a809b0d8c067404b81a226f2024c00314c1010e1d880a2802f01740958016807701bc01d403f820200fa020c00301a900de01b88a9028e289201bc14b006e218201fc44916bd00e60358065123900de0a8814910f100d6034806f00da2352019c1470a2a138a018c0a9026d00be1a182c7054d00b61228b5a805716b40894029841a2ffa013c02715ce0e0c568402786fe0e0456e40238362008a012c88308d1008e0928106803f28e4003400b8016009a00ec0df0fa500660078096802301bc03488d4800f111c1ec802101da001c22383d9096e119c105829b05320b4c00884a7094a0e742488411099e06742204011800e0064008826f191d004622384b701da0f6423380070022082c60a4011888e12dc07683d908ce001c00c829f053609341fe8451092a08a45ad828f04e2056400e80110756022c016848301e10046038802301f2025c0418011003e1d4c3b7873b09b20f04026401f8b32189400f861c8047195432e864f0c96007e1b782a3005100660768007049a111c1ec84b708ce082c00f8411004a008c00c824d005614e2011c27b0afd006622383d9096e119c076820b000e093400f8411004a0a6c14f802d08a20e4c1d580c5182a022c00c849101222d5a00cc29b05320b4c0158c0d050e006402a829d0626008c14d829905a60ff424a854f005e00cc33b874300620632019c31b07fa125401580330d760eac1b683b700a2182a015c28f04e209f40ac802b018500ce18d83fd092a0a5c0bf84af09ae00cc2cd846d08f21bdc341852b04c6017a019c41f086a00c62c0859d095d00be39187210e3e1ad42e28729076e0dac20f85aa8047044c39687690e8e1b0c343841f0071007e25b8447033a089c14b84a509a21102003c541183a00bc2a08023053e009413e83d9096e104c603844708ce0a6c016829901da082c1fe8451092a09142508297087606840cb81a305a63204024801908f203dc04d80b1017e2f74038801f000e18b431286070c6a1864195836f0482032a003c1350e5a1d1c35686870baa0c740038072803f1a843ac85cd003e18a2017c44707b212dc233854100460a6c14f802d013a009423c8882805b0e74074847706d1007e00f859880530d245bc84ae804b0e74074402387b2111c010c00307ad006e0f181df052d004e06b802c801311fc5b14005841e00140d089e7026100160d08441041e00141e783d3002611ac246802317060022009c20f0922004c0f380fe8027068422184410026083c248802317ca0d5c00d8bf3012e00842178279007e30345d3402185360a74020831480370a6c10784910342110c2208013004600141cd83c917ca0d5c207829905a60e9c017801b0066103c19c8141053e0a6414d829d0342046414b8bed026208c4063811717f203dc5f58057004a00a44ad80e116fe0b1c16282c900621d1c2e486210ca2136c0108b6c80630a7416d8065136d00a614f82990ec21c3c31687650e8219640188499077a02cc0304023841e11e4211811701fd006e1fe8451041e12441d3801b005e0f2414d829d083600d414b8bed026204dc11880c7182e079c18a80f7004a008c01483c3078a1d0432c85d1006200da01ac02f00670a2c0ac4029853e0a6414e805312b600cc177893a80470a7c14e8399021611b418f802908f604440438023050600c402185730b4a12d436182670edd00c638782610ec900a618f829f053a0e6401a84db006212d4140827f0b4216942b9852900861b6c01481bc80870a7c14c829b053a256c16380e0806b1dbc37d86e30e2e1d8413281ed034a127402c40318062170c30a80210b3100c611c84b50b3616845b48529099a1b9c0be86fc804b1b3c39d864f0e661c145d086ee8047008c30786350c5218e430a823d01d5008e18f8023004216643ac876f06da043a011c5d50b8617342eb824301d5006e1e983cf0ace186400880210b89004e1e983cf0342110c002841917ca0e8c23540118c321664396400987a62fc42464005800a12e425e8493052a110a002c043017a0a641d483ad00620e94077808f073e006c14d82d300120014337867b0ce6198401a860301020094420400980620a7c14c829d0d961b54367868d0c1e1b6c1b7831f054600944d087ad16b2224c1bc8594800b010c14c829f074a03bc1d6808f073e0a6c169829d075202f4002869d0d26012c3528607010224a4495837d1261001600483ad073e010c14f80ef053a040c14c83a905360b4c1d2808f0022004c4ac80c504de0012009c07f0e4d004614f829917a2283a004c043053a0a641d480ef017a0a7c14d82d300360e940048011073e0eb425f84b9018e2fec221895b0226068c36d867f0d4a006408180f28023010c14c83a9053e0e94004801b05360b4c0778c2b0926029404682050022045400986d50cce033441040098036008c021829b05320b4c07780bd006a0414004849300ea065c0d18113003203ea004c211040a002203fc73305461d2a00dc20f03422f9403f849101fa11040ba801b022d041601a804b02061b5415186ce80971a741518696806b19ec15186728013045414c829b014a03ec00486668027004c01180ef00860e7c1d68029018e00cc25c84bd0916)))) (q (q (ReplayFast.packedGroup 6 0x96184802380460b2c05c88a6804700cc3f84021806622aa00ecba903ce0172009c1b106122a340108813003a144c08481070282046448680131866044a00ec2cb056a146c2a1854d057200bc15282e107de0bac1d8801d0fae158a010c30910260b2c05c8878801b000c00a830909d201bc008803b001a2c145a180b905d222b406b822e802b13a4037806700920044001893915ee2c8c41180150a26008c58f40159046150c5f18339002a13bc027889e802f0f9454f401180e2004402a80028023000c0088071002d0046036807115be00440324017811a00c2007c29d0041003641482cb1609000e00180bb13fe01bc6498a168007324c05d805b00062b3c561853b00d2246453c804915820df40288aaf001a221406b800b0152005c28f80e70672093403e8b46801b0df416f81471721002e06b800b16fa0e74117400b987a08ac12382931889000e001805b017627fa001c05b0176000c5578039158a0124560800b15860034563800f007e01041f1847f1599003e05d805b00490036561844f00f5002e5608ac5155e0134563800f008e221400585490a7603040ab801680172abc40c800b024a2dec614853b00d206ac29e800d1231003e19c833d001d013656283fd02920f84176807915922b342678bbd172a05841838429080d000e05d805b158a0a640018ac707b629b402640038176016c0308ac1158a00e41f080791592000c56640618176016c03083951585018604a853a80b701bc05d8059011602da01ac29d0069013e0278b1e807300e405d8a78809b0f8c5664039817600e201ec1c101c5005e0548597002d00e60458060806f0f9455a401f87ca2222002c0bb0009003e0038aca800b007c0028ac3001e0fbc5724005809a007c0028a95182e0fbc5524005801e007c0028b1b07c62c52002c04d182e0012007cc170099001602d804d1776046400f8c8b00c6020401b8005007a00e4007403d807a06c4083851307de22bc177809e807b0fbc59a4037801e019c01e8037007301ac01c8008807b2eec08c8a57042608741f78009129203d401e80c28103322c00f807587de2c92031c05100bb0fbc583405b809a007c50b8c17010d015e00385410672017a026c01f009a2c641f08b14809b007c596403380660bbc28b401b828205540ab801b1751011e019804c803f01bc00f8c1700622b341f18ac4808b0fbc56d403187ca00c2002c17718b62eec5fc800f000e001407a8045033e0e6c25d402d87ca2ba2013c3e515a5007e037801f004b009c564401f80de0062002c447003e0f6425b8025005a018c0028468807b2eec0bb80f5008a067c62d80d901b60a5a012c447003e0f6425b802d004900e60bb8c5b146e034a01ac4470101009e1f08ac480330f941f58aea801f003c00c8c8b001207241cc8001006a009c53e8a9704420e0c38740278732088c387806b004d00d60358ae68033003c645805c801f02ec00c8035001d006607a803902ee006201ccc8b062600e402b4035807a00d201cc00f01ae03d404180dd192208ac1228038807b03d40f380e4806b03d401a40398736023a014c029025a029201ac3690b6d0066629804500b601d2007c0bb007215bc01a8c8b003200e42b78039191600f40078046807b00f40044047807201a449a83e9126d00e66458093008e00e400440939916011c02e4019982e0062023c047182e003c023c0471916006404d408381ea024c06440479916026400cc0f50106079c61a80190626011a04cc06900de0fbc492400f82ee2eec04e80f5008a0da40078098813b2eec0bb8c53033e2f0a04dc3ef07d62cca04bc3e515bd024e0628249187a08aa048c3e5128601bc48f408381ea079c5f780ae80af020c5d5401183ce309c61a83b90022015a046c3650159012e0f3804b1869021e1f78a2881071f345d740758156044a00bc0a7002e0a5a015c29702de00aa01fc29f007d01c6024806b001101961f18ae480c301bc54a400d801a039a02fc2e900a50176036800880b3022c58a4053968a0b72026c2ef186100f60368065126500c61f78aee802300a409b400385320234001400980a200f4029804d001201bc0f383eb132e2fe40088c3503ce00c4613405587ca264a029c03d00de02ec4c6404d809a00f2018c3b900ae00a4018404d80e2017201ec083007a0154004403d807a01d44e4403d809a014c4e78091007a258c0048059001227744b1899b00c2017c4c44061836206bc4ec88e308920f641a88b99073e31ba029c009009a021c1f1899313a2014c02f898280a706c40d789cd16de23741a88052809b01844e7804d01230f944d8408196de008203dc07b171d018602683ef07c626ba02fc21f00be072c0d485250a4e143459f8107170e2e9202fc115022e04640b0810716962e9202cc9a713aa15d44c440098012017c0308059010203444b7406192e20026030805f00120344041406187ce0182004c3f307ce26ba001c0030011023600183dc8117000c2c4400d89da0032043c3e312b901ce17682aa80bf017c0394083816a2702040c3e512d501fe08c8bc680eb0f8c4e0407392ee0f9c4e7407187c601860378992809b113c026405f87e20f8c4b8405d80de266a02cc06f12d1015e43580968097026c08c800c807b00f4025405180062eda025c04b00a226d402ac003089a) (ReplayFast.packedGroup 4 0x640a48b8f0a9a01cc007401987ca29fa00bc00300a2322c0378017061200641f28a9f172a2caa00ccb01151a052400e4017802e2a5a006c00300de2cb2003c007001a00464618002801b324c011800300420c240038011001a0b2c5a182e905960f940188adf017201a453f801f00320242011c051000e00dc00140218006001c0248026803313c40a08c66802b29dc55b83ef0292319c55e400f98ce0112006c3e51035002e00c8002800f001c0018c930025001e649800300220054007806f0612001c033805107ca0034218800b004500360488002800f000c008800d002a003c0378309088e2dbc0288025096e001c19c83eb07de0084218805700a605041748ba91722320c25582e1033a0ddc25d402196062ccc010801b00ad0096028830907de0f945958149172a2ea40f38b06801f00540088003001e01bc03380491272002c44f814717520fbc0f38b24801f01bc00a8003001a00940078076804b01bc01a801796422ee403a400f87b2111c0074015800601bc00b400d9926000c006801380de2322006c011000613a4033806f002a0c2400681b1002610c41f28025104a0b2c1f78b4305d20bac01785130212041c0a0811909e230d44a4402f8596146c27785430a9a0ae40178be305c20d741d88043009615843f587ed0a69)) (q (ReplayFast.packedGroup 3 0x2812003cc930006000403780848003324c00080110006004c000cc930012000c04b800b000e003c004800300a201a4645803707ca0ad453f8ad3123e0c240148a37015200cc1f7802b11122bbc000801b007a038c5b781e7184e0f4c128841308462fc2005c00b0013324c00182b5000e0144007804900ce01bc5b7806b0012003400a830900ce01bc5b782b5002a10c451b85970056005c1f28a9f128600cc054803d114d005e2cb83e5153e250c01980a9114e0284606833900be13c200acaf7127228dc2cb80a90056036428f8089067206ac126825108320ba4169807f1701003e649801700a2000c6458015005a) (q (ReplayFast.packedGroup 1 0x2b14037800307ce0fcc02c4003800a01bc001400581160012001cc570006291a002ca5d07ca29a2001c0bb07ce0fcc5624001800a0004003800307ca) (ReplayFast.packedGroup 0 0x8b000202ec00183e707e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20087 : (runProg 6 (evenMask 217) (s20087,get4 s20087 0) p20087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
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
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h69 h75 h82 h85 h89 h110 h116 h117
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s20087 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R Z6796 u82 82),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u96 Z1444 96),(R (R Z7514 u82 82) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2749,Z4126⟩,⟨⟨Z478,(R Z6981 u85 85),Z478,Z478⟩,⟨(R u32 Z1630 32),(R (R Z7638 u85 85) u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R Z3049 u115 115),Z4298⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7221 u116 116),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u110 Z1967 110),Z7749,(R u110 Z1967 110),(R u110 Z1967 110)⟩,Z3454,Z4516⟩,⟨⟨(R u32 Z1203 32),(R Z7427 u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2314,Z3827,Z4773⟩⟩,⟨⟨⟨Z262,(R Z6842 u116 116),Z262,Z262⟩,⟨Z1485,(R Z7545 u82 82),Z1485,Z1485⟩,Z2821,Z4160⟩,⟨⟨(R Z587 u11 11),Z7011,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨Z1712,(R Z7668 u85 85),Z1712,Z1712⟩,Z3147,Z4348⟩,⟨⟨Z993,(R Z7243 u89 89),Z993,Z993⟩,⟨(R u48 Z2044 48),Z7798,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3531,Z4564⟩,⟨⟨(R u96 Z1245 96),Z7446,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 (R u110 Z2378 110) 112),Z3876,Z5215⟩⟩,⟨⟨⟨Z335,Z6907,Z335,Z335⟩,⟨(R u32 Z1534 32),(R Z7575 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R (R Z2891 u104 104) u116 116) u128 128),Z4200⟩,⟨⟨Z660,Z7106,Z660,Z660⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7697 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3202,Z4414⟩,⟨⟨Z1095,Z7271,Z1095,Z1095⟩,Z2146,Z3637,Z4632⟩,⟨⟨Z1352,(R Z7468 u116 116),Z1352,Z1352⟩,(R u48 Z2411 48),Z4006,(R (R Z6353 u82 82) u85 85)⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),(R Z6952 u82 82),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1576 32),Z7601,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2985,Z4256⟩,⟨⟨(R u110 Z707 110),Z7199,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7713 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3322,Z4462⟩,⟨⟨Z1148,(R Z7408 u82 82),Z1148,Z1148⟩,Z2229,Z3716,Z4704⟩,⟨⟨(R u75 Z1403 75),(R (R Z7490 u82 82) u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u51 (R u49 Z2576 49) 51),Z4058,(R Z6529 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6807 u89 89),Z161,Z161⟩,⟨(R u96 Z1451 96),(R (R Z7519 u82 82) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2759 u50 50) u53 53),Z4134⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z6986 u89 89) u116 116),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1642 32),(R (R Z7642 u85 85) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3078,Z4314⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7228 u85 85),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1990,Z7753,Z1990,Z1990⟩,Z3460,Z4526⟩,⟨⟨(R u32 Z1215 32),(R Z7432 u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u110 Z2326 110),Z3831,Z4779⟩⟩,⟨⟨⟨Z289,Z6866,Z289,Z289⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7550 u82 82),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R (R Z2834 u115 115) u117 117),Z4168⟩,⟨⟨(R u75 Z593 75),Z7017,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7679 u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R Z3157 u117 117),Z4358⟩,⟨⟨Z1014,Z7249,Z1014,Z1014⟩,⟨(R u48 Z2050 48),Z7811,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3566,Z4576⟩,⟨⟨(R (R Z1276 u17 17) u57 57),Z7452,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,(R u112 (R u110 Z2388 110) 112),Z3880,(R Z6055 u85 85)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6916,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),(R Z7580 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2927 113),Z4214⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7152 u116 116),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1821,(R Z7701 u89 89),Z1821,Z1821⟩,Z3234,Z4430⟩,⟨⟨Z1102,Z7276,Z1102,Z1102⟩,(R Z2162 u46 46),Z3661,Z4654⟩,⟨⟨(R (R Z1358 u82 82) u89 89),Z7472,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u48 Z2469 48),Z4020,(R Z6407 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),(R Z6960 u89 89),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1582 32),(R Z7612 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2994,Z4268⟩,⟨⟨(R u110 Z717 110),(R (R Z7203 u82 82) u85 85),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1924,(R (R Z7718 u89 89) u116 116),Z1924,Z1924⟩,Z3337,Z4470⟩,⟨⟨Z1161,(R Z7412 u89 89),Z1161,Z1161⟩,(R (R Z2236 u108 108) u111 111),Z3756,Z4716⟩,⟨⟨(R Z1408 u89 89),(R Z7497 u82 82),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u51 (R u49 Z2586 49) 51),Z4066,Z6641⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z6818 u85 85) u89 89),Z185,Z185⟩,⟨(R u96 Z1458 96),(R (R Z7525 u82 82) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R Z2781 u117 117),Z4142⟩,⟨⟨(R u75 Z544 75),Z6993,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1648 96),(R Z7649 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R (R Z3103 u108 108) u116 116) u128 128),Z4330⟩,⟨⟨Z967,(R Z7233 u85 85),Z967,Z967⟩,⟨Z2019,Z7769,Z2019,Z2019⟩,Z3491,Z4538⟩,⟨⟨(R u96 Z1229 96),(R Z7437 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u110 Z2330 110),Z3860,Z4923⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6871 u116 116),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1519,(R Z7560 u82 82),Z1519,Z1519⟩,Z2840,Z4178⟩,⟨⟨Z618,Z7028,Z618,Z618⟩,⟨(R Z1762 u66 66),(R Z7689 u89 89),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R Z3181 u46 46),Z4370⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z7256,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z2131 u73 73),Z7825,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3616,Z4602⟩,⟨⟨Z1316,Z7459,Z1316,Z1316⟩,(R u48 Z2402 48),Z3974,Z6193⟩⟩,⟨⟨⟨Z374,Z6936,Z374,Z374⟩,⟨(R u96 Z1558 96),(R Z7584 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2946,Z4224⟩,⟨⟨(R Z694 u46 46),Z7189,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1834,(R Z7705 u89 89),Z1834,Z1834⟩,Z3252,Z4438⟩,⟨⟨Z1114,Z7291,Z1114,Z1114⟩,Z2172,Z3672,Z4666⟩,⟨⟨Z1373,(R Z7478 u116 116),Z1373,Z1373⟩,(R u113 Z2510 113),Z4032,(R (R Z6449 u85 85) u89 89)⟩⟩,⟨⟨⟨Z459,Z6968,Z459,Z459⟩,⟨(R u96 Z1602 96),Z7617,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z3018,Z4278⟩,⟨⟨Z748,(R Z7208 u82 82),Z748,Z748⟩,⟨Z1934,(R Z7724 u89 89),Z1934,Z1934⟩,Z3388,Z4486⟩,⟨⟨Z1184,(R Z7417 u116 116),Z1184,Z1184⟩,(R u48 Z2254 48),Z3761,Z4734⟩,⟨⟨(R u32 Z1420 32),(R (R Z7504 u82 82) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u51 (R u49 Z2590 49) 51),Z4078,Z6724⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6830 u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1480,(R (R Z7533 u82 82) u116 116),Z1480,Z1480⟩,(R Z2785 u117 117),Z4152⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z6998,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7662 u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3109,Z4338⟩,⟨⟨Z989,(R Z7239 u89 89),Z989,Z989⟩,⟨(R u48 Z2032 48),Z7778,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3517,Z4550⟩,⟨⟨(R u96 Z1238 96),(R Z7441 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2347 u111 111),Z3868,Z4935⟩⟩,⟨⟨⟨Z310,(R Z6903 u82 82),Z310,Z310⟩,⟨(R u32 Z1523 32),(R Z7569 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2866,Z4188⟩,⟨⟨Z628,Z7075,Z628,Z628⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7693 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u110 Z3190 110),Z4394⟩,⟨⟨Z1044,Z7265,Z1044,Z1044⟩,Z2136,Z3620,Z4614⟩,⟨⟨Z1325,Z7463,Z1325,Z1325⟩,(R u48 Z2407 48),Z3984,(R Z6293 u82 82)⟩⟩,⟨⟨⟨Z380,(R (R Z6947 u82 82) u85 85),Z380,Z380⟩,⟨Z1572,Z7592,Z1572,Z1572⟩,Z2965,Z4236⟩,⟨⟨Z703,Z7194,Z703,Z703⟩,⟨Z1871,(R Z7709 u89 89),Z1871,Z1871⟩,(R u48 (R u32 Z3274 32) 48),Z4450⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7403 u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2182,Z3688,Z4688⟩,⟨⟨Z1382,Z7486,Z1382,Z1382⟩,(R u113 Z2553 113),Z4050,(R (R Z6469 u85 85) u116 116)⟩⟩,⟨⟨⟨(R u9 Z469 9),(R Z6975 u85 85),(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1606 96),(R (R Z7634 u85 85) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3032,Z4286⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7215 u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u110 Z1955 110),Z7743,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3434,Z4506⟩,⟨⟨(R Z1195 u85 85),Z7422,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2306,Z3810,Z4768⟩,⟨⟨(R u32 Z1430 32),(R (R Z7509 u82 82) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2647,Z4102,Z6761⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,(R Z6797 u82 82),Z141,Z141⟩,⟨(R u96 Z1445 96),(R (R Z7515 u82 82) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2750,Z4128⟩,⟨⟨Z497,(R Z6982 u89 89),Z497,Z497⟩,⟨(R u32 Z1631 32),(R (R Z7639 u85 85) u89 89),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R Z3051 u115 115),Z4300⟩,⟨⟨Z894,Z7222,Z894,Z894⟩,⟨(R u110 Z1968 110),Z7750,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3455,Z4518⟩,⟨⟨(R u32 Z1206 32),(R (R Z7428 u85 85) u116 116),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2315,Z3828,Z4775⟩⟩,⟨⟨⟨Z263,Z6856,Z263,Z263⟩,⟨Z1486,(R (R Z7546 u82 82) u116 116),Z1486,Z1486⟩,Z2822,Z4162⟩,⟨⟨(R Z588 u11 11),Z7013,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1723,(R Z7670 u85 85),Z1723,Z1723⟩,(R Z3152 u117 117),Z4350⟩,⟨⟨Z999,(R Z7245 u89 89),Z999,Z999⟩,⟨(R u48 Z2045 48),Z7800,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3536,Z4568⟩,⟨⟨(R u96 Z1247 96),Z7448,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 (R u110 Z2385 110) 112),Z3877,Z5216⟩⟩,⟨⟨⟨Z336,Z6909,Z336,Z336⟩,⟨(R u32 Z1535 32),(R Z7577 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R (R Z2892 u104 104) u116 116) u128 128),Z4202⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z7122 u89 89) u116 116),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1818,(R Z7698 u89 89),Z1818,Z1818⟩,(R u110 Z3203 110),Z4416⟩,⟨⟨Z1096,(R Z7272 u116 116),Z1096,Z1096⟩,Z2150,Z3639,Z4636⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z7469,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u48 Z2457 48),Z4008,(R (R Z6357 u82 82) u89 89)⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),(R Z6954 u82 82),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1577 32),Z7605,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2986,Z4258⟩,⟨⟨Z714,Z7200,Z714,Z714⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7715 u89 89),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z3328,Z4464⟩,⟨⟨Z1149,(R Z7409 u82 82),Z1149,Z1149⟩,(R u75 Z2230 75),Z3719,Z4706⟩,⟨⟨Z1404,(R Z7491 u82 82),Z1404,Z1404⟩,(R u51 (R u49 Z2577 49) 51),Z4060,Z6541⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6812 u116 116),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1452 96),(R (R Z7521 u82 82) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2771,Z4136⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z6987 u89 89),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1643 96),(R Z7644 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R Z3099 u108 108) u116 116) u128 128),Z4318⟩,⟨⟨Z936,(R Z7230 u85 85),Z936,Z936⟩,⟨Z1998,Z7760,Z1998,Z1998⟩,Z3462,Z4530⟩,⟨⟨(R u32 Z1216 32),(R Z7433 u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u110 Z2327 110),Z3847,Z4780⟩⟩,⟨⟨⟨Z293,Z6868,Z293,Z293⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7551 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R (R Z2835 u115 115) u117 117),Z4170⟩,⟨⟨(R u75 Z594 75),Z7018,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1752,(R Z7681 u85 85),Z1752,Z1752⟩,Z3158,Z4362⟩,⟨⟨Z1021,Z7250,Z1021,Z1021⟩,⟨Z2084,(R Z7818 u116 116),Z2084,Z2084⟩,Z3572,Z4582⟩,⟨⟨Z1307,Z7453,Z1307,Z1307⟩,(R u112 (R u110 Z2389 110) 112),Z3881,Z6061⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6932 u82 82),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1549 96),(R Z7581 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2930 113),Z4216⟩,⟨⟨Z671,Z7153,Z671,Z671⟩,⟨Z1822,(R Z7702 u89 89),Z1822,Z1822⟩,Z3235,Z4432⟩,⟨⟨Z1105,(R Z7280 u116 116),Z1105,Z1105⟩,(R u110 Z2167 110),Z3665,Z4656⟩,⟨⟨Z1360,Z7473,Z1360,Z1360⟩,(R u48 (R Z2471 u46 46) 48),Z4022,Z6413⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z6961,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1599 96),Z7613,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2997,Z4270⟩,⟨⟨(R Z718 u80 80),(R (R Z7204 u82 82) u89 89),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1925,(R (R Z7719 u89 89) u116 116),Z1925,Z1925⟩,Z3339,Z4476⟩,⟨⟨Z1167,Z7414,Z1167,Z1167⟩,(R u48 Z2243 48),Z3758,Z4722⟩,⟨⟨Z1413,(R Z7498 u82 82),Z1413,Z1413⟩,(R u51 (R u49 Z2587 49) 51),Z4068,Z6645⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z6822 u85 85),Z186,Z186⟩,⟨Z1466,(R Z7526 u82 82),Z1466,Z1466⟩,(R Z2782 u117 117),Z4146⟩,⟨⟨(R u75 Z545 75),Z6994,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1649 96),(R Z7651 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R (R Z3104 u108 108) u116 116) u128 128),Z4332⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7235 u85 85),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7775,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3495,Z4542⟩,⟨⟨(R u96 Z1232 96),(R (R Z7438 u89 89) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u110 Z2331 110),Z3861,Z4924⟩⟩,⟨⟨⟨Z300,Z6896,Z300,Z300⟩,⟨(R u32 Z1520 32),(R Z7565 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2862,Z4182⟩,⟨⟨Z621,Z7030,Z621,Z621⟩,⟨(R Z1763 u66 66),(R Z7690 u89 89),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R Z3182 u46 46),Z4378⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z7258,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z2133 u73 73),Z7828,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3617,Z4604⟩,⟨⟨Z1317,Z7460,Z1317,Z1317⟩,(R u48 Z2403 48),Z3976,Z6205⟩⟩,⟨⟨⟨Z377,Z6939,Z377,Z377⟩,⟨(R u96 Z1559 96),(R Z7585 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2958,Z4226⟩,⟨⟨(R Z695 u46 46),(R Z7190 u85 85),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z7706 u89 89) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R (R Z3260 u111 111) u128 128),Z4442⟩,⟨⟨Z1119,(R (R Z7399 u82 82) u85 85),Z1119,Z1119⟩,(R u110 Z2179 110),Z3674,Z4668⟩,⟨⟨Z1375,Z7480,Z1375,Z1375⟩,(R u113 Z2518 113),Z4042,(R Z6457 u85 85)⟩⟩,⟨⟨⟨(R u9 Z460 9),(R (R Z6971 u85 85) u89 89),(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1603 96),(R Z7619 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z3028,Z4280⟩,⟨⟨(R Z749 u11 11),(R Z7210 u82 82),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1943,(R Z7726 u89 89),Z1943,Z1943⟩,Z3393,Z4494⟩,⟨⟨Z1191,Z7418,Z1191,Z1191⟩,(R u48 Z2255 48),Z3762,Z4736⟩,⟨⟨(R u32 Z1424 32),(R (R Z7505 u82 82) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u51 (R u49 Z2591 49) 51),Z4080,(R Z6725 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6833 u89 89) u116 116),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1481,(R Z7539 u82 82),Z1481,Z1481⟩,Z2787,Z4154⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z7000,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7664 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3115,Z4342⟩,⟨⟨Z990,(R Z7240 u89 89),Z990,Z990⟩,⟨(R u48 Z2035 48),Z7780,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3521,Z4554⟩,⟨⟨(R u96 Z1241 96),(R Z7442 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 (R u110 Z2375 110) 112),Z3873,Z4936⟩⟩,⟨⟨⟨Z320,Z6904,Z320,Z320⟩,⟨(R u32 Z1531 32),(R Z7571 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2870,Z4194⟩,⟨⟨Z634,(R (R Z7084 u82 82) u89 89),Z634,Z634⟩,⟨Z1796,(R Z7694 u89 89),Z1796,Z1796⟩,Z3191,Z4400⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7266 u116 116),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z2138,Z3632,Z4616⟩,⟨⟨Z1327,Z7465,Z1327,Z1327⟩,(R u48 Z2408 48),Z3986,(R Z6307 u89 89)⟩⟩,⟨⟨⟨Z382,(R (R Z6948 u82 82) u89 89),Z382,Z382⟩,⟨(R u32 Z1573 32),Z7594,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2971 u50 50) u57 57),Z4246⟩,⟨⟨(R u110 Z704 110),Z7195,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1873,(R Z7710 u89 89),Z1873,Z1873⟩,(R u48 (R u32 Z3280 32) 48),Z4452⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7404 u82 82),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R Z2186 u108 108),Z3708,Z4694⟩,⟨⟨(R Z1385 u11 11),Z7487,(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u113 Z2554 113),Z4052,(R Z6481 u85 85)⟩⟩,⟨⟨⟨Z471,(R (R Z6976 u85 85) u116 116),Z471,Z471⟩,⟨(R u96 Z1607 96),(R (R Z7635 u85 85) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3035,Z4288⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7216 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1957,Z7745,Z1957,Z1957⟩,Z3437,Z4508⟩,⟨⟨(R Z1196 u85 85),(R (R Z7423 u85 85) u89 89),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2307,Z3813,Z4769⟩,⟨⟨(R u32 Z1431 32),(R (R Z7511 u82 82) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2648,Z4114,(R Z6793 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,(R (R Z6800 u82 82) u116 116),Z158,Z158⟩,⟨(R u96 Z1446 96),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2754,Z4130⟩,⟨⟨Z501,(R Z6983 u89 89),Z501,Z501⟩,⟨(R u32 Z1637 32),(R (R Z7640 u85 85) u89 89),(R u32 Z1637 32),(R u32 Z1637 32)⟩,Z3073,Z4306⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7224,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u110 Z1970 110),Z7751,(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3456,Z4520⟩,⟨⟨(R u32 Z1210 32),(R Z7429 u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2318 u46 46),Z3829,Z4777⟩⟩,⟨⟨⟨Z267,(R Z6863 u116 116),Z267,Z267⟩,⟨Z1502,(R Z7547 u82 82),Z1502,Z1502⟩,Z2823,Z4164⟩,⟨⟨(R Z590 u11 11),Z7015,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7671 u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R Z3153 u117 117),Z4352⟩,⟨⟨Z1005,(R Z7246 u89 89),Z1005,Z1005⟩,⟨(R u48 Z2047 48),Z7801,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3553,Z4570⟩,⟨⟨Z1255,Z7450,Z1255,Z1255⟩,(R u112 (R u110 Z2386 110) 112),Z3878,Z5217⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6912,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1546 96),(R Z7578 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2921 113),Z4210⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z7124 u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1819,(R (R Z7699 u89 89) u116 116),Z1819,Z1819⟩,(R u110 Z3204 110),Z4422⟩,⟨⟨Z1099,Z7273,Z1099,Z1099⟩,Z2156,Z3641,Z4642⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z7470,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2459 48),Z4012,(R Z6361 u82 82)⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),(R Z6956 u82 82),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1579 32),Z7609,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2988,Z4262⟩,⟨⟨(R u110 Z715 110),Z7201,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7716 u89 89),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3333,Z4466⟩,⟨⟨Z1159,(R Z7410 u82 82),Z1159,Z1159⟩,(R u75 Z2231 75),Z3733,Z4708⟩,⟨⟨(R u75 Z1405 75),(R Z7494 u82 82),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u51 (R u49 Z2578 49) 51),Z4062,Z6557⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6814,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1456 96),(R Z7523 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2775,Z4138⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z6989 u89 89),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1644 96),(R Z7645 u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z3100 u116 116) u128 128),Z4320⟩,⟨⟨Z941,(R Z7231 u85 85),Z941,Z941⟩,⟨Z2001,Z7762,Z2001,Z2001⟩,Z3488,Z4534⟩,⟨⟨(R u32 Z1219 32),(R Z7435 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u110 Z2328 110),Z3854,Z4921⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6869 u116 116),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7557 u82 82),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R (R Z2836 u115 115) u117 117),Z4172⟩,⟨⟨Z605,Z7019,Z605,Z605⟩,⟨Z1755,(R Z7686 u85 85),Z1755,Z1755⟩,Z3163,Z4364⟩,⟨⟨Z1023,Z7252,Z1023,Z1023⟩,⟨(R u9 Z2090 9),(R Z7819 u116 116),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3579,Z4584⟩,⟨⟨Z1312,Z7454,Z1312,Z1312⟩,(R u112 (R u110 Z2390 110) 112),Z3883,Z6063⟩⟩,⟨⟨⟨Z353,(R Z6934 u85 85),Z353,Z353⟩,⟨(R u96 Z1556 96),(R (R Z7582 u89 89) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2933 113),Z4218⟩,⟨⟨Z676,Z7163,Z676,Z676⟩,⟨Z1828,(R Z7703 u89 89),Z1828,Z1828⟩,Z3236,Z4434⟩,⟨⟨Z1107,Z7284,Z1107,Z1107⟩,(R u110 Z2168 110),Z3668,Z4658⟩,⟨⟨Z1362,(R Z7476 u116 116),Z1362,Z1362⟩,(R u113 Z2508 113),Z4028,Z6415⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z6964,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1600 96),Z7614,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2999,Z4272⟩,⟨⟨Z724,(R Z7205 u82 82),Z724,Z724⟩,⟨Z1930,(R (R Z7720 u89 89) u116 116),Z1930,Z1930⟩,Z3352,Z4478⟩,⟨⟨Z1172,Z7415,Z1172,Z1172⟩,(R u48 Z2247 48),Z3759,Z4730⟩,⟨⟨(R u32 Z1414 32),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u51 (R u49 Z2588 49) 51),Z4070,Z6647⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z6826 u85 85),Z187,Z187⟩,⟨Z1477,(R Z7528 u82 82),Z1477,Z1477⟩,(R Z2783 u117 117),Z4148⟩,⟨⟨(R u75 Z548 75),Z6996,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1652 96),(R Z7653 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3105,Z4334⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7237 u85 85),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7776 u116 116),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3496,Z4546⟩,⟨⟨(R u96 Z1235 96),(R Z7439 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2338,Z3863,Z4926⟩⟩,⟨⟨⟨Z308,Z6897,Z308,Z308⟩,⟨(R u32 Z1521 32),(R (R Z7567 u85 85) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2864,Z4184⟩,⟨⟨Z622,Z7035,Z622,Z622⟩,⟨Z1765,(R (R Z7691 u89 89) u116 116),Z1765,Z1765⟩,(R Z3184 u46 46),Z4384⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z7261,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z2134 u73 73),Z7830,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3618,Z4606⟩,⟨⟨Z1321,Z7461,Z1321,Z1321⟩,(R u48 Z2405 48),Z3978,Z6221⟩⟩,⟨⟨⟨Z378,Z6941,Z378,Z378⟩,⟨(R u96 Z1560 96),Z7590,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2959,Z4228⟩,⟨⟨(R Z697 u46 46),(R Z7191 u89 89),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7707 u89 89),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R (R Z3261 u111 111) u128 128),Z4444⟩,⟨⟨Z1137,(R (R Z7400 u82 82) u89 89),Z1137,Z1137⟩,(R u110 Z2180 110),Z3675,Z4674⟩,⟨⟨Z1378,Z7481,Z1378,Z1378⟩,(R u113 Z2519 113),Z4044,(R Z6465 u85 85)⟩⟩,⟨⟨⟨(R u9 Z465 9),(R Z6972 u85 85),(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1604 96),Z7624,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z3029,Z4282⟩,⟨⟨(R u75 Z761 75),(R Z7212 u82 82),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1948 u46 46),(R Z7731 u89 89),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3395,Z4496⟩,⟨⟨Z1192,Z7420,Z1192,Z1192⟩,(R u48 Z2261 48),Z3763,Z4737⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z7506 u82 82) u85 85) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u51 Z2638 51),Z4086,(R Z6750 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z247,(R Z6834 u89 89),Z247,Z247⟩,⟨Z1483,(R Z7541 u82 82),Z1483,Z1483⟩,Z2796,Z4156⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z7002,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7666 u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3121,Z4344⟩,⟨⟨Z991,(R Z7241 u89 89),Z991,Z991⟩,⟨(R u48 Z2039 48),Z7781,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3524,Z4556⟩,⟨⟨(R u96 Z1242 96),(R Z7443 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 (R u110 Z2376 110) 112),Z3874,Z5212⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6905 u85 85),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1532 32),(R (R Z7572 u85 85) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R (R Z2887 u104 104) u116 116) u128 128),Z4196⟩,⟨⟨(R u9 Z637 9),(R Z7088 u82 82),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7695 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u110 Z3192 110),Z4402⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7267,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2144,Z3633,Z4618⟩,⟨⟨Z1330,Z7466,Z1330,Z1330⟩,(R u48 Z2409 48),Z3990,Z6345⟩⟩,⟨⟨⟨Z391,(R Z6949 u82 82),Z391,Z391⟩,⟨(R u32 Z1574 32),Z7598,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2973,Z4248⟩,⟨⟨Z705,(R Z7196 u116 116),Z705,Z705⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7711 u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u48 (R u32 Z3283 32) 48),Z4454⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z7405 u82 82) u116 116),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,Z2189,Z3710,Z4698⟩,⟨⟨(R u75 Z1394 75),Z7488,(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u113 Z2556 113),Z4054,(R Z6489 u85 85)⟩⟩,⟨⟨⟨Z472,(R Z6977 u85 85),Z472,Z472⟩,⟨(R u96 Z1608 96),(R (R Z7636 u85 85) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3044,Z4294⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7217,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u110 Z1958 110),Z7747,(R u110 Z1958 110),(R u110 Z1958 110)⟩,Z3451,Z4512⟩,⟨⟨(R Z1198 u85 85),(R Z7424 u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2312,Z3823,Z4770⟩,⟨⟨(R u32 Z1432 32),(R (R Z7512 u82 82) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2734,Z4122,(R (R Z6794 u82 82) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,(R Z6803 u82 82),Z160,Z160⟩,⟨(R u96 Z1450 96),(R (R Z7517 u82 82) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2757 u50 50) u53 53),Z4132⟩,⟨⟨Z504,(R Z6984 u89 89),Z504,Z504⟩,⟨(R u32 Z1639 32),(R (R Z7641 u85 85) u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z3075,Z4308⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7227 u85 85) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1977,Z7752,Z1977,Z1977⟩,Z3458,Z4522⟩,⟨⟨(R u32 Z1212 32),(R Z7431 u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R Z2319 u46 46),Z3830,Z4778⟩⟩,⟨⟨⟨Z287,Z6864,Z287,Z287⟩,⟨Z1508,(R Z7549 u82 82),Z1508,Z1508⟩,Z2833,Z4166⟩,⟨⟨Z591,(R Z7016 u116 116),Z591,Z591⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7672 u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R Z3156 u117 117),Z4354⟩,⟨⟨Z1010,(R Z7247 u89 89),Z1010,Z1010⟩,⟨(R u48 Z2048 48),Z7809,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3557,Z4572⟩,⟨⟨(R u9 Z1260 9),Z7451,(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u112 (R u110 Z2387 110) 112),Z3879,Z5455⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6914,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1547 96),(R Z7579 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2924 113),Z4212⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z7132,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1820,(R Z7700 u89 89),Z1820,Z1820⟩,(R Z3206 u128 128),Z4426⟩,⟨⟨Z1101,Z7275,Z1101,Z1101⟩,(R Z2159 u46 46),Z3649,Z4644⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z7471,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u48 Z2460 48),Z4014,(R Z6405 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),(R Z6958 u82 82),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1581 32),Z7611,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2993,Z4264⟩,⟨⟨(R u110 Z716 110),(R Z7202 u82 82),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7717 u89 89),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3335,Z4468⟩,⟨⟨Z1160,(R Z7411 u85 85),Z1160,Z1160⟩,(R u75 Z2235 75),Z3735,Z4714⟩,⟨⟨(R u75 Z1406 75),(R (R Z7495 u82 82) u116 116),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u51 (R u49 Z2579 49) 51),Z4064,Z6633⟩⟩⟩,⟨⟨⟨⟨Z184,Z6815,Z184,Z184⟩,⟨(R u96 Z1457 96),(R Z7524 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2776,Z4140⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z6991 u89 89),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1645 96),(R Z7647 u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z3101 u108 108) u128 128),Z4326⟩,⟨⟨(R u51 Z954 51),(R (R Z7232 u85 85) u116 116),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z2016,Z7767,Z2016,Z2016⟩,Z3489,Z4536⟩,⟨⟨(R u32 Z1221 32),(R Z7436 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u110 Z2329 110),Z3859,Z4922⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6870 u116 116),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7558 u82 82),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R (R Z2839 u115 115) u117 117),Z4174⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z7020,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1760 u66 66),(R Z7688 u89 89),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R Z3179 u46 46),Z4366⟩,⟨⟨(R Z1036 u82 82),Z7254,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2130,Z7824,Z2130,Z2130⟩,Z3615,Z4594⟩,⟨⟨Z1315,(R Z7455 u116 116),Z1315,Z1315⟩,(R u110 Z2399 110),Z3886,(R Z6185 u85 85)⟩⟩,⟨⟨⟨Z354,(R Z6935 u89 89),Z354,Z354⟩,⟨(R u96 Z1557 96),(R Z7583 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2936 113),Z4220⟩,⟨⟨Z692,(R Z7188 u82 82),Z692,Z692⟩,⟨Z1831,(R Z7704 u89 89),Z1831,Z1831⟩,Z3248,Z4436⟩,⟨⟨Z1108,Z7286,Z1108,Z1108⟩,(R u110 Z2169 110),Z3670,Z4662⟩,⟨⟨Z1371,(R Z7477 u116 116),Z1371,Z1371⟩,(R u113 Z2509 113),Z4030,Z6421⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z6966,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1601 96),Z7615,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3009,Z4276⟩,⟨⟨(R Z747 u11 11),(R Z7207 u82 82),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1931,(R (R Z7721 u89 89) u116 116),Z1931,Z1931⟩,Z3357,Z4480⟩,⟨⟨Z1181,Z7416,Z1181,Z1181⟩,(R u48 Z2253 48),Z3760,Z4732⟩,⟨⟨(R u32 Z1418 32),(R (R Z7502 u82 82) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u51 (R u49 Z2589 49) 51),Z4076,Z6716⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6829 u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1479,(R Z7532 u82 82),Z1479,Z1479⟩,(R Z2784 u117 117),Z4150⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z6997,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7660 u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3108,Z4336⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z7238 u89 89),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7777,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3510,Z4548⟩,⟨⟨(R u96 Z1236 96),(R Z7440 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2341,Z3866,Z4933⟩⟩,⟨⟨⟨Z309,Z6902,Z309,Z309⟩,⟨(R u32 Z1522 32),(R Z7568 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2865,Z4186⟩,⟨⟨(R u9 Z625 9),(R Z7070 u85 85),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u51 Z1771 51),(R Z7692 u89 89),(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z3189,Z4386⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z7263,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z2135 u73 73),Z7847,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3619,Z4610⟩,⟨⟨Z1322,(R Z7462 u116 116),Z1322,Z1322⟩,(R u48 Z2406 48),Z3982,Z6223⟩⟩,⟨⟨⟨Z379,Z6945,Z379,Z379⟩,⟨(R u96 Z1561 96),(R Z7591 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2962,Z4234⟩,⟨⟨Z702,Z7192,Z702,Z702⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z7708 u89 89),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R (R Z3262 u111 111) u128 128),Z4446⟩,⟨⟨Z1141,(R Z7401 u82 82),Z1141,Z1141⟩,(R u110 Z2181 110),Z3680,Z4686⟩,⟨⟨(R Z1381 u11 11),Z7482,(R Z1381 u11 11),(R Z1381 u11 11)⟩,(R (R (R u113 Z2521 113) u115 115) u117 117),Z4048,(R Z6467 u85 85)⟩⟩,⟨⟨⟨(R u9 Z466 9),(R Z6974 u85 85),(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1605 96),(R (R Z7633 u85 85) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z3031,Z4284⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7214 u82 82),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1950 u46 46),Z7741,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3433,Z4500⟩,⟨⟨Z1193,Z7421,Z1193,Z1193⟩,Z2295,Z3764,Z4740⟩,⟨⟨(R u32 Z1426 32),(R (R Z7507 u82 82) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2646,Z4094,(R Z6753 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z6836 u89 89),Z261,Z261⟩,⟨Z1484,(R Z7543 u82 82),Z1484,Z1484⟩,Z2797,Z4158⟩,⟨⟨Z565,Z7009,Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7667 u85 85) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3135,Z4346⟩,⟨⟨Z992,(R (R Z7242 u89 89) u116 116),Z992,Z992⟩,⟨(R u48 Z2041 48),(R Z7797 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3525,Z4560⟩,⟨⟨(R u96 Z1244 96),Z7445,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 (R u110 Z2377 110) 112),Z3875,Z5213⟩⟩,⟨⟨⟨Z334,(R Z6906 u89 89),Z334,Z334⟩,⟨(R u32 Z1533 32),(R Z7573 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2890 u104 104) u128 128),Z4198⟩,⟨⟨Z647,(R Z7091 u82 82),Z647,Z647⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7696 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u110 Z3201 110),Z4406⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7269,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2145,Z3635,Z4630⟩,⟨⟨Z1349,Z7467,Z1349,Z1349⟩,(R u48 Z2410 48),Z3998,Z6347⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R Z6951 u82 82),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1575 32),(R Z7599 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2983,Z4254⟩,⟨⟨(R u110 Z706 110),Z7197,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7712 u89 89) u116 116),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u48 (R u32 Z3284 32) 48),Z4458⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7406 u82 82),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R Z2212 u11 11),Z3713,Z4702⟩,⟨⟨Z1395,(R (R Z7489 u82 82) u85 85),Z1395,Z1395⟩,(R (R Z2574 u82 82) u116 116),Z4056,(R Z6519 u89 89)⟩⟩,⟨⟨⟨Z475,(R Z6979 u85 85),Z475,Z475⟩,⟨(R u32 Z1628 32),(R (R (R Z7637 u85 85) u89 89) u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R Z3047 u115 115),Z4296⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7220,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u110 Z1959 110),(R Z7748 u116 116),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3452,Z4514⟩,⟨⟨Z1201,(R Z7426 u85 85),Z1201,Z1201⟩,Z2313,Z3826,Z4771⟩,⟨⟨(R u96 Z1440 96),(R (R Z7513 u82 82) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2748,Z4124,(R (R Z6795 u82 82) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20087 ok20087)
