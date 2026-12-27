import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s22934 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 7822176171160722800656) (lf 548875) (lf 548875)) (node (lf 12819226791) (lf 137452242026566) (lf 12819226791) (lf 12819226791)) (lf 14027448521) (lf 1144052860663316666)) (node (node (lf 112711552835717) (lf 82472767504396) (lf 112711552835717) (lf 112711552835717)) (lf 16711622825) (lf 138003407790235) (lf 3391773)) (node (node (lf 101165338640520) (lf 8560199055398266290190) (lf 101165338640520) (lf 101165338640520)) (lf 125907840344261) (lf 16443547813) (lf 3178857)) (node (node (lf 161631296618535) (lf 108862657576996) (lf 161631296618535) (lf 161631296618535)) (lf 99740291233317385855918146) (lf 16577896691) (lf 1116979577060089886))) (node (node (node (lf 9597689991) (lf 7379481348182792060968) (lf 9597689991) (lf 9597689991)) (node (lf 16174686377) (lf 129757942218856) (lf 16174686377) (lf 16174686377)) (lf 134704738771141) (lf 1139548160517701820)) (node (node (lf 113811198713999) (lf 91268860657676) (lf 113811198713999) (lf 113811198713999)) (lf 8389107771) (lf 14832853149) (lf 3195187)) (node (node (lf 102815008776339) (lf 7453232285785140805654) (lf 102815008776339) (lf 102815008776339)) (lf 1468220762757849154) (lf 1621361843598065704) (lf 3342711)) (node (node (lf 57727112241161) (lf 107763280150566) (lf 57727112241161) (lf 57727112241161)) (lf 59928551661581) (lf 139104664330421) (lf 1116987273641484332))) (node (node (node (lf 1188989886728962057) (lf 9076437670186895654920) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 134153036562613) (lf 137454523727976) (lf 134153036562613) (lf 134153036562613)) (lf 122609976533143) (lf 3260675)) (node (node (lf 936845489248239752) (lf 127552744914956) (lf 936845489248239752) (lf 936845489248239752)) (lf 8523341855) (lf 17114587355) (lf 3162439)) (node (node (lf 120958896808090) (lf 9076861016248450646038) (lf 120958896808090) (lf 120958896808090)) (lf 48933166964805) (lf 7315742795) (lf 756683906732064784)) (node (node (lf 128105521160329) (lf 137450094542886) (lf 128105521160329) (lf 128105521160329)) (lf 130305886822541) (lf 140204310192311) (lf 927841584031490102))) (node (node (node (lf 1812062219) (lf 129751499767816) (lf 1812062219) (lf 1812062219)) (lf 855785096552431766) (lf 14564384921) (lf 3326221)) (node (node (lf 118209782161559) (lf 7231817309306648477710) (lf 118209782161559) (lf 118209782161559)) (lf 1548465) (lf 876611) (lf 3424599)) (node (node (lf 1351717) (lf 9076707896060143026202) (lf 1351717) (lf 1351717)) (lf 128107132035269) (lf 139104127393965) (lf 1080947480969371672)) (node (node (lf 11879686309) (lf 8707908145663846449220) (lf 11879686309) (lf 11879686309)) (lf 122609439694991) (lf 136905641107641) (lf 1117009263874179139)))) (node (node (node (node (lf 1597573) (lf 7822320286348798918672) (lf 1597573) (lf 1597573)) (node (lf 855780697969049742) (lf 127556905664586) (lf 855780697969049742) (lf 855780697969049742)) (lf 16174948557) (lf 68727732084845)) (node (node (lf 918828891648401540) (lf 7305604284502109274124) (lf 918828891648401540) (lf 918828891648401540)) (lf 8254873627) (lf 1126020867820175514) (lf 3227941)) (node (node (lf 118759605084296) (lf 1163278) (lf 118759605084296) (lf 118759605084296)) (lf 125908377247941) (lf 15638257863) (lf 3244397)) (node (node (lf 96218610196615) (lf 127554355527716) (lf 96218610196615) (lf 96218610196615)) (lf 99740291233317385788735498) (lf 2007157) (lf 819747495654899752))) (node (node (node (lf 10134610055) (lf 7822320299542938452008) (lf 10134610055) (lf 10134610055)) (node (lf 20535754804) (lf 137454523727976) (lf 20535754804) (lf 20535754804)) (lf 134154915848388) (lf 140204578889951)) (node (node (lf 927837190414786694) (lf 8707745985290935238668) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685107373) (lf 16980353229) (lf 3359035)) (node (node (lf 837756402579759250) (lf 108861718052886) (lf 837756402579759250) (lf 837756402579759250)) (lf 127008023060679) (lf 136904835899561) (lf 3187075)) (node (node (lf 92919941079177) (lf 8560181054193896308774) (lf 92919941079177) (lf 92919941079177)) (lf 130306155323595) (lf 9150688575524852891828) (lf 918829986596020270))) (node (node (node (lf 92919001391241) (lf 84671522357256) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 137455463252086) (lf 1499191) (lf 1499191)) (lf 1108007568621101206) (lf 3326211)) (node (node (lf 5704687641) (lf 135249326424076) (lf 5704687641) (lf 5704687641)) (lf 17114325179) (lf 14967038111) (lf 3424585)) (node (node (lf 34636696870927) (lf 91269800181786) (lf 34636696870927) (lf 34636696870927)) (lf 57729796874309) (lf 68726792478797) (lf 918813493921603600)) (node (node (lf 8560118005452542083208) (lf 134151559610406) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8707854109071898132620) (lf 9150697582724241866934) (lf 1080973869248479299))) (node (node (node (lf 1155085) (lf 137448081276936) (lf 1155085) (lf 1155085)) (lf 1107989974220062870) (lf 16711885001) (lf 3277077)) (node (node (lf 6715326495144419672198) (lf 9002704740385986658318) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 565315) (lf 1876163) (lf 3408225)) (node (node (lf 160532187676709) (lf 134150754304026) (lf 160532187676709) (lf 160532187676709)) (lf 128106595131529) (lf 1135039063399170220) (lf 810733699330375708)) (node (node (lf 11611185293) (lf 9076861041537218084932) (lf 11611185293) (lf 11611185293)) (lf 999913480378728590) (lf 1121530463204868280) (lf 1135024766928781398)))) (node (node (node (node (lf 106662426886276) (lf 6715425574329711493144) (lf 106662426886276) (lf 106662426886276)) (node (lf 11879702701) (lf 135253487173706) (lf 11879702701) (lf 11879702701)) (lf 16174948497) (lf 14020088513050138345532)) (node (node (lf 17043571204107) (lf 9076491715581447454732) (lf 17043571204107) (lf 17043571204107)) (lf 138001394393243) (lf 6241820749) (lf 3162407)) (node (node (lf 50031738724379) (lf 127552879132686) (lf 50031738724379) (lf 50031738724379)) (lf 8412670172896167502018) (lf 15503777959) (lf 3441009)) (node (node (lf 1035927981531660455) (lf 135250937036836) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 119860459299010) (lf 1675405039931916340) (lf 1080956277062393896))) (node (node (node (lf 13355901063) (lf 7231754255613330292744) (lf 13355901063) (lf 13355901063)) (node (lf 4094074917) (lf 137454792163436) (lf 4094074917) (lf 4094074917)) (lf 12618104422856315822150) (lf 140204511576254)) (node (node (lf 79724190736521) (lf 108861046964236) (lf 79724190736521) (lf 79724190736521)) (lf 12685058205) (lf 6376087639) (lf 3440961)) (node (node (lf 981886983952621714) (lf 9076707893861119770646) (lf 981886983952621714) (lf 981886983952621714)) (lf 127007486173319) (lf 132506789159081) (lf 3416479)) (node (node (lf 101716168335497) (lf 111061815083046) (lf 101716168335497) (lf 101716168335497)) (lf 112713566560397) (lf 69827109511255) (lf 1144009971319988270))) (node (node (node (lf 7379382255801213173892) (lf 107761266884616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7986405399) (lf 5973401685) (lf 3211529)) (node (node (lf 1237015) (lf 129751768203276) (lf 1237015) (lf 1237015)) (lf 12819226783) (lf 1585318752055656528) (lf 3244363)) (node (node (lf 122606218076303) (lf 107762474844186) (lf 122606218076303) (lf 122606218076303)) (lf 99135754527527676485877768) (lf 68727060930605) (lf 981863889644314640)) (node (node (lf 12483674284) (lf 111063828348996) (lf 12483674284) (lf 12483674284)) (lf 52232104534087) (lf 66528440393833) (lf 1135019264605519939))) (node (node (node (lf 42334217707533) (lf 5682236762817187397644) (lf 42334217707533) (lf 42334217707533)) (lf 12416639157) (lf 1794139) (lf 3277079)) (node (node (lf 7896026205551489900678) (lf 8560172033800502018062) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1630403) (lf 15906709733) (lf 3514795)) (node (node (lf 125906229502117) (lf 9003056027753991962650) (lf 125906229502117) (lf 125906229502117)) (lf 7969930299079227113608) (lf 13577312604388730732592) (lf 963877533110681628)) (node (node (lf 15906218125) (lf 9224480030123436720196) (lf 15906218125) (lf 15906218125)) (lf 7583965263) (lf 68727732002875) (lf 1135039055815114819)))) (node (node (node (node (lf 11074117765) (lf 8855392004271011168284) (lf 11074117765) (lf 11074117765)) (node (lf 11879686313) (lf 129755928952906) (lf 11879686313) (lf 11879686313)) (lf 6241820741) (lf 139104664527037)) (node (node (lf 9961593105864873598986) (lf 7305658327697637818380) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 16845856923) (lf 8389369885) (lf 3326247)) (node (node (lf 120407194837147) (lf 135249460641806) (lf 120407194837147) (lf 120407194837147)) (lf 8412670172895966150788) (lf 66528037642281) (lf 3342709)) (node (node (lf 1384489) (lf 7453367402570055188518) (lf 1384489) (lf 1384489)) (lf 51132458688581) (lf 139104933028053) (lf 900814488306475052))) (node (node (node (lf 40133852274697) (lf 9076428662987640897544) (lf 40133852274697) (lf 40133852274697)) (node (lf 7852171301) (lf 135256305746036) (lf 7852171301) (lf 7852171301)) (lf 135804250415303) (lf 3195139)) (node (node (lf 792713258540826760) (lf 8560199054298754662412) (lf 792713258540826760) (lf 792713258540826760)) (lf 16980091037) (lf 8523604047) (lf 3227973)) (node (node (lf 10478164998020038606860) (lf 134150485868566) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 8486466154191170060422) (lf 9150634525732254580904) (lf 3383707)) (node (node (lf 128104984289445) (lf 129753513033766) (lf 128104984289445) (lf 128104984289445)) (lf 130306155323589) (lf 140204444672215) (lf 1116991671687995444))) (node (node (node (lf 7379454317793767399556) (lf 8560199052099731406856) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 135802102669463) (lf 8120901657) (lf 3178765)) (node (node (lf 1252030385236410391) (lf 8559964868217642598414) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1564861) (lf 1810649) (lf 3457357)) (node (node (lf 999886538786652302) (lf 111061009776666) (lf 999886538786652302) (lf 999886538786652302)) (lf 110514274869385) (lf 13429734148749316948012) (lf 1143993478645571600)) (node (node (lf 1523886) (lf 1605700) (lf 1523886) (lf 1523886)) (lf 114912858300559) (lf 136905775554745) (lf 1117005965339246659))) (node (node (node (lf 95117487743109) (lf 78074720927756) (lf 95117487743109) (lf 95117487743109)) (lf 12416622761) (lf 138003542139083) (lf 3473689)) (node (node (lf 10330573028832560988168) (lf 9076680867865308987406) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1459208065542299714) (lf 16443613413) (lf 3228003)) (node (node (lf 1026919682362613892) (lf 91270471270436) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 58829174317131) (lf 132506990739632) (lf 810734798842003486)) (node (node (lf 1360121175547961358) (lf 129755660517446) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 7583965257) (lf 140204578660539) (lf 1144052852273938499))))) (node (node (node (node (node (lf 17314627594) (lf 7379481334988652527632) (lf 17314627594) (lf 17314627594)) (node (lf 11745419407) (lf 127556637229126) (lf 11745419407) (lf 11745419407)) (lf 16174948559) (lf 1135045111048782010)) (node (node (lf 112711552966797) (lf 9076473701182937939980) (lf 112711552966797) (lf 112711552966797)) (lf 16711622809) (lf 1126021967399051466) (lf 3490077)) (node (node (lf 118757524684936) (lf 111060204470286) (lf 118757524684936) (lf 118757524684936)) (lf 112713432342661) (lf 15369543845) (lf 3309929)) (node (node (lf 161631833489447) (lf 108862657576996) (lf 161631833489447) (lf 161631833489447)) (lf 99739700883462732043010058) (lf 16846332147) (lf 774711499381112872))) (node (node (node (lf 10134560903) (lf 7527082322370501181480) (lf 10134560903) (lf 10134560903)) (node (lf 16174686353) (lf 1900648) (lf 16174686353) (lf 16174686353)) (lf 134705007206597) (lf 1139544861982818492)) (node (node (lf 113811198828687) (lf 7453367388276404027404) (lf 113811198828687) (lf 113811198828687)) (lf 4094074909) (lf 14832804045) (lf 3277107)) (node (node (lf 120407194820755) (lf 91269531746326) (lf 120407194820755) (lf 120407194820755)) (lf 118211393167559) (lf 136905372803303) (lf 3408249)) (node (node (lf 57727112224777) (lf 9002893904764476096550) (lf 57727112224777) (lf 57727112224777)) (lf 100344237589254090412032012) (lf 9298276040563618513108) (lf 1135001672419401772))) (node (node (node (lf 92918464454791) (lf 82472499068936) (lf 92918464454791) (lf 92918464454791)) (node (lf 134152768102564) (lf 134156257230956) (lf 134152768102564) (lf 134152768102564)) (lf 135804116066455) (lf 3285391)) (node (node (lf 10403111059) (lf 129751768203276) (lf 10403111059) (lf 10403111059)) (lf 12819325111) (lf 14967070879) (lf 3211591)) (node (node (lf 120958896808076) (lf 137449020801046) (lf 120958896808076) (lf 120958896808076)) (lf 57729259987013) (lf 8255266891) (lf 774698305241579536)) (node (node (lf 6789194545579406164104) (lf 8707908129171172032550) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 130306960629901) (lf 9372063017957968363734) (lf 1080963973643788342))) (node (node (node (lf 5033287691) (lf 1114120) (lf 5033287691) (lf 5033287691)) (lf 1107989974287311014) (lf 14564368585) (lf 3211535)) (node (node (lf 100615985488019) (lf 84671925010446) (lf 100615985488019) (lf 100615985488019)) (lf 1515697) (lf 23757406274) (lf 3473751)) (node (node (lf 1315079681447624741) (lf 127553684439066) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 114912455598217) (lf 1135039063399366860) (lf 1116976278525206552)) (node (node (lf 11879686285) (lf 9003056050843736145988) (lf 11879686285) (lf 11879686285)) (lf 122609439662223) (lf 1121531563521933528) (lf 1144030862041055299)))) (node (node (node (node (lf 1204359) (lf 6420223625954293252120) (lf 1204359) (lf 1204359)) (node (lf 3288703017) (lf 129755928952906) (lf 3288703017) (lf 3288703017)) (lf 14027432081) (lf 68727732019293)) (node (node (lf 918828892453732493) (lf 84671790792716) (lf 918828892453732493) (lf 918828892453732493)) (lf 11585104751533025091610) (lf 1126021967331803290) (lf 3260709)) (node (node (lf 1269787) (lf 134149948997646) (lf 1269787) (lf 1269787)) (lf 117111747289221) (lf 15638257831) (lf 3309933)) (node (node (lf 100617059360903) (lf 129753378816036) (lf 100617059360903) (lf 100617059360903)) (lf 120410416455883) (lf 68727597867061) (lf 900812289283219496))) (node (node (node (lf 11208351879) (lf 7822338316140471222316) (lf 11208351879) (lf 11208351879)) (node (lf 20535787572) (lf 1933420) (lf 20535787572) (lf 20535787572)) (lf 134155184283844) (lf 140204578889919)) (node (node (lf 927837191354310790) (lf 107761535320076) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685107357) (lf 14832738461) (lf 3440955)) (node (node (lf 981871590655615122) (lf 111060741341206) (lf 981871590655615122) (lf 981871590655615122)) (lf 118210990497927) (lf 128108474212521) (lf 3219847)) (node (node (lf 128104447402149) (lf 108862791794726) (lf 128104447402149) (lf 128104447402149)) (lf 114912724082829) (lf 9298262528114529304756) (lf 963865983540813870))) (node (node (node (lf 110512261177481) (lf 90169080578056) (lf 110512261177481) (lf 110512261177481)) (lf 4228309031) (lf 1108004270018969750) (lf 3350935)) (node (node (lf 5704687645) (lf 137448349712396) (lf 5704687645) (lf 5704687645)) (lf 12819292335) (lf 17114587343) (lf 3457353)) (node (node (lf 52228882915343) (lf 8560036932408750424090) (lf 52228882915343) (lf 52228882915343)) (lf 57730333745221) (lf 68726792478765) (lf 927820693310562320)) (node (node (lf 8560118009301034123400) (lf 137450094542886) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8707854107422429315212) (lf 9372063017957162926262) (lf 1117002666804314179))) (node (node (node (lf 42332338626571) (lf 129751499767816) (lf 42332338626571) (lf 42332338626571)) (lf 8120639543) (lf 14564270233) (lf 3293461)) (node (node (lf 7895918115861830975622) (lf 90169483231246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 581699) (lf 1990887) (lf 3440993)) (node (node (lf 99517413531813) (lf 135250265948186) (lf 99517413531813) (lf 99517413531813)) (lf 128107132035209) (lf 1135037413527748780) (lf 927827290380328988)) (node (node (lf 15906218149) (lf 9224434994127162933316) (lf 15906218149) (lf 15906218149)) (lf 999913480378695822) (lf 2056315) (lf 1144031961552699459)))) (node (node (node (node (lf 9463472261) (lf 7896026202248525037592) (lf 9463472261) (lf 9463472261)) (node (lf 11879702697) (lf 137452510462026) (lf 11879702697) (lf 11879702697)) (lf 1744981) (lf 139105067245805)) (node (node (lf 43431850270731) (lf 90169349013516) (lf 43431850270731) (lf 43431850270731)) (lf 12819325083) (lf 8389369941) (lf 3211559)) (node (node (lf 10404224882845128286218) (lf 9076842997451894620174) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 7822338331541218279556) (lf 1108013067185733798) (lf 3482023)) (node (node (lf 1035923583082487942) (lf 137449960325156) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 119860593516738) (lf 1675407238955171892) (lf 1116985074618228776))) (node (node (node (lf 13356032135) (lf 7305541231908302716936) (lf 13356032135) (lf 13356032135)) (node (lf 434213) (lf 1998964) (lf 434213) (lf 434213)) (lf 12617996333166656798742) (lf 140204243140798)) (node (node (lf 97316511015053) (lf 108861046964236) (lf 97316511015053) (lf 97316511015053)) (lf 16980091061) (lf 8523604059) (lf 3547567)) (node (node (lf 1286173) (lf 127553416003606) (lf 1286173) (lf 1286173)) (lf 8486466157489772093634) (lf 9150666052579048063176) (lf 3473789)) (node (node (lf 128105521160359) (lf 111061815083046) (lf 128105521160359) (lf 128105521160359)) (lf 130306960629963) (lf 69826975031351) (lf 954862082686738484))) (node (node (node (lf 7379454313395251101828) (lf 107761266884616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 65424633159703) (lf 5973401673) (lf 3293449)) (node (node (lf 30238650343447) (lf 134149814779916) (lf 30238650343447) (lf 30238650343447)) (lf 17114325167) (lf 1827037) (lf 3293515)) (node (node (lf 122608365592731) (lf 107762474844186) (lf 122608365592731) (lf 122608365592731)) (lf 114912455614661) (lf 62129722466349) (lf 1080943082922860560)) (node (node (lf 12483674284) (lf 111063828348996) (lf 12483674284) (lf 12483674284)) (lf 43435743043599) (lf 13872496543862660726840) (lf 954876376337989699))) (node (node (node (lf 9887797112474236461066) (lf 6124958620587021942796) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 12416639145) (lf 51133398212635) (lf 3326231)) (node (node (lf 7896026205551422750854) (lf 8707745986390446866446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1663171) (lf 16443580645) (lf 3539297)) (node (node (lf 810742502202318980) (lf 135250265948186) (lf 810742502202318980) (lf 810742502202318980)) (lf 8560262142083443769480) (lf 132507057856721) (lf 1080949679992627228)) (node (node (lf 130303739076749) (lf 111063962566726) (lf 130303739076749) (lf 130303739076749)) (lf 5436465169) (lf 69827243499579) (lf 1144046255204073539)))) (node (node (node (node (lf 13221601413) (lf 9150539909450900865052) (lf 13221601413) (lf 13221601413)) (node (lf 11879686289) (lf 134153975529546) (lf 11879686289) (lf 11879686289)) (lf 7852499029) (lf 1139548161054703836)) (node (node (lf 96216999387271) (lf 7453232280287582666764) (lf 96216999387271) (lf 96216999387271)) (lf 1126004373065261210) (lf 14832853205) (lf 3457325)) (node (node (lf 102814874558611) (lf 137448483930126) (lf 102814874558611) (lf 102814874558611)) (lf 1630279) (lf 62129453998121) (lf 3228023)) (node (node (lf 26940786663461) (lf 107763280150566) (lf 26940786663461) (lf 26940786663461)) (lf 59928551710789) (lf 139104933028021) (lf 918828887084392492))) (node (node (node (lf 40134926016521) (lf 7231763262812585050120) (lf 40134926016521) (lf 40134926016521)) (node (lf 134702591025317) (lf 137455329034356) (lf 134702591025317) (lf 134702591025317)) (lf 119311441649815) (lf 3219847)) (node (node (lf 936828446616682632) (lf 8707773006888699510796) (lf 936828446616682632) (lf 936828446616682632)) (lf 4228341815) (lf 6375989279) (lf 3260741)) (node (node (lf 103914386186381) (lf 135249997512726) (lf 103914386186381) (lf 103914386186381)) (lf 8486466157489704943750) (lf 9150666052579047833768) (lf 3506559)) (node (node (lf 101716168319113) (lf 1359910) (lf 101716168319113) (lf 101716168319113)) (lf 114912724033677) (lf 140204444672183) (lf 1135006070465912884))) (node (node (node (lf 1006739467) (lf 8707773004689676255240) (lf 1006739467) (lf 1006739467)) (lf 105015642742935) (lf 14564384981) (lf 3244301)) (node (node (lf 1252047979033067543) (lf 82472901722126) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1564857) (lf 1810641) (lf 3457359)) (node (node (lf 999903581552459926) (lf 8560199061995336056858) (lf 999903581552459926) (lf 999903581552459926)) (lf 128107668906183) (lf 13429788191944845393964) (lf 756688304778575896)) (node (node (lf 1417261) (lf 134153572876356) (lf 1417261) (lf 1417261)) (lf 114912858267791) (lf 136905775456473) (lf 1135020364117164099))) (node (node (node (lf 95118293082253) (lf 78074720927756) (lf 95118293082253) (lf 95118293082253)) (lf 12416622745) (lf 121510733373595) (lf 3490073)) (node (node (lf 119307280507017) (lf 108861181181966) (lf 119307280507017) (lf 119307280507017)) (lf 1459212463588810818) (lf 15906676933) (lf 3260771)) (node (node (lf 1026919682631049348) (lf 91270471270436) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 43435877294091) (lf 132506990543024) (lf 954849988058832926)) (node (node (lf 11879702695) (lf 1622086) (lf 11879702695) (lf 11879702695)) (lf 5436416017) (lf 138005018534075) (lf 6420151563962208682000))))) (node (node (node (node (node (lf 1106053) (lf 6715425569931664982032) (lf 1106053) (lf 1106053)) (node (lf 12819226767) (lf 129755660517446) (lf 12819226767) (lf 12819226767)) (lf 14027448465) (lf 1144052310303523002)) (node (node (lf 774704907479523460) (lf 6125012663782550487052) (lf 774704907479523460) (lf 774704907479523460)) (lf 1531963) (lf 999920078253801626) (lf 3178789)) (node (node (lf 118759605084310) (lf 127552879132686) (lf 118759605084310) (lf 118759605084310)) (lf 125908377215173) (lf 9003074085041038983332) (lf 3342697)) (node (node (lf 161631833538599) (lf 111061680865316) (lf 161631833538599) (lf 161631833538599)) (lf 99740291179273090748661770) (lf 16846348531) (lf 783718698635870248))) (node (node (node (lf 11208302727) (lf 7822230227550390878248) (lf 11208302727) (lf 11208302727)) (node (lf 3959873589) (lf 134155988795496) (lf 3959873589) (lf 3959873589)) (lf 120960776315076) (lf 1720444884831944766)) (node (node (lf 783713206245908614) (lf 107761535320076) (lf 783713206245908614) (lf 783713206245908614)) (lf 8389107741) (lf 16980353237) (lf 3309875)) (node (node (lf 120409073901723) (lf 107762206408726) (lf 120409073901723) (lf 120409073901723)) (lf 127007486189767) (lf 132506789404841) (lf 3449251)) (node (node (lf 97318121824421) (lf 9076680881059448520742) (lf 97318121824421) (lf 97318121824421)) (lf 100344827939109294114947084) (lf 9298276040563618513076) (lf 1144008871808360492))) (node (node (node (lf 84122371432581) (lf 9076473698983914684424) (lf 84122371432581) (lf 84122371432581)) (node (lf 134153036538020) (lf 135255768875116) (lf 134153036538020) (lf 134153036538020)) (lf 1108007568621101254) (lf 3293443)) (node (node (lf 10335994003) (lf 1146892) (lf 10335994003) (lf 10335994003)) (lf 12819325103) (lf 14967038159) (lf 3293511)) (node (node (lf 1302559) (lf 90170288537626) (lf 1302559) (lf 1302559)) (lf 40136939708425) (lf 1941613) (lf 783705504496336912)) (node (node (lf 8560118009301034123428) (lf 129753513033766) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8117504253868195217548) (lf 9372063017957968363702) (lf 1116992771199623222))) (node (node (node (lf 5033385995) (lf 134149546344456) (lf 5033385995) (lf 5033385995)) (lf 1107989974287310998) (lf 16711885013) (lf 3244303)) (node (node (lf 118208171532435) (lf 8707556835206096961550) (lf 118208171532435) (lf 118208171532435)) (lf 104466222612656) (lf 1892581) (lf 3318163)) (node (node (lf 160531650773029) (lf 129752707727386) (lf 160531650773029) (lf 160531650773029)) (lf 128107668906181) (lf 1135039063399366828) (lf 756690503801831452)) (node (node (lf 15906250925) (lf 129755526299716) (lf 15906250925) (lf 15906250925)) (lf 999913480378728646) (lf 1121531563521802424) (lf 1080981565829988419)))) (node (node (node (node (lf 1597575) (lf 7822176175558769311768) (lf 1597575) (lf 1597575)) (node (lf 3288670225) (lf 1654858) (lf 3288670225) (lf 3288670225)) (lf 16174948553) (lf 68727329366109)) (node (node (lf 918828892453707908) (lf 84671790792716) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685107355) (lf 6241869909) (lf 3309861)) (node (node (lf 32437673631771) (lf 135249460641806) (lf 32437673631771) (lf 32437673631771)) (lf 125907840311429) (lf 16577781959) (lf 3342701)) (node (node (lf 127005875364007) (lf 1343524) (lf 127005875364007) (lf 127005875364007)) (lf 981897982156300482) (lf 68727329169461) (lf 918826688061136936))) (node (node (node (lf 13355835527) (lf 7822338320538517733428) (lf 13355835527) (lf 13355835527)) (node (lf 20535787574) (lf 134156257230956) (lf 20535787574) (lf 20535787574)) (lf 1761367) (lf 140204578693311)) (node (node (lf 1187857) (lf 9076680866765797359628) (lf 1187857) (lf 1187857)) (lf 16980091067) (lf 16980353181) (lf 3473723)) (node (node (lf 981886983952629915) (lf 8560199059796312801302) (lf 981886983952629915) (lf 981886983952629915)) (lf 127008023109831) (lf 136905372803273) (lf 3375485)) (node (node (lf 97318121824393) (lf 9002902911963730853926) (lf 97318121824393) (lf 97318121824393)) (lf 121509793849541) (lf 9298276040562678857908) (lf 1080959575597277230))) (node (node (node (lf 110512261243017) (lf 91268592222216) (lf 110512261243017) (lf 110512261243017)) (lf 3691307031) (lf 1108007568553853078) (lf 3514795)) (node (node (lf 151738242203672) (lf 127552744914956) (lf 151738242203672) (lf 151738242203672)) (lf 12819292319) (lf 14966972575) (lf 3162443)) (node (node (lf 87421577519247) (lf 91269800181786) (lf 87421577519247) (lf 87421577519247)) (lf 57729259970569) (lf 59930564993069) (lf 954842291477438480)) (node (node (lf 8560118009301034107016) (lf 108864805060676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8707854109071898083468) (lf 9372058511608756486326) (lf 1144024264971190339))) (node (node (node (lf 42333143932939) (lf 135249057988616) (lf 42333143932939) (lf 42333143932939)) (lf 8120639529) (lf 16711884953) (lf 3326229)) (node (node (lf 7896026205551489900690) (lf 91268994875406) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 614467) (lf 1892547) (lf 3473761)) (node (node (lf 95119098552453) (lf 137449289236506) (lf 95119098552453) (lf 95119098552453)) (lf 128107668906121) (lf 1974385) (lf 954848888547205148)) (node (node (lf 12684992653) (lf 135253084520516) (lf 12684992653) (lf 12684992653)) (lf 5436465229) (lf 69827377979483) (lf 1117012562409111619)))) (node (node (node (node (lf 11074084997) (lf 7822320290746845429784) (lf 11074084997) (lf 11074084997)) (node (lf 11879702673) (lf 8707908148962381332554) (lf 11879702673) (lf 11879702673)) (lf 5973385285) (lf 139105067245789)) (node (node (lf 43432789811215) (lf 90169349013516) (lf 43432789811215) (lf 43432789811215)) (lf 16845889723) (lf 8389369933) (lf 3260711)) (node (node (lf 10404368998033204142090) (lf 129751902421006) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 8412634141899923931268) (lf 1908841) (lf 3178869)) (node (node (lf 1035927981128999046) (lf 129753378816036) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1679437) (lf 136905641320661) (lf 1134999473396146216))) (node (node (node (lf 1122313) (lf 7453115184498247565320) (lf 1122313) (lf 1122313)) (node (lf 7852171301) (lf 2015350) (lf 7852171301) (lf 7852171301)) (lf 12618104422856315822102) (lf 3162371)) (node (node (lf 114908697059465) (lf 9076689873965052117004) (lf 114908697059465) (lf 114908697059465)) (lf 12684992669) (lf 6376054863) (lf 3178821)) (node (node (lf 1946378253) (lf 129752439291926) (lf 1946378253) (lf 1946378253)) (lf 7896134315035445444742) (lf 9150666052579048063144) (lf 3506557)) (node (node (lf 128104447402121) (lf 9002920926362240368678) (lf 128104447402121) (lf 128104447402121)) (lf 121509793849485) (lf 1684412239320891446) (lf 954870335466537012))) (node (node (node (lf 7379454317793297612932) (lf 108860778528776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 101717107859607) (lf 5973401625) (lf 3326217)) (node (node (lf 47830836387863) (lf 135249326424076) (lf 47830836387863) (lf 47830836387863)) (lf 17114325151) (lf 1827033) (lf 3342667)) (node (node (lf 105014031999119) (lf 108861986488346) (lf 105014031999119) (lf 105014031999119)) (lf 119310502125765) (lf 68726792233005) (lf 1116971880478695440)) (node (node (lf 1425580) (lf 127556503011396) (lf 1425580) (lf 1425580)) (lf 12322848423588720623686) (lf 136905775554793) (lf 963883575726948419))) (node (node (node (lf 9887797121270329483274) (lf 7231763265011608305676) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12416639129) (lf 52232909840411) (lf 3408153)) (node (node (lf 1253401) (lf 107761669537806) (lf 1253401) (lf 1253401)) (lf 1613893) (lf 15638241477) (lf 3162467)) (node (node (lf 1026919682631073957) (lf 137449289236506) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8560262142083443753096) (lf 132507057856689) (lf 1116978477548462108)) (node (node (lf 8707709976289488437388) (lf 111063962566726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5436448841) (lf 139105067229371) (lf 1135043453861691459)))) (node (node (node (node (lf 13221798021) (lf 7822230222052832739358) (lf 13221798021) (lf 13221798021)) (node (lf 16174686381) (lf 135253487173706) (lf 16174686381) (lf 16174686381)) (lf 7852433477) (lf 1139548161054703804)) (node (node (lf 113809185431687) (lf 91268860657676) (lf 113809185431687) (lf 113809185431687)) (lf 1548349) (lf 14832853197) (lf 3457327)) (node (node (lf 120407060603027) (lf 84672461881366) (lf 120407060603027) (lf 120407060603027)) (lf 1468216364308684866) (lf 66527500509225) (lf 3252619)) (node (node (lf 22542605918217) (lf 8560172046994641551398) (lf 22542605918217) (lf 22542605918217)) (lf 42336231399437) (lf 136905641205973) (lf 927836086473351212))) (node (node (node (lf 40134926082057) (lf 78074452492296) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702859460773) (lf 9003074085033454960744) (lf 134702859460773) (lf 134702859460773)) (lf 135804250415255) (lf 3227907)) (node (node (lf 936845489248256140) (lf 111060070252556) (lf 936845489248256140) (lf 936845489248256140)) (lf 4228341807) (lf 14967070935) (lf 3293509)) (node (node (lf 103364630364300) (lf 137449020801046) (lf 103364630364300) (lf 103364630364300)) (lf 1646665) (lf 9150666052578913616040) (lf 684626312694005776)) (node (node (lf 128105521160357) (lf 134151559610406) (lf 128105521160357) (lf 128105521160357)) (lf 130306155323533) (lf 136905775308983) (lf 1144013269854871604))) (node (node (node (lf 1812045835) (lf 111059801817096) (lf 1812045835) (lf 1812045835)) (lf 135802505322663) (lf 14564384969) (lf 3260685)) (node (node (lf 1252047979033116695) (lf 9076473702282449567758) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1564849) (lf 1777873) (lf 3391829)) (node (node (lf 999903581552459918) (lf 111061009776666) (lf 999903581552459918) (lf 999903581552459918)) (lf 119310502125705) (lf 132507057823917) (lf 783709902542848024)) (node (node (lf 59926403915789) (lf 135253084520516) (lf 59926403915789) (lf 59926403915789)) (lf 122609439695047) (lf 136905641238745) (lf 1144027563506122819))) (node (node (node (lf 112710479126669) (lf 9076437672385918910476) (lf 112710479126669) (lf 112710479126669)) (lf 16711622837) (lf 138003676356811) (lf 3244315)) (node (node (lf 119309428007063) (lf 9002902898769591320590) (lf 119309428007063) (lf 119309428007063)) (lf 1459212463857246274) (lf 15906676901) (lf 3309923)) (node (node (lf 1368103) (lf 107763145932836) (lf 1368103) (lf 1368103)) (lf 58829040082955) (lf 132506722107568) (lf 963857187447791646)) (node (node (lf 11879702671) (lf 134153707094086) (lf 11879702671) (lf 11879702671)) (lf 7583965201) (lf 1144052860663513306) (lf 7822104113566684741648))))) (node (node (node (node (node (lf 1204357) (lf 7822230214356251344912) (lf 1204357) (lf 1204357)) (node (lf 105015105872015) (lf 137452242026566) (lf 105015105872015) (lf 105015105872015)) (lf 14027432137) (lf 2072701)) (node (node (lf 918820095555379332) (lf 7231817308207136849932) (lf 918820095555379332) (lf 918820095555379332)) (lf 4094124059) (lf 1126021967399051418) (lf 3195173)) (node (node (lf 972878684850667656) (lf 129751902421006) (lf 972878684850667656) (lf 972878684850667656)) (lf 125907571875973) (lf 16577798375) (lf 3178861)) (node (node (lf 100617059377319) (lf 111061680865316) (lf 100617059377319) (lf 100617059377319)) (lf 99740291233316286277107722) (lf 137455464251635) (lf 810740296400142376))) (node (node (node (lf 13355786375) (lf 7896017203845363302440) (lf 13355786375) (lf 13355786375)) (node (lf 168229171806260) (lf 135255500439656) (lf 168229171806260) (lf 168229171806260)) (lf 134155184308437) (lf 1720444884563509310)) (node (node (lf 927828394321764486) (lf 8560172032700990390284) (lf 927828394321764486) (lf 927828394321764486)) (lf 12685107381) (lf 14832803997) (lf 3326259)) (node (node (lf 120409073868947) (lf 107762206408726) (lf 120409073868947) (lf 120409073868947)) (lf 113812943986823) (lf 136904835899593) (lf 3506553)) (node (node (lf 101716168335525) (lf 108862791794726) (lf 101716168335525) (lf 101716168335525)) (lf 114912724082885) (lf 9298276040563618382004) (lf 900815587818102830))) (node (node (node (lf 92918464454789) (lf 84671522357256) (lf 92918464454789) (lf 92918464454789)) (node (lf 1098981675520925860) (lf 137454792163436) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 999917878962077846) (lf 3318163)) (node (node (lf 3557007385) (lf 134149814779916) (lf 3557007385) (lf 3557007385)) (lf 12819325087) (lf 17114587351) (lf 3342663)) (node (node (lf 17044242358287) (lf 7305658335394219212826) (lf 17044242358287) (lf 17044242358287)) (lf 57729259986953) (lf 62129722712141) (lf 900799095143686160)) (node (node (lf 8560081976655523119240) (lf 9003074048749571244070) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8707800064226900869260) (lf 9372063017957968232630) (lf 981894675969933379))) (node (node (node (lf 9814001127880497659915) (lf 135249057988616) (lf 9814001127880497659915) (lf 9814001127880497659915)) (lf 1107986675685179542) (lf 14564368537) (lf 3178773)) (node (node (lf 118209782145171) (lf 84671925010446) (lf 118209782145171) (lf 118209782145171)) (lf 1597507) (lf 1990885) (lf 3375457)) (node (node (lf 160532187643941) (lf 1261594) (lf 160532187643941) (lf 160532187643941)) (lf 119310502109321) (lf 1080994217999302828) (lf 783712101566103580)) (node (node (lf 12684992677) (lf 9003074065242245660740) (lf 12684992677) (lf 12684992677)) (lf 8191291231262545068174) (lf 1121531562716496056) (lf 1117010363385823299)))) (node (node (node (node (lf 1597587) (lf 7379481339386699038744) (lf 1597587) (lf 1597587)) (node (lf 7583703081) (lf 134153975529546) (lf 7583703081) (lf 7583703081)) (lf 14027399313) (lf 14020088513050675216444)) (node (node (lf 1171471) (lf 9002704739286475030540) (lf 1171471) (lf 1171471)) (lf 16845873339) (lf 8389369947) (lf 3326245)) (node (node (lf 32437539397643) (lf 137448483930126) (lf 32437539397643) (lf 32437539397643)) (lf 125908377182341) (lf 16577781927) (lf 3285391)) (node (node (lf 819750800968704134) (lf 134151425392676) (lf 819750800968704134) (lf 819750800968704134)) (lf 113263389532354) (lf 1675407239156768820) (lf 954855485616971816))) (node (node (node (lf 11208417415) (lf 8855392017465150701620) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 135255768875116) (lf 1482805) (lf 1482805)) (lf 65426780905495) (lf 1148555360443547838)) (node (node (lf 9346855575561) (lf 7453376395475658784780) (lf 9346855575561) (lf 9346855575561)) (lf 12685058221) (lf 1826911) (lf 3350935)) (node (node (lf 981886983818403986) (lf 111060741341206) (lf 981886983818403986) (lf 981886983818403986)) (lf 118211393151111) (lf 136905372803241) (lf 3391869)) (node (node (lf 128104984289447) (lf 9076689888258703278118) (lf 128104984289447) (lf 128104984289447)) (lf 130305886871749) (lf 2023543) (lf 1116988373153112110))) (node (node (node (lf 6198790635083801870468) (lf 91268592222216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7986405415) (lf 1777753) (lf 3178761)) (node (node (lf 151738242203676) (lf 9076842996352382992396) (lf 151738242203676) (lf 151738242203676)) (lf 17114325175) (lf 17114587295) (lf 3195211)) (node (node (lf 105014032031895) (lf 9002758790178584969242) (lf 105014032031895) (lf 105014032031895)) (lf 99135754527527676485877828) (lf 68727060930637) (lf 963849490866397200)) (node (node (lf 12550791341) (lf 108864805060676) (lf 12550791341) (lf 12550791341)) (lf 1695823) (lf 2039929) (lf 1080976068271767619))) (node (node (node (lf 42333143965709) (lf 137448081276936) (lf 42333143965709) (lf 42333143965709)) (lf 8120639513) (lf 9150562459341049888920) (lf 3211543)) (node (node (lf 7896026202252887867526) (lf 107761669537806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1614019) (lf 133056343867586) (lf 3490145)) (node (node (lf 125905692598437) (lf 127553684439066) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443769540) (lf 62129722695761) (lf 963856087936163868)) (node (node (lf 15906349229) (lf 137452107808836) (lf 15906349229) (lf 15906349229)) (lf 5436465225) (lf 69827377979451) (lf 1117024657037197379)))) (node (node (node (node (lf 13221568645) (lf 7822176177757792567324) (lf 13221568645) (lf 13221568645)) (node (lf 16174686383) (lf 127556905664586) (lf 16174686383) (lf 16174686383)) (lf 7852466261) (lf 139105067180221)) (node (node (lf 9961593105863934074890) (lf 7231871351402665394188) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 138001528610971) (lf 6241755165) (lf 3309863)) (node (node (lf 10404369013426366930954) (lf 134149948997646) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 8412670170696942895236) (lf 66528037642313) (lf 3277173)) (node (node (lf 1035927981531652230) (lf 7305793449980110340134) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 44535388921925) (lf 139104664576181) (lf 783720897659125804))) (node (node (node (lf 22541666230281) (lf 76974940848136) (lf 22541666230281) (lf 22541666230281)) (node (lf 958517) (lf 2048122) (lf 958517) (lf 958517)) (lf 12618104419557713690646) (lf 3187075)) (node (node (lf 114908697043081) (lf 111060070252556) (lf 114908697043081) (lf 114908697043081)) (lf 16980091053) (lf 8523604055) (lf 3195205)) (node (node (lf 6241361933) (lf 1228822) (lf 6241361933) (lf 6241361933)) (lf 8486430125394151096454) (lf 8855486620552901755048) (lf 3359103)) (node (node (lf 97318121808009) (lf 127554489745446) (lf 97318121808009) (lf 97318121808009)) (lf 130305886871693) (lf 1684415537855774774) (lf 1080962874132160564))) (node (node (node (lf 7379454317793767399558) (lf 111059801817096) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 135802102669479) (lf 5973385289) (lf 3522827)) (node (node (lf 47832447049751) (lf 137448349712396) (lf 47832447049751) (lf 47832447049751)) (lf 1441185969646010416) (lf 1827025) (lf 3391821)) (node (node (lf 122608365592719) (lf 108861986488346) (lf 122608365592719) (lf 122608365592719)) (lf 128106595147973) (lf 13429788193594314408012) (lf 1134986279256612880)) (node (node (lf 1523884) (lf 129755526299716) (lf 1523884) (lf 1523884)) (lf 114912858300615) (lf 136905775554777) (lf 1080977167783411779))) (node (node (node (lf 9887797121271134789642) (lf 7453124193896525578252) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 16711622839) (lf 67626072629275) (lf 3424537)) (node (node (lf 1677910025) (lf 9002893891570336563214) (lf 1677910025) (lf 1677910025)) (lf 11953868503918762827842) (lf 15638241445) (lf 3195235)) (node (node (lf 1026915284316102788) (lf 7453232293481722200100) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1663051) (lf 132506990739664) (lf 783713201077731358)) (node (node (lf 1433647) (lf 127556637229126) (lf 1433647) (lf 1433647)) (lf 5436448785) (lf 139105067032763) (lf 1144050653250650179)))) (node (node (node (node (lf 882795696314450053) (lf 8855392005370522796062) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879653521) (lf 137452510462026) (lf 11879653521) (lf 11879653521)) (lf 12544308438262711230532) (lf 1139548161054572732)) (node (node (lf 96217938927759) (lf 8560036924712169029644) (lf 96217938927759) (lf 96217938927759)) (lf 4094124077) (lf 16980353243) (lf 3162419)) (node (node (lf 120409073885339) (lf 90170020102166) (lf 120409073885339) (lf 120409073885339)) (lf 1468220762355195970) (lf 1621357445551554600) (lf 3277175)) (node (node (lf 57727112241189) (lf 8707745999584586399782) (lf 57727112241189) (lf 57727112241189)) (lf 59928551710733) (lf 136905641074869) (lf 1080958476085649452))) (node (node (node (lf 1188989886728896521) (lf 78074452492296) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 103366442524836) (lf 9076861061328427384936) (lf 103366442524836) (lf 103366442524836)) (lf 135804653068487) (lf 3252619)) (node (node (lf 936845489248256136) (lf 9002920912068589207564) (lf 936845489248256136) (lf 936845489248256136)) (lf 8523341879) (lf 14967070927) (lf 3342661)) (node (node (lf 120956816408716) (lf 9076843001849941131286) (lf 120956816408716) (lf 120956816408716)) (lf 44535120453701) (lf 8255283307) (lf 711647910458277904)) (node (node (lf 128104447385737) (lf 135251071254566) (lf 128104447385737) (lf 128104447385737)) (lf 121509793800333) (lf 135805995245751) (lf 900819985864613942))) (node (node (node (lf 5033271307) (lf 127552476479496) (lf 5033271307) (lf 5033271307)) (lf 135801968320663) (lf 16711885015) (lf 3293453)) (node (node (lf 87421443301523) (lf 6125012664882062114830) (lf 87421443301523) (lf 87421443301523)) (lf 1548473) (lf 122060556402896) (lf 3359063)) (node (node (lf 999903581552427150) (lf 9002920919765170602010) (lf 999903581552427150) (lf 999903581552427150)) (lf 128106595147913) (lf 132507057627309) (lf 918817891968114712)) (node (node (lf 11068532865974057410572) (lf 137452107808836) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 113813078204559) (lf 136905641238713) (lf 963886874261880899))) (node (node (node (lf 112711552868493) (lf 7231799293808627335180) (lf 112711552868493) (lf 112711552868493)) (lf 12416524441) (lf 122610245001371) (lf 3277083)) (node (node (lf 119309428007049) (lf 111060204470286) (lf 119309428007049) (lf 119309428007049)) (lf 117111747322053) (lf 16443547845) (lf 3342691)) (node (node (lf 1324087980348211239) (lf 107763145932836) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 58829174300683) (lf 1085497268139327664) (lf 1080950779504255006)) (node (node (lf 97318524477583) (lf 135253218738246) (lf 97318524477583) (lf 97318524477583)) (lf 14027448525) (lf 1144052860663513274) (lf 6420223621556246741008))))))
set_option maxRecDepth 524288 in
private def p22934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cfe117822a967b0d1418f47138e260cda59dc1a302c92ce61248196966f0adc3114b3584662a9a599c33d079e0cda572c5830c2a180a32dc0af14ce196c03a4ae1846a2a9e114873b94f205a2398c6b90de6156a395c2ef00211ca6177858315c11936326873a8e4b181c2b685568e3b140c18c47178a06007418c471587360bf2389c3cf07091c3e00e817a8dbf160c36f470986b2009c0284701873e0e12372c39b05f11ace00b8ae48d63005c35846af84f22a9a17ec2e905f90bde17482f685f70ba417d42f985d20be218fc2eb063d0e161768384870f0bb41c3438385da0e0a1c0c2ed07010e26176838880cf1acc03340038d5e000a353c6af0d4d19ce35786728cdb1abc33646618d5e198232ac6af0ca919ae372866a8cbf1b9432f46538dca194a36dc7130db51b6638986d88d3b1c4c34e469b8e261a6a370c7250dc11b5e39886d68dfb1c3c38b467f8e1e19fa334c70f0cd11bce38e87088cb71c7432d46518e561942376c7290e291bae394870089c71bf427144d18de61342374c6ed09a1195e37584d08c931ba426840678cae019a001c64900052a1e1778a8686430bac190420f87f2083a575c01b15d50c5e00e831695f70bbc57d4af985de2be2559c2ef15651cde2318736953b006454e4aad85de2ab218ac2ef06290e3e179838e86270bbc189431985de0c62188c2ef06210ce61788338866b0bc419a433785e20cda1c6c2f307190e4617983908e230bbc3884abb89422aea598c14d014d2cbe016833a965b02c40444b2b94a21a1a594c28503b6075a593c203005602aa592c1f103ad011e0e6804701492c8e1018a62810302040084b21840600ac0cb4b1f85e613ba58ec29903b1295652886a0863b295418e4b1b885e0c8202cc06100b12c662e885b48e3f1c3c38f4b17802e2a3a361c72b0d862c56175831c80f301e40fa4ac982d21a162718ac90d092c4e00e8176961f00a45874b1183ee18ea587c0c3029a03ca586c0c3029a04c252bc2eb14ad2a66349818294c700a40a680aa8dff1bfc27146f9802a0042332c021153118f627684e500360c522b8c6f914c501660a38099000618f4332405780b2001402b420f841e146c2b84b0b843602f2584c4c10c652c1e2638444960b104411180be85730ae43104b03880e2c0624e84de95ff103c05e45a18b42129430f4afd854a184239ac5850e691c4600b84f50e212bee27d831495f313ec18c4af789a6135c1e44af588ba1314579c40109bd2b7e17182db15bd2bc601480a495df00a45684aed84060762393c3570e4d2bae1d8808695d3004c0084ae78b0213cc39ac50709dd1bc6178801706b20c52341c7350de21a0a1bac50906e92b961ac805495c716042774ae189fe13ba56fc51104110e4e17883df07252b7627c85648d630d6402943178a060c5a16bc2d701f21ac433bc7250ced1c9e27a85328cf71c9c378867a95b700ac0084ad981c2041a56bc5010b49293628081788e230da418a46f58d6a0bf2365c6f509c514f62718a4d070914ee29e84e50a7516b638986ca8b4f16b427385a68087010c00846c98d921c943884ad5802a2962569c1bf02ed2b460618010959f2994360472f8e621cba566c68d0d7b1b9435e47238d021c8a565c2f90d6b138c35a8ac98e521bd2563c4fd0ac92b16176806307092b0e0a6812a958300fc348864f8e52193a55fc03106752af611c8168956f132c26f433b85e20cea39bc407156d1b9e08d80108dbb1b74268462789a2189c39b86e695770ac408e8140956b128455a4ab98b0613ba55bc2ff06e12ad625f84de87cf0bbc20084bf15660f9c26f838b08c60c62559c49b093a0c621f3c40107ce137a39cc1c3039a142c0cb46ef85de0c5a1f3c35507cd172e17883270021171e2e384eb0b951b7637487310db9193632686ef09a11cde39c873695630e2c242466f8e5619ba557c4690bcd19f638e867c955b13d418b4aab8b0a13ba554c4f109dd2a9e157821905c92a96254862295470c042774aa185e60e4a354c7390d510cce17883328d031cc43404a9f85de0d5c1994a9d83d2021236fc50109dd10c626884310dce1ce436f47078e521c1a54dc69303011bde37b84e28ce31c3c33846c58dca1b1234cca770d21192e32586988cc71cac331463b8c760612540c24f150229ea351c6c50dca1a5a321c6a30c86190632080029533005c00846d18e3a1b4254bc2fd0c6f1ad431b86358c6a000a54ac6b50e521a7a347c64b0d1d2a4e179801b07620c62548c05d14b529760018a5d02d1199e3948666822f017409a8116951f008c0084a8d86ae14ca349c4e30d261cac37b4a8b875e158a544c24f14df138c537822c950f006c008463b8d2618ec350822c950b04d40674a83844e2a060c28a7f94961a8253ec2290d4218ec349818294f7093c11646fb8df6138a53cc69f14ef1ca43424a75846a08aa32cc7290cb1293652686d094e708dc538c4e3045629be37d8a6d8e1e1a8a31ec71d0c7929ae058802101511b4e37286d294d300b4008463f870e1b4431f8a678c7a000a532c7290d69298e17684e294c30614529ca530d25191e27186fd0c8b191c322800294bf000c52ec6850e5218d252dc13500ed2966010801094af0c8452ac6c314a718ec31cc6390005294639586c2949f1be42714a4d8e3a1be2525c72b0d25) (q (ReplayFast.packedGroup 6 0xc5c22d84de8e3b0074281871d07222f6c23184bf09362bca677c38f15420cdc19d8c97897a325a676c40b018133ae1ce82f899d307ac27e856a99cf13245ea4ce59896082266bc01903d2305c6638cd702f5338e15382e497d32fa43074ce1800a337e0eb81d502ee33660bd8ccf054e336266bc2a719ad337614c812e99b7075c0ea8cd9858a335e10982e499ab12ac0a14cd38cda033a668c4a70285333e0bd827902ed333600a81bb02ed332e00a81bb02f133261a682f8998f07a400c8c1704f205ea63ac03318e93316206857c998300540d48cc09987128c26f4cc182ee0abc0bc4cbf888603ba65ec1ab0a1605dc0028194997700cc19d4cb983ce075a65bc2ad03ad32d615381d68d371a6c3564cb3982206a4658c4e503290f2e1ff83e8878f0f2c26d83c696af00545ab4caf953a00640468173081606a405f46558caa1afa656c34505f114a61408529039932ae2658632995309fc0744ca7804a06c40c74bd78a222f5a652c0f700812f4e2358bd29947142c5ba4ca183b20aa40ea4c9f83f608740ea4c9d899618c264dc28d0252326615a81d698d731ac06d4c95992a12b40964c9788ba2c0a64ac2990c0218140eb812d0b060adc3118b250285324e0f78c91851e075a045c1f1164a022c647c2ab023e0502646c3ad06aa137a644c51100663222645c1d5058609cc6414c89832609cc0ec82c3190b32140ec4c8783da075a642c1d51907086415482e49903063c63fc2c303b131f60f081d498f700ac10180a498a314346284b7f833a06045bf869098f315942b382b30952187a63bc403042e15f263ac511066d31ce272856b18e31594637c4090af931b6206857698d719cc3634ad180462b42634c4c509bd319e16384c3024a056a1c4c54308ee0e2203cc21b00f11b3e12686ce965b02c40098b2d010e319615a814098c70304630c21503a909a62de826898bf117c2f345c1898e0b3c2e0862e98bb07640ea82a9043607d262dc3af071d316615b85610c41315e23682830211315611180c098a7117423580ee98a300c4221833a989f11b42f44c4d89ee05d2078c3650a7103b6076800b01e12e0e1e08b829897075416281d698930234043821b017d09160d982570329090e12282df0485311e009802901f630ca622c57d0aee085c621c1e503a9310613982e4987f0e5461ec3cf071d05fe0cc817e98770a140ec4c3980b6191261bc2fb159b2b340b34c3585d2191a338c67101b130ce058805098630a640eb4c2f83420602616c24d0451025e3318096965b004c596458b8b161a140b34c2b80660652614c6fb184f29b41144c258d7a0bea611c51b02c930860fb81d4983f29dc0b44c1d804a004260dc3b1071d14ae027852b00a11b0e1e986c3158930660198338982f07a400c8176982b009400a81a900a9304600a8c108e0f1c1c2ad46b1804e1ac2609c19f030130460d48176981f08e40b34c0d833e0594605c699030118fe176863e981313e42774c0785322c925d9c199176530160138ae88257050c0954c038d1a1af4600c41d05f52ffe17c8bfd959a05a25fdc68f02d12fe6030864497ef009c19c4bf58d1a2fce35e8bc097e307c40ea4bef81c6056a5f6c4fd09dd2fae013801097d31cbc3244b4180b62d0232dc05b0cb51b3e52981828d871b0c3674be783522f8a5f2c3b7071d2f8e012819297c32b3c58a4b7d962a2df43604acb86862b2a5efc2770bcd2f760ec838f01462f525edc01d06292f6610b857a97af00cc0cb4bd585a205725e9c04d04fe04225e8c46308b60cca5e7c4ff08420d5400d86ee979b02ac0538bcb842a030259cc1f716712f261248194973b13dc0df835f173a05dc19b821d16ed2f1e1278182978b0b841718240978709441164bc1883a0bf25dfc15b01552ef6157821105c92e561768b949777093c0bf4bb9849e08a22c7c5d10b1d2ede2338104976b08742bd4bb3845e05e25bdc24f030606645bd471f8e3e1a525bdcb7b02f12eb62858bac976303a42308444975f100c19b4bad8356064a5d5c34d0dc91b463688386975309e40e54ba7844602a25d2c1bd174708ec5264ba188162c2a5cfc41d0e292d6e11b8b5a973b13dc0df835f0a6d2e6e19e842d06712e66272833696cf142419b436986d22d9a5cbc6bd05f92e5653386370da21c4a5c9ca9504552e4652f8164971f18142fe82ad0c451796009805484d309dc2f2426784d20b6c1334b8d86860be25c5c1f703092e260d08182970f13d41ab83148e270cf43894b85850217925c1c01b06291c1e38386ca970313fc18a4b7f94ee2da2059c0b301092df653282f88c6f18dc17c4b7b845e08a22b8c3850da215c25bcc4090af52dde201857a96eb160c27984ee96e7005c0294b7180662d925b7c01706b21bba5b6c353066d2dae2848357066d2da60ce816496cf005c5564b658a122d9236dc6db0dd12d961ab833896c7104c18c453d85da0e6c29e4b618a6e14cc1408b5f88be17925aec2ef09ea13ba326c23504511896326862496b709441144b59849206640ca4b57835205ca5aac5d10b212d4e07b80db0ce219025a8c6450d4a08a214bc27304c90a461488296969f08ec0d38a4c969b08dc1144b4b8a061c3a5a4c40b017d0a5e14b82e4968f16445a2c6ed0d3d0efe1df8318968708bc0b94b41815e01d252bc3d314ad) (ReplayFast.packedGroup 6 0x1943234e3f8dfe1a3c0ce8b691c5e2a6a71ec08b072138ee23c83909c731a340b34e37876e2f946eb84bf07d6136c202808a9c6b126c251839087030e6c1c0471f833e1c7a58cc06500051c7e12981830e3e2c62719c41d12152f865f082fa9c4b1a9435e8e250c892b3e17d8acf063d2a3e2748013151d38c60ce8b69030238be0ed8c209c5b009c1af8338985b08d46164e2b888610ae0188338885310ac26c84289c530a643024e278d32059a712c37d05f9388e11a8e1f9c46387c17e86bf0d761a3c37e854b02d1387e2a6854902d2387c2c94e2385d21bec37f8d830dfa1a3c2c9855502d1388670486fe9c3f1bf43454e1d8a82386e1cd86f49c331bfc1268e178c9638565378e1398760612708c90f0a7e241a707ca7714da3642648c1ed192138361da84de9c17325c5504caf83d232ba31bc2e90c6d295e0318a56973b14245ce453d8a8214f26fec4a31bf92bfe0d48afe9a77140c69d4cf185de33c266bc2c519ad2bce1778af2991b0d4c6464aeb87fe2baa704c2eb000536061d78d8095a3004c5684c8184023202631cdb118c532266448bd681e313d40784c7d83f631f26fbc013186537b61758b1a9bab13ec6fb45d388b2174a6dac5071ba914d628385348c1f126430741c9805636d20e3c1c905c6071a6c5c1eb1b1509162838244871301941c446b3804e1aca57ec49915f9379e0178dec9b6713f46f34d4d856a36ca65dc5111975112e265844a889b14242264d4389fa353262cc2d51a8530662888c18989f0a0c627426988be09a262ac41118a92e0e27d8b8297b712a462c44ad8a062f6a15cc4ad0571381e1a682fa9c0b06540cb81a7034a3442701c01100a2030c700c27f020937fe20280bc9bfb109426e83cc9bf70adc25286209bf30bc428884ee9bef0ebc3784df58a0208f40ba4df3854e091a6f8c23302cd2bae26d84dd08020c5418984ff084d122e1d88aeb023a0e42244c48b09a612226f7c42f063d37b6287825f032d37ae24f861e9bd308842928d9c9bcf00640f981769bcb0b8c170823e9bc713941d383151bc310041c745d384de174a6efc5070b0a2aa20e9c1eb03a5377654286670c69376e37685929bb3143c2774cab8c0618042c28caa9baf0edc1c84dd589e61754299453589e6175429a47078a7e1c1a6e9c5410c8d374631186029b9f16ec3194dcd8b0618126e5c6570dc210d22cec59d0bd137261d8801b18360e4469e8dc787ce0c526e2cd3f09bd370e10881f49b8312745724c65894231926dfc2e913a936f62768a589b7712f42234db98cfa04526dbc467021136d610181928bcb02f42f280be9b67020c66a4db1843603026d7c061000536b6210842309bd36ae1d783909b530ce4200833a8a97152c2c94da7855e08fa604c581181136961c883ff1541368e2c186130c05368600b83129b3f12741e44d9d880615f26cdc0cf022208aa5fbc35917ed2b0e0038ac29b3308140fe82e4877f006c1df4d97800e046c0464d9587620e321bac4d509ae0cec1ba83349b2708cc6c8c1691b1f2ca41154d8d850a075a6c5c4fd19c136261aa86ee9b0f0be41bc8b14862f0bbc18b4d85802629626c1c2e90de9360662d84bf072135fe2838b5c9afb160c30986030bfe0b4c5844d7b85b20a5467d8cf69af314241ab84f50a6d35de0d585369aeb07740b2480d82d21a640c24801900200e44064d73830a08b461dc1f7187535c6142822a9adf08dc6b24d6d8d462c526b5c02d07be029a6b4c609083a08e42c94d678466359639d822a9ac708cc1154d618baa1692383c6090e0d183e152860e9abf13cc6aec5d50a71356e61286a48c87190c11640c7818e089a6acc3b70ad217dc1c84d57804a06c402b8d5584ea065267fc40519fd354e0d880ff00ad354613c82710329353e17486449a9b00640f9817a9a97053458680c31a9304a46a3c4a1028511361af8027066d112e17882f308060f921ccc44d09aa112a1cbc3970732195a6a2c2730426061c0e54d43899e057a6a0c02301e518f61d8863c9a7f118c22d83388b430acc2d04d3d87be0e3a69dc2f106462bcc5ed84a3062d2ebe6628baf0af934e610b8c77198a31d269bc50b0a6d34d62878aaa9a67117c2f14d318c9e00fa697c02f04b6065a696c66d0d7d34ae20780be9a531014693c4bf07d5349625681409a47100c2bb4d2180320edc0f980889a3f06a400a802509ee142c5d68179182234760ca82cb04e22ef2658c50302f12bfe012801515fe09ec13a8cb102f1346e0f481d695ff013c57f8c149a330b54267815c9967127c3104b57804a2d5c1388cb296fb0d145be4d17834e09ec13a817302ea00146584d158c4216aa0c8c1e1032132f60fd81cf1979344e0eb81d903ce0784688c20105c906460f3850b035613dc0e78bad03220014161817904e20b9265ec1ab09ee07540eb8cbd189a08041388ce29a0707a46814d0f880631dc0ea81e103d615fa686c1eb09fa159a685c50909ee00540df802702ee07ac5ce4d0989ee1cd2683ccfb0c6134162808ae29a0707540eb8c4b19ad34062838c4499e712a46794cff842a028405e4cfd89a60f3267dc2d30592076263fc2cb18fd33e61698caa99ef180430285830c4533d600e850319bd33ce62c8cb70c4118be26582cf0c5d1c7638e838e99e312f426f845d08b60c5a579caf5098a))) (q (ReplayFast.packedGroup 6 0x227276dc08d1c8a3b6c27988c69bbb139c6188299163a12046e182b70c05326602e82391bb904f609e82ab193137fe10f8dfe954b140427e84e7090230c414c839103ce2a92779c24d1de31a5c3528d729ddb08742bf4edb811a233253cca790455236e73688da9da70e845c64e9980ba1912612cc251dd52e5e10c81f494ff30b453f8b3881bf093429f8eec811b023460d83b1072212fc27f850309ea037c047831b1da60faa06fcb9701bd3566352822a995f10746ad4bc186861b1435e8eda96af093477644a18a7e29ca05bc4f1076e2f946eb81f1164a2fc46cb84bf18ee12846ac8486811b276405b81e9000e3bc42508d1b1cc202341ca8e9914660a145e086bf0d4e08dc1154a9d953a08540f4800704122d246578b571cea0902778c0b703d2346c0ea8c4b024e0a3408d8aa11b4a2a740508215017e08245ab82e4816f02dc4c64d5b846e356a776c2eb1c2f385c37f45498a92164a05bc0b71d323bb2692c0071a493bb60b08a331dda037c1ca8bc11ddf1af47754eed9466259c7678eea9a4b13c41db8be503e22c945f88c771a493bae11a8d909c3f107470f40b79d32058405b808f1dd6037a05bc31b016e3bae1ca8ee994e21afc17e841d1465155e11a85569cd7030c175823314e239ac37f824d0a7e24f2737c2351cdd3b962408aa09d33140474c898c9c4f067c06189250466389c59c4e999dca2764722ca711db902de1c8838f1c8a3a6423f80b707d53b9e27384e50bae170a772c4f314453b8e03086469dc3181c7394edf868618da751c34300c23a8c31b86c7187b0e5461e8b149b231a343528d909dbb0d0c36386bf1db72c5461f8b8c9db3093476bc2331cd53b565388b350d7e09345c689b69da7001c57544a1800e0ed41c884a101193b460cf81670d0e1a2c5258a6d182630ec1154ecf85d62fe2766c6451d91278e0cf816693c327844f384f113c5278627984f913c13b2e29f89ee9d93067c346869702ca38bc6094ec7830a07dc58e4ec584661394761c00b1c8d3b06352868d1b253afe00386ff15362d0e3538199168608aa59cc19f16713af60cb827303253a8e1758dae9d1f06645e34b39849a060a331c257032d026600586630cde026206ec0d10189026604c8b3901b939b62728c8b84062c840e48c8b15d91b0634786a71b210ad61018de681bf242406f84ff13b213cc4c68ea3071e0f3c0038863068a2c54360864f14ee288c0d18e8e81bf242406f82b510c626347498a33071e0f3c11a8e6d14453a4e27a89d8856b0e3c1e7898d10c60d1458a8be10d82193c53b8e93071e002c27282b5015a028401f819903263aee20e89c89d73080c0ea4ea381620ad2749c007033a2da4749803e9847138c52786cb0d7a1bcc53b8c2305f13a3e01f8e93167539c673885589cdb068c1a38e6c9c8b001c1c8838f056a101405f8c4905c204747474a718d1e39122abc6fb1c1e1b2a295c6fb0d9629dc5368d9288d70a2429f8a70856b001c74c8089010e0ad4235448b8de6155a06fc00b000e037c06189090162122c74c8395172e14ac07a812315420f841d5836d00a606640da898d14663a8c607899b124a1a2c5368c2c9d6f08cc6144eb5846e0332091c00b0716048c0534e99800e0e4408e808681bf2424062800b01623a645cb852b01be03ec05383e1075514ae00580070a553a66058800707223a645964eb395d60e44758c47d07d53abe0d18e398c8a38e2748cb3b1d220be2756c34518013aae23081029d4f02c400580071d4d3aa61a28b149d4f37dc700ce0100a53a9626984db07c93a8e11c841d019a3a8669682fc9d3f0d1442f4e9d89fe276274dc9df09ea28a274cc4a1010d3a5e29f8a2a954b2a943014e958a7e281232ac1a3008303dc1a68e070caa0102368c00b0da1308e61185589d27076c0568088972f0ec41db850494d70e545cb47238e46174a368c0b114d60b4605382d102b51ae636886b89d23154c28f446b8282020c2354e8f828201f4235c4a107210416080810508d6014a746c45b08493a2e26984d9088d3a26042808909560502728c1e303ad0f0e1e184de97c700cc22681b517c606541348e509d0f0eac26f83d7071d3a162748c049d07150435a4e8187362e5273fcaa1071e12f424e84869ccb0f741d54b49810a2d2404642b185620abc73282e105620abc05f80849cfb1bb43654e7b8ca61a3273cc38f097e121a6f9c2711be539de26d83ea9ceb0abc65a4e7382d2156c738c6f30d1139be1268e6a9cdb059c595cb2b162939ae1148aa70d42076c5258b8b03a92ff65fe82fc95772aec0464d8780ca0ba458c86470d8e1afc6c34e698d8e1afc6c386fe9c8315047204e678402065a732c08d08160212706c2c305c90eae1d58e0c9cc70b0c1628bd69cc30aac0a04e5f8bee397a692c569011a0ab46924e5f855a187a634caa11b4a31a26adcd5b045532a601782551952065272ec2e504ae396272dc025032939660d881949caf1afc17d4e5385a2057a728c3231ca2394a72ac215017d394e1918b770a75392672481d6984f059c613868a9ca3085c29d413382660232727cd5b14e9393611a8bc89c9729dc53286ed02ce0bec28e8590968b2d142c94e49850a29d2723c68d0d4a2f260b38199179208a2722c6a71b25390e716835f089a06d41eb8be3032a2f64134853a9c83) (q (ReplayFast.packedGroup 6 0x267c27c89a28d533c140b882eb1d8a39b4322806311dd19d64f084ff09ea13ec51e42278d1a1a940b38b59044d155e33a8f050a820bac2ab4681846a1b0233dc5410a5519de17586768ceb3c0433a467787a6016233ac08d0ba613fc50d45d382e202344e943898ba613f41c445d3931613c44c4454792c6030c4994397941613e450743418ba619ec07c417182e2151c1a083971df20d0c175841d046e0bec35f86bb0d7a19b435386fd09c6033c114822b0b26150c1528afd05761cb43548d87051515361758ecc87a33a7441689b8872f0d041a1854705d629c47344341872e13f4278834113110e5e0b8834113160e2627b8a208683151c0b8854d083a08cc7758a710cd61af43698719019e033475682fb05fa164c2c88499054a0d041ce826f0d6e03e433a86770e5e1a041cb8afd02720f441c446b78d8a0bac322806506f604e458d87228a8f023435b84fd130a1adc27c882b0686151c447c41d18491ade0b886b6905b3b3c762482b82e2023435b84f114111ade0468a0a8a9b153427c84f11449153677d8a20878f28242788a0a82e305c41e380650d6d152e1758aca878f152c27b83c702e2023420e82370a9a1c1445c834305f61afc33686a7019e08ac0878e088e0b0e84361cea1150915361e38237083a152c1758d1b050a29cc11586a50a931a7c35e86ed0a920bf22a5c3c7011a3c444c243c7878e14042a3c08d1435147e32f868c878f02346b983c689432d646f843c7878e02344c38343011a0bac272800b14e21afc38286ff171a15342a38b350a3e09240cc819f032a26ca1e3c08d141105c617588db09ee14040b883c7094215041cd854b17e6138a2a5c9711c36223a250c1711e150f1e46d817105d60f1c2a08dd311b605c41e3839b0a8213dc28082eb12e20d0c0f48d1b0d86075414288e903ee39b475f894e878f13dc280808d12be256c68d8343050a32ba0b8c8db05d612840b885411ba605c41cd81611c3905c617a8545011a0f1c280842909ee0bac5078a09116e0d0c1d0841d046e0be441686bb0d7a05c437e84e30a9620aa250c8db05d63a8c25085411ba5128604682eb03d2346c61882850942284a6b8cd711a353a8e46d850102c202341758a0f0a820e6c751834303d2346c36181d5050a3b6c0fb8ebe9c3b39ac7518e1b80be3b7a6e9c41d1c35236e6e9808d05d6236c20e8e1d1309236e6e9808d05d63c5446d89849e2b374c7514f0b811a25726e9cf0b1ba63c4611a8e1e9e172f04782c08d141920360ed81f71019374e0468dd31e031504175852a9ba728246b9c4f3141d2f0617588db8a820e6c56546b785d6374a168c2d1015102360468f0101bf140c4ec408d9e0a3c2c02e805b01be236c27e82eb1782138c3528697011a3a746b9824d1875023627e834305ea0234769853f0d6e294458a83cf15420e3c24e83cd0816259c5528123121d236e7828f0b01be2f04352869700b6017446d8f13128a35cc061824d123d037e7828f0b00b6017478084fd09ee28844b1890501862a9473689331452037c4db4f0b9e223c2a789c9791cda23aa788c2eb00063b72785cf051e163c4c27e84f71e222882789cf0b11b62624278898b1e230e841758f0f883a2a5a786c06111153c2e7808f038a0228ca780c8db13193be677c898f09fa28b277cc50109f2262a77bcef7131e140c4ed4ef78a0213fc4be4ea39d46263c27b8a249d47140427989889d27251428089689cd7231c28088929c4f10747254ddd818625226c8c939018625a261dc935018625925fdcbfb09f213ec4ed4bfb93ae13fc51648db97f630ec1758eeb1d32236c48ec0c312cd236e61d8bfb1dd60bac322805b1d2608d43608edd1c4e13ec6c88161011a247449a88db1bba39ac4914bfb98763bdc749823318763a8c061896909fe13e44a889651dba07745fd4ea39d2608cc6c8893909fe24943608edc9d273a8c11a8c3b05d63bac3608e990d7a19ac61d82eb0c8a02341758ed51d253a8e61d8d911d46030c77c8ef780ba3ba611982eb1ded3a8e49c84f3126530ee7748ea31b2202344408eeb0186222c76788791cda22740cf8df118271a1c3458a4b14da304c61d8a749dd33a8c11a808d11823c0c2788e1f11853a8e0468d911dd23c0444080c31d46222a784cbc11d913a764dc8e6d120d3a6e266815a9c8b191477546919672067c3488a771be136467228e9d1d3629fc782823501a2058404682eb1b221b0432286ff00ba016c71384fb018a37747088e6d1e0f3a5c4e04f05811a231274dce9d046a391404682eb1e063bac322805d0d823a4e37f8e9312c613d44a84e9382c23a4c27a84fb1442377429f8e9a9d273a4c4ea4f03918213d44524e2792a223bc7138e6d13353a767228e9d14653c0646384ff11493bf677e89db1dff13d45124efd89e613fc4ea4efb89e628b277cc96309e625a2774c8c709e6230276ac2391dd1391676a8e451dd608d4175866b0d7a1914774c41d00db033c03682fc9dab391476a8bc11dd53b56722808d1daa39140468eeb11163b3c04688791cda39bc44e4ed5846a058446086c109e21c644618ddd1ad2232a722ce451da93b6e4858e6d13793b5676d8ed5144a13c476d8a2d07423ba277bc6451b213b5627c84f305d6288411983a103ba3b5452e8e6d1deb016c4824ea397823a8c76488791cda) (ReplayFast.packedGroup 6 0x1af4067813305f9044611b841d00ca15041cd811b0e2a1ae435f811119a503e607c826f801602640328e40821b095472c40f99486265204cc10d04de042c272800b05ea2e4c2c4841d046e02641c481610d023bac44782430d7e1c64335833d05fa164454280cd019e0ce433a80c507ea125c1d2845915c2039436b881d0296192204cc10d01f208dc20e810b09ce139400782e906962fb4692809900c218d43338a8511250d2e0868237083a2b2c174890700c236bc35f87190dfe18d47038b550cce3a5c54285d284df0f1c1cb80f9130a13f450540f9846e10740478a711dd6223c35f87190cd60d241a5834d05fa164454280cd019e125c13780f9074a1b6433c4aa585d20e840ee8c22903f097c2218e2b032a2f4c076410d954a28345c982f5159614042148909046e107427b810b05d201846d786450c822a5c38c86a50cd20e542c9822b019e0e441c7854f050a043425f8d0f17ba207a5c9cf03154b28345658aa500c22422552c2e90c8a3b044c64807849a2d422a4c2a7048102460f489871a35023e047898d0122093404782e90a92201c77c841d169a389470c48078a92024417485411c31152627e80d1018a0244174854914162a9470c86439d2e28c22a4c501012209341748643141e107411b8b4d016e1524778464381a2031404882e9154a386429f8a368abb0934321450589ca271c282411b883a08dc5c98714816f08dc6144099930a2b2c4754091811e0264048806300be26ec7898e4b05d213f47368e9d10f2150468d828514e5024604c8e1d011e02444bc89b10a022b2c476805b00c2227408d89488123026470e808f01a239b42ae890900b602442c480c51cda046c462409180b6162473682f509ca002c4c28243016e33bc644803507ba0f5c10081fb017e10a420e823702be201c048881c8abb39b4725805b00c239ac749898d0a02046a069c39d118502de272800b130a224c42580b70ab902664dd8e431c3a3854174863514ca199c32286a50c721394005841d05f60cf419c8337085a0f3c04c82370452034c0664e4b9e26140476d4e43811e3c0c4c643c3833e23021dec3bd078539062728a9c986708e420e86c295c32b2c4844959937a13e44dc46c3873a1b0a2aece430a09023e047823515c21572417c41d15091576174808f0aba39744ac455d811e08d4570855d011e39044178959811e3bac33586810d7e08d4174800b000e223c20e833d019a03d407b8e451daa2424736884d18662272417c2e91c8a018c02d86810d7e20bc4ac8a0b116e107459281f105fa0e546cb482f85d2391402d8eeb0cd608d42c481611c96090c4174e4b8b12139400584f11372390c20e8e6910c120be17a858908521a0438c823502c2141405b88c1113a3224447841d1a72164428b882e8abb023c72086810e3208d42c4816105ea02344fc84f1048610a44fb888f083a392c2c8869f0a2e08ac41782850aba075a734c0f7019939961748e449cbb01847224e419e22023a570c24d15c2076c0eb81d5050a07dc5414e2f8a8226ca714c0651d01374e73a8d51047d04ce1ca8132953b0e6c2a08b948e4728ac27c8a3281bb1184753408f811e093411982290d42292c59c80dd14451c4e35e86d30d6f1c4c17c467b8902375a2e9c4e50016282c5178a3111862a74430408f811e174c17489bd09f219ec4dc45d3811e174c35b84f91db51ade04785d31d3a08cc17487228ba70ba40318d86811f26ec04780dd89e628ca047c0dd1ba63854047805b1c3a174c27c8a0f016e231a2e9c16105ea141411982e901a2283451588c50db632241ee820102be174c51a82510d6e2cd429f81db186228da70ec08d13f5386e565890a9c2b39b44844e0384922cd26e9c2e91b0f19147624d739c06014a35cc6b905f9290e2808a42984b12041c84b1b83f62c6a5f9ce2f02c92b961478ae497c733e42408e289723017445e4b5980ba21da5abc1db03ee303258dc2011cb92c4634b818295fb016c3234acb89ca002c4a74a9d92be28f64b8847d08f23a1a4f0cc590259271e5f18e2c933f0ba454b498783aa0a145884971954239941c8495f88720d7419c411b83d2346c62581d502362a724adc249045e30a24a7c3df19dd174e1ee83d70ba51b6e55088db071d0f5636d83d491d3093470a472f89ca002c39748db871631d464b8cba905b0d6c415c43906711cbe71a8dc48ceb13940058e351a7e1092318cd3d07be31d47058cba8ba7174c240847b0c62137c21c8ee68ba70f741c883ab08723b9c64e8c310532155e6a6812c82e313dc511416f833e2e42046c16f0a06023427e817113c9153612686451de10f464a280c3123d0236046850302df0f444c6408d82e205bc3968951011a0bac72089d082df15340b882eb0aae174c2a08b570a821394005823714e630a4142824903ae05bc0ca89a08aaf05c41e88ef68a9b0f440b8897c87a319d42ab808d0e5e13d427d8c3b14160f442a68a208e5f05c433a8557011a0bac396895117f627440328e448e5b030c49247238a821ade27284a180161bfc614868f09411aa62a08a0c8a9b01942a646759e0a0bac0b885570d5213fc27d86b70cea3bac322806309ea3a7453f8a208ceb19d434889c68d6f1aa427d8f050aae0bac0be8ec50c8a018c74e46a982e2155c35486b71cde266a35bc6750d22)))) (q (q (ReplayFast.packedGroup 6 0x10745718a2c932726142a18992948f019403088fe900b002c286895f19de0f741eb88049487127c2b14a3b892e26e250fca190a86291a402cc89100a0b7c58d4945855a0a6a4a1c50d0016204419b833b15420e3c21f8b0287a3250c28689371c560cf404c83d1011e003c27785850b0225141448a1f046608ac352869f0d7a29dc17d8df1083a067c0ce8a2506be219250fc9bd083a393a4a2c33d138228ec119841d186e067c0ce8a2906be21a24a1c50d126e38ac19e809901860f4406e800f187625141198c0912d2107461b819f033a151c1af884687a3143406e808f001e250c715833d09de16142c083d1143e0a24521808f195e24bc4c74a43995e28b250fc08f132624bc51843d1811e0f444978c3a928703740478935123e24be003891d83d6337a408c3d707ba1b9c26f480589be32241d981fb04020e44172849f03de15aa04cc50d0016030c04c46e7876611ec1c8464f9286150c497458788ca10921cbce7102c904162a0839681bb037411981050a22143428489bb146a288c127819f184d11ae1278a34872f1afc36a864e820b041406e8233011e0ba41cb8b1f08d628dc2c18e1f14650e5e1cb8105820a14242c380dd0be603e22c3c511020b247406e8161001e002c0038233129e161c36086bf143e03e406889bf018a099c59a822903b6077434f81d703aa29dc09386e705260a346f88391041206641ca82e3042a0be411f8105100a021419e881100ae00dc41b4a1f923a161c0478b1f001e2aac2c08a4301ba26ec50f8a330e321a9c6164a4381ba08cc70f8d908b0f24740478b1f01ba290c2c380f88bcb0a642408c951955161e06880c5001605846e9894f046615140078007146a3224677825103f608041eb8b350452076c0ee869f03ae30c44628a77024e1b9c6cb828d0b0e37c44b88b49010a33cc17281991a7e0d742f282830b4d290e06e823311d21c6448e808f163e003c5558581143f28cc6b48a36937f093412889be923b247450642b1856208fa48ec2e90a82247437f499584660724590895b8332092461349459bba248a48eca7101b917ce4dd8691144516de2f985b691d70d6c2ee853291d31a9c347800b1791223e1178aa6903f08bc7704041808234b47034041811e001c020472389b6135c20384870719010607b804117660332354c5810d511b4e02e806110f51aa62ea85a88cf30f7c7058d3c87eb14fc50f43c783d205ea06ec0dd078e142451143c781ba023c0058007078e0fd2324c0e703290fd651186a913190f1e33c83f5131a03e432483c687eb19e407c872301ba023c40f853f0a82284c50486d31a06283c1fa88b6903f002c7148a0c8e4726142a08722903b093c5c543c7811e002c1e347238cf2002c1e88e29130919e606e898d14461c8c06e898d0cf2288c2a2808f0016001c174894f173a218c4848d03049a23141d0805b0c6e2e6c5a946798cf2288c391c08f0016001c354c1ab137519e6354808f0cf11bb62d48dfb0b491b7e1728d990daf0a4c0e846d3801e2dd235bccc117ce06a4608819502f2084416586939aa20b9233cc00705d2125a327c39b00ca1ada0d5cbad035605e468e81768ba735445de44978d261b4a1e3cb1f129e174a0bfc5fd059218ca06ec545011e0bd4174849701ba05fc29f898d146e259c1e38b1d0532120468189bb04022a846d28391195614f625483cc878f28dc4b380f90902340c55088c507be3bcc61c890882ff05fc24b898d05d21b2c327808f078e06640d48863069a329407c43c78a22002c00383c682ff0ba437f864b092e14f4286867913760ba437f864b011e05fa29ec0dd092e2634047800b05d2253c29e88ed1a062bf444e453d85d21bfc325853c81bb1aa424b80dd0a220ba436f86d713751b7e37f864b0cf30f44474897881bb125c06e867905d21b2c532808f0016001c1e381a9141a2eac43146b9840632220bfc00702fe1ae4061896a8daf0ba437f864b011e001c07c86d3849a30a45d981828cf30ba437f864b011e003c00384ef0cf21b4c061894902fe25aa369c9bb05d21bfc325808f0d73001c474817f127519e617486ff0c961b2c53285810a7a26c45cf89bc8a7b0ba447480f881bb125c00582e9130a25141cd80c30d96138c53286d317560be4425833d066e0ce41e7853d158a017c475889301ba37da24bc08f05d2125c288850d131a26ec51a8d03118a01743228675849e3bc224bc4970c93023c007853f146e263436f8d0314660fd4462449785d21bfc24b800b129e36bc48445d385d21bfc32586cb14ca023c0038daf02fe2434681858110f238cc1d082fc892f023c00382e9072e14442868a0d131a26ec51a85410dfe192c0bf43f5883a08dc3824099903e379c04c8c51099a2f521cbc00b05d228342a086cb14ca0e5a1e3c17912b606520bfca89049e0a1461481d9045e07dc0bf8178872f0e6c03282f9166614f21c4c24d14c10d2e22180c484df24a4061895482671a7c3768b54811f023c70e411183b630c204ccc51103e028c6f3408f811e026407cc91d126d026608880f90132019473240f989ce003c27280f917da0264099841d046e1b0c449811b800e2c940f8811a826703e42a28ef881f3026403280f91cca0446137872281f3026407c841d046e1b0c088898b1186001c0f48d1b02370a1411586a50cd6) (q (ReplayFast.packedGroup 6 0x318276dc14d161e3b5e075827584ea0422750cea1066d147e28f8b409dab0bbc27f8a88953f142454f45c38a1a170a762c4e5064a0c52761c4f50a120d5c199838b06292c4e2818b129d7f13ec3774ea3802e2962551c2ef06662a8c1c74b5d8a122d72750c50d08912b4e00a8ad2952f0ba41ca8a969d3b14fc2714c1f83b62e7627c8b9c8d9b307c3664db9828e36e45334e9b89fe2c7a405c1f710153a4e19e83169c5707ac7154e83849a039a740c65319491c0602f85410e01294e2a08a1e90430014377480b85d6294c0c047ff90421ffc01c880a9ceb294437b4e7187d62a82613c233184d39be1d78afa9cd7067471c4e6586ae2ab25fac39d17e939762c28bec8ff700f401d87fa9acf0a146b34bf585d23c3a55ecbf51579396e1a286368ffb00f43fe4a5985e6296272cc6bf0d761af435386fd09c608ac2f88592997f00c465f4e578432072a727c4a3084d392e27a85389c3b140c00e81b71c3a015a567c343159d390e0ca8213032d390610f80c095a713dc56944a588b6129426f461f8566187a71ec15b02ba00a40774e2d804603a25c0c4251702109a715c4fd02ed38a6281817680f701ec585426184c2099428781929abb10446ae4e2583d2074270fc1e1036e05da588cc391621387610d81769c33144435b4ad984ea2b62706c2711c1938563098da30bfe130424d84849c27097c01781949c0f14242774ad988c22b626fbc49b0982137a605c19d1816059a6e2cdc507d5379e2878511073132c600e8cb09b2f100c5ec44899b2e12222afc55f1769377675d899a9bb32acc2434d97890e12741c74d69814a3a6c0544d618056063a6aec2230179353e165821705c931260438405013a31226a1c49b08b634b625e84de9a4b017c1ce83869a3b178423680ef01d60b341314ab79b4a2adc5504d0f84e209dc2d2423f854e08fa682c6ef062a116c66146e59d061b92566cacd05f1337e1d8831499a713341f54a6194c23b92660c50d1a09161e27c85869813143460444ab9b4a12ac1e645e58bca3b9258dc50f16352c0e0128b028e4710043914caf85d6191258cc2ed1631271e28889c6972713e45c94ca385e62aaa35bc0250d6d23ae28488ea95ff0b8c57f4b9f89e62e7a086c02302192aee2798aba8cab13e432a492f89fa24ba4afc50d12bd1c2600b8708992b14247164c838a1a38aa628c3b71c7929a61798a6892e3314423f897098a325c423d8e86986f0bcc00841c98056004427681c8931f0bc4534429782f6263c0bb41c996420724576866305860a5a611c58309f237e25fcc4f915712bf630985fc8cc7143c01582030cc62bf25f9c35f0a7110362068bb497cf30fc17c4be397c613cc5f341ab89ee06aa5f3c50b138e13c45f1c50b089a38b41af81b5098a14e422f844897bb0bcc6514bd38a1606d472d4b558a162d5257ec1c904062bf46424bbb85e22b9a5d6c2f315b52cbe1ef8b2e929f00b44a74b9f8b0235825cec6130ad52e6e3628c3c86db0db462341f3800e07ca5c9c61303e215aa5c5c1eb0c2615922c3c5830b0d2a9e53b8249154e05925aac20315da07240ea82950366320a5a9c1db183d2cce12a8ca6960733040d48c1103c22b8a57ec25d040e065a571cc8105c92b8629c8acb844215ea562c581163d06ae28581aa957716042ea85a2954f06640c74a898b023762538ce091cad29865f18b1c930f150c4ba41ef83de0a340eb4945833235720f9cdd7076e07cc55d8d428d83101406ec21f017d010606e8a610c86010451a4643849e3b5a073c98703ad037636080e701ba01041748a61137608cc06880c514e226544748643128a075c0938a890c8a018c02d88c51bae28324a2c1db03e22cd4128890d18722322321ca2f04a21bfc59a81110c85039e07386c18a2226ea073ca61154e26ec119800b14e2265407c810b018a039c1248195033237c43458a6d04560a1459286d31a9d039e11986c10d7e023c00784ef001608a459a869f03b629dc0eb8df11cc606640ca80e706720cf417c83950ad617d44a24aa794c203741748c3b137229c44ca8bf9120d29864c6808f125e29822c3c6130b0d2a5620e8b5494fb19446524a3b85d23a624c7c22f033229f24b0c19f0d31250e49880c312c120b67098a7a8d3320b453d828503ae07640ed81f702ca1a645dd482d8d421a7c5258a7717e62eea402c2d50c65161e2d585a51c6a161a361c1f1076e159a30cc6190b4d19560078ab88be72a545a6417f8c2605fc6d144a18c2616aa1e8c2370d85046e2cb856480830374047800f001614341e880d1018a046c55580410c8619541e880d1018a046c02088050be6003c047850d15560374321800b0caa003c047850d155603742508642900b023c286800f00822aac06e892f0c85010617480410a5626322f9c5f31319195641689428943003c2868c09011e26345198a23100a107432a886282372834286808f001e046c2a184ef0b0a28da08dca3b07a214341748a61094214ac174800f12f20934604898f046e10745a6811b0d4a224c02f86448943143451d82e9131a08cc2504a89932a2422538c2331d85298606e8a2a9477143406e808f001e01042778585125e287a020c08f008224bc174808f01ba0f440038a3a80830f4428680dd0082023c4974041800e002c04786b7001e06ac4308a210082) (ReplayFast.packedGroup 6 0x184c2c185a3094209f411f8da28b9b148c2768b9d09f2184c2b284090b06168c250827d0c5a135440485cd0bcd18b6291800909f2184c2b285830b46128413e852f0aea05dc31684c1047e17fa316cafd1b4618b4671481581da0312291c4f90b06148c277480989aa205232ac42d0b06195427c859d173a184c2b28409072a168c250827d045e130426f85dd08da11a42eb880900aa1bbc19c8d1d123e3e2421788671322289c79b89dc923f247c4918929124a2b344214f89930227dc34889a69563127425f8ab08a472e742c184f90c26168c2b28523081231120d7c4f90c26160c26b81af098217fc70681e50aca18a62ba8c44835f09f427c84d515fa368c16786291c1a2f7c1318575035e14da7c3c4bf08f20f5c26f472595761c946da4b45968a08aa39dc23503ba1cec53a4cf186ce0c5c233805095e71c741d383ad19e22bcc5504f8585d20c727c1c25d04ae0b927c0c013131d39be1d784fb1cde118c18c4f7f8016001c73483388abf10242af4f7d929e158c7738dab1b02316c10e849b1b892e6e17483430a962e6c2714043803236cc0f980431a4106de0db817299af13f45928cd717e13dee6d683189ef311941f14f779c5614c46864def85e200cc0208010820309fc08041ed85be07b47974c6b885e03dc1a38c6b1bdd3dd6019851103253dce00e8503092d2a3601781aa91d714241ab84f50a6623ac2ed846515191856309861507913dc664683189edf075c30084a9166d0d861ab836095bb184c56e4f6d92721074492415d81da03bc061815c891f0fec2474f6b813e339a40ac6290bce0b8c2be4809844207123fec8150ffa202240ac03b006e205253fcbc502e9189e4d88a0914fe24aa307c4b70b66189a2bdc5f7196504e6307813888231044111857a9ed300740d5444789ae13742234f678cda1c627b2c05f0d053d8e1ed802d06a60cd27b0c3a709bd30061a18c008943160c27c84a09ebf315c0774afd8b062bf27aec2eb09c53b9e1eb8ee69cc736046d683d918b51a4e15380330a22398c72186929eb70eb41d383dd191a143441584de98cb021c63280889bcb37947064d9b8466366a732c01d1cc93d6627284eb0b513c3e2868f0e9eaf100420780a69eab1bbc6da84091b592c361ec838e86c313d419c833706c213d473444cd899a028c7294ac395862c3415581429ea706646584f51811a0042324c0310a22192460c40a1880a02824a2c50709e62512339c6730e413d3e27584e7032a05e40c9818b02ed39d62878e5c9a5f081c6974141868639d204dc1e91a060754274808f002230c46488e89013608545a480bf09b60502132c26505b209026dcc05b1b713d360318cae9e97130c5ea4f499ac2063c017815e9a333bac68c4e0d854e38327a3c1e119f60b92749c21305c60b746424e69898a34121b4c4f5002e32541b486f1089a116c25184c506c2137a703c2f11c0d1ade28186b69bdb08cc5e44bc388820f7419a4133846e04cc5dc41ff83fe063a361cbf10d8631dc5f2470f803a140c3878177045e06647348ca508263a4a52acded14aa2f0a72ac3a1195902860508e549e43375c5f284bf076e006c73784fb15d62be42318ab309bd3c0e13881d91e06075a0c6c54308ee18fa0c5c18b031a3c82615c511185533662748cd88173087c05c4cd983ae33640ea4b89849e2e227a2cd7b1e392cae1a38b2b167539ee73d803e96af30c45ab8b1c9e8731d460c83ff1a753c465788f1101553d066cb853a9e7f0154027840f06dd3cf60ee8e729e5f075c0ea8293051a3cba566c345033a2b3279dce97146d3ce621d835d08553cde1a681a315992f9e36286bd17ce2c5266ec48119b93cc61a18f309e6b28cc11a898c9e67260411a89fc971b2e3417c8f31869a2152797c1fb05c939f673e85909e5b14fc5524d2b842a34aa792c2d51e4931061108c409e57008c0618c369637009458d449984fe070a09cc499054a04e2794c4dd08be30641f54b99804e1bc41ac8b989e4f085405e4dcb85360b140ea4cb7996e18725afc19d0d312a3627a8e65151a35e4002828116be2d923dac2ad05c908e611c841d0f690aa61548cc5852a0b92298c2210a623312296c52d155d0f8e1b28aac86eb0dc41f18374996f0adc65b44b18962372a141c28308da041a792c4cf02b52b0e5618aee8967128c20384de891f123c25985ed17d13c8e15382c505c938a600e80330a22064c6158cb11c523c8616585d287cf316c27d8dab07ce39ba78fc1e119b605ca78ecee509020a646554f1b98fa0b941498d129e33001478bc38f1e2b0f9c1c84f1387621c72788c4051c8111560aa814d05af028c0ec8ca105350b0622a82c101aa0b5a787c43f06753c2e0a680e89ceb39d458a468385da191a307c6830c1d3c1613d81009e070b2c5de4f01897e0dd26dcc1351b7103ae07580f308ce09d277dc029029a03aa76dc0291db53be604684ee9dd7133c16a86630c652a0e4978c368363093c54141ad835a06c4172436187fe0d8418a46a388b611122e1c00b01510c860c086a30641167600484ee8a4f126c27284df1bee12fc2e685c3066609dc293859c9dcf0e9c1c745cb805a0cd46a18aa08ac70ebc27d80050016316c2e58314843b0ebc27d831106ae0d541a98d811b56137c24f85630ad608746624ee182a22f32630c0bd1616))) (q (ReplayFast.packedGroup 6 0xd54415409984fe3552046c099032e044c0468c13011a065c0cf8c0f0225023e02e8a82811b065c76c811301ea08d452984ff09ea140c047808d09ca002c121810306960ce45fb833d06020c140e3885f033a309c6f888251046058c3c38827049e1a3420b841b0ca2391421b8e99007e019437183f70db20e8a1a5c11314a613d407a810b02060d2c513824f166a08d40ed81d503ee075c14281b08207294c27a808d13ed03d652984f50a8e294c27a8503011a3e240898c2d0d4219bc1268a5309ea309c0cc819d01ea1acc42f40f581a2294c272800b01ea036c216833917ee0d5408141138226294c27f8efe8227065c52984ff02261a446c84113833e294c27a85030d2215bc2958359038e294c0cf84ff0a06090c11987871d9a01940308113141d15be52984ff011a27f2295ca5309fe14ac34c8a388a57320c49c41979376026652984fb013228aa0a5cc6d1a460cda04cc08d13f639b404c8a5309ca002c003890900c2018c02d880514a6001c4b38a0d118a200c1ee872f0a55026604c8d8702930bb45064099811a2bf46c389fb1cda065c272823311d21c64529850309fe090c27a84fb09ce3b9c40183dd0e5e1ecc20b841b01320344062880f146e32dc30487ba81330f7407c810b17aa1de448480f91a721edc0a4814b126e02645118a3519f215bc2c787bd0c1218920cbc23309ca002c0cb895b03252bf652984ff146514ae1d8897106aa0c4a089ca5309fe023470d89fc81b31504176852a818f07dc06c81d9050a031c0894a79846629e46f84af99e46075a0b1c6a10d0e08ac5948162938f13c427989c68d0b1a146f84ae183aa08547444acd80ca1a0a560ce6109b602fa545c2ed0a821bfa541c1dd14b9294e04789d893c3018c322491d9f063812407cc2509020a6461886051a9a2472401c4e500160cdc272800b06762a8464b838e8fff2a845938c6715d914ce57085328ff71ffc3fd8803006e203a4c8cdcb03ad1c961cd871505f2104c19e872492bf14440198b948fd308d43f445ab8b4a16ac2328bde923f118c6fb42cd859a2fba48ec0c313c11cde1098187038512160ec8c911b310dd624282ff0e6e00b41ba48838066144400b880997ee0d644028e69066d20165758b6c8fd3068c0b3477180523c421bac4d706e906be22881ae8a4f139c293431d85d60c72372ce1500a91b2617686e488d311a4794426584e2099235bc1e71e8d026e00c809a8d530b8c78f465581863b6a2e5c3df0b9518b626b8ee086df0dbc5a54629802e33c21c0c5410701180e2858d7680870bcc02145f989d23d420ffc02b03fd177600b86b68b9b00c45e145bb89fa24722dcc0151c3116260618efa8af7003c77c452d9b162a0a291c4fb1515133e1bb8a528967006c66f44b1802a387a250c4f30d511236156857a890b118c259446d893e397a225c4cf100910e6013895e87f30bac71040dd83f6310a025c40f009603721e2cd391ee90ef66c5892f00210dbe00e850315f216842b54361958206021a7c027002a30da1a0c01d1eee12b216ac00b000e0abe284836082ff002c00380ab014e0abc0bf8bca859f111c6a142b1881e02ea157c00b1eae2f32148c1dd16d1085610a8ce4841f0fe428d820f0d920d3a130c3d3143108fe21c84de847b0934127834083cb093444141af891a12c20bfc40b062904e6127893a82530b4c16285fe823311f4550408599f618ca02ac4a100aa160c27c86130b4609f404240b389b213741e24085855e079417282950bfe07641698bbc80ab160c27c86130b462e742b284090a460bcc02a80b3099e0b5404286031b82137c2eb8b08810b01545ce852305e602cc16a84cf09f2184c2b280850b06168c20482f10252003400782ef0012128413e82a705ca15d411082230562201402985bb1ebd02ce30985830bfe2bf424e84c3024a1212042c0550c26160c04285ff18ce2bf2042c0550a46003427c86130aca160c2d184a104fa112c7928c59010a0a4410b8ba6810b0154792810b0b0613e430985a3173a1594204852305e204a417782f30b1217ac3018dc102320f1403480850fd204e43b840858942015416a858309f2184c2d1827d18b22e742b284090a460bcc1778dc1078a00247928603023202cc172823d09da00340bf8085013e065c32a417f84fa184c2c181af0c0617fc26085bb100901562c184f90c26168c5ce85650812148c1788129001a003c27684a104fa05fc02a81af0c0617fc26082cf1b9d06be15382c31a9e3104130417f8812184c2c180f302fe17fc3148e0c82ff09f416785bb0a5a06bc319412988be01f457e85b9160d01f624e8d2c80ab12842c184f90c26168c13e8b9d0aca148c03e817f00a901f617882f30812184c2c1823f00fa17fc09484bf07c904a600680ab014e0854791407d88120bcc177849d078a0034007844b098217e4053848500fa04a211fc00d15fa368c22582a7059202ac053821505c905fe178839908be36ec2dc8afc80ab2e7427c86130aca10242c185a30b9a015455d85dd160205fa02acb9d09f2184c2b2840900aa08842be40558b0613e430985a3173a1594204852305e20bbc158800d001205dc02a823e856311a41b7405580a601546ae846d077908fe29182ef00120bcc5ce84f90c26159420485830b46128413e823f093a0ac41e2423f89f2) (q (ReplayFast.packedGroup 6 0x35140e6852905be09e42e28d470e3e1182167ccef0db6009c0e3426f8746006c008832f183502e6416814915e601bc175892907320e344fc882d02920664173898101720b3c458873b04de27f457389f6859f3a2c1d8801b18360e4457a82cf062509be17382eb1aea1cec34389fd149613fc5448b39134d02e6175898100de0e641c689f90f2628044168199050a075c0ec81db03ee05943438a4b0302269c6f381891daa08044fe8cb70ba6182443987ba80df20b40a4879305d601bc05c843b140214c41758981005203443a4895504de05345438ea30ee2084c20d849901d11d260cc828914f110ee0378149105a10ec22083df10620e3a05cc06f00520524416838d0a6202e420b8a868173080c05c453182922bcc41640b983aa32845cb406f8e5220b40a480310af223140a4838d0f2620b421d8441106200c4298806f0172005c3788743811a30da05cca2b0172129c3a485530a9e1d0c3ab82191bf60adc38b81f480df01bc05c8753094f2424057886280df1f3c00b8359173236846ff8b81094e01bc3a945798746006c61b4531844214c45bb8b670af11dce00c8c3680df01bc3b9470396ee2de41c743d585da0bac1ea46d98c1202bc3ab452180721d62089c2e90db213fc17682eb13e6110c495843f071a282c19e83531b5a08fc1df88b70a421c5c4c281131ae914862c084a90b46173c2908e810e051f2604680108f270bb41948a0c8f031e043f787cb0a361e4a3c0c7810f16145c3c847818a3a14643e4458d8fc21ee42c687f488c31f843dc80cb0ee90ca63948897105a13242308ee7047e0e3419488a7117e1c7e51a86799466174451144c99dce00b41c983df129e34f433c85cb097a120460d84e5104e2dbc06044618e52225c41688a71dce118426f84c5099211047728781121224dc0a3896688c30e34394882d1dce0ca444b88a7117e08fc51a842d08ba116c230843b112a0c5c38f87628193090c06487b88e3f0b9c5198a23126e263438f89bb0066004400b88d381ee218a11fc43f047d22fe284835709ea14ca453cee708be137c25e8c68912f0ba471d83ad13b10d8e1b184de912b001c04686ee90e70bac799432986521ca617589fa8c2b0ba417589cd09fe0e344fc84e108ba117c22d83110b463d6418b83950c0e08bc79e89808653160c174832909ba117422f845b0e521b6427f8bcf0b461854188472986520ba43948bcf13b11ca61748873065a1ca44ec487388b6117c22e8583071a21cc27f83170b460c44550848d03b214ac0eb40c185a203045e582dd177d21ce26e84d9071a0f341c743298652131425e82ed15422832194c2e906520524438c83113b121562848b7490630eb47b043298ebe0ba436c84ff0b061ca45ae8df90652143425688308ebf0e3c7c38390871b0e34416457389e214242b98b608e7b1b7420f459985da03dc652875f0eb6194472086870e7a05946078071117d0e361c68599029120c61768985141226c44b08a108ed303dc39e4599843a3b9c6a18daa871b20c417682e905ce0bac4e689f309f60ebc1c684451e4222c43b489551b56316c23d84df15ea20cc4388b0d0806101442a842711f6148c0578ae70b321d4c3a387550a2e27da1c6c4bd098a0e323b4c10b05da0bac4f982e9139a0ebc418838f15e636042228f21027a22c409a88730b02090c799876890e720c422282eb13020bb44f982e9139a0ebc27d82e709de35fc28789f7134e067c3b28de9038e148c00b8833094a0c62438cde1062120ce1dc8363002e2bea3b3c2eb05da27d2339c1350ecd036e06d86730b6920c6416845d08b613ec18883af029120b617489d8905734f424e8392904f00c41ef85cd074e0cd421d84de904b07ac5a543bd803a0ef2341c5410d051ed62848da90f6a0ce2411cd4d03ad207e34b8c2e901f225c41881a1114d200e25184248f7b01f455047b787660ea426f47b586b6137a3d9c1a5034e0b923bcc3af1cde36ac18c8ab31cc6109a250c4a1103e2aea39bc6ef1c9e0c52399c4d709a60f24310847d0c091cc66f98f028e5f150445e44cf899e0fd450f46d985da2742345ce3508c6137a308c1fd040a2ef457c45f180c221ca2c5c06500c621c20dbc01503c206da274c4c5014d12562a186fe869301942a18c3482cf059c1a488d0874b0bb44f0434989f622aa0b3c16711a213e446942a180c60f4c18e416789d2234427888cd046a059c3268e270d3d059e124872f11a213c446684e902ce067c2728199034622740ca8c2b004a20ca0b3c41d11a213c446684e90e620d2411a81670d1629b453a86fd0d1a1af417482fd0b22164c150858b0be2125430887330db20e941be86448e6308d460181668e5f234427888cd18023bbc274c8d109d213942738bed112918be04684e9002a30722e0c5410e2a0e6c398433b8b8218bc19d4719811a3a12371c2331b1e2972348c68d0d2e38c2312c013186d183e52f8b688b1f08cc0b442f78d8a1af461e82f68aff0b143da456f87e2183a2b0c0290155111e26e84d71d42111a2a3c07f174114ae15b85611b8510de13d8108883709cc39b441798360f641a543f7993e15fa1d1c08d1b910d2e0468a930966306c182ce3508c60c061f084de832f093c41641638ffe2bb41e7828514a902360468a530a062632089ca7d0d0d040e29f8a4081eb) (ReplayFast.packedGroup 6 0x218c0d0878b0eb600e462e8740818305fc22184bd00de3dd40788a2300020d4c19583230286350c26f8717077e044c23d80c104cd044e755833d00020bb44d88857130a24ac0d081130b3105fe0788a2305da05fc1918a0d00020e3a0bfc4bd00de1e4c00087811a6613fc1888dad09363b9c2414143811a0b9c1838010826f3b5c079411f85da28340008d3d03ee00041c780f11446348c6ce8f211baa08841118f75047d03c600084f50e220d5c1888315000a006c5b58b65098a0e343c9806f1af2315420184a51b5a05241ef82c9146d02e62818d02800300040a4407589d601d42f382df04fa345203ac4eb1eb201d42d1408580522cc203bc02d06690006416808501720ec41d783a7000201dc17f8335004e00b40188aa1017603c441884c308fe045e462890912ce24dc253825281e30cd4013802d017600c454f857708ce119406d81170611036e499890510be050c46040d78726130c0bf8a68812b2f6c31082b3169501de00080b9010a035c1ac807709aa12bc1d383af153e15dc1d88aa10982130c23e8cf318c635ac06d813701e216bc2868aa30b020254483890f0c12242a04ac11f012a1d343a58753092611441f883d4812b0bac04a87d70fa60ff42498451086103c60788908826f1d5c08bc4a7118903c608f80f10fa602543a640f1823e124c2288116812b02543bd877f09261144078411f8e9e1f5404a877c822f047c08b87d6823f047c0788752823f02543bf8117946a03c43ea85b30b621f045ef87d881e30fc415f40db8ff21f8c3f587dd0fe61d64228849307fa0f5206bc333066a1394410407790623234199833509ca00146c4407585661882000c3af07620bac4fc88b106160c3417580d7023e11fc418844f09020ec445883af13f20e9c04280b9072a000408b870b0e1a197c353807700ea341c1d882eb116204dc18680d708fe20c422783af090233cc50089f9074e021405c822d01b603c41f982be81b7036c3d2422d889e0bac1fe822d0ff218244fe8dad050d08b622782eb057e1f6c304838b0459045e1758a0105d20004270855b0ab2182430589fd1b5a341c1438117045a1a9432f807507fa0afc3ea87d3096e1cf215fc4b907a9047e08f8822850f0ba43f187eb0fba107c25a83f10db908b62f7822b045a032c15f87d30ade1f7a08bc76b0ede0fc425a83d481af0bac1868471076222c41d789f9075a021405c8395000213844aa832f140211f4418844f066219fc536813f026a296c08b876b0ede045432f8287096a1c2c2ad855907e2035c249860d0eda0e2e21089fc81af0bac5f48657169a1b8406b843286630004198432f85d6255423888b1072a000419783318cba296a197c2890cfe045a196c669019d0c360428aa08617076c0ee8cf513010216175808513f5094e0a3873e828702bc3b4408587ba0ba405c8085183232344ec408587ba0ba443882e913b2136404285eb07be0f741ff80b907620ebc646814304a602ec15183170842186c16443098ea61d1c28b8754859f241451088c110be1b6451242c99456218c51988c50db22422129c253112a119c3598dff0e11050e5b288bf000a3de2042c3df07ba0ffc05c882d0762323460c8143010a0c5c12982a3155a00145b242a39446099e0e380bb047d094e01380170e5508fe43189bb118a242405781a10e81021651b882d075e0ffc1ee883108ca22fc0a1830b0e5600c41988421061202e46468c191946099c0428a350cf21fdc3f385b30f89052e5a58ccf0a91050e05c838b105a0f746468831075a0ebc00588951eb60ce421084eb146e2e3c31982d905923742078c79d0abe1f5a06dc55f0fe502e617489d9074e0eb405c8af51c1502e6037838d05da03c422d83090616128c26f8e690172052c1d8876718ea08fc2208a091362284449582530aee1e045ef87c30f7e146c3c440b981e2128c22d84df098e0c241858e691a860e540378793071a10b41518c7506d214246bc823f0882392c2b684110b9e2a8417684e11426282c4d88857142224ac12980db0b6a050c05c871b0bda122a151c2ed05d6052c1d889f2829703c42518309061639a46a1838d15420f22078c1490762052c18b839500de1e4c1c682eb09c20a8c556800516d628044fc8981116207743de845f01e208cc27586151ce618244fe42a382961ef422f806f071a15dc187414b862e01bc1c682eb098a0524418845f05462604196832f117e052c3c0898885471314418845f05460ec41ca806f071a0b3c186832d065e052c187c78114450c3617584e1116227dc0ee87810ada3bb41cb87990a3a1e82167c45f00de0bac078832d13f50a8e037838d05d627e4196832f117e052c3c08a2082871d4401c87c6817314843e6407d8a9e1e7a037c82d02920e3405c8af31dce2b2c167806f071e2a8436d807d1a8623ac5b781c680df0b3c1c68149017220b47738acb00de1314151844911d6050a151c323065e3b9c11f8f5b1c6a0c420a1c82d01720524173826f1dce0b3c1918e69002e2bcc0e38c890426073413c828105be01bc3c984c51a0e0f7c6ff838d08921364227845b0c42050c18885a70e3e1dd446d87cb0fee1fd43f6858d0eaa1ee4151848e859f02e4416814905ce09bc579879309ca139c04684ff09ea0b3c262832f1a0e30dc00b830f061a071c1c88c890426))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0c25641c782aa2bc20e1c0010e0e18241ca8b630b25061e00b850d06b2009c19c8805087e34120acc031055d0526000824f16a2191411786971d1e29320a1c2f117d504fe1788cc0822f000454c410980020e8437a410780021ad475640f58a1e15ea072c0011c7d036e0008c2881ab000473e40cb83d6039a064c5011a0503061798ae6817f141c2788ca30b0a184c2ea8db50dca2e7c29c85751c1a0a9c13c85c50c560b9205dc36706c5029e1c88da50a790266233846300a101f61ff8cc280f7029c16880e5002101c6700805080df1354084404b829a029201ec001153500ee6a4813080730d1c6b68c2e806f191c000c14905d627ec0008d3d000220b47738039006e02ec05f821f00f615e42728f190c7900de000838f007200044168ee707ba00dc00280330ac60c9c5c38577095a0c4c0e382a31c6a3a1c232830e806f00ec1ee8039006e00044168ee716ca012c2bc803d0a222f5c7218c1906aa137c06d81cd05b602640ae83911ca611ec08b404b806e30ac01ec0db105a00ec5b280391dce15e4151403b807200dc000882d1dce0304173838d00de09bc1918d3b18560a8c6bc88bf1b2e2ed462b87a90e8a1fec3cb8071106d00e64168001002e2e6401381431d8a01bc06586b0806f00044168039007600dc51b403b802e1bc40138742806f012c4168039007600cc28880d50af202ec01b81871c5201f41c68bd91af2218c01e87411446068c4c6407d830e1444019833b183232ec5b8835518ee2f7c431803d0e9e1d543a987590e8214642d88a26807b23140578908806f20b401d8511006603542bc80bb009600e419d80c11d7a00dc3d8874518322dc43d5890910c602bc55788c90b621eba01dc82d00021c74025803b059608241718262807720b40608037007613942848dc91dce071c05d87850e8a08fc07580af113a06844604037905a0304173806f04de2b643c2875d10c600dc01e874505621e9a025c82d05ce1434064804b00fa1ac406d803b04de16fc4168b5d1dce0a8a01dc04b00fa036c41686b1000203d45c3803b0596082477382a303c6022207ac82d000a006c06a8b65054500ee02580c10e8a01f43c280db105a1ac40008b8701d600ec01b87a70eba0d5413a40eb909a217c0cf884a81b70adc416407d905a0004037822c809720b4000807b00de09cc025821f028612b40e1407b905a0004065802700fa01ec77380ba80fb02841c7407b905a032c06087851836009c58280c10f5a0b9c416826f0f56158c002803900020ba417583d7064e31243d3807b0572114c03e820e819720b42bc882d01aa00040658f2716160e345898c5c81ab0f5c5b640cb8672050c15840c98a1a20b401980f50af2095c12f825d007200041c783910e3a3df464481fb1dce3b541ee8c9d156a1cc46cb8cb7030e394c7938f8309be35e4358829d1c6a17a416781070f020c8c06480cb01aa14643f940cb8f0e1e3c065876481931f84064876281ab09b428c877f0ea61f943b0820d006e0b0201cc001071e00e400080d5000a0c9c189882c81ab0f5c01c8329000220b438b814316ca15e41518c1906aa1d7a01cc001184a0ca4174838f072238d41eb83dd1f0e1a2c232846700722f5406a87b51b8a311427289d9183200040a184b3023e08b405080eb0f02036a06ac32900020e3c1ee83d70d16306401c83911f0e119c61280050062009c050882d0e3a3b0c176826701b500e60008391071e3e1c233846507ba0f5c3458e35184a0ca406087a70f5e1d7401c80d5000a009c6248c8f03b103561948001184a0e3c71a83d707ba030434587a707223e1c23287af08ce1d7401c85790f6a37141838dbe807303043d5813f0062009c0ac80bb0eee1d1406a8039108504fe06087b51b8a0c1c4608963027e19ca183c0c10a2e14743d68de90f090b262b582c90ad10c06170820885db006c63242c989e231da03ec00100fa0b242a885550f9d0b2600087d10aa61fc2129c4fb0a4636ac1298566857f0f6418042b780021c7203ec0010f4601f43cd4287895a1c5c2ee8f6908c60dca141c391091a076213ec34b150d094e15b8dea847f23b441e81a1120908b60a1822d0e3a0e4476181c6845b001400e8b65038d088e2848c4481830304416417f89a61354213411f800e023418a41139e2e0c52060c0c10e5103c60f5836e8183000417680c1022603c4506411386aa1bc40138da109ca34fa078c00101820d5425684dd03ee03c4511811f0226306469e81c70f021194189801b0545030608f80f1018205fc111822d09ce0234183814915460c9c61b422d85da28340fb8c89018203c408f817f04462cbc1a980010286288c38e8dc904cd088e00082ed064a0e3c506417f8002050c51182ed095a30640e3878102fe0c4418a800506720cd42868a0d0bc60f741eb8dac82ff000460c84ad09ca13fc19c83330856178c002831302fe0f5c293839082ff0bb44c28627141d050e37884e517ed03060788a23023e000403780c10de20d6435984ff189e1e02060c1f7023e0bb40608a0d00020e42089c06f1eea1e4c1c680f114461e040a18c570225050e00082ed141626c442b81a10f221e342a785530f2a1e0c6fd82b7062213fc30e40c180de03c451182ed02fe110c060878105062834089c001095a01bc7ba838d01e2288c173826f1376) (q (ReplayFast.packedGroup 6 0xe541e0841305fa273208fc2f11809045670384f103e22c945f88c4b0bea08242ba856480e7242408a807300a2147c0cf826f1456047c34188b6823f1a0c08f8a0884df0bbc27a83690a1209bc46281dd064a0e7c1488327046a2ae4432432587e6215a137c861033a08fc34b8aab178e28ba0cfc05113f21a0c4f94115921201cc028851f021627ec0cf81151192093c1c5823f046a1a9413788c6822b067c028851f064a08fc34b811481d705f40ce80ea822b288c08a8a34864b067c1b48a350932218a137c5830dca0a1453d88d4833f1614286826e822b067c5e3410585e22152039c07313b103fe616893680e7148417880510a3e000c03988b704660f5413a88c1106e14241af8027192a113408284c51186059c5fc87350ae60fa2039c0510a3e014407f839d0c6e267c00186d5061619fc11f868d00e60e0c1f781350832045425d832480e7014407f839d133e18dc1878659047e1a3423a8473026a01cc1fd832588ae08cc37485ad06a103fe17883d501fe0c942848b75141d0d4613a89e306a11486028851f061e199c119832711622a140ee8413083a27e402a89fc8a3f01940308b5886c30d1c0d083608a3b02bc1a381a11a620c3a028c98d00a21484041c481184a3b9404182d280a3014428f817d0a3a259a28fc2d30a4d0a460ee851f0521149e028888b11c6016c179848309720f544b4896b15ce258a1fec05b07f91486028896681070a6458e8c310146020c096451d984a0ed4240867b05322c746bd8e51041111be17c82fd067a104c237451b984a33740418c308a2b08cc76842d38902309414c8b1d186214ac78e82d30c0113be0618b1689c7093c19844a599260b946cc8c42894319d435e8cc8875714344a7431d987e0c72047c4c3011d0c362868ca284fb0d145f340c78a12253a047c8310ebd014627780c7011e042c13e89d91922051c26c817d1e12138c186885f002600840588b2d046601447448395067a076c5ff430d89c60c321b6c0b101310c36431814705e636141b680c4828f051c1c78aa108fa0eaa0a3c3e1057e0eac71d40c789de023c18d80c7028e2414784851b11dd051e06384ef192205f40858061093608cc13a832710be076c0098ae0818f13bc1798515094a031c47780610942120c4ee8efd0e69031e277808f1212138c1798061094232bc2418311061a1a94337867d0a3a149c290824d028e031c19c452785e6129c04685238e6a28d2290c93915ce24ea28ec86515ce219a28dc01b07623acc60d42ed9d9e3b0213ec01b0762306c575839105da09f2277c4ef1189145e127838a87fb08cc1fe44ef80ba014a273c735097228d2241c23f0d4a08d42418a748933067424c44e3868a2f9c34843f190f20e8448340ff861619a41198327150a0774209841d144201545124053847e1a941f8405180a2014c07f8e93038913261c9847d10560f7c69e802d0992323419a44e1846a09d2263cdd7076e2f945928bf103e217dc16442ed813a0bb2252c01b0762306c1c884f51b8d05be1268330823f07740b740bb9d4602ec08f4305860a139431e801b07623c5460d430589ca18f45498c1b1bc60c12250c0610971023e04789fb0a12128446284a51445130e1ee81188983017425c44a18a1213942868dc9147a130469e84a1144513061ca84c3144627640cf84c10d32219a261c4d5021612bc1ae804113aa126c47783df188e1b42260ccc90d7a3b2225cc23f0ce912de1ff8182895f009c3124325883a0c92252c05d07a9023e17984a516ea27ec4a78a33121201840478ca3095e28d2047c4f1145608d413a808f10c61c6446244af849e08d41c544a780461892252ca2313f6253c250c909093701841ea4499849e0d4a24bc9730a1a255a24ac2eb14ee364a249c05f1121123e17582331c1e0c1a246c05f110d109e2138ea8891708fc1c4448396520c9a232c25101b5118612882b888bf00ac543445b846a08fc7234245873a2e52006c5851552003464980dd048a0b947c18e6688a708cc723445184660c1c1848a6d0d1e2f22227c3090d1e0c1c5368e4c8883018c01b443f836a2fca21dcf4d1eb910ce1198326886336b42d1442b8fd21a3c184442794a20b4220fc1db064d106e11f8d58855f00b415742678a86099a208ca6505d50ffe11f869687fb07741934001800212520a0c00102810fce000860e87e3000437143d580023b321dfc0011c71023e000808e87470004757439780023dca1c6c0011b710e2e0008b508713000474e436f800239621b1c0011d310d4e0008b108697000461c433b8002153219cc00107110cce00088068663000470b432f80021572195c001092d0ca60008ee2816f000405b416f800205ba193c00114b90c960008c98864700046d7431580021c1a189c0010d9d0c460008638861f000431a430d8002299a185c0010c810c2600086fe860f000437d42eb80021b2a174c001149d0b9e00084e285a3000437b40038002000a167c0010cb5016600080588597000456442c1800229ca15cc00114dd0ade1cd85410942104c2e08bfd0c0e08bc5cf423d88b208f2158c1a1022d0a8e6bc872711d62e1214ec017004e202213ac0011cd509be17784fb09dd09b61198bb884cf00040cf868484bb000475b4257868a1b2211fc0010c8908b61ca8c1e841f03a467380ee841b) (ReplayFast.packedGroup 6 0x26ec23580ca8a632424194c4f1065111ae23589ba8a572a7448344f18a8228aa239c4f105210d2601382f115d2231209cc9bf0272248a148c29108e60d2451b4473852211cc4ef4291931a27642958041004e0bc457482908a570194013852b045a25e42888c23153a262a295c07313760194013851118462a7451540d393b21c4c54e80d28a53150c4f7448d80ca1232293c05f0d05148e0d0803c892701942494521899e138a1e3c019078d09be13789b28473271c11c43d1883a0f42180c1d503ae0b141808dca8917016c245451d8e5e22ea231c511000a118c677451794da0c1a231cc89079e118a28ac06109eb0c3c1858a7714da37b2279c2891ac513c631785b8843f02f4171821f176e1aca277c5410655139e3e48d02822f045c5d980da852f093c14b44e1802a16ea25ec1791cae05ea25dc20908ad12a600e81eb068238ac563822118dd0bee20882fa893715042a189ea8933145c5e3822f1ea5121612780ca88eb150c48d4473963200021cdc5410736360a234c39d12bd118e0fb805888af07ac0ea4453846a0e8a21fc659061d052e281814a8867017c5fa441f80b61472129c3af04a510660468f7e881b13ec3bc400d8a160032151c50905450256254809486eb118c1ba43fb89aa11a21f9c2e10d510fbe25e8f00870313e45c5437f8c5e2c0a182c01b06090df602f858a86db0bc4604436b8012336219dc4f70c050c960468a8e863f143c709407382c201ca135c4f51ea908f6135823c857b018c241426f8a86272a121c3a508a508e6284843e83cb002c00381e4845b01cc4c641f98bb216a20cbc14d1936352a039c19700e6288a0cbc051032e28320d7c8631f0223120cdc54113c9065e1ea8b5700ca259a0c2c541154901ce039808d001e1cd40c2819b032e259c0618b1d186208cc09c880c8337061412681f90336259a0cbc065062208fc52586a5032e06ba0fcc065067507961b68ea6830b01cc046800f00a206120e0c54110d5045612781e480e701cc0fc8c3103b62c740fb8b7f10c503661198c0a80e707e461881db00e6014411880d9048610a408a89d904660c9c02f8a33118a08e46c241158462036421489d1141e107411c8e230c86282c6ef8a1081b30a6458e826f046230c40ed81c101b2276411981690c861a3434486bd0de608b206cc0d913e503fe08a840d0a6903662c18c3103b62c740fb82331d822cd40b480ff0d8a092434385070baa1724525842d0302036418f41c18b060a6430980551b4607042ff836b123d070658e8205094a04a40e0811484df11347c080a304dd09d61bf837d16f907e603981f9046201444b384f505de1cd415e8065047e1a9434b8197046609d443342bd94222d7c42b42b780aa2e742098a9683f327640288a0d00a2259c0328073047e1a5c35281f90906065c51980030d7e08fc385822d94560cfc51a41f9864a07e402a822f08260c9c116899e853f08fc3484291918a30cc519426d8a822812118c2ef0cc908a602e88a283f313cc2c186130dca169414a85df0949036619e8944817f3244662848480e701cc4b380d9053e02fc061823303f20934114869f16a630c20fccb5711b102fe14f80be830b1cd407fc64314210366039896704da03fc13680bf81b20144039896709ea0bbc05f88ff0bd6061402f81f9049e0c243258ec683f323fc2a08879180e241a0cdc23304521a845258ec6830b093c11f85170d2e1a941188bc7030a29ec0cd82bd051607e434e86ac84db01cc4b3826d16ae288a136c07312ce036427a82ef04da0adc031873505de2c7414881f710ce0ce458b893a856f13d417780510e6a2842136c2b70d2a29b4136435184660d4215bc24f1d8d036614f80d900e6259c07fcb1d186207dc0ed8c0d120903661c0829f00e6259c15b80ff180e036447940ff853e01cc4b38c31163a08440be887500be000c2418a8b11ee03fc47942b780e6259c1f78c31180e076c483839b157a190c48582b712190fbe61881db10f2017c2194381853e014447f429f870201cc088896683bf0a7c0ef869b05150e060288a0c82230e940884351883e30c2088c68d046604440b440ff81fe0822148cc3103b60fca137cc9b0075067e17784ee82530a646be8b1c81ff160c309812880e7014403980ff00ca067c039826e81ff03fc28a890081ff126c50b407380e603fc48441af811a003c29140ff811a003c03084e6817f1cd4486407392120a440398051148e02fc1ea8a22817f283452385851afe0a8419e830b14da382438686bf017e06bc4ec80ff145628cc19fc5410e4906be150833d07a616146bf80bf14ae382435f86d50b5e03444ec8a2b067e0e040d78714817f042c05f8325890628ca148c07300a22834523830b14da38240858a35049e2a2c3268a2b1466160c1278a7b0c9a0a143728a32822b141c6af40eb8a822452044cd2b011101ce0288073148e03ac47d8115033f0f54482411585e2291c42a811f1216138441e40eb80a2291c0398115052201440cf83a509361a344fb811f01d637c2148ca4705220c9408f82f110aa0e94348848310c90c964fc85410646120c1d286bf0e1a27f434b86a50b06065c4ff87251afe2732148c9f305e221542418a0e822b0144039811504df126c511419f87aa282208ac17d09e20454523832309061afc4fe8b9300aa))) (q (ReplayFast.packedGroup 6 0x2b1219bc337011a3a8a1bac001130901de01683df129e0e4c69e8e7f09ca122403b837507de2a4c18180d686d307bc64486db01ba080467f881105ca0d746a940bb8762306c1c88aeb08f611fc05d83ea86a70934158413186b606cc29d40d381a604c21a4c1f7079e025a19bc35916de3b9c2e5433585120d8c6ac4333964e31ec195c40518c5086e0588c7a842b33e416c41f19bae07c41db8bf1042a022a10cc3911542369467e83ea815f080c65081d515da02bc63f825505360b940a6821b18f502be645850b040632840ea8aed0cc62eb40578d610536086416d82c700460732170caed04060a5459984a485b337347b742d7882e020e041800b04062bb40ea8c5d19420294054829503ea0f8474982cd1e910b26005820315da317405285c302420b1c16b408980360f045c181f101122fc2148cc63010903ee07d843d0b11099e16c82e10412328204bc05b012d097e25f8e77090d097627f85810bae10c2122c05b195d087e68385c68423146c16940af96460f84057404587b2318a011c0231c5a350407d804509d21112057c029029a2ec45874097815e025c18841e58842108c6d68119857e04620e2c007035f10341f3418383062c920cfc05d0615061e5f28bf1076e07c4164418397ca0edc5f88dd703e211b41644169857e1edc1c7412b868a2f9c17340e58a8621ba069c28d025500064c680d3000201cc29880e481a705a44dd806301a505a64dd80330a22116c01b84f10a62308c519400186ee000443141678066144427a4151829a1dc20a1c531006d034e35c8908816b08fc3528d8f064d01ee50680018002034c0a1801705e201ec00080d30a060d6418b84ad094602d400b8291004e0bc40a88503053a005c18d849711ce340c127806306a6223203dcaef00f5050e00080d30a060d6418b84ad0946005c01382f102a201ec2818359062e12b42518017004e340c0a18af707920f2c223833482a316ec681816681a70a444b38001033e000400b8359004e02d40be829112ce0f6c37786f109460a740c38139045a14c417881691b7a034c0f283c9002e0d64377829d1b7a07941b4822d0a620c2415c864b050a054402f81830786224a0a8c027002e0bc41ac86ef053a36f40f286f101a60e542b8863f079e11c419a8d0502a204b40f78cd082d3009c00b83db030e04e40b4418598c2026604c8d7282d3009c1b4801707b60a7437882b9050a07640eb821115be151c0e286b080e3005c1ac8027084201c4205821e816b02d400041678792034e26e840b1ae502d600b802705e2004404688831375000601382f1016a010457480010a62010401a82e701a608fc02f81ae81a711ac11f4001816a010401382f10df208b400040b582ce02d4000816902c2034c4ef80c30a8605bc4924169800206141228439004e0bc44be89d5192a0d7c1198443124a0ccc031805f11de05a4452424582ce14a41228f651149091605a800105e22b440be897d027209720c2c00102ce25f413389de82cf02d4000829102ce009c178822d002a2c7427385bb002207dc061818500be09142a080150656249a122c3391875061645484ef10fd059e0008073011a034e01382f10df225f205ac29112a501366cc81d88003059c069804d0002009c178804115d2143444e8aab00be0e7400889c1002a150c4bc87131d8100060b380d3009a0914000802705e20104574889d136e017c1ce85091a1611341e780b51382150c2b840b592f222741ce82f11572097c05a4001804e0bc40208ae9113a0e74008801512f206144dc825f1382150c00086a70929097e6188b1d0532076c6be8abd137909160698291129105a67538ae882cf2684069c04d13b2059c12285b90082009c1788ae902d2034c44941dd992a2f4c2de823882cf01342dc898d13b20a444b3804102d2009c1788ae9118a0e7429884f10252059c6184169804e144422840d380be11a2026c08d09ca0a4401382f101a6097c0268f8100220054736899b113a25e41ce805f04661c4c34686a502d2076c0ee8e4912b1097e4dd824599122c6c2988c9309e101364b3802705e20234574846b09ca01344cd824511390136013808d066e01346448b1b1936394c2668f0e809b0c7c12f804d197d0cde013808d09ca0cdc6418c891636133464d40d381a639b44dd40d3811a009c17880d30df22632069c29112ce0234069853109e227641a4812918620e740b3ca3303b62af2069c02705e2023457483e9067a11ac27282e70d7a034c2a2816719d6266c2278bfa87d3009c178808d09ca2ba42358337079e0fa2235c06300be21e21f4c02709ca15c417380d30a8a059c1ce845113350f6e17887c886a70d4c5d9838a86532d1c1154291852228320a1c92f028502d64bc89bd1372227411a81dd0d9a1c0203dc50306b20c5c25684a3002e009c17885391a060f2457b83db1ec602d403d429186520a441ac820d0a06061c1f4853509e10fa61ac820d0a06061c4dd801708d6045a194c291065214ac441808d04610ca6148832906d2019451189bb07aa2632194c01706b2306463a84c515d60fa2148c32905e211cc1488539925e2b52295cacd0a6208b44dd447389e22b32194c29113b211cc28682f10652397429585318a8628da295c04105ce28ec1a4432980ca009c194852a88e711cc14885310a6b) (q (ReplayFast.packedGroup 6 0x1a406e800d091d03d610880f514c1003608f835100b630c40ed8131028e285c0ff800d0251051e5958b3b03460d1c0498e7a826304846038834823f047c0468210823f0bcc2c18a8914c101a6484813100d228cc11a80dd0216047c03183a5064e0efc1c584410d4a082c2a1854114ea0aec0ef411f823e2832098ca33023e0af40448482823f2424519811f02621a040c18f3b061104c6241812f80b6231208fc0dd021b043433d82d2821b0b4c61283b51dca120464882991af6188c65540fd95ce28d2070c3791f090376052890881a7238c02e8878814b259c176800180022632040c39f0319000600089fa80d72a547b3882e80af016c02940018002242201fc34d0ca61af401f806b1991000605280330a22000402b8863191233bc0fb80a1079e025c46280810a2a259a02bc1dd192a271c0da8bd306be2f8c32480e100ae34dc2538d5c810332240fd82010a2200cc67781ed12e20b9426c835b07f606cc6288f408003020401985110002034c51b89d91446010408f88c504663cb4515836912ce0a241b1822681a7218c07e80dd118a034c51540fd8a8a3cec4ec80fd14450376288803301b903f60d1834d05ce0c2417586bd0d1e1bac74840d38d8613e40c1408980b622f2040c0d301fa020403d816700b622f40448a1881fb034c2a280330a220004267845081a700cc28880d3006615e42888863118a0376644834919dd034e00b8743053902a629f88d6810714fc437407985562d2200dc481184a12ac0974001803600044c180071bde25fc1ba8511011a001c77386db07ba10643458f708003006c00089fa801f016c03088888003001c6f7800100f2274c03c80071bde23d4007808d1a6a322410084c30c66002c03c80071bde020c06185110151020e062815f0bc901e6046800f0a222ae400082d51106020c47f885700f2283c504805b085622dc04481fe8107002c7738cef011e0d5420c401b931a27ec019801b0422020c2bc89090066144405f84f4810724244fd8033003614446e980830a2200cc6778c89095e33fc07e821101a6141418680dc81fb32240fd82010986144464982e51aae0d743db875e81bb130c64482010c6612bc06e8c8903f60804288803319de3ce40868f8705ca029c147860081a714440198cef07ae322426180d308722c6c7c38ae509bd034e25780d301bb00cc61b896708c624da069cc23047214440198cef1e7204343af85e71f0e37f405385a6817f016c7864083991207ec100821109862f540198c370a2233bc00f8c91147a131c17283fb16ee32a40988083108e118c42140838466020a054c4f500c2254a041c96700c2118c1d18932803727ec04180a9000200cc178816700b6004400d88b6810727ec04180a9800223fa041c08313f502960008a0c810701ec01982f102ce01840088967003e30c460381db0b1e29dc0ff82ea810300cc288824280f300045048a0f08a6215a011c203004601e44c681d503b62bb414281cd0101008e4c6820300462bb40ea80790152076c142802b02b607fc041814703c602fc0408203014a136464584eb03aa076c58e8e6d018a095406e80fd1ac20a0c0cc8279072a05942d4868d1d1a1af423789d88153080c0118aed03aa01e44c681db050a00ac16b81ff02b501e64c6802300f2034c10181d503b62bb414280819ade28ca03cc2030046072456d898d03aa2bb414a8b1d194200ac03c8c7b015235a477581f5040607540ed8aed050a00ac6b7815b03fe020451941ff89e22832040c2030392322c27581d503b62bb414a86631cda2d5401583d9010217dc23c82bf01ba32140c78249111e16aa0fac20303aa32844c681db08be07d47498e0303fd07361018023163a086c0e640d381a6073210dc2e10189034e1018c8b09d62bb414a8ca10cc639b45aa861301a507361018aed052a12940528c8b09d632847368b550c26343c2d282211ac1058e50e85411489049e13689f48243070442e40dd84aa17846b082790b49034e01581ad031e37942d54081872217f4040853c80ff0174024c345063a396a011c6b901a626341018023011a00ac0ec81d500fe04843318c8b1942076c16484eb0a160374093810b05360b6c63f8c81058e07345938c7b00920f840628da701da11143518c5f09b216a42438a3307220e5455e412793f6259c06181628243276415a80d38502263410181d503b6034a03fc203194207540ec802b03c601fc14d82db18fe3204163821b0e7101fe10181d503b204840938c7b00fe0e4215ac023000e103420b82c88453019411442818a6228320e4c4ed1915056e1758aa7057102be25f862c814b0a0413b8d60808f056c59340238d722634052802303922654101802b0a162bb46508046804702944c68023132902964c680a513f624dc0b180af141a14c411984651469058e49b81630cc628d2069c233059502be2878994814b02bc0524023856a080c01584ed15da328456d829b05b60b741618c8102aa008c39c404785360b6c16e8c81058e011a052c20300562c8c0a68ea5014a10141f284d5097e131406980b10ca903de07b867106150d9626e85db06ca14ca1e4c343068a2162123c4d309b2111409b422184f20734357824704422b72134c4d709ba11247b14239847232545ee826917a50f160198511078a08845d743c38a1a) (ReplayFast.packedGroup 6 0x3a0c0d8805d049224944ee8951161e077c373843d057d01b606780b913f6107427b806305e602dc39a8237118a28d433a84b90cd61af403640b79e7602da083c0151e5502e605c89d900c61c7467a83ad072a076c59b8107118904a606984b8817308dc05c88a513ae277c1c4853f03ba0d8c1a582c102de3db44a888ef050a1cb40cb40b980c61c7467a839503b602e40528129145504ce79d84e282531c741ca8cf503b60c5400e82f31e760e5c09481fa819f033c511411394421c7467a83ad072a076c59b80a5062a258c07a8a288223107411b8222821f08dc0318f3b060e0b44173816f14da1bf4525822b050a07640eb81f703b6079c61780b906c60d2c087892512a2352c477410f85e6140c00e871d03f60e540e18253120e30ec11840b9914a02e41ca871c819f04444fd841d18020d0c56786bf0d761af45f0866d0d4e1bf425a823702660dbc5388ef31de23ad4067822b046a1644087824b08b20a9414584350dc21aaa088c9d900c61c7467a820b072a0eb40ed8b37118a28ac18a8a37020f02944b380f589023d1205cc8c3062a232a052c05d087e2a42048c8f913e2122c4f4406380c6283c03181130122029420e8cd7141627cc11b81dd00f6026c509409180c6044c0528cd7141602dc048818d049a340c04d832512550296031819b13a5018e0898cd7003203d405280b913fa28b40d18541006e018c48540b9822603d408340a581ea044c0f48cd7014a28b412b8bc110ca2b4c51240a5812207a466b80190172279c2a080a4820f07a40b089db1dee044207ac113047a089420e839b046e335c4fc80f5013628c42a1810682232d2c0888cc7190e090211ec11319ae089405b80910a8615041268d03146224d4192809a844b066c0898cd713ae08dc2a08106833702e4089c19b1436066c08989d1083a08dc11e81eb04490a46457807b106908f6089819b13a2107450588b703fe0422112c1d7050a088e5a2822b0c0e1a945358ce88337066c51941d183d6051411781750332202c0ea419b918a017c0e888c50226017c219819b006d07ce45880f5106d074611b814583d6363420d4113941a00742dd81130a4e28aa089c01d05de230c2a0839706120b9c00183a5044607ca052c107044a30840524107860e29b46b840f783322cfc0ba40d5849a0cbc19c80f7050a07dc0a281d103ce00ea066c01d02260d5c39b40b7846e107417580b701aa0bec0838667068608f4066409d97520b8c5e284bc8087010c04e428980061afc5c686371d3e27da0f9c05f03e502064e8895113ae22944ef848d01010a0e71983f11b0509e6423827d12a909b641c834b10810986069809884bb034c001425390ca218418a886883e70194445409d803207cc04e8d211b662f944c786c084870bcc5f640bd87fe30ba013c027002a140c7738359066e2dbc39b862908ce387405e417f8a12140c00e82af06ae39945c3873702fe0f2c5e8423999a2335418c41dd8c1214fc6ed82ea833f07740cf4235883a164a113c5cd1b5906fe18c86ef06ce20c207fc1bf01fe2b4a111c87915de2202059c0b31739088632f8a9084371814225812c84231cd44b7420b875e1c720fdc93d121e2bbc4b640b38166200a0fac1a1007d07b623b8d2483bf077c1c741e3882239520efc3a9052107763348a84839b3a545034083810621aa0dcc98712b906d617386bd068a109c17c8261074222f20d9c06300be21f20d6cecb13c9068e020898e831b15041fa418592da14fc4b2416784ae28820aacd9905ca05540a6415f8a3e0df44ae415b98f215f463784db0c3e33a208fcd99023d05362b0832b15e1047e08f81d4825304a4173409d829a07cc3b98be5013a3482052c309168600f200bc017014a21d200dc29900350136154804c829b2f946908d291bad00a60a6802901d1052e1888a4b0931046626a8118828f0aa435b847d05b1050e4188b0c826307840dc8a7e81a702fc069412f8c220752094c34b11ad047e0ec81e105260b92089c50706c9044600e814a821b135412e400195fe000207ac37700f5008e011800081af0f8406b407589ca01d2075cee71efa088c12940bb826a067c11b832c816b135c1e640a98a22143c4ff40a580ba238204ccf3b006d01a6708805b00ad0006000898c80af02a4468400180022422029c4751205003607589028003003400080531dd100360068001063638dc02b88c4802f018402d8886801b003400b805380c6283200bc1ff006d0036000800d002e3cec247401780d20432006c00d0002005c0308966802f005c05a80371e763cd45ee8a22802f000c76e89d8801b2424000800d00a6029405d84fb1066005c01282a1067a1bbc5c1809881770ddc0ff843a814b0f4c031801712ce0e94001830f05421a9436a8667067a10ec2788ebf15f6104c1ca8d9b0705026600b82ef0309014e484800d0002014c0528a0d002e0c6c05d405380020034029801707ce0224774405381ea04bc00680530002009400b8c3705de044426e836718c2026444a411180061b1c01b8017004a07fc79d85f902260e9c1d6883118c211f45508d7b156e0f3c16c8b15051e0cf40d68b7280a702fc02940f594160ff445b40dd87c620c2034c58301e90036484800d00c603740888142801b0034506848f0002014c02d831b1e7638dc462400d8002)))) (q (q (ReplayFast.packedGroup 6 0xcdc113807081032d747328595117d01f600d8501078501ee1d38dad01b9019e280810e80bf160402f81d503ae08140fe828d05ca08ec2ec8ad71966029a02fc5810a02079c097811e807b07544c881fd0079012e14c8ee50902334c09640398b021c741d3801d0a02079407a823b03f100b623f8153052604b2010c021057e055c6cc80aa801b1c741d38095021a33d40f381e115e60074280806706e608ec37786b705ca167c63f85c6801336b40df400380be1214004800300be142400d850105e22ae4290400380be003401c824f0006002403d8ef10972138c28e812113a607d450b400d8012006c03e801d00be00340f48112801b007400680090062006c02f824f00060bc418d81490022030c4ae805d052222e428e82b0801b002400d801d0102160c02f807b000616bc28081130292079c11c804b0a3a017402d895d001a0a640168269043602bc6cf8f7a8097012c02f408180be093c00d8501099e045a03ec5011a0601f202fc003015a2842025c24f0036140408b40038096017c00140638a0208ec0de817480bf121400d80631469000e00d80c90006017c46240038012012c04280810006006c284850105e22ae45458041047e1a9439086d5118628c41ce854303da0e1c1c28965079e035449a8bbb157e032c51740818012012c04280bd000e006c03e85090a020bc455c849b047e1a9400187210daa22944eb89df01020e7c38080d5070e0f3c4928093157e032e1278a7b085a16da05ec01b00fa0524049cbbb13b90216004801b009601f403d81c1186a214203ec01d1cca0d5c0ac8b8708422bdc135844900fa2a7a025c04b19ae021402f804b0012006c0f5836d03ae075414281f715022352042c0850096002400d836d0972289a042c04b001201ec00d81eb06da07540fb80bd0972219a025c039001201ec04980cb0636017c0f988c100be00c404288d100be150415882e70a46093c35e81f70366124c5d58a630096054445684051b622c4a065c0cb0012006c07b813f01fd03de11f86970012006c3418b89027e28ba049c009063603dc02f81f3119a230c2a0809281ef02b407b80ff847e0b9c2a084b9147d03de05680cb03421a0c25b8313049e2502065c00900f6048401b40ad810a0022049c353110102161788cc10035019e2c0850102f604a425e4009801200e6064801a8013002401c89f480c714042c085070b3a16ea01cc109003600e40598009024e3d944594039801222c402f80370a862802004c109003614040318123001202cc01c88bd00ce005405b80ff01ea021402d8902810b006c704814902c60c22033c1ff033500e600d8109001202cc09180630a0222f401c8015016e03d4033805b001a060a033ce090d7e05fa01cc8bd0072017402d814b1de6257434b82e7163a0a646188121001a07dc0f38c2f1a9624b201cc3c90c6e22f41d08a188013048c031801b00ce00e4065824f0b7600245738a1c807307ac00d850102fa00e40e8815f0b7607544c881fd002a00f616f81cb1be900e60f5801b0a0216ec0eb81d5002a0a140fb81d11d06285c01e885d0c9e30bc1b080390d2e02b404983cf03ea021443b403d80361404184803d0d4e03da033c0630262065c00d80630246063408584cf0a020c2432586a700ce005425880b715a603fc5bd816f03ce250c49882e5029e0a4c01d406780c604c4091810b099e019c0cdca0b03c6215a033c2e70d7a1b1441a8345195a06d459e8ea905f60fb42488067096a10542684197972225720c6c4cf03070b9c35e88b702ff282c7698a0882971af41e482f9117a0e8450a81f510b504c626783f8821f0054087412380c604244e940638246231400d850100c502ce0f580b300a904be11d81298bb21bb2091ca2b0a4e048c00d854117820b9c17484e311821af4379833f1191048e4558109821200742dd8a2a8227006c28082968213042450640f581ea07847498176821f12c405b80f581ea01360f3804c8213149c46240f5825e05ea05bc1bb174502760f584fd00f600740bf8825013a2c4a036c4b1002a07540eb8ccd1e4605ea031c05f03a1006e0be8063003600640f48d0318960754272806d129e08245e283f280db018c00d8d03011a07a40ea8c4b05e605f407a8063003607a468184f700da07540fb8cf5016d01b6031801b03d2340c0be82f318960754046806d01eb36141048bc5036d01b6031801b03d2346c1428cf503060b0479d809b13b1006e031817d00da006c06bc4fd03d607540eb80cd03fa253c1c980c708da31ca00dc01b146503360ea81d7058a08241098a7e804f0e4c1ef84c914d2035c0918488803701b403182f3004e13dc0988703019a031c46289d9008203d479d8735003604a451a40f585ce0d2c14140cd89ee0334151402780c601b40138237118a276420e8041069e03d479d801b0212034c4cf819f07422592084c41d1a7a0eac1ca8a3505fa093c2f940f582120bec510834d10c1009e03680630a06009c07a810f09920c34069814b1469043e79d807704ba0c2207ac0630e3a33d446283ad166e0bd407a810f0225033e14c8ee509022c740538219040a32aa05cc27f02e902de4fe8a2513b6219413e881e80db28cc031817d019e13dc098806d041607ac0ea81d715a60b1414282090222075c14281d503ee229411b841b0c76) (q (ReplayFast.packedGroup 6 0x331c789862f0136214a042cc7d0109013663e82f3003a33d438e83a7075a00440478c63009a01b41548d1280db0bcc00e80110a0634d457982db034e2d3c7a78cb114c209c413d80c501da057468c806c809b31f40268119040631ec0d38b1d059a063a047c1a900fa0dfc658820304e2329a045c071137601ee001805080e301cc03d8070810b0204689407b80e601ec03e886281030a3c662407d8c5e0dfc681800080f701cc03d8c7d1cda080c57681d503d601340908ca71c1a332a03dc07300e3000c03884e1109d01d6013897680e72634039802680e338bc4e2404f9a3e06a400a80250482000413d8271194e296460a804f1e7e33fc04f845d1dca2052036c4d308fa2e3a035ccf50e3a076c1ca80a480d3000c03480031bba01ac4d189a5133a174411b832880d7000c4de800300d6252c44f8111046e1c144e1406b8686356a034c947132e26a44d789ad113208dc035406780a2018e013897a80bf30942408ee505322c7461884cd0aad015e1c88d27071d012e73c8390807f160474d403d82820dec2a5403997e2061c1db8dd717ca127c04581f101620282013c1610043008c4dd401b9dce03ac6c08dad0439003600688df00b62212006c05d0be10026039898d0007006c0648003001207ac0eb8285003614040ea800d02fa0b14016804b007208241098175045e0bcc660822b0d42292c35281f700da06c40a2818104da068401f400d8006006c004800d018214040f581d503ae018c0be82c504c601b467a8d8b125e3a0c01082670412039c66d8575049e05d46868565045e0ea42cd81450a760dc462988dd00b60452010c00302fa006c004800d018207ac28081d503ae018c162826300da33d449781fd1b3218442bf8df5051a33a42b2852f076618642128e8d1b6e135471e80ed0272039a006c01b000600240be81eb03aa075c1628501004200340cc8df502ea08ec01382e4801b00240f580210036000c280806d001a039c1278cf500ae07540fb81810d2e08fc136803d007f233c02d8912807b00fc13e88b4801b000c00481eb19ea006c280806d02fa00b401080571d0607540eb82c503ee362c497803d03fa07bc172823b02ea066413f82731e16039c0c0824f022a1a5c49f800d1089015e073824f13b9008600d8003001205f401681eb03aa075c16282850a0201b401082090426085c0ba8d0d045e0e5402b822b0d4a1af45c689f7120a09144604057803600240be81eb03ae0a140ea81f70a0201b467a814504561a845258181101e016c4788c2f1075012e0f581d503ae0b146c585010a12031c0318cef0602099c1048cdb102215d41ad8536807314040f5806d03ae0e4c69e803d024a0ea46318d6a805b07ac67a81d703aa0e042c3821704763c8a013c513042e046c12140218182160428081eb00da33d40ea803d03fa1b9c0f786df047617642d48175084a3a3413984d5043d00360fa823e8013000c00680090036009c020834f118a00842c1810514c2019c1d08a35144612844314021801a0082013c003001a002400d802d004e160c530803900be27b2013c02d00060034004801b004e06b402584e30121012e4a780c71a7a20ac6fe83cd09ba01d2013c0030012006c280801d0e3a01c47738c63004e00340408cf503b60e54025824f0cea12e41a5891100d20ac441f404b90da0b3c48c402d8006002400d802d115600e62618501003a3b9c042402d80ae00e4006c00300fa00260018009001a012c01680cf116227fc2608954805b012c004800d00060bcc684801b0a02033c4e788b313f225541d0805d014a00b4144404b918a01ec0018009001a033c0258067945e13044b2404b80361404001804b00f623141d0806700ba029425c804903b601b4433406780f6012c0018009001a033c00d896b0cea12e413c806701a501ee51588c500960e84006800305e6342400d85010012033c03d806d00ce076c06980a51dbe258a03dc3a1051201744b3404b80122762006c133009600344ff404b801a012c047807b012619d451d818509c5024e04c805d12d501ee099808f001a2914001817d00f60cc40958867020e04e2047c009001a06b4271800913d901ee29f8a4880bf19d41b189528097003402b803989c62322006c00305e6006c57380391406000c00d800900720034280804b00be27e44e78955039a0e84173865f0d7a2a440168b8c80970734173834b11f500e6006800305e6006c57380090072012c02f8a2102060fe402e8962809728840818ef507f100e600180391e762e6a01cc009035a00341fc805d00b6254c001801b00be23d2016c1db00d9003645880030036002400680030036015c1798ae700120e541c783cf119a0504455400d80ae0bcc57388cd0a9622aa004c003003605f4004800d00433cec2718a34801b33d40f0871d003a0bcc2808ab90a262e940a3807a8013000c00d817d0b021c7467a8395074e076c6a68021118a00340258009014a255c001801b0a020bcc1088849083e239a006c0030e3a0e9c67a817d003600842c08d4d03ce07846bf801d001a025405b810d05ca20c40168260801333d40f381e10e3a0e9c00e8501016e1adc15485ff0e660022010ccf503ce078438e83ad074e16046bf801d0072003404a80b7021a0b940108830810b023c6d68d8880e33b9c3788b6f06b2) (ReplayFast.packedGroup 6 0x840dc40098012000c02280390782006c025898c8013002400d826e8013008c017801d0356002402280390772004c01a8e2b095224bc41285a105660c5c3d9837304b6314a004c04509f6006c0188009007e09bc0118f691bf20f1425481eb104a165c63c403f803600840228039001206e41e0803f0006018c4c94009801201141778027009e01541de897a80ab0834011404f804e011401c82ff0606015402780231c5220940b58060809f25ec00d809d0089012e031803f80ca2e4201cc01b008a00a401c826f01e2008a01cc07306820112014c003045a007e140801b808a006c0d78045003614b40148021003e004c01a8045005201a401c801b0a5a008403b898d01a6018c013401f808a01a401c8013003e2634348803f0026255c13e8952807f2634031804500d200e401f805d116500fe02280690072004c4c6869100c609f403e401f80da004a00dc071008a00a403480390042004c01a801f007e006c02283af00ae136c025403f808a01c401480690072004c01a801f18b60f3c6c083af09f6019c0038005004201dc0b4814308aa013c4c68247029a04dc0138d01007e07dc216819d18160c847994071808a00a403480390042004c01a820b03d601c403b830080d3011404c802280cf00a4010804500721364009803500d201dc0338071802600d400f800300db25344d588a100fe2682034c045007213640098035060207ac00f8067875e012a031c29f0025013e02283911486012a014c07b008a009c02781eb0051013e0108063008a131c0ea81d7058a0a1403384fd041600b406b80cd094a01ac027825904e609c4626806880d709ec05c404f83aa0114031807b0042075c03384fd1b1600b406681fd04163774214892f002603bc07480a31ed60e3c5508c970bf617dc3fe8b1f012a2b1c292804e80c700840228023005e021449781eb04aa345c0ea8203041d018602284fd199e05ec5468bc50482185c049405b840e071a021c2b7008900a6011807b12f5008601480210086076c02d806102c900a602d8013033a0086014802080c31a1c525818103ee022a02dc0291319010e01481d503ee263400980d9004d00a60228029008607ac7974043805201840228043000613f40f781eb023e075c66d88a1050a05d4117841b00b623b2030c003008a07ac024cc3104dd00a6022804904e609fc01481a705c60b6c25d4029818600a2027c8011051012602284fd0186362c0f58c3102ea08ec138827b1e1601140f584fd01320332022c1ff1e76013c0118085034e011402f8b1d053212047728c25063e0852022c045009e008c79d81ff010a069c16d8013006a0184024802f04aa0c7c0368c2b032a063c10c84e508fa11e47a5806309ba0f3402b4063888a03cc0ae8007086e05e2030c045009e008c79d808505be31f4009803500a300640f48d1b16922b04744404992ce01440ff8063071e100c027802308020cec79d84dd0ebe004c01a805900c2017402489cf05120e844fc4063802600d40ff804f0046014402c8da5072a236c20384090676259c030805d00920a244e7404980ba07fc027802300b23694238804500260124493838d11dd018602288b310f607fc027802300b2004c030804913b1016626e84d710621c72028cf3b03fe013c0118045002601441c78aa1072a11e41e68cf503b6016444582cf11c501660ff82f3009e3cec01185031a6a021400e8b4f008a016443c8061061629b446388c916b6220202cc04f004601ac0ff4051808a013c0118f3b03fe02140d382df00260f3c03884e50a0613dc28083f70106381475e8051027a10a413b81f700c6016404b8911026a023c71988f4811f206c40b85191031020e027802300e2140c0228f3b03fe00cc0284071809e008c03880050066338402780231e7607fc0428b4f008a0b7c009803500ae0fac02883ad156213542658cf70e6e06441b9407183fe013c0118f3b010a0f3c022801300da014464481f700c6016404b890880b3011443d804f191207dc02c888080c7004c03180971119018e02288e680a33ac410c4045809e008c79d81ff010a069c16d8013006a39b4101802b1a062c746b082550ffe01146b4404f937607fc00180511e7500561a280e11cb5004e00a8013009e023c13740158026008c03181eb09fa30440384013809e004c00a80230132340c3178082802b013c0478f070072004e0098015011e213a009c09f0122004a04fc015011e013c7834015809e008c04c8083000306a4317837f002a05e400082710406358204ccc7d03d613f40ea81d7197a02542bf81a702ea08ec0ad409589fa07ac049cc7119d1024600a852c8107013c041408f8006004e00980639d2e0242009c063131a023c011801300721b4c048830b14da13ca009c98d004e26340098ed9126d004e048853f011e008c0278093007221ac0c280131e55024e031898d011e242417988c500b6120c1ea84b9146603f45114091809e28da031c063011f013c140408b9ace0762031c98d0046218c031804f146e3cec01c8233118a022c19a896681173b6449b823305e607bc3738d4b15860a1423f8d631aca05a435081db01f6292c0ea881d146901f602e88aa80e3013c072885c809f022c011808b00e2021416f809110c6005403e862f011e02dc6658631009d02460458071010a))) (q (ReplayFast.packedGroup 6 0x144dd800705b60b7c663829b15da057a000c0051376001c04282db034e003460b800102be00ac75c82031ac209546b48db109ae1014023400d93760b7c0028c7d000e39b4317805102bd00164dd8c7d00223ae400a8005004a00345a4813b002e1ecc0b9822f03ae00761428026802f080436b400d9376004475c800c802b26ec008801509ca3cbc0eb81a7050a010a00ac9bb0022005416f8e050492007c0eb401593763cbc008c9bb0022080c0e4800302da3584124801f03b100460f4800d800e11ac04489028007000c56d400b80060042003c9bb0006002c0118007006200044fd8863118a00e401089d90cc21c7467a801d072a076c5d68b411211002e00380230c6200540248908800f000c01184e5001a001c16f81a70016005c01986db191230ac3b984cd0076092400fc2850051005e011862f0a0613dc4fd89d9002e00e442f401b80563ae40b681e715c5002e16f802f0015005600180330ee6322436d8511000e0b7c00a801f099a073c01d40158a2200cc16f800b84aa3812004cd130045001e78d828d1a25000e0048007049a00b44c68003000f26ec011800702fa0052003c023007e00f400489ff006a001c14281a71a25001e0118009011a002c003817702f208bc00d8037015100fe0058007011a31f401f817b196a31f4287891c807b00f402089d8807b008c00480d1018a38a40d38056802b023400580071376005401e817b02f2069401fc50f00a900f6287800b001203440628d511e5e006e0b581950316064a00ac9bb00a626ec00a82490016001c0d58a3510c600246358a22802b0024068831b0732006c080801480370024068831b0732023400381791e0a005651a8251085e234c40940098012004e0018014801326ec0048937004603e400985111c52006c01083231211004e00989fa8037008c029808d04062c8469780e30f660ccc1e382a71c49004e00489370046030c18d803f0026071400d8045009200f40258aed11c9011600d8937001200fc18d8013008a012e01180070186012467a871d03b60e5401e8d1315da2d3c18a8916807b008c02c8cf503ce014c01e871d18fa33b457980c3011a001c14d82c705b631fc02d80ed00de012a022c01300120c6c01f803d038a008c67a871d03b60e5405288d0803724dc004803f0636004c01e8023018633d438e81db072a25d400d822111ad004e0098a0c807f24dc011800b002600240618045007e2572022c00f00ba008c046800b000e16ec018804d116d004e00980f8807f0714789804c80130024022803f009e00e4431404f80a6008a01fc045008227ea004c0450082008c0058007035616ec029800913ee27cc4fc8f310d9100260118053000e16ec00581ab0012217c0b38a088013008c0058007035616ec04680091a0600fa022c045126e008c061804f0092273431888f4809f24dc04680231a06030c0274045926e008c061808d06360114681804f801e1234114895c808b008c02980070b76002c061808d006201140d38255009e080c0c74045804631f40428045040632840aa40098036002411f4053811a014c000403d80460c1401e405799ea079c78d402d846600b202ac1e7123900f6046800b000e0ec42598287007a1c8c200811d1b29014e0d48c16809f034c007404b9bb239c2024c00d1a0602fc00740458432097c1c78489093a02d2006c0df02e2005c4fd800d0c5e39b404680330db632243b98863118a0d24484400d800600344d38049008a000c280834300363aec17b4049800613dc4db40458a06000c4cd400d8006140c4d0800d011a0d3c272894f01360112006c00309ca253c006404583d20c02021c175045e009a01ec3bb010e103c2564027804e08aa004c009007900fe00481828073002409540378012119201ac00908c100b600480da8053002415c40278012145a010c0090611007e0d38d5102e90036006800e80370024173401780122e6a00ac98d0012123a009c0091599003e01b8009808a00240098021004631f427e81eb002e069c0eb81751c1a30ac4fd4009801e00540098021001e0024022802303d630c475c8017034e115c58981f7124e254c33b88f4802f31f40408026802714c4007c01b008a007c007801712ee13f468181eb1136004c02e804912b9004e00f800f002e006c4bb801b008a07ac1378c3112ba004c4cc80430071004e02281eb0036004c0048921061e199c18886510e1d005e0078017008a008c0f58eb909fa340c0af8c310112014a013cc7d03a632e46884017808a008c0f584fd18fa07540eb8201050a32f404a82ad0f6605d4117841a801f002402282f3004201a40118c7d1cea017c263808509fa082c0f581a703ae075475c8175005a0a1465e822f04ca1a4c04a85f715420e441e7839508360114009801716fa003c08888fc8043006c4dd401f804e006e001898d1db2002449b4015802a09d40094015802a004a004c03f0052006c00f80750052007c01a801b04de00fc010895d0012011427e8d03016600e64da841d008a13f468180bb1135007e0118039003d00fe00d828100e600a4004801b0042011427e8d03016600e401a88a1129a0f444e44039808a13f40f58d8b125e008463e81d503ae080c040825500d6083a01ac009134100c668180228013002400e85bb0089002603980090036) (q (ReplayFast.packedGroup 1 0x34004815f03d2006403c8990800726ec00181e90032305c1e3836b045e002c0c4801d1c49000e4dd8011000a31f4003815f0392006c00140118002) (ReplayFast.packedGroup 0 0x4c00789bb004626ec0038c7d000a00040018e6d0c5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22934 : (runProg 6 (evenMask 217) (s22934,get4 s22934 0) p22934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h41 h50 h51 h55 h57 h69 h74 h85 h89 h105 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6637 u41 41) u55 55) u105 105) u119 119)
  have u80 := (R (R (R (R Z6638 u41 41) u55 55) u105 105) u119 119)
  have u64 := (R (R (R (R Z6639 u41 41) u55 55) u105 105) u119 119)
  have u128 := (R (R (R (R Z6640 u41 41) u55 55) u105 105) u119 119)
  have u25 := (R (R (R (R (R Z7714 u41 41) u55 55) u89 89) u105 105) u119 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s22934 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4792,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 Z1185 85),(R (R Z7781 u41 41) u105 105),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u112 Z2061 112),(R Z3155 u117 117)⟩,⟨⟨Z292,(R (R Z6925 u41 41) u105 105),Z292,Z292⟩,(R u96 Z1457 96),Z2341,Z3452⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z7146,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z1750,(R u113 Z2557 113),Z3793⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7532 u41 41) u105 105),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z1892,(R u113 Z2921 113),Z4243⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5330,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1245 96),(R (R Z7818 u41 41) u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2176,(R Z3208 u128 128)⟩,⟨⟨Z336,(R (R Z6967 u55 55) u119 119),Z336,Z336⟩,(R u32 Z1523 32),(R u112 Z2378 112),Z3555⟩,⟨⟨Z656,Z7324,Z656,Z656⟩,(R (R Z1791 u3 3) u51 51),(R (R Z2652 u50 50) u51 51),Z3857⟩,⟨⟨Z999,(R (R Z7593 u55 55) u119 119),Z999,Z999⟩,Z1943,Z2991,Z4359⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6746,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7839 u55 55) u119 119),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2233,Z3323⟩,⟨⟨(R Z405 u80 80),(R (R Z7016 u41 41) u105 105),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u32 Z1582 32),(R u112 Z2430 112),Z3642⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z7390,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,Z1820,(R u49 Z2687 49),Z3987⟩,⟨⟨Z1035,(R (R Z7617 u41 41) u105 105),Z1035,Z1035⟩,Z1969,Z3044,Z4483⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z6864 u41 41) u105 105),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1407 u89 89),(R u112 Z2275 112),Z3380⟩,⟨⟨Z548,Z7072,Z548,Z548⟩,(R u96 Z1649 96),(R u49 Z2500 49),Z3719⟩,⟨⟨Z883,Z7466,Z883,Z883⟩,Z1856,Z2780,Z4107⟩,⟨⟨(R u85 Z1122 85),Z7754,(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2018,Z3094,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u119 119),(R (R Z7797 u41 41) u105 105),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u112 Z2070 112),Z3163⟩,⟨⟨(R Z296 u69 69),Z6937,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u25 Z1485 25),(R Z2346 u105 105),Z3491⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R (R (R Z7154 u41 41) u55 55) u105 105) u119 119),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,Z1755,(R u113 Z2604 113),Z3813⟩,⟨⟨Z968,(R (R Z7546 u41 41) u105 105),Z968,Z968⟩,Z1897,Z2946,Z4267⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5375,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R Z7822 u41 41) u105 105),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,(R (R Z2186 u74 74) u105 105),Z3249⟩,⟨⟨(R Z349 u69 69),Z6996,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1547 96),(R u112 Z2388 112),Z3589⟩,⟨⟨(R Z665 u69 69),(R (R Z7363 u41 41) u105 105),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1799,Z2669,Z3866⟩,⟨⟨Z1018,Z7599,Z1018,Z1018⟩,Z1953,Z2996,Z4387⟩⟩,⟨⟨⟨Z184,(R (R Z6789 u55 55) u119 119),Z184,Z184⟩,⟨Z1360,(R (R Z7851 u55 55) u119 119),Z1360,Z1360⟩,(R Z2238 u105 105),Z3327⟩,⟨⟨(R u10 Z475 10),(R (R Z7020 u41 41) u105 105),(R u10 Z475 10),(R u10 Z475 10)⟩,(R u96 Z1602 96),(R u112 Z2434 112),Z3654⟩,⟨⟨Z738,(R (R Z7416 u41 41) u105 105),Z738,Z738⟩,Z1830,Z2742,Z4015⟩,⟨⟨Z1039,(R (R Z7627 u55 55) u119 119),Z1039,Z1039⟩,Z1974,Z3049,Z4575⟩⟩,⟨⟨⟨Z247,(R (R Z6868 u41 41) u105 105),Z247,Z247⟩,(R Z1412 u89 89),(R u112 Z2285 112),Z3417⟩,⟨⟨Z559,Z7079,Z559,Z559⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2509 113),Z3759⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7471 u41 41) u105 105),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1860,(R Z2784 u117 117),Z4139⟩,⟨⟨(R u85 Z1127 85),Z7761,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z2027 u119 119),(R Z3104 u128 128),Z4688⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4979,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u96 Z1229 96),(R (R Z7801 u41 41) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2076 112),(R Z3182 u64 64)⟩,⟨⟨Z302,Z6944,Z302,Z302⟩,Z1502,(R u48 Z2359 48),Z3498⟩,⟨⟨Z628,(R (R Z7159 u55 55) u119 119),Z628,Z628⟩,Z1759,(R u113 Z2617 113),Z3828⟩,⟨⟨(R Z984 u81 81),(R (R Z7550 u41 41) u105 105),(R Z984 u81 81),(R Z984 u81 81)⟩,(R (R Z1922 u69 69) u117 117),(R (R Z2970 u50 50) u57 57),Z4299⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6721,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u25 Z1312 25),(R (R Z7826 u41 41) u105 105),(R u25 Z1312 25),(R u25 Z1312 25)⟩,(R Z2210 u41 41),(R (R Z3261 u119 119) u128 128)⟩,⟨⟨Z380,(R (R Z7002 u41 41) u105 105),Z380,Z380⟩,(R u96 Z1557 96),(R u48 Z2402 48),Z3616⟩,⟨⟨(R Z670 u69 69),Z7375,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1810,Z2673,Z3875⟩,⟨⟨Z1023,(R (R Z7605 u41 41) u105 105),Z1023,Z1023⟩,Z1957,Z3005,Z4419⟩⟩,⟨⟨⟨Z189,(R (R Z6841 u41 41) u105 105),Z189,Z189⟩,(R u25 Z1376 25),(R u48 Z2243 48),Z3352⟩,⟨⟨Z512,(R (R Z7027 u55 55) u119 119),Z512,Z512⟩,(R u96 Z1606 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3665⟩,⟨⟨Z765,(R (R Z7446 u41 41) u105 105),Z765,Z765⟩,Z1843,Z2749,Z4031⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z7741 u41 41) u105 105),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z1988,Z3054,Z4615⟩⟩,⟨⟨⟨Z263,Z6886,Z263,Z263⟩,(R u96 Z1440 96),Z2295,Z3427⟩,⟨⟨Z563,Z7131,Z563,Z563⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2549 113),Z3763⟩,⟨⟨Z927,Z7476,Z927,Z927⟩,Z1866,(R Z2866 u64 64),Z4168⟩,⟨⟨(R u85 Z1131 85),Z7768,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u48 Z2038 48),Z3114,Z4715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5174,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1238 96),(R (R Z7808 u55 55) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u10 Z2154 10),Z3202⟩,⟨⟨(R Z326 u3 3),Z6962,(R Z326 u3 3),(R Z326 u3 3)⟩,(R u85 Z1512 85),(R u48 Z2364 48),Z3506⟩,⟨⟨Z648,(R (R Z7168 u55 55) u119 119),Z648,Z648⟩,Z1763,Z2646,Z3849⟩,⟨⟨Z989,Z7589,Z989,Z989⟩,Z1929,Z2984,Z4331⟩⟩,⟨⟨⟨Z159,Z6729,Z159,Z159⟩,⟨(R u10 Z1327 10),(R (R Z7830 u41 41) u105 105),(R u10 Z1327 10),(R u10 Z1327 10)⟩,Z2223,Z3319⟩,⟨⟨(R Z400 u80 80),Z7010,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1561 96),(R u48 Z2409 48),Z3635⟩,⟨⟨(R Z695 u16 16),(R (R Z7380 u41 41) u105 105),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1815,Z2678,Z3881⟩,⟨⟨Z1028,(R (R Z7613 u41 41) u105 105),Z1028,Z1028⟩,Z1962,Z3031,Z4459⟩⟩,⟨⟨⟨Z193,Z6857,Z193,Z193⟩,Z1396,(R u48 Z2261 48),Z3372⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z7062,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R u96 Z1643 96),(R u112 Z2477 112),Z3675⟩,⟨⟨(R Z772 u80 80),(R (R Z7461 u41 41) u105 105),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1848,(R Z2757 u50 50),Z4047⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R (R (R Z7750 u41 41) u55 55) u105 105) u119 119),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z2007,Z3082,Z4639⟩⟩,⟨⟨⟨Z285,(R (R Z6894 u41 41) u105 105),Z285,Z285⟩,(R u96 Z1450 96),Z2329,Z3436⟩,⟨⟨(R Z590 u16 16),Z7135,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1735 u2 2) u50 50),(R u113 Z2553 113),Z3769⟩,⟨⟨(R Z933 u81 81),(R (R Z7494 u41 41) u105 105),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1874,(R (R Z2888 u119 119) u128 128),Z4203⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R (R Z7777 u41 41) u105 105),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,(R u48 Z2047 48),Z3147,Z4731⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4816,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u85 Z1186 85),(R (R Z7783 u55 55) u119 119),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u112 Z2064 112),(R Z3156 u117 117)⟩,⟨⟨Z293,Z6930,Z293,Z293⟩,(R u96 Z1458 96),(R Z2342 u105 105),Z3456⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R (R Z7148 u55 55) u119 119),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z1751,(R u113 Z2558 113),Z3799⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7535 u55 55) u119 119),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z1893,(R u113 Z2924 113),Z4255⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5343,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 Z1247 96),(R (R (R (R Z7819 u41 41) u55 55) u105 105) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2179,(R Z3210 u128 128)⟩,⟨⟨Z346,Z6993,Z346,Z346⟩,(R u32 Z1531 32),(R u112 Z2385 112),Z3559⟩,⟨⟨Z657,(R (R Z7325 u41 41) u105 105),Z657,Z657⟩,Z1796,Z2659,Z3859⟩,⟨⟨Z1005,Z7594,Z1005,Z1005⟩,Z1946,Z2993,Z4363⟩⟩,⟨⟨⟨Z173,(R (R Z6772 u41 41) u105 105),Z173,Z173⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7843 u55 55) u119 119),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2235,Z3324⟩,⟨⟨(R u65 Z443 65),(R (R Z7017 u41 41) u105 105),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1599 96),(R u112 Z2431 112),Z3644⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z7394 u55 55) u119 119),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z1821,(R u49 Z2698 49),Z3991⟩,⟨⟨Z1036,Z7618,Z1036,Z1036⟩,Z1970,Z3046,Z4499⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R (R Z6865 u41 41) u55 55) u105 105) u119 119),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1408 u89 89),(R u112 Z2279 112),Z3384⟩,⟨⟨Z550,(R (R Z7075 u41 41) u105 105),Z550,Z550⟩,(R u96 Z1652 96),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3721⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z7468 u41 41) u105 105),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z1857,(R Z2781 u117 117),Z4111⟩,⟨⟨(R u85 Z1124 85),Z7756,(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2021,(R Z3099 u128 128),Z4671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4938,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1212 32),(R (R Z7798 u41 41) u105 105),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2071 112),Z3166⟩,⟨⟨(R Z297 u69 69),(R (R Z6939 u41 41) u105 105),(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1490 u21 21),(R Z2347 u105 105),Z3493⟩,⟨⟨Z618,(R (R Z7155 u41 41) u105 105),Z618,Z618⟩,Z1756,(R u113 Z2605 113),Z3816⟩,⟨⟨Z979,(R (R Z7547 u41 41) u105 105),Z979,Z979⟩,Z1899,Z2959,Z4275⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5474,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R (R (R Z7823 u41 41) u55 55) u105 105) u119 119),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,(R (R Z2187 u74 74) u105 105),Z3250⟩,⟨⟨(R Z352 u69 69),(R (R Z6997 u55 55) u119 119),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1548 96),(R u112 Z2389 112),Z3593⟩,⟨⟨(R Z666 u69 69),(R (R Z7370 u41 41) u105 105),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1800,Z2670,Z3868⟩,⟨⟨Z1019,(R (R Z7601 u55 55) u119 119),Z1019,Z1019⟩,Z1954,Z2997,Z4399⟩⟩,⟨⟨⟨Z186,(R (R Z6799 u41 41) u105 105),Z186,Z186⟩,(R u25 Z1371 25),(R Z2239 u105 105),Z3328⟩,⟨⟨(R u10 Z478 10),(R (R Z7021 u41 41) u105 105),(R u10 Z478 10),(R u10 Z478 10)⟩,(R u96 Z1603 96),(R u112 Z2435 112),Z3656⟩,⟨⟨Z739,Z7417,Z739,Z739⟩,Z1832,Z2743,Z4019⟩,⟨⟨Z1040,(R (R Z7629 u55 55) u119 119),Z1040,Z1040⟩,Z1975,Z3050,Z4579⟩⟩,⟨⟨⟨Z251,(R (R Z6874 u55 55) u119 119),Z251,Z251⟩,(R u32 Z1420 32),(R u112 Z2286 112),Z3418⟩,⟨⟨Z560,(R (R Z7088 u41 41) u105 105),Z560,Z560⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2512 113),Z3760⟩,⟨⟨Z920,(R (R Z7472 u41 41) u105 105),Z920,Z920⟩,Z1863,(R Z2785 u117 117),Z4159⟩,⟨⟨(R u85 Z1128 85),Z7762,(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R Z2028 u119 119),Z3105,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4996,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1232 96),(R (R Z7802 u41 41) u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2136,Z3189⟩,⟨⟨Z304,(R (R Z6952 u41 41) u105 105),Z304,Z304⟩,(R u85 Z1506 85),(R u48 Z2360 48),Z3500⟩,⟨⟨(R Z639 u9 9),Z7161,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1760,(R Z2626 u119 119),Z3830⟩,⟨⟨(R Z985 u81 81),(R (R Z7551 u41 41) u105 105),(R Z985 u81 81),(R Z985 u81 81)⟩,(R (R Z1923 u69 69) u117 117),(R (R Z2971 u50 50) u57 57),Z4303⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u25 (R u10 Z1315 10) 25),(R (R (R (R Z7827 u41 41) u55 55) u105 105) u119 119),(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,(R Z2211 u41 41),(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z382,(R (R Z7005 u55 55) u119 119),Z382,Z382⟩,(R u96 Z1558 96),(R u48 Z2404 48),Z3620⟩,⟨⟨Z671,(R (R Z7377 u41 41) u105 105),Z671,Z671⟩,Z1812,Z2675,Z3877⟩,⟨⟨Z1024,(R (R Z7608 u55 55) u119 119),Z1024,Z1024⟩,Z1958,Z3018,Z4443⟩⟩,⟨⟨⟨Z190,(R (R Z6844 u55 55) u119 119),Z190,Z190⟩,Z1380,(R u48 Z2247 48),Z3357⟩,⟨⟨Z518,(R (R Z7031 u55 55) u119 119),Z518,Z518⟩,(R u96 Z1607 96),(R u112 Z2472 112),Z3668⟩,⟨⟨Z766,(R (R Z7449 u55 55) u119 119),Z766,Z766⟩,Z1845,Z2750,Z4035⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z7744 u55 55) u119 119),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,Z1990,(R Z3077 u64 64),Z4623⟩⟩,⟨⟨⟨(R Z269 u2 2),Z6888,(R Z269 u2 2),(R Z269 u2 2)⟩,(R u96 Z1444 96),Z2304,Z3430⟩,⟨⟨Z564,Z7132,Z564,Z564⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2550 113),Z3764⟩,⟨⟨(R Z930 u81 81),(R (R Z7484 u55 55) u119 119),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1869,Z2878,Z4175⟩,⟨⟨Z1140,(R (R Z7769 u41 41) u105 105),Z1140,Z1140⟩,(R u48 Z2039 48),Z3121,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5175,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1241 96),(R (R Z7812 u55 55) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u10 Z2155 10),(R Z3205 u128 128)⟩,⟨⟨Z332,Z6963,Z332,Z332⟩,(R Z1515 u89 89),(R u112 Z2375 112),Z3531⟩,⟨⟨Z650,(R (R Z7169 u55 55) u119 119),Z650,Z650⟩,Z1765,Z2647,Z3853⟩,⟨⟨Z990,(R (R Z7590 u41 41) u105 105),Z990,Z990⟩,Z1930,Z2985,Z4335⟩⟩,⟨⟨⟨Z160,Z6738,Z160,Z160⟩,⟨Z1348,(R (R Z7831 u41 41) u105 105),Z1348,Z1348⟩,Z2224,Z3320⟩,⟨⟨(R Z401 u80 80),Z7011,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u32 Z1573 32),(R u48 Z2410 48),Z3637⟩,⟨⟨Z705,(R (R Z7381 u41 41) u105 105),Z705,Z705⟩,Z1817,Z2679,Z3885⟩,⟨⟨Z1029,(R (R (R (R Z7614 u41 41) u55 55) u105 105) u119 119),Z1029,Z1029⟩,Z1963,Z3032,Z4463⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6858,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1403,(R u112 Z2269 112),Z3375⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7064 u55 55) u119 119),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u96 Z1644 96),(R u112 Z2478 112),Z3684⟩,⟨⟨(R Z773 u80 80),Z7462,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1852,(R Z2759 u50 50),Z4059⟩,⟨⟨Z1095,(R (R Z7751 u41 41) u105 105),Z1095,Z1095⟩,Z2010,Z3086,Z4643⟩⟩,⟨⟨⟨Z287,(R (R Z6897 u55 55) u119 119),Z287,Z287⟩,(R u96 Z1451 96),Z2330,Z3437⟩,⟨⟨Z600,(R (R Z7138 u41 41) u105 105),Z600,Z600⟩,(R (R Z1736 u2 2) u50 50),(R u113 Z2554 113),Z3771⟩,⟨⟨(R Z934 u81 81),(R (R Z7497 u55 55) u119 119),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1875,(R (R Z2890 u119 119) u128 128),Z4227⟩,⟨⟨(R u85 Z1175 85),(R (R (R (R Z7778 u41 41) u55 55) u105 105) u119 119),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u48 Z2048 48),Z3150,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1188 85),(R (R Z7787 u55 55) u119 119),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u112 Z2065 112),(R Z3157 u117 117)⟩,⟨⟨(R Z294 u69 69),Z6933,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1466,(R Z2343 u105 105),Z3488⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z7152 u41 41) u105 105),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z1752,Z2574,Z3800⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7539 u41 41) u105 105),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z1894,(R u113 Z2930 113),Z4259⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5345,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u25 Z1255 25),(R (R Z7820 u41 41) u105 105),(R u25 Z1255 25),(R u25 Z1255 25)⟩,(R (R Z2184 u74 74) u105 105),(R (R Z3235 u55 55) u64 64)⟩,⟨⟨(R Z347 u69 69),(R (R Z6994 u41 41) u105 105),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u32 Z1535 32),(R u112 Z2386 112),Z3560⟩,⟨⟨Z660,(R (R Z7355 u41 41) u105 105),Z660,Z660⟩,Z1797,Z2661,Z3861⟩,⟨⟨Z1016,Z7595,Z1016,Z1016⟩,Z1948,Z2994,Z4367⟩⟩,⟨⟨⟨Z178,Z6777,Z178,Z178⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z7844 u55 55) u119 119),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R Z2236 u105 105),Z3325⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R (R Z7018 u41 41) u55 55) u105 105) u119 119),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,(R u96 Z1600 96),(R u112 Z2432 112),Z3649⟩,⟨⟨Z724,(R (R Z7404 u41 41) u105 105),Z724,Z724⟩,Z1822,Z2734,Z3995⟩,⟨⟨Z1037,(R (R Z7623 u55 55) u119 119),Z1037,Z1037⟩,Z1972,Z3047,Z4503⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z6866 u41 41) u105 105),(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1409 u89 89),(R u112 Z2280 112),Z3385⟩,⟨⟨Z551,Z7077,Z551,Z551⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u113 Z2506 113),Z3756⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7469 u41 41) u105 105),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1858,(R Z2782 u117 117),Z4127⟩,⟨⟨(R u85 Z1125 85),(R (R Z7759 u55 55) u119 119),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R Z2024 u119 119),(R Z3101 u128 128),Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4945,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1218 32),(R (R (R (R Z7799 u41 41) u55 55) u105 105) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2073 112),Z3175⟩,⟨⟨(R Z298 u69 69),(R (R Z6942 u55 55) u119 119),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1500 85),(R u48 Z2349 48),Z3495⟩,⟨⟨Z621,(R (R Z7156 u41 41) u105 105),Z621,Z621⟩,Z1757,(R u113 Z2615 113),Z3817⟩,⟨⟨Z980,(R (R (R (R Z7548 u41 41) u55 55) u105 105) u119 119),Z980,Z980⟩,(R Z1919 u69 69),Z2965,Z4279⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R Z7824 u41 41) u105 105),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,Z2189,Z3253⟩,⟨⟨Z353,Z6999,Z353,Z353⟩,(R u96 Z1549 96),(R u112 Z2390 112),Z3594⟩,⟨⟨(R Z668 u69 69),Z7371,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1808,Z2671,Z3873⟩,⟨⟨Z1021,Z7602,Z1021,Z1021⟩,Z1955,Z2998,Z4407⟩⟩,⟨⟨⟨Z187,(R (R Z6811 u41 41) u105 105),Z187,Z187⟩,(R u25 Z1374 25),(R Z2241 u105 105),Z3337⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R (R Z7023 u55 55) u119 119),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,(R u96 Z1604 96),(R u112 Z2436 112),Z3661⟩,⟨⟨Z761,(R (R Z7419 u55 55) u119 119),Z761,Z761⟩,Z1834,Z2744,Z4023⟩,⟨⟨Z1041,(R (R Z7734 u41 41) u105 105),Z1041,Z1041⟩,Z1976,Z3051,Z4587⟩⟩,⟨⟨⟨Z256,(R (R Z6879 u55 55) u119 119),Z256,Z256⟩,(R u32 Z1431 32),(R u112 Z2287 112),Z3420⟩,⟨⟨Z561,(R (R Z7100 u41 41) u105 105),Z561,Z561⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2513 113),Z3761⟩,⟨⟨Z921,(R (R Z7473 u41 41) u105 105),Z921,Z921⟩,Z1864,Z2840,Z4163⟩,⟨⟨(R u85 Z1129 85),(R (R Z7764 u55 55) u119 119),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u48 Z2032 48),Z3108,Z4699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5014,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1235 96),Z7803,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u10 Z2151 10),Z3190⟩,⟨⟨Z309,(R (R Z6955 u55 55) u119 119),Z309,Z309⟩,(R u85 Z1507 85),(R u48 Z2362 48),Z3503⟩,⟨⟨(R Z640 u9 9),(R (R Z7163 u55 55) u119 119),(R Z640 u9 9),(R Z640 u9 9)⟩,Z1761,Z2628,Z3842⟩,⟨⟨(R Z986 u81 81),(R (R Z7557 u55 55) u119 119),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1924,Z2975,Z4307⟩⟩,⟨⟨⟨Z141,Z6723,Z141,Z141⟩,⟨(R u25 Z1316 25),(R (R (R (R Z7828 u41 41) u55 55) u105 105) u119 119),(R u25 Z1316 25),(R u25 Z1316 25)⟩,(R Z2212 u41 41),Z3317⟩,⟨⟨Z386,Z7007,Z386,Z386⟩,(R u96 Z1559 96),(R u48 Z2406 48),Z3632⟩,⟨⟨(R u10 Z676 10),(R (R Z7378 u41 41) u105 105),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1813,Z2676,Z3878⟩,⟨⟨Z1025,Z7609,Z1025,Z1025⟩,Z1959,(R (R Z3023 u51 51) u57 57),Z4444⟩⟩,⟨⟨⟨Z191,(R (R Z6849 u41 41) u105 105),Z191,Z191⟩,Z1394,(R u48 Z2249 48),Z3359⟩,⟨⟨Z519,(R (R Z7032 u55 55) u119 119),Z519,Z519⟩,(R u96 Z1608 96),(R u112 Z2473 112),Z3670⟩,⟨⟨Z767,(R (R Z7454 u41 41) u105 105),Z767,Z767⟩,Z1846,Z2754,Z4039⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z7748 u41 41) u105 105),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R Z1998 u55 55),Z3080,Z4627⟩⟩,⟨⟨⟨(R Z270 u2 2),Z6891,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u96 Z1445 96),Z2310,Z3433⟩,⟨⟨Z565,(R (R Z7133 u55 55) u119 119),Z565,Z565⟩,Z1712,(R u113 Z2551 113),Z3765⟩,⟨⟨(R Z931 u81 81),(R (R Z7485 u55 55) u119 119),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1870,Z2879,Z4179⟩,⟨⟨Z1147,(R (R Z7772 u55 55) u119 119),Z1147,Z1147⟩,(R u48 Z2041 48),Z3138,Z4723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5240,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1242 96),(R (R Z7813 u55 55) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u10 Z2156 10),(R Z3206 u128 128)⟩,⟨⟨Z333,(R (R Z6964 u41 41) u105 105),Z333,Z333⟩,Z1519,(R u112 Z2376 112),Z3540⟩,⟨⟨Z651,(R (R Z7300 u41 41) u105 105),Z651,Z651⟩,(R (R Z1788 u3 3) u51 51),Z2648,Z3854⟩,⟨⟨Z992,Z7591,Z992,Z992⟩,Z1931,Z2986,Z4339⟩⟩,⟨⟨⟨Z161,(R (R Z6741 u41 41) u105 105),Z161,Z161⟩,⟨Z1351,Z7834,Z1351,Z1351⟩,Z2225,Z3321⟩,⟨⟨(R Z403 u80 80),(R (R Z7012 u55 55) u119 119),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u32 Z1574 32),(R u112 Z2428 112),Z3639⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z7382 u41 41) u105 105),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,Z1818,Z2680,Z3975⟩,⟨⟨Z1030,(R (R Z7615 u41 41) u105 105),Z1030,Z1030⟩,Z1966,Z3035,Z4467⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z6859 u55 55) u119 119),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1404,(R u112 Z2273 112),Z3376⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z7066,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1645 96),(R u112 Z2481 112),Z3708⟩,⟨⟨(R Z774 u80 80),(R (R Z7464 u55 55) u119 119),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1853,Z2773,Z4067⟩,⟨⟨Z1114,(R (R Z7752 u41 41) u105 105),Z1114,Z1114⟩,Z2014,Z3092,Z4647⟩⟩,⟨⟨⟨Z288,Z6899,Z288,Z288⟩,(R u96 Z1452 96),Z2335,Z3445⟩,⟨⟨Z601,Z7142,Z601,Z601⟩,(R (R Z1737 u2 2) u50 50),(R u113 Z2555 113),Z3773⟩,⟨⟨Z936,(R (R Z7524 u41 41) u105 105),Z936,Z936⟩,Z1881,(R (R Z2891 u119 119) u128 128),Z4231⟩,⟨⟨(R u85 Z1177 85),(R (R Z7779 u41 41) u105 105),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u48 Z2050 48),(R Z3152 u117 117),Z4744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1191,(R (R Z7793 u55 55) u119 119),Z1191,Z1191⟩,(R u112 Z2067 112),Z3158⟩,⟨⟨(R Z295 u69 69),Z6936,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u25 Z1472 25),(R Z2344 u105 105),Z3489⟩,⟨⟨(R Z616 u80 80),(R (R Z7153 u41 41) u105 105),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1754,(R u113 Z2603 113),Z3810⟩,⟨⟨Z967,(R (R Z7542 u55 55) u119 119),Z967,Z967⟩,Z1896,(R (R Z2942 u89 89) u105 105),Z4263⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5346,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R (R Z7821 u41 41) u105 105),(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,(R (R Z2185 u74 74) u105 105),(R (R Z3236 u55 55) u64 64)⟩,⟨⟨(R Z348 u69 69),Z6995,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1546 96),(R u112 Z2387 112),Z3561⟩,⟨⟨Z663,(R (R Z7358 u55 55) u119 119),Z663,Z663⟩,Z1798,Z2668,Z3863⟩,⟨⟨Z1017,(R (R Z7598 u41 41) u105 105),Z1017,Z1017⟩,Z1951,Z2995,Z4383⟩⟩,⟨⟨⟨Z179,(R (R Z6786 u41 41) u105 105),Z179,Z179⟩,⟨(R Z1359 u74 74),(R (R Z7845 u55 55) u119 119),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R Z2237 u105 105),Z3326⟩,⟨⟨(R u10 Z471 10),(R (R Z7019 u41 41) u105 105),(R u10 Z471 10),(R u10 Z471 10)⟩,(R u96 Z1601 96),(R u112 Z2433 112),Z3651⟩,⟨⟨Z735,Z7414,Z735,Z735⟩,Z1828,Z2737,Z4011⟩,⟨⟨Z1038,Z7624,Z1038,Z1038⟩,Z1973,Z3048,Z4571⟩⟩,⟨⟨⟨(R Z218 u21 21),(R (R Z6867 u41 41) u105 105),(R Z218 u21 21),(R Z218 u21 21)⟩,(R Z1410 u89 89),(R u112 Z2281 112),Z3412⟩,⟨⟨Z554,(R (R Z7078 u55 55) u119 119),Z554,Z554⟩,Z1659,(R u113 Z2508 113),Z3758⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R (R Z7470 u41 41) u55 55) u105 105) u119 119),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1859,(R Z2783 u117 117),Z4135⟩,⟨⟨(R u85 Z1126 85),Z7760,(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2025,(R Z3103 u128 128),Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4969,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1219 32),(R (R Z7800 u41 41) u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2074 112),(R Z3181 u64 64)⟩,⟨⟨Z300,Z6943,Z300,Z300⟩,(R u85 Z1501 85),(R u48 Z2351 48),Z3496⟩,⟨⟨Z626,(R (R Z7157 u41 41) u105 105),Z626,Z626⟩,Z1758,(R u113 Z2616 113),Z3823⟩,⟨⟨(R Z983 u81 81),(R (R Z7549 u41 41) u105 105),(R Z983 u81 81),(R Z983 u81 81)⟩,(R (R Z1920 u69 69) u117 117),(R (R Z2968 u50 50) u57 57),Z4287⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5634,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,(R (R Z7825 u41 41) u105 105),Z1307,Z1307⟩,Z2209,(R Z3260 u128 128)⟩,⟨⟨Z354,Z7001,Z354,Z354⟩,(R u96 Z1556 96),Z2401,Z3613⟩,⟨⟨(R Z669 u69 69),(R (R Z7373 u55 55) u119 119),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1809,Z2672,Z3874⟩,⟨⟨Z1022,Z7603,Z1022,Z1022⟩,Z1956,Z2999,Z4411⟩⟩,⟨⟨⟨Z188,(R (R Z6814 u55 55) u119 119),Z188,Z188⟩,(R u25 Z1375 25),Z2242,Z3351⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z7025,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,(R u96 Z1605 96),(R u112 Z2437 112),Z3663⟩,⟨⟨Z762,Z7420,Z762,Z762⟩,Z1839,Z2748,Z4027⟩,⟨⟨(R u85 Z1070 85),(R (R Z7737 u55 55) u119 119),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z1977,Z3052,Z4607⟩⟩,⟨⟨⟨Z262,(R (R Z6880 u55 55) u119 119),Z262,Z262⟩,(R u32 Z1432 32),Z2292,Z3424⟩,⟨⟨Z562,(R (R Z7130 u41 41) u105 105),Z562,Z562⟩,(R u113 (R u65 Z1695 65) 113),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z3762⟩,⟨⟨Z922,(R (R Z7475 u55 55) u119 119),Z922,Z922⟩,Z1865,Z2852,Z4167⟩,⟨⟨(R u85 Z1130 85),(R (R Z7765 u55 55) u119 119),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u48 Z2035 48),Z3109,Z4711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5081,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1236 96),(R (R Z7804 u55 55) u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u10 Z2152 10),Z3193⟩,⟨⟨(R Z323 u3 3),Z6961,(R Z323 u3 3),(R Z323 u3 3)⟩,Z1508,(R u48 Z2363 48),Z3505⟩,⟨⟨(R Z643 u9 9),(R (R Z7167 u55 55) u119 119),(R Z643 u9 9),(R Z643 u9 9)⟩,Z1762,Z2645,Z3847⟩,⟨⟨(R Z988 u81 81),Z7588,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1925,Z2979,Z4315⟩⟩,⟨⟨⟨Z158,(R (R Z6724 u41 41) u105 105),Z158,Z158⟩,⟨(R u25 (R u10 Z1317 10) 25),(R (R (R (R Z7829 u41 41) u55 55) u105 105) u119 119),(R u25 (R u10 Z1317 10) 25),(R u25 (R u10 Z1317 10) 25)⟩,(R Z2213 u41 41),Z3318⟩,⟨⟨Z392,(R (R Z7009 u41 41) u105 105),Z392,Z392⟩,(R u96 Z1560 96),(R u48 Z2407 48),Z3633⟩,⟨⟨(R u10 Z689 10),(R (R (R (R Z7379 u41 41) u55 55) u105 105) u119 119),(R u10 Z689 10),(R u10 Z689 10)⟩,Z1814,Z2677,Z3880⟩,⟨⟨Z1027,(R (R Z7612 u41 41) u105 105),Z1027,Z1027⟩,Z1960,(R (R Z3025 u51 51) u57 57),Z4455⟩⟩,⟨⟨⟨Z192,(R (R Z6856 u41 41) u105 105),Z192,Z192⟩,Z1395,(R u48 Z2253 48),Z3370⟩,⟨⟨Z531,(R (R Z7033 u55 55) u119 119),Z531,Z531⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u112 Z2474 112),Z3672⟩,⟨⟨Z770,(R (R Z7457 u55 55) u119 119),Z770,Z770⟩,Z1847,(R Z2755 u50 50),Z4043⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z7749 u41 41) u105 105),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,Z2004,Z3081,Z4635⟩⟩,⟨⟨⟨(R Z272 u2 2),Z6893,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u96 Z1446 96),Z2315,Z3434⟩,⟨⟨(R u10 Z567 10),Z7134,(R u10 Z567 10),(R u10 Z567 10)⟩,(R Z1734 u2 2),(R u113 Z2552 113),Z3767⟩,⟨⟨(R Z932 u81 81),Z7493,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1871,(R (R Z2887 u119 119) u128 128),Z4199⟩,⟨⟨Z1148,(R (R Z7776 u41 41) u105 105),Z1148,Z1148⟩,(R u48 Z2045 48),Z3141,Z4727⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5294,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u96 Z1244 96),(R (R Z7814 u55 55) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2157 u41 41),(R Z3207 u128 128)⟩,⟨⟨Z334,Z6965,Z334,Z334⟩,(R u32 Z1521 32),(R u112 Z2377 112),Z3553⟩,⟨⟨Z654,(R (R Z7313 u41 41) u105 105),Z654,Z654⟩,(R (R Z1789 u3 3) u51 51),(R (R Z2651 u50 50) u51 51),Z3855⟩,⟨⟨Z993,Z7592,Z993,Z993⟩,Z1934,Z2988,Z4355⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z6744 u55 55) u119 119),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1354 u74 74) u89 89),Z7835,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2232,Z3322⟩,⟨⟨(R Z404 u80 80),Z7013,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u32 Z1579 32),(R u112 Z2429 112),Z3641⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z7386,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,Z1819,(R u49 Z2686 49),Z3983⟩,⟨⟨Z1031,(R (R Z7616 u41 41) u105 105),Z1031,Z1031⟩,Z1968,Z3041,Z4475⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6863 u41 41) u105 105),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1406,(R u112 Z2274 112),Z3378⟩,⟨⟨Z539,Z7069,Z539,Z539⟩,(R u96 Z1648 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3716⟩,⟨⟨(R Z775 u80 80),Z7465,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1854,Z2776,Z4087⟩,⟨⟨(R Z1119 u21 21),(R (R Z7753 u41 41) u105 105),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2016,Z3093,Z4651⟩⟩,⟨⟨⟨Z289,Z6922,Z289,Z289⟩,(R u96 Z1456 96),Z2336,Z3446⟩,⟨⟨Z611,(R (R Z7145 u41 41) u105 105),Z611,Z611⟩,Z1749,(R u113 Z2556 113),Z3774⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z7527 u55 55) u119 119),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z1887,(R Z2892 u128 128),Z4239⟩,⟨⟨Z1180,(R (R Z7780 u41 41) u105 105),Z1180,Z1180⟩,(R u112 Z2058 112),(R Z3153 u117 117),Z4785⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22934 ok22934)
