import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s22809 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043483061248158040088) (lf 90117) (lf 90117)) (node (lf 104465954169010) (lf 127554154201096) (lf 104465954169010) (lf 104465954169010)) (node (lf 9224362949183415074970) (lf 84664945688590) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105599)) (node (node (lf 82209907429036952849055752) (lf 7600896313666168111132) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341879) (lf 945844442769276954) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 130849265991702) (lf 1990887) (lf 1990887)) (lf 3260711)) (node (node (lf 122608365592731) (lf 7895990182247599030312) (lf 122608365592731) (lf 122608365592731)) (node (lf 12175256454401242972170) (lf 1126035157578367094) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 9372026984762366017710) (lf 1107975676205776932) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3244399)) (node (node (lf 7449468967) (lf 9371864823832450269238) (lf 7449468967) (lf 7449468967)) (node (lf 14564368595) (lf 1107996566926999560) (lf 14564368595) (lf 14564368595)) (node (lf 140204310323383) (lf 9076870052035007725642) (lf 140204310323383) (lf 140204310323383)) (lf 1144014369366499382))) (node (node (node (lf 9740205152083120300036) (lf 6862972505321892069400) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12416622761) (lf 1157540562351046668) (lf 12416622761) (lf 12416622761)) (node (lf 16980353237) (lf 97859890626574) (lf 16980353237) (lf 16980353237)) (lf 3449251)) (node (node (lf 47832447049751) (lf 9371927859933582409756) (lf 47832447049751) (lf 47832447049751)) (node (lf 466993) (lf 141300800765990) (lf 466993) (lf 466993)) (node (lf 1621361843598065704) (lf 738675003834531866) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424565)) (node (node (lf 29140078338053) (lf 8043618180232095678508) (lf 29140078338053) (lf 29140078338053)) (node (lf 14832738507) (lf 97859890429960) (lf 14832738507) (lf 14832738507)) (node (lf 16846332147) (lf 9224416962136467374116) (lf 16846332147) (lf 16846332147)) (lf 3309943)) (node (node (lf 11879702701) (lf 9371864826031473524794) (lf 11879702701) (lf 11879702701)) (node (lf 16577650899) (lf 945832893064790028) (lf 16577650899) (lf 16577650899)) (lf 9445854496202495295672) (lf 7895891089861657165840))) (node (node (node (lf 24740957921293) (lf 9372080980121890029592) (lf 24740957921293) (lf 24740957921293)) (node (lf 8254873627) (lf 115459526115342) (lf 8254873627) (lf 8254873627)) (node (lf 14967070879) (lf 1071967769371164686) (lf 14967070879) (lf 14967070879)) (lf 3408145)) (node (node (lf 50029859659787) (lf 8043591150937750011934) (lf 50029859659787) (lf 50029859659787)) (node (lf 1450145) (lf 1157555958064201778) (lf 1450145) (lf 1450145)) (node (lf 16846250187) (lf 1125984577425555482) (lf 16846250187) (lf 16846250187)) (lf 3375437)) (node (node (lf 57727112241189) (lf 9297996778346138517550) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845519) (lf 909811792090447880) (lf 16040845519) (lf 16040845519)) (node (lf 1675407239156768820) (lf 1126010965704917030) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3506557)) (node (node (lf 133602945179827) (lf 9371900864724097204300) (lf 133602945179827) (lf 133602945179827)) (node (lf 14564368537) (lf 9076536751577721241612) (lf 14564368537) (lf 14564368537)) (lf 9372081034555501002938) (lf 6862963493724590800912))) (node (node (node (lf 918828892453732493) (lf 6862945485923151052828) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389107765) (lf 115459526115350) (lf 8389107765) (lf 8389107765)) (node (lf 106390194915959185433296928) (lf 84664945688598) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293467)) (node (node (lf 10478164998020239958028) (lf 8043681222930297585694) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1761481) (lf 1157559258746617938) (lf 1761481) (lf 1761481)) (node (lf 1957999) (lf 9224317877447106904090) (lf 1957999) (lf 1957999)) (lf 3408225)) (node (node (lf 163831125229612) (lf 9371927869829187059758) (lf 163831125229612) (lf 163831125229612)) (node (lf 1728595) (lf 115454224154632) (lf 1728595) (lf 1728595)) (node (lf 69827109511223) (lf 9224281861844227407922) (lf 69827109511223) (lf 69827109511223)) (lf 702645109250031640)) (node (node (lf 12148170917) (lf 9372081028500401651824) (lf 12148170917) (lf 12148170917)) (node (lf 121510733439179) (lf 9076707888363561631756) (lf 121510733439179) (lf 121510733439179)) (lf 69826975227999) (lf 9297996761853464100880)))) (node (node (node (node (lf 872488965) (lf 6862900447727854010392) (lf 872488965) (lf 872488965)) (node (lf 135252682408119) (lf 135250735710216) (lf 135252682408119) (lf 135252682408119)) (node (lf 8389369947) (lf 1044919782924828686) (lf 8389369947) (lf 8389369947)) (lf 3162371)) (node (node (lf 936845490254913676) (lf 9150422815860589019164) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819325111) (lf 1098966830100152346) (lf 12819325111) (lf 12819325111)) (node (lf 16577798375) (lf 1125997771565187094) (lf 16577798375) (lf 16577798375)) (lf 3162411)) (node (node (lf 270367) (lf 7896026211044618059816) (lf 270367) (lf 270367)) (node (lf 119860593524939) (lf 76968364179464) (lf 119860593524939) (lf 119860593524939)) (node (lf 9372022478413690945710) (lf 8560090981101837107236) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3375473)) (node (node (lf 12752126127) (lf 9371900852629469298742) (lf 12752126127) (lf 12752126127)) (node (lf 1745107) (lf 1126015363751493640) (lf 1745107) (lf 1745107)) (node (lf 9372063017957968363702) (lf 9224416987425234813010) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1117010363385823299))) (node (node (node (lf 106507) (lf 7527091320773662916632) (lf 106507) (lf 106507)) (node (lf 16711622825) (lf 1107974028415385612) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 134148203528206) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 10330428900450345598984) (lf 6862945487022662680606) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564861) (lf 141302814277670) (lf 1564861) (lf 1564861)) (node (lf 136905372803241) (lf 8560027925209495666714) (lf 136905372803241) (lf 136905372803241)) (lf 3440961)) (node (node (lf 1315079681447600132) (lf 7379517380278345973806) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1810637) (lf 134148203331592) (lf 1810637) (lf 1810637)) (node (lf 16577880275) (lf 909824986230177830) (lf 16577880275) (lf 16577880275)) (lf 3506553)) (node (node (lf 11879686313) (lf 8855419042361449857082) (lf 11879686313) (lf 11879686313)) (node (lf 5973401625) (lf 76968364261388) (lf 5973401625) (lf 5973401625)) (lf 68727731871803) (lf 8043483056850111528976))) (node (node (node (lf 42334217674757) (lf 6641539521041959993372) (lf 42334217674757) (lf 42334217674757)) (node (lf 138001260109979) (lf 141303216979982) (lf 138001260109979) (lf 138001260109979)) (node (lf 17114587343) (lf 1044950569250865166) (lf 17114587343) (lf 17114587343)) (lf 3522833)) (node (node (lf 10404369013426501148682) (lf 8855256897381701435422) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 614467) (lf 945866983227408458) (lf 614467) (lf 614467)) (node (lf 16980467917) (lf 8781451904489196240922) (lf 16980467917) (lf 16980467917)) (lf 3359055)) (node (node (lf 89464347826477860678582280) (lf 9298059828740921819182) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436448785) (lf 1098962979258581000) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576181) (lf 1108000964973576230) (lf 139104664576181) (lf 139104664576181)) (lf 3473791)) (node (node (lf 1089973376620331187) (lf 9372081008709192351820) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 51133398278219) (lf 945832893064986636) (lf 51133398278219) (lf 51133398278219)) (lf 2072701) (lf 6862972500923845558288))) (node (node (node (lf 43433863553039) (lf 9297933718055750565916) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107373) (lf 130852689133590) (lf 12685107373) (lf 12685107373)) (node (lf 2105567) (lf 1044919782924828694) (lf 2105567) (lf 2105567)) (lf 3440925)) (node (node (lf 8117414157133615939724) (lf 8043744273325080887326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 126458200178888) (lf 1157562557281550418) (lf 126458200178888) (lf 126458200178888)) (node (lf 69826438094895) (lf 9224416956638909235226) (lf 69826438094895) (lf 69826438094895)) (lf 3514795)) (node (node (lf 1417261) (lf 9298276001523035996206) (lf 1417261) (lf 1417261)) (node (lf 1522266157712302146) (lf 135247849373704) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1684412239320891446) (lf 9076870038840868192306) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 837756396606275614)) (node (node (lf 16443187381) (lf 141303216980001) (lf 16443187381) (lf 16443187381)) (node (lf 138003676356819) (lf 9224317869750525509644) (lf 138003676356819) (lf 138003676356819)) (lf 140204578889967) (lf 9150566924451595370512)))) (node (node (node (node (lf 22541129293829) (lf 7895918115857467949080) (lf 22541129293829) (lf 22541129293829)) (node (lf 3825639449) (lf 725164211797442572) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 1125984577425457166) (lf 8389369933) (lf 8389369933)) (lf 3252619)) (node (node (lf 12080873624) (lf 8043699236229295472668) (lf 12080873624) (lf 12080873624)) (node (lf 17114325175) (lf 945846092506480676) (lf 17114325175) (lf 17114325175)) (node (lf 2023655) (lf 1098989367538040854) (lf 2023655) (lf 2023655)) (lf 3309867)) (node (node (lf 1319071) (lf 9371873823335123632168) (lf 1319071) (lf 1319071)) (node (lf 1679437) (lf 1044912086343319560) (lf 1679437) (lf 1679437)) (node (lf 111225898279995991730552880) (lf 7748542328248197529636) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3482023)) (node (node (lf 130854635831471) (lf 9298140897932261146678) (lf 130854635831471) (lf 130854635831471)) (node (lf 2007253) (lf 1126030756914511880) (lf 2007253) (lf 2007253)) (lf 9372058511608756486326) (lf 1144050653250650179))) (node (node (node (lf 5033287691) (lf 9371765728147973521432) (lf 5033287691) (lf 5033287691)) (node (lf 8254890043) (lf 10804707342) (lf 8254890043) (lf 8254890043)) (node (lf 6376087583) (lf 945853783786012686) (lf 6376087583) (lf 6376087583)) (lf 3195149)) (node (node (lf 118759605141657) (lf 6862963501421172195358) (lf 118759605141657) (lf 118759605141657)) (node (lf 2105535) (lf 135248588226598) (lf 2105535) (lf 2105535)) (node (lf 1117024664621465768) (lf 9224110711864247484442) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3547567)) (node (node (lf 12081004709) (lf 8855256906177794457646) (lf 12081004709) (lf 12081004709)) (node (lf 61028197556239) (lf 2550317064) (lf 61028197556239) (lf 61028197556239)) (node (lf 16309182643) (lf 1098976173398310950) (lf 16309182643) (lf 16309182643)) (lf 3244411)) (node (node (lf 16174686377) (lf 9298239979323086733370) (lf 16174686377) (lf 16174686377)) (node (lf 5973286937) (lf 693631310979350540) (lf 5973286937) (lf 5973286937)) (lf 140204713140467) (lf 6715326490739862650896))) (node (node (node (lf 81000834017446539126980612) (lf 7526983236581629083676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1126004373065261210) (lf 141304022384654) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 778333) (lf 1126015363751493646) (lf 778333) (lf 778333)) (lf 3375385)) (node (node (lf 119859250954395) (lf 7527109338470707314718) (lf 119859250954395) (lf 119859250954395)) (node (lf 14228750536) (lf 1157555959674814538) (lf 14228750536) (lf 14228750536)) (node (lf 16980517037) (lf 7748542322750639390746) (lf 16980517037) (lf 16980517037)) (lf 3277139)) (node (node (lf 1044936280432255140) (lf 9298086850338686091310) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14027448525) (lf 801730896981164040) (lf 14027448525) (lf 14027448525)) (node (lf 139104664330421) (lf 1126030756914511910) (lf 139104664330421) (lf 139104664330421)) (lf 711647910458277904)) (node (node (lf 1482805) (lf 9298140915524447191126) (lf 1482805) (lf 1482805)) (node (lf 67626341195859) (lf 1107962482066243596) (lf 67626341195859) (lf 67626341195859)) (lf 114852675792889672658288700) (lf 6862999522521609830416))) (node (node (node (lf 9961593105863934074890) (lf 6862999529118679597084) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12685058205) (lf 141303753916438) (lf 12685058205) (lf 12685058205)) (node (lf 1810593) (lf 90162503909398) (lf 1810593) (lf 1810593)) (lf 3490079)) (node (node (lf 52228882915351) (lf 9150566932148176764958) (lf 52228882915351) (lf 52228882915351)) (node (lf 1712329) (lf 1108013062487457896) (lf 1712329) (lf 1712329)) (node (lf 132507192058031) (lf 9224470999834437779482) (lf 132507192058031) (lf 132507192058031)) (lf 3228003)) (node (node (lf 103915460010125) (lf 8043618184630142189620) (lf 103915460010125) (lf 103915460010125)) (node (lf 1089990970954121427) (lf 1044932977064558600) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204444672231) (lf 9002956974950468698186) (lf 140204444672231) (lf 140204444672231)) (lf 927833887450095656)) (node (node (lf 1499191) (lf 10804641800) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 2550317070) (lf 138003407855819) (lf 138003407855819)) (lf 9445881521099733975230) (lf 9372080975723843518480)))) (node (node (node (node (lf 22541666230281) (lf 6346436649659320827928) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639513) (lf 141296639721484) (lf 8120639513) (lf 8120639513)) (node (lf 14832853197) (lf 945846087204503566) (lf 14832853197) (lf 14832853197)) (lf 3318163)) (node (node (lf 116560313417880) (lf 8043744272225569259548) (lf 116560313417880) (lf 116560313417880)) (node (lf 516153) (lf 1125990074983677985) (lf 516153) (lf 516153)) (node (lf 62129453998121) (lf 1108013059601661974) (lf 62129453998121) (lf 62129453998121)) (lf 3277107)) (node (node (lf 1351717) (lf 9372026945722454507560) (lf 1351717) (lf 1351717)) (node (lf 14027432139) (lf 1476509704) (lf 14027432139) (lf 14027432139)) (node (lf 132507192074449) (lf 9224281854147646013476) (lf 132507192074449) (lf 132507192074449)) (lf 3277173)) (node (node (lf 3288702993) (lf 9372062982216054931510) (lf 3288702993) (lf 3288702993)) (node (lf 14564384979) (lf 738667307118739468) (lf 14564384979) (lf 14564384979)) (lf 136905775554793) (lf 6346364587667236257808))) (node (node (node (lf 1155085) (lf 9371864807339775852568) (lf 1155085) (lf 1155085)) (node (lf 67624193450011) (lf 17247289358) (lf 67624193450011) (lf 67624193450011)) (node (lf 8523603999) (lf 1107983372787269646) (lf 8523603999) (lf 8523603999)) (lf 3260687)) (node (node (lf 50029859676187) (lf 7600842271570151194654) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105533) (lf 945853789087875122) (lf 2105533) (lf 2105533)) (node (lf 1958123) (lf 1044919782924927002) (lf 1958123) (lf 1958123)) (lf 3244363)) (node (node (lf 161631833489447) (lf 7600896323561772761134) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027448523) (lf 135247849242632) (lf 14027448523) (lf 14027448523)) (node (lf 68727597867061) (lf 1044946171204288550) (lf 68727597867061) (lf 68727597867061)) (lf 3391869)) (node (node (lf 168228903354419) (lf 9372080998813587701818) (lf 168228903354419) (lf 168228903354419)) (node (lf 16711885015) (lf 738667307253137420) (lf 16711885015) (lf 16711885015)) (lf 140204578660539) (lf 7895918111459421437968))) (node (node (node (lf 112711552966797) (lf 8855148809891132719132) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124077) (lf 17247289366) (lf 4094124077) (lf 4094124077)) (node (lf 761937) (lf 1108016358136594446) (lf 761937) (lf 761937)) (lf 3490073)) (node (node (lf 51129237069837) (lf 8855274911780210950174) (lf 51129237069837) (lf 51129237069837)) (node (lf 14430101705) (lf 1157562556744679498) (lf 14430101705) (lf 14430101705)) (node (lf 138554573144236) (lf 8560235090792355086362) (lf 138554573144236) (lf 138554573144236)) (lf 3424597)) (node (node (lf 1044936280432255140) (lf 9371909855430677545006) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 16174948557) (lf 1107975676205760520) (lf 16174948557) (lf 16174948557)) (node (lf 1135041812513849524) (lf 8560199075189475590194) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 954842291477438480)) (node (node (lf 93091568025198314593337380) (lf 9298276025712291807322) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 50033349713947) (lf 9224173754562449391628) (lf 50033349713947) (lf 50033349713947)) (lf 16980598973) (lf 7527109330774125920272))) (node (node (node (lf 44531361898505) (lf 8043600157037493141532) (lf 44531361898505) (lf 44531361898505)) (node (lf 9298010295745849426076) (lf 88521021112346) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1712289) (lf 1071946878649925654) (lf 1712289) (lf 1712289)) (lf 3326245)) (node (node (lf 34636696838159) (lf 9372080983420424912926) (lf 34636696838159) (lf 34636696838159)) (node (lf 15638143177) (lf 1108016361022341230) (lf 15638143177) (lf 15638143177)) (node (lf 140203773485263) (lf 945846087204519972) (lf 140203773485263) (lf 140203773485263)) (lf 3178857)) (node (node (lf 1433647) (lf 9150422830154240180278) (lf 1433647) (lf 1433647)) (node (lf 133055538446547) (lf 945866977925742600) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775308983) (lf 9003056054142271029322) (lf 136905775308983) (lf 136905775308983)) (lf 837765192699297838)) (node (node (lf 65424633258007) (lf 90170758299656) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675210) (lf 127550328324110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056895) (lf 6420169582758764707864))))) (node (node (node (node (node (lf 548869) (lf 9371648634557661675544) (lf 548869) (lf 548869)) (node (lf 1107989974287311026) (lf 141302814277640) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224371956382669815962) (lf 801725399422943246) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105597)) (node (node (lf 114359947894924) (lf 7822257242551085383708) (lf 114359947894924) (lf 114359947894924)) (node (lf 4228243487) (lf 1157540563290570778) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 134148203528214) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 999903581619609754) (lf 8855220874082240544808) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12175256455500754599946) (lf 1157562559697469558) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 1125990074983694372) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3285391)) (node (node (lf 4228243471) (lf 9150512902146787754038) (lf 4228243471) (lf 4228243471)) (node (lf 14832804051) (lf 1126010965704917000) (lf 14832804051) (lf 14832804051)) (node (lf 140204310192311) (lf 9076897073632771997770) (lf 140204310192311) (lf 140204310192311)) (lf 981886979388497978))) (node (node (node (lf 9740205152083657170948) (lf 7600842268271616311320) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416622745) (lf 1071945231396356108) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 111055640772622) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 1252047979033067543) (lf 9372026939125384740892) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1056825) (lf 115459526115366) (lf 1056825) (lf 1056825)) (node (lf 132506789404841) (lf 6567779565245240213530) (lf 132506789404841) (lf 132506789404841)) (lf 3350935)) (node (node (lf 1315079681447624741) (lf 8855419034664868462636) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13758980237) (lf 111055640576008) (lf 13758980237) (lf 13758980237)) (node (lf 16443662547) (lf 9224443983734231646244) (lf 16443662547) (lf 16443662547)) (lf 3408249)) (node (node (lf 11879702697) (lf 8043708259921224646714) (lf 11879702697) (lf 11879702697)) (node (lf 16577716439) (lf 1044912086343335948) (lf 16577716439) (lf 16577716439)) (lf 2056315) (lf 8043465042451602014224))) (node (node (node (lf 42333143965709) (lf 6198817663272125448220) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001394393243) (lf 141301337702414) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967038159) (lf 1098989367538040846) (lf 14967038159) (lf 14967038159)) (lf 3440913)) (node (node (lf 50031738740763) (lf 6863008537417445982238) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 1157559256599134258) (lf 2105521) (lf 2105521)) (node (lf 16980517099) (lf 7453286331179692605466) (lf 16980517099) (lf 16980517099)) (lf 3391821)) (node (node (lf 57727649128487) (lf 9371783754641110941742) (lf 57727649128487) (lf 57727649128487)) (node (lf 1071978771065200842) (lf 945840589646282760) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1675405039931916340) (lf 1044950569250865190) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3539325)) (node (node (lf 133603213615283) (lf 9371927886321861476428) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711885001) (lf 9224110704167666089996) (lf 16711885001) (lf 16711885001)) (lf 9372081034554964132026) (lf 8043555114444149587984))) (node (node (node (lf 25839664226315) (lf 8043537106642709839900) (lf 25839664226315) (lf 25839664226315)) (node (lf 4094009373) (lf 141301337702422) (lf 4094009373) (lf 4094009373)) (node (lf 1827037) (lf 801725399422943254) (lf 1827037) (lf 1827037)) (lf 3326235)) (node (node (lf 10537361549) (lf 8043699237328807100446) (lf 10537361549) (lf 10537361549)) (node (lf 1892553) (lf 1108000967859552338) (lf 1892553) (lf 1892553)) (node (lf 69826572574799) (lf 8781695098869074690074) (lf 69826572574799) (lf 69826572574799)) (lf 3440993)) (node (node (lf 163830319906826) (lf 9150666020136072118318) (lf 163830319906826) (lf 163830319906826)) (node (lf 50033618231379) (lf 127550328455176) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440148023) (lf 8560235103986494619698) (lf 66528440148023) (lf 66528440148023)) (lf 837755297094647836)) (node (node (lf 134702322573477) (lf 9372081032898448162936) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003542139091) (lf 9224281840953506480140) (lf 138003542139091) (lf 138003542139091)) (lf 115457138711704186634616894) (lf 9371783738148436525072)))) (node (node (node (node (lf 2483101701) (lf 7379409281792660979736) (lf 2483101701) (lf 2483101701)) (node (lf 135252682399922) (lf 137449758998536) (lf 135252682399922) (lf 135252682399922)) (node (lf 6241869853) (lf 1071941381091704846) (lf 6241869853) (lf 6241869853)) (lf 3195139)) (node (node (lf 12147990681) (lf 9297996768450533867548) (lf 12147990681) (lf 12147990681)) (node (lf 12819325087) (lf 1107974029354909722) (lf 12819325087) (lf 12819325087)) (node (lf 1908967) (lf 945866977925742614) (lf 1908967) (lf 1908967)) (lf 3195179)) (node (node (lf 270365) (lf 9371765736944066543656) (lf 270365) (lf 270365)) (node (lf 128656686547147) (lf 801717702841434120) (lf 128656686547147) (lf 128656686547147)) (node (lf 1974385) (lf 8781451909986754379812) (lf 1974385) (lf 1974385)) (lf 3408241)) (node (node (lf 130854635831471) (lf 8855401025763917086774) (lf 130854635831471) (lf 130854635831471)) (node (lf 16443416787) (lf 1071984262045827080) (lf 16443416787) (lf 16443416787)) (node (lf 9372063017957968232630) (lf 9224444009022999085138) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1144031961552699459))) (node (node (node (lf 5033271307) (lf 7896026202248525037592) (lf 5033271307) (lf 5033271307)) (node (lf 16711622809) (lf 1157560353560641548) (lf 16711622809) (lf 16711622809)) (node (lf 6376087639) (lf 135247849373710) (lf 6376087639) (lf 6376087639)) (lf 3211529)) (node (node (lf 10330573028833030774806) (lf 8043537107742221467678) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564857) (lf 130852689133606) (lf 1564857) (lf 1564857)) (node (lf 132506789159081) (lf 8781388854094412939290) (lf 132506789159081) (lf 132506789159081)) (lf 3473729)) (node (node (lf 99517413531813) (lf 7600878309163263246382) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832738445) (lf 135247849177096) (lf 14832738445) (lf 14832738445)) (node (lf 16577880243) (lf 945853783786012710) (lf 16577880243) (lf 16577880243)) (lf 3539321)) (node (node (lf 11879686289) (lf 9150566947541339553850) (lf 11879686289) (lf 11879686289)) (node (lf 8120901717) (lf 801717702841516044) (lf 8120901717) (lf 8120901717)) (lf 69827243499579) (lf 9371648630159615164432))) (node (node (node (lf 42334217805837) (lf 6715326497336932417564) (lf 42334217805837) (lf 42334217805837)) (node (lf 855787295844221082) (lf 141303619682318) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14966972575) (lf 1071972167417741326) (lf 14966972575) (lf 14966972575)) (lf 3211543)) (node (node (lf 102265185861787) (lf 9150404802561591132190) (lf 102265185861787) (lf 102265185861787)) (node (lf 680003) (lf 1157540566511796298) (lf 680003) (lf 680003)) (node (lf 16980467885) (lf 9002812833374113513498) (lf 16980467885) (lf 16980467885)) (lf 3457359)) (node (node (lf 128104984289445) (lf 9371864819434403758126) (lf 128104984289445) (lf 128104984289445)) (node (lf 7583965257) (lf 1107970178647539720) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 1126015363751493670) (lf 139104933028053) (lf 139104933028053)) (lf 3506559)) (node (node (lf 133053122248883) (lf 9372026966613175435342) (lf 133053122248883) (lf 133053122248883)) (node (lf 67626206978131) (lf 1044912086343532556) (lf 67626206978131) (lf 67626206978131)) (lf 68727732084797) (lf 8855220860888101011472))) (node (node (node (lf 43433863667727) (lf 9371720694350722990108) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107357) (lf 141303216979990) (lf 12685107357) (lf 12685107357)) (node (lf 1826977) (lf 1071941381091704854) (lf 1826977) (lf 1826977)) (lf 3473693)) (node (node (lf 1302559) (lf 8855401012569777553438) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 1071984265468428392) (lf 1646665) (lf 1646665)) (node (lf 1648379043718479918) (lf 9076870025646728658970) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3539297)) (node (node (lf 3020201997) (lf 9372062977818008420398) (lf 3020201997) (lf 3020201997)) (node (lf 1522266157846519874) (lf 137447141064712) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204444672243) (lf 9224443991430813040690) (lf 140204444672243) (lf 140204444672243)) (lf 1116979577060089886)) (node (node (lf 12685058213) (lf 134151224172660) (lf 12685058213) (lf 12685058213)) (node (lf 122610245066907) (lf 9224443970540092112908) (lf 122610245066907) (lf 122610245066907)) (lf 140204578824415) (lf 9298140877041540218896)))) (node (node (node (node (lf 40133315338245) (lf 8043492068447412797464) (lf 40133315338245) (lf 40133315338245)) (node (lf 8120639541) (lf 738678858970333196) (lf 8120639541) (lf 8120639541)) (node (lf 6241755165) (lf 90162503909390) (lf 6241755165) (lf 6241755165)) (lf 3260675)) (node (node (lf 14228357272) (lf 9371864809538799108124) (lf 14228357272) (lf 14228357272)) (node (lf 17114325167) (lf 1044925284308811812) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 1107996566926999574) (lf 1908841) (lf 1908841)) (lf 3326251)) (node (node (lf 1319069) (lf 8043744278822639026216) (lf 1319069) (lf 1319069)) (node (lf 1495239061920104460) (lf 1098955282677071880) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13577380161131920359472) (lf 8560199067492894195748) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3506545)) (node (node (lf 15973466287) (lf 9371927874227233570870) (lf 15973466287) (lf 15973466287)) (node (lf 1761367) (lf 1126034055449444360) (lf 1761367) (lf 1761367)) (lf 2039929) (lf 5756068777307456864272))) (node (node (node (lf 221195) (lf 8043618169236979400728) (lf 221195) (lf 221195)) (node (lf 67624059232283) (lf 17247158286) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376054863) (lf 1044932977064558606) (lf 6376054863) (lf 6376054863)) (lf 3244301)) (node (node (lf 1269787) (lf 8043555122140730982430) (lf 1269787) (lf 1269787)) (node (lf 1548473) (lf 141303753916454) (lf 1548473) (lf 1548473)) (node (lf 1080992019110232232) (lf 801725399423041562) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408201)) (node (node (lf 30239724216359) (lf 9150404811357684154414) (lf 30239724216359) (lf 30239724216359)) (node (lf 61029271330831) (lf 97859890495496) (lf 61029271330831) (lf 61029271330831)) (node (lf 9224480056519836713138) (lf 1107983372787269670) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3277179)) (node (node (lf 1466419) (lf 9372026955618059157562) (lf 1466419) (lf 1466419)) (node (lf 8120901657) (lf 6567734521552385032204) (lf 8120901657) (lf 8120901657)) (lf 139105067229403) (lf 6862900443329807499280))) (node (node (node (lf 95118293082253) (lf 7600770212876601507868) (lf 95118293082253) (lf 95118293082253)) (node (lf 1126003273486450842) (lf 88521021014038) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 778329) (lf 1071984262045827086) (lf 778329) (lf 778329)) (lf 3408153)) (node (node (lf 119859250970779) (lf 7600896314765679738910) (lf 119859250970779) (lf 119859250970779)) (node (lf 1671368) (lf 1157559258209747018) (lf 1671368) (lf 1671368)) (node (lf 16174915757) (lf 8560199061995336056858) (lf 16174915757) (lf 16174915757)) (lf 3293523)) (node (node (lf 127555161366692) (lf 9371873826633658515502) (lf 127555161366692) (lf 127555161366692)) (node (lf 14027448521) (lf 909817289648668680) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982863572) (lf 1108019656671526950) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 756683906732064784)) (node (node (lf 64325255864371) (lf 9372026971011221946454) (lf 64325255864371) (lf 64325255864371)) (node (lf 52232909840411) (lf 1125976880844161036) (lf 52232909840411) (lf 52232909840411)) (lf 14020102025499227422780) (lf 7600878292670588829712))) (node (node (node (lf 9961593105864873598986) (lf 8043591149838238384156) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16980091061) (lf 137449758998550) (lf 16980091061) (lf 16980091061)) (node (lf 2105561) (lf 801730896981164054) (lf 2105561) (lf 2105561)) (lf 3178789)) (node (node (lf 34636696870927) (lf 9298140884738121613342) (lf 34636696870927) (lf 34636696870927)) (node (lf 1777865) (lf 1157560359734657128) (lf 1777865) (lf 1777865)) (node (lf 140203907735759) (lf 9224480007033692536858) (lf 140203907735759) (lf 140203907735759)) (lf 3260771)) (node (node (lf 12684992677) (lf 9371864822732938641460) (lf 12684992677) (lf 12684992677)) (node (lf 119861130461395) (lf 1071954575231434760) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672215) (lf 9076743951245441122378) (lf 140204444672215) (lf 140204444672215)) (lf 963862685005930536)) (node (node (lf 65424767508519) (lf 17247092744) (lf 65424767508519) (lf 65424767508519)) (node (lf 120410684874907) (lf 97859890495502) (lf 120410684874907) (lf 120410684874907)) (lf 9445881521099197104318) (lf 5829873772398985314328)))) (node (node (node (node (lf 40133852274697) (lf 6420223625954293252120) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639157) (lf 801729253753634828) (lf 12416639157) (lf 12416639157)) (node (lf 16980353243) (lf 1071946878649925646) (lf 16980353243) (lf 16980353243)) (lf 3326211)) (node (node (lf 30238650343447) (lf 8855419025868775440412) (lf 30238650343447) (lf 30238650343447)) (node (lf 516145) (lf 1157562554194542628) (lf 516145) (lf 516145)) (node (lf 66527500509225) (lf 1108016358136594454) (lf 66527500509225) (lf 66527500509225)) (lf 3309875)) (node (node (lf 29140078370853) (lf 9372062974519473537064) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738507) (lf 84664140283912) (lf 14832738507) (lf 14832738507)) (node (lf 16175145169) (lf 8560235096289913225252) (lf 16175145169) (lf 16175145169)) (lf 3211639)) (node (node (lf 3288670225) (lf 9372080996614564446262) (lf 3288670225) (lf 3288670225)) (node (lf 135804250415315) (lf 76968364195852) (lf 135804250415315) (lf 135804250415315)) (lf 9445854497302812360920) (lf 6715299469142098378768))) (node (node (node (lf 15944059559941) (lf 8855401009271242670104) (lf 15944059559941) (lf 15944059559941)) (node (lf 3959840795) (lf 97867339808782) (lf 3959840795) (lf 3959840795)) (node (lf 14967070935) (lf 1125997771565187086) (lf 14967070935) (lf 14967070935)) (lf 3293455)) (node (node (lf 50029725442059) (lf 7895990176750040891422) (lf 50029725442059) (lf 50029725442059)) (node (lf 1515697) (lf 1157540564901183538) (lf 1515697) (lf 1515697)) (node (lf 2056427) (lf 1071941381091803162) (lf 2056427) (lf 2056427)) (lf 3260747)) (node (node (lf 161631833538599) (lf 8043618181331607306286) (lf 161631833538599) (lf 161631833538599)) (node (lf 16040730831) (lf 738675003700232200) (lf 16040730831) (lf 16040730831)) (node (lf 66528305913909) (lf 1071967769371164710) (lf 66528305913909) (lf 66528305913909)) (lf 3416479)) (node (node (lf 168229171789875) (lf 9372026963314640552008) (lf 168229171789875) (lf 168229171789875)) (node (lf 14564384921) (lf 6567779557548658819084) (lf 14564384921) (lf 14564384921)) (lf 138005018534075) (lf 8043492064049366286352))) (node (node (node (lf 94568470151309) (lf 9150296715071022415900) (lf 94568470151309) (lf 94568470151309)) (node (lf 4094124061) (lf 97867339808790) (lf 4094124061) (lf 4094124061)) (node (lf 729169) (lf 1126030756914511886) (lf 729169) (lf 729169)) (lf 3522841)) (node (node (lf 10478164982626875817996) (lf 9150422816960100646942) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15503843529) (lf 1157552661676752978) (lf 15503843529) (lf 15503843529)) (node (lf 131957100478636) (lf 8781596019677272358938) (lf 131957100478636) (lf 131957100478636)) (lf 3473755)) (node (node (lf 3959808045) (lf 8855419035764380090414) (lf 3959808045) (lf 3959808045)) (node (lf 14027432081) (lf 1125990074983677960) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982617780) (lf 8781560004074392862770) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 1080943082922860560)) (node (node (lf 11363716799950966136882) (lf 9372063002007264231514) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 67626072694811) (lf 7748542315054057996300) (lf 67626072694811) (lf 67626072694811)) (lf 9445872513900345000124) (lf 7822257235954015617040))) (node (node (node (lf 44531361882121) (lf 9371765730346996776988) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228341791) (lf 801729254693158938) (lf 4228341791) (lf 4228341791)) (node (lf 9445732885817342951584) (lf 1107975676205760534) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162407)) (node (node (lf 86441664369572614550798358) (lf 6715398561528040243240) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663051) (lf 1157560360137310318) (lf 1663051) (lf 1663051)) (node (lf 140203773452495) (lf 1044925280483065892) (lf 140203773452495) (lf 140203773452495)) (lf 3211625)) (node (node (lf 3288719375) (lf 9297996782744185028662) (lf 3288719375) (lf 3288719375)) (node (lf 1744981) (lf 1044946171204288520) (lf 1744981) (lf 1744981)) (node (lf 140204310421719) (lf 9076843030437243453514) (lf 140204310421719) (lf 140204310421719)) (lf 1116988373153112110)) (node (node (lf 65425170161703) (lf 10804838408) (lf 65425170161703) (lf 65425170161703)) (node (lf 8191345281055680184474) (lf 135247849242638) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056893) (lf 6715317487938654404632))))) (node (node (node (node (node (lf 548875) (lf 6198817661073102192664) (lf 548875) (lf 548875)) (node (lf 1107989974287311026) (lf 130852689133576) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6241869909) (lf 909811792090447886) (lf 6241869909) (lf 6241869909)) (lf 2105593)) (node (node (lf 936845490254913676) (lf 8043618171436002656284) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8523341871) (lf 1044923634571608090) (lf 8523341871) (lf 8523341871)) (node (lf 16242262246) (lf 909824986230177814) (lf 16242262246) (lf 16242262246)) (lf 3326247)) (node (node (lf 122058542678175) (lf 9150368779262130241576) (lf 122058542678175) (lf 122058542678175)) (node (lf 120410416455883) (lf 76966753566728) (lf 120410416455883) (lf 120410416455883)) (node (lf 9372026984762365821102) (lf 7453286336677250744356) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3309935)) (node (node (lf 7449468943) (lf 9371873831031705026614) (lf 7449468943) (lf 7449468943)) (node (lf 14832804051) (lf 1044950569250865160) (lf 14832804051) (lf 14832804051)) (node (lf 135805189939383) (lf 9224471026222716846154) (lf 135805189939383) (lf 135805189939383)) (lf 1117005965339246659))) (node (node (node (lf 1006739467) (lf 7895990173451506008088) (lf 1006739467) (lf 1006739467)) (node (lf 16711622837) (lf 1098966829160628236) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 115454224154638) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 1252047979033116695) (lf 6346436652957855711262) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1056817) (lf 141301337702438) (lf 1056817) (lf 1056817)) (node (lf 128108608430249) (lf 7453223280784909303834) (lf 128108608430249) (lf 128108608430249)) (lf 3375425)) (node (node (lf 1315075283132653572) (lf 9372026947921477763116) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1712333) (lf 115454223958024) (lf 1712333) (lf 1712333)) (node (lf 16443662515) (lf 9224471005331995918372) (lf 16443662515) (lf 16443662515)) (lf 3424633)) (node (node (lf 11879702673) (lf 9371873833230728282170) (lf 11879702673) (lf 11879702673)) (node (lf 1108007568621101266) (lf 1107962482066046988) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 69827377979483) (lf 5829873768000938803216))) (node (node (node (lf 42334217707533) (lf 6346391615862070296604) (lf 42334217707533) (lf 42334217707533)) (node (lf 138001528610995) (lf 141302814277646) (lf 138001528610995) (lf 138001528610995)) (node (lf 17114587351) (lf 1107996566926999566) (lf 17114587351) (lf 17114587351)) (lf 3457297)) (node (node (lf 50031738707979) (lf 7600878300367170224158) (lf 50031738707979) (lf 50031738707979)) (node (lf 2105505) (lf 1157560356110778418) (lf 2105505) (lf 2105505)) (node (lf 16175161549) (lf 7748434236359582302234) (lf 16175161549) (lf 16175161549)) (lf 3457357)) (node (node (lf 57727112241161) (lf 8855337970971087274030) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 1044919782924828680) (lf 5436465169) (lf 5436465169)) (node (lf 1675407238955171892) (lf 1071972167417741350) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3359103)) (node (node (lf 133603213631667) (lf 9372026965513663807564) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564270233) (lf 801717702841647116) (lf 14564270233) (lf 14564270233)) (lf 9298289549712696230074) (lf 9371720687753653223440))) (node (node (node (lf 25840603766799) (lf 6862963500321660567580) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107757) (lf 127554154201110) (lf 8389107757) (lf 8389107757)) (node (lf 1827033) (lf 909811792090447894) (lf 1827033) (lf 1827033)) (lf 3375389)) (node (node (lf 12684861595) (lf 8043708244528061857822) (lf 12684861595) (lf 12684861595)) (node (lf 1761487) (lf 1157560358258262098) (lf 1761487) (lf 1761487)) (node (lf 69826572574767) (lf 9003056027753991962650) (lf 69826572574767) (lf 69826572574767)) (lf 3473761)) (node (node (lf 163831125213194) (lf 9298239972726016966702) (lf 163831125213194) (lf 163831125213194)) (node (lf 12470404365078758056002) (lf 130849265991688) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 69826975031351) (lf 8781596032871411892274) (lf 69826975031351) (lf 69826975031351)) (lf 981870486714081308)) (node (node (lf 16443154611) (lf 88520082333708) (lf 16443154611) (lf 16443154611)) (node (lf 121510733439131) (lf 8560235083095773691916) (lf 121510733439131) (lf 121510733439131)) (lf 115457138711704186097745982) (lf 8043681215233716191248)))) (node (node (node (node (lf 2483134469) (lf 7526983234382605828120) (lf 2483134469) (lf 2483134469)) (node (lf 3825655833) (lf 88520081391628) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 1098962979258581006) (lf 8389369941) (lf 8389369941)) (lf 3219847)) (node (node (lf 14295670937) (lf 9371783744745506291740) (lf 14295670937) (lf 14295670937)) (node (lf 17114325179) (lf 1125988427864424474) (lf 17114325179) (lf 17114325179)) (node (lf 16577847527) (lf 1044946171204288534) (lf 16577847527) (lf 16577847527)) (lf 3244331)) (node (node (lf 270361) (lf 8043618178033072422952) (lf 270361) (lf 270361)) (node (lf 128657491853515) (lf 909804095508938760) (lf 128657491853515) (lf 128657491853515)) (node (lf 13577380161132323209264) (lf 9076599815166644076580) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3441009)) (node (node (lf 15973351599) (lf 9150548930943806783542) (lf 15973351599) (lf 15973351599)) (node (lf 1777877) (lf 1108013059601661960) (lf 1777877) (lf 1777877)) (node (lf 9150697582724241866934) (lf 9224480053213180903534) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1117012562409111619))) (node (node (node (lf 1812062219) (lf 8855256894083166552088) (lf 1812062219) (lf 1812062219)) (node (lf 1531963) (lf 1125988426924900364) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 137447141064718) (lf 6376087631) (lf 6376087631)) (lf 3227913)) (node (node (lf 84628054252200188107210760) (lf 8855193846986918133790) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564849) (lf 141303216980006) (lf 1564849) (lf 1564849)) (node (lf 136904835670185) (lf 9002749782979330211866) (lf 136904835670185) (lf 136904835670185)) (lf 3506497)) (node (node (lf 11544101029) (lf 7822239238048180518958) (lf 11544101029) (lf 11544101029)) (node (lf 1679501) (lf 137447140868104) (lf 1679501) (lf 1679501)) (node (lf 16846315731) (lf 1044932977064558630) (lf 16846315731) (lf 16846315731)) (lf 3187075)) (node (node (lf 16174686381) (lf 9298140900131284402234) (lf 16174686381) (lf 16174686381)) (node (lf 5973385241) (lf 909804095509020684) (lf 5973385241) (lf 5973385241)) (lf 1702428837122097210) (lf 6198817656675055681552))) (node (node (node (lf 80999653353768227677749252) (lf 6862900449926877265948) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1126004373065261234) (lf 141303753916430) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17114587295) (lf 1098993765584617486) (lf 17114587295) (lf 17114587295)) (lf 3277079)) (node (node (lf 119857371906203) (lf 9371765731446508404766) (lf 119857371906203) (lf 119857371906203)) (node (lf 14295867593) (lf 1044946175029739594) (lf 14295867593) (lf 14295867593)) (node (lf 15772262573) (lf 9076599809669085937690) (lf 15772262573) (lf 15772262573)) (lf 3195219)) (node (node (lf 128105521160357) (lf 8855364992568851546158) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416017) (lf 1125984577425457160) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 1099009158747635750) (lf 139104933028021) (lf 139104933028021)) (lf 3539327)) (node (node (lf 133053390684339) (lf 9372081009808703979598) (lf 133053390684339) (lf 133053390684339)) (node (lf 51133398278171) (lf 1071933684510408716) (lf 51133398278171) (lf 51133398278171)) (lf 14020102025499227619420) (lf 9297942718657935556624))) (node (node (node (lf 9961448981879765196810) (lf 6862972507520915324956) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16980091067) (lf 141303619682326) (lf 16980091067) (lf 16980091067)) (node (lf 1810649) (lf 1107970178647539734) (lf 1810649) (lf 1810649)) (lf 3490077)) (node (node (lf 17044242358287) (lf 9371909846634584522782) (lf 17044242358287) (lf 17044242358287)) (node (lf 1477237858288402505) (lf 1157555961688080488) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 1648386740299874350) (lf 9224443978236673507354) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3162467)) (node (node (lf 11879686309) (lf 9372080992216517935150) (lf 11879686309) (lf 11879686309)) (node (lf 133605092925651) (lf 909824986230177800) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775538391) (lf 8560235117180634153034) (lf 136905775538391) (lf 136905775538391)) (lf 783718698635870248)) (node (node (lf 16443154597) (lf 137449759055994) (lf 16443154597) (lf 16443154597)) (node (lf 138003676356811) (lf 84664140349454) (lf 138003676356811) (lf 138003676356811)) (lf 140204578693311) (lf 9371927853336512643088)))) (node (node (node (node (lf 22541666164741) (lf 8855148807692109463576) (lf 22541666164741) (lf 22541666164741)) (node (lf 3825541145) (lf 1157515273583230988) (lf 3825541145) (lf 3825541145)) (node (lf 8389369885) (lf 801730896981164046) (lf 8389369885) (lf 8389369885)) (lf 3285391)) (node (node (lf 14228553880) (lf 8043708243428550230044) (lf 14228553880) (lf 14228553880)) (node (lf 17114325151) (lf 1098968479837356068) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642313) (lf 1126010965704917014) (lf 66528037642313) (lf 66528037642313)) (lf 3195187)) (node (node (lf 1319065) (lf 9150566937645734903848) (lf 1319065) (lf 1319065)) (node (lf 12249052440094493458444) (lf 1107962482066030600) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175194345) (lf 8781559996377811468324) (lf 16175194345) (lf 16175194345)) (lf 3539313)) (node (node (lf 3288719377) (lf 9150666024534118629430) (lf 3288719377) (lf 3288719377)) (node (lf 48934106587159) (lf 1126035154961088520) (lf 48934106587159) (lf 48934106587159)) (lf 66528440393833) (lf 5829855753602429288464))) (node (node (node (lf 5033385995) (lf 9297996766251510611992) (lf 5033385995) (lf 5033385995)) (node (lf 4228341787) (lf 88521021014030) (lf 4228341787) (lf 4228341787)) (node (lf 8523604055) (lf 1071954575231434766) (lf 8523604055) (lf 8523604055)) (lf 3211535)) (node (node (lf 17044376608779) (lf 6715398556030482104350) (lf 17044376608779) (lf 17044376608779)) (node (lf 1548465) (lf 141304022384678) (lf 1548465) (lf 1548465)) (node (lf 1117020816129196200) (lf 909811792090546202) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3490121)) (node (node (lf 1324087980348211239) (lf 9297978763947629002798) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12322920488879407095882) (lf 111055640641544) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 2007157) (lf 1125997771565187110) (lf 2007157) (lf 2007157)) (lf 3342715)) (node (node (lf 32439284441139) (lf 9298276008120105762874) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564384981) (lf 9002704739286475030540) (lf 14564384981) (lf 14564384981)) (lf 139105067032763) (lf 7379409277394614468624))) (node (node (node (lf 112710479126669) (lf 7895918118056491204636) (lf 112710479126669) (lf 112710479126669)) (node (lf 1126004372998078618) (lf 90170758299670) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778321) (lf 1108013059601661966) (lf 778321) (lf 778321)) (lf 3424537)) (node (node (lf 1286173) (lf 7896044219945569435678) (lf 1286173) (lf 1286173)) (node (lf 1736904) (lf 1107996569813041226) (lf 1736904) (lf 1736904)) (node (lf 16980222125) (lf 9002920919765170602010) (lf 16980222125) (lf 16980222125)) (lf 3342675)) (node (node (lf 127555698237604) (lf 8855401021365870575662) (lf 127555698237604) (lf 127555698237604)) (node (lf 16174948559) (lf 945846087204503560) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982863540) (lf 1126034055449444390) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 783705504496336912)) (node (node (lf 64325524299827) (lf 9150666044325327929434) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626341195803) (lf 7453286323483111211020) (lf 67626341195803) (lf 67626341195803)) (lf 14020102025498824769596) (lf 7896026197850478526480))) (node (node (node (lf 1187857) (lf 6863008536317934354460) (lf 1187857) (lf 1187857)) (node (lf 12684992669) (lf 141304022384662) (lf 12684992669) (lf 12684992669)) (node (lf 1777825) (lf 909817289648668694) (lf 1777825) (lf 1777825)) (lf 3260709)) (node (node (lf 52228882915343) (lf 9371927861033094037534) (lf 52228882915343) (lf 52228882915343)) (node (lf 1908937) (lf 1157562558757945448) (lf 1908937) (lf 1908937)) (node (lf 140203907735727) (lf 801730896981180452) (lf 140203907735727) (lf 140203907735727)) (lf 3309923)) (node (node (lf 11611185293) (lf 9372026952319524274228) (lf 11611185293) (lf 11611185293)) (node (lf 133055269994707) (lf 1107983372787269640) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204444672183) (lf 9224317903835385970762) (lf 140204444672183) (lf 140204444672183)) (lf 1080956277062393896)) (node (node (lf 30239992635415) (lf 10804707336) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855771) (lf 111055640641550) (lf 138003407855771) (lf 138003407855771)) (lf 9445881518900173848766) (lf 6198808653873847435288)))) (node (node (node (node (lf 40134926082057) (lf 6715371531134182948888) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639145) (lf 909815644810723340) (lf 12416639145) (lf 12416639145)) (node (lf 14832853149) (lf 1098968476816801806) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 47830836387863) (lf 9150566931048665137180) (lf 47830836387863) (lf 47830836387863)) (node (lf 499769) (lf 141299189956646) (lf 499769) (lf 499769)) (node (lf 1621361844068098088) (lf 1126030756914511894) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3326259)) (node (node (lf 24741763391493) (lf 9372080988917983051816) (lf 24741763391493) (lf 24741763391493)) (node (lf 1679563) (lf 90162369511432) (lf 1679563) (lf 1679563)) (node (lf 9445818464106941382832) (lf 8781596025174830497828) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3252619)) (node (node (lf 7583703081) (lf 8043681238323460374586) (lf 7583703081) (lf 7583703081)) (node (lf 16577667287) (lf 801717702841450508) (lf 16577667287) (lf 16577667287)) (lf 9445854497302812229816) (lf 6862873421732043227152))) (node (node (node (lf 24740152582149) (lf 9371909843336049639448) (lf 24740152582149) (lf 24740152582149)) (node (lf 8254873651) (lf 141299189956622) (lf 8254873651) (lf 8254873651)) (node (lf 14967070927) (lf 945866977925742606) (lf 14967070927) (lf 14967070927)) (lf 3326223)) (node (node (lf 50031738724379) (lf 8043564129339985739806) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 1157552659529269298) (lf 1515681) (lf 1515681)) (node (lf 1925323) (lf 1098962979258679322) (lf 1925323) (lf 1925323)) (lf 3293515)) (node (node (lf 1384489) (lf 8855274920576303972398) (lf 1384489) (lf 1384489)) (node (lf 14966972619) (lf 84664945688584) (lf 14966972619) (lf 14966972619)) (node (lf 68727329169461) (lf 1098989367538040870) (lf 68727329169461) (lf 68727329169461)) (lf 3441021)) (node (node (lf 168229171806259) (lf 9372081006510169096264) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564368585) (lf 7453223273088327909388) (lf 14564368585) (lf 14564368585)) (lf 9372081034555501134042) (lf 6715371526736136437776))) (node (node (node (lf 112160656195725) (lf 9297870667660967264284) (lf 112160656195725) (lf 112160656195725)) (node (lf 8389107771) (lf 141299189956630) (lf 8389107771) (lf 8389107771)) (node (lf 1056857) (lf 1126035154961088526) (lf 1056857) (lf 1056857)) (lf 3244315)) (node (node (lf 10478164998020239958042) (lf 9297996769550045495326) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1695945) (lf 1071972170840522834) (lf 1695945) (lf 1695945)) (node (lf 138554170245292) (lf 9002956948562189631514) (lf 138554170245292) (lf 138554170245292)) (lf 3318163)) (node (node (lf 3959808011) (lf 9150566940944269787182) (lf 3959808011) (lf 3959808011)) (node (lf 16174948553) (lf 97859890626568) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 9002920932959310135346) (lf 2023543) (lf 2023543)) (lf 1116971880478695440)) (node (node (lf 11363716799950966136868) (lf 9372081016405773746266) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 67626072629275) (lf 8560199054298754662412) (lf 67626072629275) (lf 67626072629275)) (lf 2089087) (lf 8043618164838932889616))) (node (node (node (lf 82209907429036952849072140) (lf 7379535384781250838556) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341883) (lf 909815645750247450) (lf 8523341883) (lf 8523341883)) (node (lf 2900034) (lf 1125990074983677974) (lf 2900034) (lf 2900034)) (lf 3211559)) (node (node (lf 86441664369572614550798350) (lf 7379481348182792060968) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 50033081294923) (lf 1157562559160598638) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773255855) (lf 1071946878649942052) (lf 140203773255855) (lf 140203773255855)) (lf 3342697)) (node (node (lf 61026184060967) (lf 9371783759039157452854) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308438262711230546) (lf 1071967769371164680) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 135805995245751) (lf 9224416983027188301898) (lf 135805995245751) (lf 135805995245751)) (lf 1144009971319988270)) (node (node (lf 65424633159703) (lf 97867339808776) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675162) (lf 137447140933646) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056889) (lf 6862891440528599253016))))) (node (node (node (node (node (lf 141841429250052) (lf 6420178589958019465240) (lf 141841429250052) (lf 141841429250052)) (node (lf 135252279746738) (lf 134151224066056) (lf 135252279746738) (lf 135252279746738)) (node (lf 6241869901) (lf 945840589646282766) (lf 6241869901) (lf 6241869901)) (lf 2105585)) (node (node (lf 114361021759633) (lf 8855274910680699322396) (lf 114361021759633) (lf 114361021759633)) (node (lf 8523341855) (lf 1071945232335880218) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 1071954575231434774) (lf 16040927463) (lf 16040927463)) (lf 3506473)) (node (node (lf 1318945) (lf 9371729708147047514152) (lf 1318945) (lf 1318945)) (node (lf 1053962173398221003) (lf 76967290437640) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9372026984762097385646) (lf 7748434241857140441124) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3342703)) (node (node (lf 61026049777679) (lf 8855392018564662329398) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443416787) (lf 1071972167417741320) (lf 16443416787) (lf 16443416787)) (node (lf 9372063017957968363734) (lf 9224480033421971603530) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1117009263874179139))) (node (node (node (lf 1812045835) (lf 9371729699350954491928) (lf 1812045835) (lf 1812045835)) (node (lf 12416524441) (lf 1157559254048997388) (lf 12416524441) (lf 12416524441)) (node (lf 14832738461) (lf 127550328455182) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 1253401) (lf 6420223629252828135454) (lf 1253401) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 127554154201126) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136905372803273) (lf 7748371185964799000602) (lf 136905372803273) (lf 136905372803273)) (lf 3408193)) (node (node (lf 1315079681179164676) (lf 9371756733043346669614) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 14027432077) (lf 127550328258568) (lf 14027432077) (lf 14027432077)) (node (lf 16846348531) (lf 9224480012531250675748) (lf 16846348531) (lf 16846348531)) (lf 3449251)) (node (node (lf 16174686383) (lf 8043735281518988918842) (lf 16174686383) (lf 16174686383)) (node (lf 8120901719) (lf 1125976880843964428) (lf 8120901719) (lf 8120901719)) (lf 69827377979451) (lf 6862891436130552741904))) (node (node (node (lf 42333143932933) (lf 6420178592157042720796) (lf 42333143932933) (lf 42333143932933)) (node (lf 138001528610971) (lf 130852689133582) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967038111) (lf 1126010965704917006) (lf 14967038111) (lf 14967038111)) (lf 3490065)) (node (node (lf 10404369013426366930954) (lf 8043600158137004769310) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9445588753034933305504) (lf 1157562555134066738) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16175161517) (lf 8560090975604278968346) (lf 16175161517) (lf 16175161517)) (lf 3490125)) (node (node (lf 57727112224777) (lf 9150485876150976970798) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965261) (lf 1071941381091704840) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028083) (lf 1098993765584617510) (lf 139104933028083) (lf 139104933028083)) (lf 3383707)) (node (node (lf 102266796671155) (lf 9372062994310682837068) (lf 102266796671155) (lf 102266796671155)) (node (lf 1794139) (lf 909804095509151756) (lf 1794139) (lf 1794139)) (lf 9372076526007534436538) (lf 6715398548333900709904))) (node (node (node (lf 43432789811215) (lf 8043555121041219354652) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107741) (lf 141302814277654) (lf 8389107741) (lf 8389107741)) (node (lf 1827025) (lf 945840589646282774) (lf 1827025) (lf 1827025)) (lf 3391773)) (node (node (lf 14832345243) (lf 8043735266125826129950) (lf 14832345243) (lf 14832345243)) (node (lf 1892567) (lf 1126015366369067090) (lf 1892567) (lf 1892567)) (node (lf 62129856700463) (lf 9076843004048964386842) (lf 62129856700463) (lf 62129856700463)) (lf 3490145)) (node (node (lf 163831125229578) (lf 9372026949020989390894) (lf 163831125229578) (lf 163831125229578)) (node (lf 1522263958689046594) (lf 134148203528200) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1684415537923153974) (lf 9224317890641246437426) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 756691603313459230)) (node (node (lf 12416622757) (lf 88521021857818) (lf 12416622757) (lf 12416622757)) (node (lf 122610245066955) (lf 8781596011980690964492) (lf 122610245066955) (lf 122610245066955)) (lf 115457138711701987074490430) (lf 9371864802941729341456)))) (node (node (node (node (lf 13745036271621) (lf 7600770210677578252312) (lf 13745036271621) (lf 13745036271621)) (node (lf 8120639543) (lf 88520081457164) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 1107970178647539726) (lf 6241820701) (lf 6241820701)) (lf 3227907)) (node (node (lf 14295670941) (lf 8043681221830785957916) (lf 14295670941) (lf 14295670941)) (node (lf 12819292319) (lf 90170758316068) (lf 12819292319) (lf 12819292319)) (node (lf 1958119) (lf 1071967769371164694) (lf 1958119) (lf 1958119)) (lf 3260715)) (node (node (lf 270353) (lf 9371864816135868874792) (lf 270353) (lf 270353)) (node (lf 128657491869899) (lf 945832893064773640) (lf 128657491869899) (lf 128657491869899)) (node (lf 13577380161132323012656) (lf 9224173767756588924964) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3457393)) (node (node (lf 130854635831471) (lf 9371909859828724056118) (lf 130854635831471) (lf 130854635831471)) (node (lf 1810645) (lf 1108016358136594440) (lf 1810645) (lf 1810645)) (lf 9372063017957162926262) (lf 1135043453861691459))) (node (node (node (lf 122891) (lf 9150404799263056248856) (lf 122891) (lf 122891)) (node (lf 4094124083) (lf 1157562552583929868) (lf 4094124083) (lf 4094124083)) (node (lf 8523604059) (lf 909824986230177806) (lf 8523604059) (lf 8523604059)) (lf 3293449)) (node (node (lf 10330573028833030774792) (lf 9371702681051725103134) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564833) (lf 141303619682342) (lf 1564833) (lf 1564833)) (node (lf 1117024664621465800) (lf 9076536759274302636058) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3522881)) (node (node (lf 12080971941) (lf 7896026214343152943150) (lf 12080971941) (lf 12080971941)) (node (lf 1695823) (lf 84664140349448) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 1071954575231434790) (lf 16846315699) (lf 16846315699)) (lf 3219847)) (node (node (lf 11879653521) (lf 9371927876426256826426) (lf 11879653521) (lf 11879653521)) (node (lf 8120901705) (lf 6051225687487578062860) (lf 8120901705) (lf 8120901705)) (lf 1702429936633724986) (lf 6346391609265000529936))) (node (node (node (lf 81000833945388945089052676) (lf 7379409283991684235292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9224227824150620029082) (lf 137449758998542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371950412022486253726) (lf 1108000964973576206) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293463)) (node (node (lf 981886983952629915) (lf 7379535385880762466334) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14228750536) (lf 1157552661139882058) (lf 14228750536) (lf 14228750536)) (node (lf 16980517069) (lf 9224173762259030786074) (lf 16980517069) (lf 16980517069)) (lf 3227987)) (node (node (lf 101166882300068) (lf 9150512897748741242926) (lf 101166882300068) (lf 101166882300068)) (node (lf 7583965201) (lf 90162503909384) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 1108016358136594470) (lf 136905641074869) (lf 136905641074869)) (lf 684626312694005776)) (node (node (lf 133053390700723) (lf 9372026969911710318676) (lf 133053390700723) (lf 133053390700723)) (node (lf 67626206978075) (lf 1098955282677284876) (lf 67626206978075) (lf 67626206978075)) (lf 14020102025499227619388) (lf 9371729694952907980816))) (node (node (node (lf 9961593097067841052682) (lf 8043564128240474112028) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12685058221) (lf 135250735710230) (lf 12685058221) (lf 12685058221)) (node (lf 2105565) (lf 1125984577425457174) (lf 2105565) (lf 2105565)) (lf 3359007)) (node (node (lf 34636696870935) (lf 8855419026968287068190) (lf 34636696870935) (lf 34636696870935)) (node (lf 12101532535098593320968) (lf 1157559260223012968) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 132507192058063) (lf 9076897047244492931098) (lf 132507192058063) (lf 132507192058063)) (lf 3195235)) (node (node (lf 11879686285) (lf 9371765743541136310324) (lf 11879686285) (lf 11879686285)) (node (lf 133605361361107) (lf 945853783786012680) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775538359) (lf 8781596046065551425610) (lf 136905775538359) (lf 136905775538359)) (lf 918826688061136936)) (node (node (lf 9002857885867424759972) (lf 88520081375240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138003676356763) (lf 90162369576974) (lf 138003676356763) (lf 138003676356763)) (lf 140204310388959) (lf 9372026932528314974224)))) (node (node (node (node (lf 40133852209157) (lf 9371657641756916432920) (lf 40133852209157) (lf 40133852209157)) (node (lf 8120639529) (lf 88520081588236) (lf 8120639529) (lf 8120639529)) (node (lf 14832853205) (lf 909817289648668686) (lf 14832853205) (lf 14832853205)) (lf 3293443)) (node (node (lf 14228553884) (lf 8043735265026314502172) (lf 14228553884) (lf 14228553884)) (node (lf 516157) (lf 1157559255659610148) (lf 516157) (lf 516157)) (node (lf 66528037642281) (lf 1071972167417741334) (lf 66528037642281) (lf 66528037642281)) (lf 3227955)) (node (node (lf 1319057) (lf 9150666016837537234984) (lf 1319057) (lf 1319057)) (node (lf 1495245659191222284) (lf 1125976880843948040) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16175194289) (lf 9076707901557701165092) (lf 16175194289) (lf 16175194289)) (lf 3178869)) (node (node (lf 7583703087) (lf 9372026953419035902006) (lf 7583703087) (lf 7583703087)) (node (lf 65426781003799) (lf 76967290454028) (lf 65426781003799) (lf 65426781003799)) (lf 113643749955257345633878072) (lf 6198790635077291409424))) (node (node (node (lf 614411) (lf 9371783742546483036184) (lf 614411) (lf 614411)) (node (lf 8254906427) (lf 10804838414) (lf 8254906427) (lf 8254906427)) (node (lf 6375989279) (lf 1098976173398310926) (lf 6375989279) (lf 6375989279)) (lf 3244303)) (node (node (lf 32437673631771) (lf 6862972508620426952734) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548449) (lf 1157536166854606898) (lf 1548449) (lf 1548449)) (node (lf 1117024664621220008) (lf 945840589646381082) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3195211)) (node (node (lf 161631296618535) (lf 9371765740242601426990) (lf 161631296618535) (lf 161631296618535)) (node (lf 12322848423588720623630) (lf 115454224023560) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68727597867093) (lf 945866977925742630) (lf 68727597867093) (lf 68727597867093)) (lf 3375485)) (node (node (lf 1378133375436881971) (lf 9372062984415078187066) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14564384969) (lf 9224065668171392303116) (lf 14564384969) (lf 14564384969)) (lf 140204578857147) (lf 7526983229984559317008))) (node (node (node (lf 112711552868493) (lf 8043492070646436053020) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124085) (lf 10804838422) (lf 4094124085) (lf 4094124085)) (node (lf 761945) (lf 1126027458379579406) (lf 761945) (lf 761945)) (lf 3473689)) (node (node (lf 33537051025421) (lf 8043618172535514284062) (lf 33537051025421) (lf 33537051025421)) (node (lf 1736908) (lf 1157560357721391178) (lf 1736908) (lf 1736908)) (node (lf 138554573144268) (lf 9076707896060143026202) (lf 138554573144268) (lf 138554573144268)) (lf 3391829)) (node (node (lf 127555698294953) (lf 9150548926545760272430) (lf 127555698294953) (lf 127555698294953)) (node (lf 14027432137) (lf 1071946878649925640) (lf 14027432137) (lf 14027432137)) (node (lf 1117027414004367540) (lf 7748542335944778924082) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 900799095143686160)) (node (node (lf 64324987412517) (lf 9298239996915272777818) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694859) (lf 8781451896792614846476) (lf 67626072694859) (lf 67626072694859)) (lf 16980599029) (lf 9371765723749927010320))) (node (node (node (lf 9346855575561) (lf 7896026204447548293148) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091053) (lf 738678859909857306) (lf 16980091053) (lf 16980091053)) (node (lf 2105553) (lf 945846087204503574) (lf 2105553) (lf 2105553)) (lf 3309861)) (node (node (lf 52231030431771) (lf 9372026940224896368670) (lf 52231030431771) (lf 52231030431771)) (node (lf 15638077641) (lf 1157559260625666158) (lf 15638077641) (lf 15638077641)) (node (lf 132507191861423) (lf 909817289648685092) (lf 132507191861423) (lf 132507191861423)) (lf 3342691)) (node (node (lf 846773498580074636) (lf 8043618185729653817398) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 133055538430163) (lf 1125997771565187080) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905775440055) (lf 8781695125257353756746) (lf 136905775440055) (lf 136905775440055)) (lf 819750794189783086)) (node (node (lf 65424633258023) (lf 88521021014024) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407790235) (lf 115454224023566) (lf 138003407790235) (lf 138003407790235)) (lf 2105473) (lf 6346382606463792283672)))) (node (node (node (node (lf 9740061028098951421956) (lf 7527046284777389129752) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16711622839) (lf 945844441829752844) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 1125990074983677966) (lf 14832804045) (lf 14832804045)) (lf 3416479)) (node (node (lf 47832447000599) (lf 9298140883638609985564) (lf 47832447000599) (lf 47832447000599)) (node (lf 499761) (lf 111061479538726) (lf 499761) (lf 499761)) (node (lf 1621357445551554600) (lf 1126035154961088534) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391797)) (node (node (lf 29139809902597) (lf 9371765739143089799212) (lf 29139809902597) (lf 29139809902597)) (node (lf 13758980237) (lf 2550251528) (lf 13758980237) (lf 13758980237)) (node (lf 16577896691) (lf 9224317882944665042980) (lf 16577896691) (lf 16577896691)) (lf 3277175)) (node (node (lf 7583703057) (lf 8043699252721969889338) (lf 7583703057) (lf 7583703057)) (node (lf 14967038163) (lf 909804095508955148) (lf 14967038163) (lf 14967038163)) (lf 9445854497302006923448) (lf 7526956208386795044880))) (node (node (node (lf 42332338626565) (lf 9372026936926361485336) (lf 42332338626565) (lf 42332338626565)) (node (lf 67623924949019) (lf 111061479538702) (lf 67623924949019) (lf 67623924949019)) (node (lf 17114587355) (lf 1044946171204288526) (lf 17114587355) (lf 17114587355)) (lf 3375377)) (node (node (lf 32437673615371) (lf 8855220868584682405918) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105529) (lf 1071954578654478386) (lf 2105529) (lf 2105529)) (node (lf 16846282987) (lf 1107970178647638042) (lf 16846282987) (lf 16846282987)) (lf 3342667)) (node (node (lf 22542605918217) (lf 9150422825756193669166) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 801725399422943240) (lf 16040714443) (lf 16040714443)) (node (lf 1675407239156768852) (lf 1107996566926999590) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3473789)) (node (node (lf 102816619602099) (lf 9371873843126332932172) (lf 102816619602099) (lf 102816619602099)) (node (lf 16711885013) (lf 8781388846397831544844) (lf 16711885013) (lf 16711885013)) (lf 9372081034555501134010) (lf 6715389541134645952528))) (node (node (node (lf 112161730035853) (lf 9371657643955939688476) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094074909) (lf 111061479538710) (lf 4094074909) (lf 4094074909)) (node (lf 1056849) (lf 738675003700232214) (lf 1056849) (lf 1056849)) (lf 3277083)) (node (node (lf 85837127663781805736280076) (lf 9371783745845017919518) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503909065) (lf 1157555960211685458) (lf 15503909065) (lf 15503909065)) (node (lf 138554572898476) (lf 9076743924857162055706) (lf 138554572898476) (lf 138554572898476)) (lf 3375457)) (node (node (lf 1342104577880981514) (lf 9298140893534214635566) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14027399313) (lf 111055640772616) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 9076707909254282559538) (lf 69827109511255) (lf 69827109511255)) (lf 1134986279256612880)) (node (node (lf 12416622771) (lf 9372063014101892137072) (lf 12416622771) (lf 12416622771)) (node (lf 104576584825608357357961290) (lf 9002920912068589207564) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 69827243729007) (lf 8855274904083629555728))) (node (node (node (lf 82209907429036952849072136) (lf 7527109337371195686940) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228309023) (lf 1157536165243994138) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 111055640772630) (lf 1925351) (lf 1925351)) (lf 3227943)) (node (node (lf 86441664369572614550765582) (lf 7600842277067709333544) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12175202411205714526218) (lf 1157562559563251828) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9372026984762366017742) (lf 1098968476816818212) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3211631)) (node (node (lf 3154436111) (lf 9371846809433940754486) (lf 3154436111) (lf 3154436111)) (node (lf 1531287651155116117) (lf 1098989367538040840) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 140204310323415) (lf 9003083075740035301450) (lf 140204310323415) (lf 140204310323415)) (lf 1116992771199623222)) (node (node (lf 135802102669491) (lf 115459526115336) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 738675003700232206) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056881) (lf 7895909108658213191704))))))
set_option maxRecDepth 524288 in
private def p22809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12544bf849712160774301899b0bee0afc26c84d71c4625bc29c8261059a26241d5840d0baa1cf431086d906fd39be302860305860afc2c785549303181c30181dd09ae136430089970c0a266424a897f092e242c24982c3057e0b342c7855a923f2bd456783d715b5141e23f86070c0a180c25884af02560b3426f41dd8c0218144cc8603133617dc2838119123e25bc098853904c2084c26681dd13021a8420886210e7a175248fc507123e12ec23f86010c0a266430389970c06266c15c82b103c209344be8e710a6e262473782cd09be04ac48584b1092e2612737c60105620ae4126897d0c0a2664303899712fe12bc24a8985957a08f457a491f8906181430181ed0aa9141e25d84830c0218144cc8603133617dc15c82b10a0e26144b785550a7209841098aff123e13344c084110baa1cf431086a103b606cc11e8a97849a25f248fc603152e141e24186050c06141c1c885528a0f141c48f4985897a12e424186050c0639bc2a98507130a2bda737c08f1cdd141e25d84830c0218144cc8603133611dc16282c3057e0ae415885370a7226244b7808d011e07bc0e7883110f6094408682190766105413380b301ba199c30f8653015e39bc283808902b21f5c00c890a9cdf11dc16282c31cde1334043805c9ce32bfc11e8ac29cdf180c54bc607065a137a513c72d0dd9141e30086051332180c4cd860705860ae40bb84d909be11fc24184af059a154c4c48537123d1416283847f0a0926163008607132e11dc23482c3056213840c78343126e139c4c2491f944e180416182b9152e05dc0b5891e9cc314b47304e6d8a5e09240e74e6b859200c417f4db98a4a36e2734c23d1bbd399e30386030972135a732c36b0da3001c36887030c2519ee12480ca8c53008433d872d0c51398e6f3813a9cc3180c30085bd07ea184272fc2c30562062272ec1f50c19396e0b48d9a9cb312a42d04e39835238e2434ce5904ba09644344e5990ca09944454e3b9c760382462c8c500d222d272bc2b108d2040a72ac2ab0311394e1c880949ca3390c1fd4e4f84a2393629781ca9c9701a403388069c9314842424e45887a3914723c41708320b5a407c80f00ca208a353c6a7054d366e23e8d9b02c539161a982f308f5390e1b983750a5a0ffa71ace35054d163e09581588b17162c240858e9c8314ac0e64e3f8c4e1baa71ec4e1031d38ee23086670e761b8271cc12b029d38de089842700b203a236bc73b0dad1b9e31286e708c11b1e37486c69c6b1a943a2c7470e89192e397864a9c67347c1ec8d188d3f1cec34f465d8e3a1972718c4bb09b938be1c881ee9c5b14bc0e74e2b895a1682714c4bb09b5285650a8a13058d09be0d4826f025605da713c1151c2e11cc1634e258a4e1212711c12b04de07ba710c17500b5387e25d8484900b044408a8804878302441e080968cbf197c70ec7030d1d386e0f081cc87830f0470b4e1983c202421e2c115078a02c270bc115016137c66f8867c9c2b1ae43674e13891e1212706c2671c19384624684848c6f1c7431b4e0f897e12122f3c5f90bcd38362fd8415054e03843538e0b8e76199a704c2a70e1e1c443554e0787120dda702c52906f1380e17a82e88d931d1c3644e0183da04c26ffcde7026d1bbe377847c9bfb1a04326c7030c9937de23b82c50586015e02b80848c23181c30082c30562184425f8df70312140248dc91b0605183e30780069bf700bc0bf81669bf3373433d461d8c3a1a4a6fbc48f0c2137d63488619800e185e30c86169be7187434246358e5e18d2306c60d027537c639786cc8d731c7435c46118c06180415c82b1097618442e185bd0a5e092a304c609000d19e630e86789bdf14bc2424ded863e0b5a308c4bb08de11a43088de507f50da616583688d1337343444da9800e36a40944615837a185434c4deb859614e429b81bb1bba0da2369c6dd0da537a6165853d1bc5265638186d09307181c30286011332265427189829bcb181c3018de48c2b1854379c6f3059611f26f3c47d0cfa1cbc3774de5863a135a6f1c3691bc31b4430a8dce9bbf0b2c1b581bd1bbb1b4c36e869a9bb7061c09d46118976180c300852d07e218442df4dd9828204e26ebc1f71b7b11f46de81bc8c1b19f43068695037937566c886949ba706e46e8c6950c1a19f409c4a7183ea29c26e7c6f308f9373639686729b97371c6e4cdbd08f9371e0eb81ba9b8b0e2404b4db5859236d26e1cd990d71370630286030716154a6dfc47d037636f63798dbb8e061a6248dc0070d721c743074611878e181c30186111236135a6d7c38905ad246e56882c9062236cc3464611890a08b430846f18aca25aa346c2c9006e0c02308cdaf0de21844346891a9b5f124415882c3031611f416481811b5d36e6302860303c615526dbcdb306051af636e86bc9b6b36cc1804a7f8d16183433e8136923706046c78167006e29fa48bc6070c0a180448d891709ca24126d9cda10d7136c630286010742161a6d7c2bf05622b5c23e82090eef181430087770efa15843bd4dad8592181c300895b12c2138c1814dab824e001c6d4c6730e5a18226d3c03302cd369623e8d9b02cd368e38e868c9b4318446cfc6f108f9367623e8d9b8d1a366638e86f09b2f06046c78d958276364e3458d918e5e19f26c7c0330302059a1b2c2cb06c9) (ReplayFast.packedGroup 6 0xae415f8e27107e11dc162805301121fbc31280550032016448c40558c02181c23b82c3058a014c04480550fdd1896300860705860ac415c82bf1c4e20fc23b82c500a602243f780590dad187e08580e085cb04344494265854e02b435482618e4e19520cec6a9054d03e63038605090e12ba02cc6070c02181423482c505860afc158810502ae23dc24582e5095e274c16e809d1396019c51940558c0e180423482c505620b744e589f3020a019c47b40538c02181430389df0dda20fc10c83b30072180c4f082bf0572015414f826704c209944518975124a038c71b8053033a1fbc1a481d9003238e448c40558c02181430389df0dda20fc10c83b30072180c4f085f7058a187c22c8415081a104445189cf033a038c047805900aa25d449287ef0a72066472b88f701f2165c24981d900321a8448c41d9821a0762310c6550e4e190a07cc10d0e4a1ca431086250c861aa432c807d054e03e4055461f8c02181c23482b1058a041447b860513be1bb441f82190766043430189e112e6274c04e80ab0cce194c29a861f0e7125ce300860708d20ac4162810511ee1bb441f82e58c0e180423b82c505860b9417089cb010e26ec3f7801b00ce27ca333c6010c0a181c4ef86ed107e08641d9810d0072180c4f08a6d015614dc29c8653139e25d430f808f0cce243c451496f830a2ab239cc5f70e7217524a5c6e90cb1243e13380e0842714e4109490b8c4a043432c80ae8e8f1184322c6550e4e1b8a311c6230c8919be3a3866e912702bc0ee80e090f71a5438dc72f0e3520e66ee81b88faf1b441b346138c26001a391c6050c0212442c4470f87ae39a2386c477058a0b0c04346ed85860afc15c82b11c4d1b5e3038605096e18044ef883f123226ec24d801d14051ace5628a71156519261c882d68c4f2b4c1eb8afe8a0f0afc15c8e2e88b7189c32443af811e017a176c6ed08f909be2df8af4842f11f46e182fe833b181430089c70c0e271430182c305720ac426f819d042e0bb426b847f097605dc13784b11b72243c1268497130a2682176c19d0c06181c26f82c305720bb40bb86010c0a271c30189c90a6e27040ce82170c0e180c26f84d70a0e181430089c7138a04ac487849708ee0b14161808914061f9c00c808d1071085e30186010c0a271c4e48973042e14e4176ce6715ee180416182b103162abc0c0894a842f181c30286030aaa120c26b41dd8cce1cec329419d8c0a18044e386031392067429c81dd12e50676301860709be05d43028601138e271416182bf042e0564487849715de135c241819d0aa9085e301860709be00e430089c50bee11dc23482c30562124c26b8e67097612f410b889300a61f9c087819f069e144c38986250c8e01f40c78343129601a44df42178c02180c4e485f708de11a415c82b10216105413385d50e82189433680df016609441ff89a1017a270a0cec6030c0e137c3028601138e27244e285f7042e067424b82ed00a6224c20a826706fa175422d873f0a260eae311870e85db181430089c70c0e271424b819d042e17dc3f3805d069e144c38686210e4a165c1d5808f1381077630180390c0218144e389c908ee0b1416185371382023c04688931072042c20a826701c20ecc10c86670c3e194c05781dd121e006404387e683bb180c15f86071c72137a0ecc0810117190c3108655015d015e0ee86010c0a2664303860309ae015c1d583af13120b344bf405780ae181c30181dd09ae076430086051332266c2fb846f08d2022c29b8539131225bc046808f063a0b34418887b12fe043420a826705da187c333873901ba174c05983fb13260f6c1ee8aca85db1804303899706961acc176408b83b2180430289990c0e265c301899b0bee11dc16282c3011621ec085841504ce0df42ea82a10e721d0430f86250e1619b428980e1069e00e404487d68117181c30181dd09ae13640ec86010c0a26644cb85f70116165c39286210e1a37dc3eb83a7833e0d3c289421384c21752045c219042620c4045896e86fb099c20a85970baa1c8c0bec73b0e71015e3008605133205f4485821706c2181c30181dd09ae13640ec899b0bee0df44c48057074e165c29c896f0dae37dc3eb8019011a20c236bc6070c0a2a5c50143a78bee180c300899b0c0a26640ec836102fa242c10b837d131207741d383af131e25fc1b682df0909015e3008607132e067430181dd09ae13640ec85f708ee0b1416187250c421c34289834f00ae1f5a1bec537075610342cb837d0dae1c8a54bc48b096105f60be89818a4637021bfcdf9027105f6300837f02fa25bc30181dd0c0e136415f8e3882fb1804302899912fe0ebc30389970696180c0ec899b0bee0b0c158853904262bbc2cb84af090e1c945578af70c421c34289817d031624da1bfc6070c06077426c86010c0a26644cd82bf05720ac44c0837f094a1214298852d1c4625bc29c8e71152d0dfe30081dd0c0e180c26c898103b218144cc899b15de14e41bf896e9303148c24284a51cdd1b6673784d88d430b0c15f815686ff181c30182c3057e163c26c41d98c02181c4cb8605133212544bf84971216124c0ee8603133617dc16182bf06fe06cc26c84d7059a262429b840d02b20464095896f04c2084c0ec85d50d421c9c39e465b8c4e196a1bfc9810c02181c4cb86051332)) (q (ReplayFast.packedGroup 6 0x42c33647039c96203a37dc10b1c191be62ff87ee8deb17ec3e242138bfa084a374c6051cb11b7610e82008d6b181471545978bfa165a06fc10b01bd037608580dc81b7042c06d45e38bf2178a2f2c5f90bc9173e2fd85ce8103043c040407d821e01f2286c5ff0a19144e2ff8512815f043405740ab821a02aa054c10d015102b608680ac8ba317ec2e845d58bf617522e6c5fb0b99174e2fd85d285ff0b2417f430185920c02181c2c90605143e2ff850e8d471ba435a46718dd219c2003c6a3000d1a76351869c8cc71a8c33146618dba1982327c6dd0c9d18be36e862e8d971c4436546c58e221b12361c73b0d851bae38187188c671c7431946e58e5e1bea315c72f0c551b8e39687168dc31cb437c447d8dea11f2230c6eb08c11b7e37284608d5b1b8c23046ab8dc2118230dc6df08c10a9e35682a68c171aac15340078c36001a1b5c60b000d0d9e165836682130b2c1b540fb821203ea07ec10901f901fe087807e81ff042407f486b8c0221aa2a8c6030aa11bb608786ec874f17fc1d348ff8442388a041c1170105021e08b8086810b045c04240e9822603a2082c11102091476303851c91fb12f46f245a18c0a16822fac6010be9167e302859e8b3b18142ce459b8c0a166a081c111020517ce30085f28be318042f845db8c06176a13ac2751c6d1a660de869902c91abe15384611c7e1aba399c0e301a11a9635282a68d630a9c35886ae8e3f06f40b386999c3a1a62380c0eb01a5064e23e8d990e0106360c682ad03251bde2ef87308c7b1a8c31e463b8dba18ea137c2c3057e09bc24581568d17255455a468583e208b40e7467d8b2a15a2308c92b0c0a18044a98561129d1416381871e89371c0c39942e7857e0ac4104426f8a0a123c4b782e705620b0c0c88491091611fc480826f09361a14579868b06622b5c18786110cf91a1624584910a0a0ac4161848f03220b9c4b7890104de1a1424dc6050c022aa4559868b120a126a33ec9010a0a123c4b782b105860644248848b0cfa1a1447e8af28d17181c30288ff129e125c4a6468584de2404282848f12de0b9c1c982b10586064430086f103e2376c34286a30dee1a2c482877d08f9241630386050abe138c4b1468b8c0a18044a9855f129d19f6302860115522acc55a85df0937014c4b58497120d09be4808505091e25bc173839305620b0c0c884910916120423f86030c020cbc16d849b15522bcc37881f102761a1433e86a30e5e1c1c34584ed1bf6177c116826e92031414247896f05620b0c0c8848b15da23f6171849a85cf0b0c24582bf02ae0b9a308c3f70c210b9e282848f12de0b9c15882c3091e0644248848b090211fc3018601057e25644808aa915da2bcc2ef86f115ea23f4101449b8c0a126a481c22d1bf523f62df82490c21126e24d8903120a125447e496f82fe25ba339c47d144e19ca4bdc97b12fe180c02b897b0b4e2642398c5af1b421cc224dc6070c0a126a4c1caad158207d453549578276185e00386170d05255656381f514e9251e2d3860c928b177c38e870109d9249623e80070c2e1bd2359c23f0c19141624885048b7b268452c86b303f22a72282c601090211fc30189890b7a0f1c2df822d05860afc1588189147229343088e6107ee09245218925091e080c51e8a4903ee377c0c085050abe260a480c6070c0a2402481c4970932251a24dc9631206126c4a2490192ae240424b89548d271a4c2d786a30e6926ee6f0836a93431acc0fb81fd14b9266e6f38138931312444c4499983ea36f24c4c48f1311265e2ef84ec8de3181430086f1132e15842af892e932f180430286f100ae158c4ac49939bea059a37fc72f0dfd015615f82b10406015402b498985860ac45288a49149a063c2ef85050db3060451c450580a6120423f86070c0a180c300896b0916291428284970db2241a4c2c6f708f925ee301805712ee16944bd497f8b5616a405849759cb613624b9c037042d22fe30080b112c216a44a147cb89c61f2c03388be924b11dc234848f0685139e27484e700a524661648db2921f012c3d448f780ce01a445e48a38036066402081d8912713ac17f86bd0e0921ae21f85f48de324cc378895690bf364c0b0483f86ae106423d45118bfe14423f7c1970a1d15462a884210bb51f3e30182250a9a16723e2c2670ba50d4e1db844306a611ea3d5c4b90a111ce626a82d68e531ca43e781970fdd1ca60cf819512cd0386087804308260382393c10b04c60104070438b8a460e2c1bb464584320ecc23086450155022e08782190766022c03f47258c0e1814245870d85ea12ba162c491058914165258a450b2a2932162c5291b6103e618f805c8163014c30186010c0a278c28289bd092a0b1423b847308d20b0c15f82b1010e1fc40588105108223e400d89f31406019407c87248a0b0b743018601139a1c9c38687f10c0e0b1423482b1020a23e40338a491cbe1412323c6e90c8d1c9e301860100a60b0c15884e109ce1c960c8896c8ddb067c1a7807c8daf0e4416a46a9894a1212350c415121e199c2ea466d882a099c2ea80dd0ccf1d0432cc6e90cd9195628f848481130224450888d0186217a044c08911be02e44d746259c12144a044c0bd016e23d202cc0590f56012c3e2405980860114435405595522bcc0fb8abc80a7180430382c30562) (q (ReplayFast.packedGroup 6 0x241a058c60108de11a4292853107f22584058862715c102c6302860112d602c429c8595124e2bd40e188be842f18040fd877d042d07ee15f82b103f614b4293852f0406085c165877715c9085e30186070906135c1968725063a14bc293852d0a4201ac18884d9042e25d45694217857e0ac4101834b14322acc554821715410d2e0b4860506962adc56b8acf03ee1654499434b88e611a41a583a50de10d2e515802b1b3507ee03586030c0e120c26b8311069614ac292853103f60b2c2be8b0315fe0c74392832d15b22bd451782178b2a00ac4b182168afb01ac1a5852b0a6207ec16586030c0e120c26b846f08d2177c18e832d15ae0fe451583d7005611f435e8dac86970afc158820106950db655a8b0303ee2b1a1a5c06b0c06181c24184d70c0a1804237846906960b1428f858b06da16f4345857d12ca16944ad831d07f115f6345839304de181c302860309c615f44b4895105b212bc4a484951552299c0fa8abc8afb138c302846f08d216942be895d129e0c141fc45bd958629b40fa8aae8afb169429b857d15760b2c6f083648afb16943088a6303ea2a921b6c26f0c0e18143018933126224d4271892b05b212bc494849515ea2b6c5778abd0b4a18421a5c6070c0a180c23984690b7a24cc49a857d0bbe1bc41d2836d13023a941a5457d8b7a2c0c562894715651436416809d11910d2e4c384e5125907ce303860103e6250a028c02500a10a0601289bc83f72b942ef8ae883e7138c49e4197847a04ce014869880d73a6403588fd15a101ae74c89e90c0a18042fb846f08d20bec164806b155a260c295852f0a4a2bec57e8af703e614c41fc8adf07ae07ec0998053016225844ed81970b96165435887150a1904ce0f985610502181c30286030bee25744ec89d50266065c2e586b10e2a1be4286834b1d5101ae17d8e990c0e1814237846900d6157416285270a56147c56f8afd07f22b0457b83d70f621f4c46282850afa169c3088ddf13aa10d41a78ea30bcd15f6142855d0c0e180c4c889d70afa0d3c4e886f9086a1c243a285e6918b181430080b113b614e429b81b90fd337741b447d39d3201ac1628adf0a4e2bf41eb846f05f611a41fc86070c06120c26c84d70c021f4c6fb87ec8fa7180c303848309ae136417d806b1d320b1456f852715fa0f5c3e9852b1582147c57b846f08d20fe430286111bee1fa23e9c46f058a11a429383f90c0637dc3f547b18c0a180c300896112ba257c308c5a71bd501ae30186070906135c26c8df71d32292423b82fb08d20d0c57d82bf05620414104806b118a019c032861080d71f1c3e9806b0f613aa637786e509413a9e30b81388db3061436c4ea58a6e2bfa751c6f90e930eac3a44ea18c863a7e13080ae9217242c1534975806e181c30184bb12e9258e27386070c0a18044b184e312d53a76191830a9d3700a40b149a182d6261433c89a09d3309bc30386010972140274bc4b909fd3a5625e830a9d27087c2cf427181d209c404a4e91882e0ffa747c2f305a9069629683f506ed02160d28084948708ec5214a6594ce29941634e73830239ca730c5211cc139e60c08e789d1b06046ff4e8b82fa1a9a744c39706cd3a1e6fa81649cb705fc72d4e85895a155a741c1f702713a060fe81389cff0fd46d049c982d2272273ec1f9037939ee2e485409443288450f82c695072a0c54082c69cf307dc09a4e7783ee06e22a0c5950a8139d60b18169025a04f409b4e7383ee04d433f86811b4636ec0b189050371396e72d813d059237fa72dc0370592396c0964e7183a204ba737c16902c929c61cb8a709c6b38d42f24e678442055a730c1e3039539661e3836893a700dc4e986910d36262272bc23b0e3d1c1e30e87069c970e241ba4e3f9b76184a71dc52d06ee0dd41cc8db290d717142df829110d538e610f859c841714b41ba420784160aac1034e37818601ca717c38705a938ae0a281389c4f0e141bb4e238a5a0e241ba837705a20e641788db29c3b07f40fb8bf29c1b0bd4704c38905a937e6114859c9bcb121c2424dc38d1a0c4416b4dc18a5a383a6d9c3e307d211ea6d8c38706e9368629683789b3300dc16489249233246417f4d9584921cca54ece1506d12a5e0fc8a3294eb0dec1b44a7183fa02922e1c2190d5d17062e184830b8129ae0c2816294bb06146cd4a5986a20b4a528c00b0c3129360bf8a4b83fa04ea522c2f505a5290e0fb871e912719c4153472191261c8251ec17f027528e66ca81629467075c0dc4a2785d6280e1bd82d493e704fc6ff49e182fe058a4efc1d10261274e36986bd139f0f6434689cd86d2272e188837b05ad272609e812c938f16542a149c5912611f24e0c6190d3606e24dfc5b1090917ae2f584fe86570cac16b428f851e0412028c07700a11f2e0e885568c13051c00581248253183c3048da31b9a0594094822d0f9520e641c8366937b01dc004860f0c6601424d0c00d0249262611d894c92df16544acc6ef0e371c6c2b44955897e123c724494d83760594482c1d102d204c2480c0e300bd228e29782490399224e3698366901f07940e647ef8a5e07323e5c1d103991f161ec81088e771af4181472f81c6025a396c50f0e3b0eac36f4719821638ea38bc34d11451c4616488928c8b13a43e5410d821a1912350c10b0d410df62fd837c8cdb) (ReplayFast.packedGroup 6 0x29b613b8a67834205da532c52714c712ec2e34a5f897614842eb85c4949313bc517c3550a39245e0ba8981065a136c48b84dc92370b24198891a8d9f1a5c36781bb06d207441bd809694570c7c1844933851204c4499812e931f0b2c6f1498b89160bd425948eb91d62752476c1e3025d23ae08b811301f2264241dc111022a262c475809b107520f60888115131e23b404d883c94330e5c6ef4991805226424f4c11302220adc157892893b3045c089805a93ab00dc0178a3e93a3045c089805c937b00dc0198a7c8ccb037407d866f0cc90a5e05582610339077614b829903ba187a4ddc525039526460178a0c930f0dec04c498380ca28324c0c17502611e863dc809b0f4125fe54f81fd14bd25ee10d812e8a23067c1a785108c4308641d980ad0c4201fa4bcc21d0346055a4bac3db06d125ce0b9816d04a909ce13985508ab71ce42ad43b98772166a226c35f010d0a5607180ca82070a54226810292d30f0c1df82d48fd310ec3f4496587ae0da24b1c131044204b21aec35d0a3925762c48591077216824adc4490be525661f88da08fd30edc3f4495186620c0a4a4ce150211251e749856f090924d618d82f3058d24ce10e82688a13112c226850884d306a413482549263044c08a8e18925b00bc0034929849a032a493c113022a024a48fc53106e9245e13984cf0aa20b5a483c4d909b609cc212c4250bb5240e1aa84f7034e147247ec2c91b6d23ee0fa8ea6919338e42b785771c3d23161dc859e917f12fc2438e488d6b08a435a48b3882a05f470585d30482037a458c31d1d290b160a284a1058a04e20eec1dd015521162938e10907f0cb416942938a2a121c281829309fd140e24385150a0506ae20c841f06ed017e02f805d0356021a1c2c385012e024c1118e16905b145426d405380a6388a3ffc0531c751fee0298db28fd3014c41f435380a60d4a23dc0531c890b1e029847a84ab014c163425384a60aa412a47d38302250a308c61111e51ec605c888a8efb009430c4161939205823bbc9411286169449d4193832613b23a4c2dd05a51cee29883788e4b0a1c2f2472390aa026c3ff470f909602743fd46f99122238c05b899e8de30fd406646d9908a22cc05e88b08d27196406e468b827a1282339c145026d18d612081668c4f07d40dc46158c3a0592308c9ad016e227a10bc02d042d181e0178da48c0b18d4038460387ba36d2300c673024d17de1ec83688b7b373c6dd81b88b1700bc038457d9bce376a2b3c3971375155646a88c3013e2022283c5a511bd139e2988e4a88ef08f46de447383f22562237c55d0bc511a637182ec86db050409b4055806e0152173c7e903750b166f986fc858707c40e881ca857f04f473842b989721212158c9d90b4e26aa029ce5f00a509be3a4850e842f03b403941fb8d26059a029c8fd00a507ce0c3813680d7060409b405580aa059a02bc17d0d55015639d869080a70afc158805700d6157410181f300d60b0c02a826f090a12ec15c82b100ae093474c860508de11a40298983158225ec11e83f912f226042ca8af680a701ac0f982c300aa09bc24285df08ee014a0f9c06b0aba0b0c02b805504de121425d8e990c0e18143018afd158e2b6401b821708e60db455a8aff0302154c2aa89331262141c24b8e7280d7015c02a826f090a12ec15f82b100d62c0c100872280d70154137848509760ae41588057049a3a640358afb158a2b5c11e8ab3030207cc0fd406b80ae01541378485097611bc23482c507f2015439181f1058a01ac55b8acb047a1852035c0550e4609bc30086050b0e0e4c0f882c51d32181c301803705ce2b7c55d823d0e3e1a640de84e702d21a6c26f86bd062201aa173c03707ae39a456081090d9e1ae418184e71b590b0e02a826f090a12ec15c82b100ae093439286050c022b3c55e8af505862bcc16287230b0e2b6c0f883930e1d0b0e3928abd15ea08f45678e9915da18042ef894309ce07ea02bc05504de121425d87251d32181430082c3057e0ae415882170b120b9c5768af315ea2aa42ef805703fa2992173c26f042e181430080550b12121425d86070c060b9c2b38ad716062acc16480370302014c0fd898509c618744b285a702cd159e173826f042e015424284bb0e4a0b0c15f84730ace014c2ef8aff156a36e454d81510282245c2b088fa8acf0b9c1378055090a11de25d84e7030211da239ce990b2a11ca23bcab503f62a82239c9630c0a11dc23483430db2253a173ce9900aa085c5688aad0592261430e81cf1206292210bc05504de121425d8e990c0a180417382c50b0e0e4c0f8821708e62b2c55082cb0a7111ce1648473156a14e60c08e6288e70b244c28dcf1be626541a58aa5030204ea1a5c3d70211085e5688afd15be0b241eb89ba83f70b2423e86bd130a187401b86070c062464181831112fe39bc26f41c38ace14146e740b1859225ca035c03705fd015630186070906135c196831d00d601542738311038628640588aa0838701ac0c08054816300ac48c40558c06181c24184d703f6085c02a82c50c0211bc234831d0e4a0fe44b0891f00a71c94302860112d6014c16182bf03850156302860103f625ac02982c3057e015439281c315e5015610b86050c0207ec4b580530c06181c24184d705860afc18e8725016201540e1c49702ae)))) (q (q (ReplayFast.packedGroup 6 0x61427789608393044408980cf1469037e06f8058832f0b04157818881bf044408980cf01be123c5434151833e143a06fc2c1055e38f206ec113110a037c49084d109a626b44cf841504ce010c06e40df8226221408880cf032e098c02084cf135a105406ec5d50cce037a02cc0db0072044408980cf00b2037424284c5098e065c490405981b600e40888113019e2a3415c81110226033c02c85a705820abc543815114f2062c0c0895f0986121202cc5350222044c06789e71142121402c866d13b901660888113019e045c26484cb1386018402c8a1082a303742d384850222044c0678a87039205440ad84e51246132c4eb41c98222044c06784bd137a29f408b868d06060c4427189d71136132c0218ad882a3044408980cf097a26f416082af0d7e18740b1818b02d2044408980cf022e257c43784c900822b6206ec1110226033c4d789a9090a12f425c8a7d150e1394271805481b700e40888113019e2a3415e82b705820abc06d80dd14f629e40a881c90b4a13c424284bd097229f4543818b07ae06041e8894089e3044408980cf151a123c54384ef8bbe124454543d195ca2a0a1e5c93d127e0ecc1a341c993ce11d415e8111020e044c08a88df111a20dc218840b0392138425c8de5090a12342cf89b707660d1c4d984ef09e2269456b8942868f067c1a7872c839329e416082af150e062c3e941518222044c0678a7901ba29ec546803901b6279c15e82b705820abc11b82310b5616a40a88a8307960f5c1e88a7d097a12142478a8703160d1c0c0848b022a209c23a82bd022e041c23c82c10a3a259c394834f036e25ac2a6859f0aee07220a8c1110226033c54685a90b5629e406e8a7b01b60af415b82c1039a2b940f18a77068e12e46f28a8502a2050448e434794f20b041578a87031606044b641b78766170a06ec1110226033c54680db057a0adc16082af01ba0d1c3f8823d005205943478dbb1b460b0415784bd090a06dc2468a87031629e40c087791b3d06de5458e7d03660af40888113055e29e410181f7118625f40db887508620a1c12f840b0cc90d1e0888113019e28441a384bd06470c8c1864347857a0adc16082af0fe103760888113019e2a3411e80390222044c067819715c2037453e419782d2045c089806114220114020887e81b7044408980cf057a0adc16082af0906149428f852314f62a0c1eb8a7d01b60c3406ec169064628440b58e0114ed036e0888113019e2a2c18683231422065c0fc8a528073044408980cf151a045c15b84710fd61f843f385db0072152429280db14f500e615b84710222044c0678a8d022e1fac3f085db0fce00e406d81cd14f5036e08b87e10222044c06782bd056e0b041578115047a1ecc3e0879d0f4e1f8c3e8843109aa1344205828704be1f643ef866501ba0d1c1c5809b0cd62a0c09986c507ae0c5201cc2b708e2044408980cf151a045c3f587e10bb61f9c4f38107058204542a887ed14f608f43d987c10f3a1e9c3ed843109aa134420583ad0fb21f7c1a381ed0d5605dc705803901b51fb615b84710222044c0678a8d022e1fac3f081e50bb51fae0888113019e2a3408b82b708e21f743f6823d0b4e29ec3f585db101f149440747e782d2044408980cf151a0af408b82b708e20b0415787e10bb61f9c53b816b1422018419187f18fe229f2572c1cd0aa20dda3f3c2b708e2044408980cf151a045c3f085db02d238023ecc7d90b561f9a570c1110226033c15e82b705820abc3f8c3d707162a0a3f0c7e10b5216943f147e18fc216ac3f84adf9bea3a6a4a4c94906012b6e0fb85bc91eb061451a45078a0e16a42d388f48a0f141c46b46938d260a9a56cc06114212b5e0348a349093163c4244ad39d3e1ab2568c113022204543f983a9076621542b9885a908f063c4234acf801e2492566c65b015d2b2e08882d9067e233c24a8acc8e4b10e439240f781ee0d3c0cf86af054e0364323894b0dda03b405540f7833e03da14bc19f076608641338acb01ef03dc07882969597099c20a834f033e0ecc10c86af01de0432563c11111ae044c143827f011215d44bb4ac592960ec45624aa588ea044410a8211115623042a786b4921711d415e81110e9a1d0c2f1855d0b3a14d42a58ac68ae711d423582bd055e15cc2cf8aa50b3917862ba80888ba3085448545118222044c05b85750112045c3dd834f04b611d415e81070f9e167c71c8ab711e6170424985351602174439f874107561b9c2f085108aeb11d423582bd055e15d42cf8aa51c712b1e2e888f2958b006c0574987822604544c340998a9a152c04c490b8032066c4854ac385b22262560c54f112d2af60888113018602f42d4885c9577045c08887b3033e236244fc1110226236c05c88888f63044408987b0913b045c08887b3069e0d1446c84f311a51ff60888113022a1ff405c88088473045c0838113022a221444f889d0f52200444d8233047217ec10c819f069e1ac438a850e91e3227405b88f0956f02dc20a88f2902704440898115102602dc4004ab585820abc0c54ab38136083444980fe955f044408985ab0b4e1842556c111022616943d8c7b111b9290e0c08a4295530c7c74e830d08f60b4a4f0c16b0249107601789e081d310740744aa58be222fc2fa4aa1844a153c2d04a9f805a001a54dc31d0619) (q (ReplayFast.packedGroup 6 0x235c01c8475057a035c11885fb082a097c150819b033e24344d486e909a6065c4cf83b30692010c30f87190cd203c413080aa84bf035c1188415022e1f7408888d708d611e40ec89a909a6267c1a4804304be188c362807d062a019403382fb1276268c27b834284bf045c3ee80d7046207644d484d3133e02d433580e083b310542fd80b5022e1f7408a88330222235c01c8475057a041c0898297069e065c2d08ac709260e9c38987150756191c35884ef041a243402c86b50aea267404483b108721b7a06bc0b5022e1f7426884d51352267c021841301ae19ac30f40d7822e1f741a7819f08d611e431186c507561bb418a850f06620bec2708343134502d601c811111ae02d408b87dd022a20cc15e82b708e20b0414e829f04c6035c12f8267124225c44d684d1099626a40ec801900361524486899d0a6a04ac47f85db02b214bc35441d9822e1f741a78115106611d404081d90c8e0eb41d98713134e065c28984931541152649084cb12e2045c3ee811510661e0c15e82c10032006c007890d133a1864095867702b2048c3548549152916662ea834900ad16060cf834f0c4915de08981170f52221401c8199033e219c26884f08aa311ac15785f30be2147c1e54545899e2ab2261c34f0e3a0e9a158c34900861aac3618314813300e42a08a5f0a6a044408981150562022404c8111022621341438431022e1e9c3fe8475057a1ec455684090b9a1cdc39f87450756178c2f2855d09c2167c24983a7110e12a426188608a83297c29a803908ea0af408b81110226045405e80c30f4a1fcc15880890b5610bc13e850110ba09742e787370e7e1d141d585e30bca1574270859f09260e9c42c84a90986210a280c115022602620edc111022600e452f82b10112215c13d88130a6a041c1198aaf047e153443982110d4e1a7c0ed44f18222044c44d80b711dd12760888113007211ac15785f1011211d415e859f1026045c28a84a9094e13c424e8019003a1f92278c1110226218c05b88aa89930c8c26444ef8032085404080d70d61132623a82bd0b3e045c3ee811510661454254890d0987006424eca0b1412177c502432388f20b0428f859907961472158c46b055e17cc2f88571097219520cbc039032e26aa118c0390222044c30841c984fa178a0cbc111022623c202cc0390222044c4bb88c3017221d201cc1110226033c02c8a11007212ec0cb85270b8a1724532832314fa297c15b82bd05922a241588a77046229ec0f781d7130e0722158c11702263882118c5270976073c2c08484832f065c01c852d0222044c0678059142212ec2e2837706f617241918a7d0592297c5448115012207440e4c2ed0dc615120cbc2af056e044408980cf057a0b0454182cb0072297c545805914222a2408b8113065a20fc03082eb05ea05d44fb8a8514ee16540a38ea881bf12ec4df405980b200e425d8a9a80b3044408980cf14fa00ac02c89190222044c0678a7d059229e401c8a5f151212ec06f816902d629dc0e48a850dde373c37286eb04622a2c53285e9032d08c62ca82310a1612740a289f6846313642e489df0a81072619784bb05820abc0e4818b0a2a121c27f89bf09b107261978503032f28d41988a8681bf044408980cf0592367406f40598222044c0678a7d14f2044408980cf0592261430e805902d2037e20e8a3480b3044c16489850056045c02c82fd01be011448740df822e044c3e1804310cd01660888113019e28d430e863d02fe01c4022841c807311ac15780df09720164118803880b3044408980cf032e016406f8a8d08ea11ac15e82b708e20abc2ed8a8903922a2c2f8859d046e2a142ca82b113b508de25c8515090e14020e4c0df0222044c0678059151a065c11b81110226033c08b83d114f608f446b81c90fb90f4624680db8972036a11bc48d0222044c06784b9127608f453d80db8a56121202cc2b708e2036c2ed805881b7037c25c846b055e036c118c5f1091a195202cc1110226033c5468197022e016411887c90b521f3202cc0df032e044408980cf151a11ac15780590be208c451a89e7079614ac2b58a7b047a08da1e5c48d057108de2708111020e044c08a88b7104221b42188067081624e427983ca8463044408980cf146a05fc53c41c980ca28d202cc4e100b2044408980cf151212e44f38475057a0724118859d0b42123428a8500846306540888107022a130c11b82310b52210447c89e3086201941e880fc898706540888107022a237c41b89b9136e10c4032828301fa172c1e8c219112501660888113019e2a2423a82bd0bba16ac21785a50eee2374142806501fa19c43a585e70aba167402c40df832e044408980cf151a11ac15b8471055e17cc01c85db01be03ec3bb85ab03910d1e29483a106f107263bb85a912d903ee47a8a8681bf044408980cf150e037c47a896081bf044408980cf150e037c47a877681bf044408980cf150e169c47a895e81bb12e46f240598222044c0678a8713ce041c08a89ad111620d44da840b0b2a0ecc54283470a2a26c201cc0390222044c0678a8d022a14d406d80590902120c292851f14f62a2c11e88d7106626bc06e82870872177c4d48a87069e0544280870902f219bc07e80fb005e026c38f405981b6044408980cf151a016406f81110226033c0e4848f150e) (ReplayFast.packedGroup 6 0x44402b8857022e1ea40ec889501fe019443781dd89fa2ad207fc0570226076444a823101e60444228888504ba17ec06c885704f6045440081170f52041c55988790aea065c10c860b054e188c338807f01fe006c04e8ac3111d07660898057046203cc2068897022200e420886f908a2221412e85fb01b2215c13d81151002045c3d4810700ce2acc43c8575032e0864305862300fe06de00d82cd111d03de0898057110a090401c40f38226015c442823104ba17ec06c811110ae09ec08a8801022e1ea401c810701e6169c04480b7112a019c21b8ab3036e21e42ba8196816f168c23582af0222044c01c823100ae22142d380890be217cc24684e108ea0af405b84f90caa08e42d0856b1bc903ce0898057110a09742fd80d90222215c13d8115100200e423a82bd020e174c39b87410e861d14358820d0432084443c819710e615d404484390bc61b9c2ae83ad1582167206cc11300ae2214088885704f6045440081170f5200e423a81070582117c22c8349069e0d1437c84f1112a134c26284cf046221a405b85d30e861ac410a820d0432218c43c8197095229244a340b7807211ac0888113055e168c2d3807d811213cc2f940578072015c06c80b7046a01f205bc117022200e402b80b70f76044c2ff85fb09e223cc26784d111c6018402189e481b3045c088803900ae02dc3dd846b02260abc0cc8195033e1b6445e84f1098e134406c84f50be617d4070c5270b89036608b81110072015c05b87bb033e13c408981990db2134c47184d1156e08c412d85070dea1d0432c80e080fb044401c8057016e096c409810702260adc238807d08a6115c1d483ad07660ec447488e7032e23842b98aa501121ac448585a3155e152c2ed407d822200e402b80b71026044c03e820d043208444638197118215d404480b504622adc2e08aaf0dea1d0439b874501b210d44748579093a144427840d9822e044401c8057016e1eec08386e7069e178c278855d093902d623a82b708e21f3c2a68a650bb501f608b81110072015c05b87bb04b6204c08381130c161ac435382a707561d0c7058ac511c202d42e8807d01b21abc209840f0df20b3447340d98072015c05b81111156238408b87bb04b611e4160845101b2143c27884ab0a3a03cc11885d30a0e13cc27a88f711c903ce08b81110072015c05b87bb0226134439386d881b3044401c8057016e11ac0898479055e138419988e5068612f416c82db11d210d404485f30bea149c06f85c480fb041c02b825b0d4e02d435887430c160eac3118117022200e405b87bb08d6044c15780d900fa114402080430db21be426a84d3046213c42e981510b46141c27085f2816b045c088803900ae02dc3dd825b02260d241a786f909e2133c26982310db20104459405780720af408b8111020e044c23c82c1055e045446b88330fba02d40ee81d90546065c2fe83b300ae297c2a88089050e10e407b89a9062a124c28e84b901e6268c4818a4912761954242819500ca1494559820300b103ce08380390222235c08b87dd022a20cc15181970bfa0ecc0ec80b50226015c52f855101120a1c07b89a9087207741a2806701b2066449084d10462105437387410ba9036630586af0c46036403e4057822a20cc1518197076617f40ec80b5022e1f7408888d70072041c08982b708e2015c4d48297033e0d3c07b89ad050e03cc077828304fe176c04486211276016425d85b10032006c486899d0d5225e202bc11111ae00e4235811308f20b041578057050e0a0c044893b09ea14742f985f504bf122406bc5271c3d015e08a88330546065c1d985fd03b2077405a81170fba041c089847905820c54249851d00ae1ac412f8743124201045128061099e08c420a85d480af045441982a3032e0ecc2fe81dd016a045c3ee811111ae00e4083811303320654490893b01ae134c27a8231133e022420a85d5069210e402b43158bfa0df42cb89ad0e561344358819912410a8e0ec81dd016a045c3ee8115106600e423a82bd020e2b1c15189eb0b42124c2c089a90dd2243400c8a06854700e456381d903ba02d408b87dd022a20cc08888d7020e044c52f8551011217e415189a9033e03dc3588457075a1d0c4d385d50a9626b2151c111022600e452f8551099202220ecc1dd016a045c3ee81151066044446b8039020e044c151820d0432084402c819712e215d4044843903b215342a78231134e10541d685d50d421d0402080430dce248437c834f09a626a20ecc115106608640cb820d00b2085448682a108ea0af415b84710dd223244d485db03b208c20eec115106611d415b84710a6a07744d685db062a083410c80591192065a18ac1170fba0c544908199016a04544198039020e13bc22e845707661c9c0cb8659158e0a9a277c1170fba0c544908115106600e408881130e2e26742778413081e1be416689a689df045c3ee811510660c544908717133a01040cc8535016a044446b803908ea041c39382e50cd2196400c8261121a02ac35a80ef032e17f415341dd822e1f7418a89210082066408a88330222235c01c841509de065c1d982190df603bc0ee44ef8a6a045c3ee8315124206640ec89a90bf602d408a8833007211d415e81070b422b1c37484a7121a267410a8ac5054d0c5629a80b5022e1f7408a88330222))) (q (ReplayFast.packedGroup 6 0x1ff410c82b708e21c4c3858ac502fa233c37a84a50f62037c2ed405980ae00e423a82bd022e04440838113022a026405c840b017a1ecc40488db015602d435a85a10dd2233c24980a911b20ec42ff83a70e262b14373820d085e178402c40b58156015c01c80990172044405e88db0816044c23c82c10a6a297c2a8850101121ec42178aad04ce175439b8745016a0a6c55d85e50952138428e40b58a6a026401c8057017a02e408888db0a021ec4133840b0baa1cfc1d587370e8a044c52f855101122ab421780ab022e1ecc23a82bd016a0a642f1855d0b3e124c25480a90a26236205ac535013200e402b80bd0172044446d85010f62099c20585d50e861d040898a5f0aa2022405585f90222045440481170f6611d415e810705820abc56286b1119e0a1425688b70b3e147c1e5818a8157015c01c80990172044405e88db022a202408b87b3022622a400c80ab14be15442808089155a282a055c03900ae026405e8115022202e440481170f6600640cd88db08ea0af4089859d0b42122405480ab0102010402186d911a2135426684850f6215ac2b7856d0a4e141c2aa8a728157044408b87b3057a11d42d080a909260454404801903360854321864704c21c4c28988d9094e03c446740a9869e0d3446c84a7119d026602b803908ea0af408b8113016e02642d080ab016a1ff43d380a901e60d3c1a68887094e21f2079c11702261e9c4308019033603cc03f40a9822e044c3d3886100320854088884d057a11d42d0849301da019443680f5110e0e9c389894b015103d616082af0a2a0642079c11702261e9c43080190336085415e84750b42124c321864704c21c4c2898887094e21f4078c3b1015d02d615e847500ae02642d08493016a157401c81170222044c08a80c30f4a1fcc0788843042a066c00c80f510b2129c28a884f140a0ec41a680f30d0e052407b8ea100fd03de088811305820abc0c3884681e7044c08b81110f4a0d3408a87f3076203ca07ac111022a044c01c805701861fcc08b87a500320e9c38487130e8a03d456880890b56072207ac94b042a02ba055c03900ae02dc15e84750132168424980ab0d6a03dc08b81130ffa1e9c44380f510f903de15e847500ae02642d084930072045c0888113022a030c3d287f310b2213c07ac34f074e0ec400d871301e71a8c17740f180ae00e40888113085e10ac044857310a902de0888113113e030c42d40b580ae11d415e80990b3902ae02b8475057a044c055888901321ba2055c057007211d415e81110226030c42d85410dd1015e01c8475057a045c0898057110a1ea4055819b033e218c27880b5032e1ba425483230b3d02d602b80ab0072044c44281170f52067c27880b50aee08c40cc886709a622442088349098e066c43182a1054a044442b811510020af408382af076602dc056809b013a03c443c88990dce1b743a08209042621cc0e08585090902de02b80ab0aee08c408981170f5206644338039110a067c27884d3112210441a4829f054a044442b81070ca609840be86ad0ba610dc05b889481b303b407a8747015902d608981170f52066c431811510020af4160801b111e12ac0ab40ab8222044c02b8857022a200408b87a9110a00e407980d901da0194033886f112a077407b829d04ae21cc05a8197076602ac089805701b2044442b81170f5201944378067112a07744428039011203fc07a827b0ca21d140ec40f78222044c01c805701e6036442b81170f5201944378067112a077404485f901fe03d4076888504f604544008475057a041c0db81db032e03dc352819d0e8a09842f180ad0aba0eb42ce854b112d076e1d9821904c906de08980570222215c08b87a90072221405f8115036e20020ecc2c1055e38f42f240ff8226045c02b87a90222215c06c803901da03cc44280bf04f604544008765020e0adc23885a30466176c2a880890bf2076c0cb83b3043206741308acf0159036607980d90226015c44280390222215c05f827b022a200408b87a90eca041c15b847101fe168c11985db0aa202242fc81db032e08643058623159e01fa07fc1150226015c40081170f5203fc44280390222215c05f81b78eca003c30c811300ae1d9423e40ff81e603640898057110a044442b827b022e1ea423a82bd020e01fc32380ff036e065c2ce80f70f9e297c43989ed04ae0a9a0dbc113022e015c3d480d90222215c08a8801057a0abc310809b041221e207fc113022e015c3d480d900fe18fc3a28647110a044442b827b022a200401c855d01fe065c310809b013a03c443c88990bc6160c04440ff81e6044c02b88850222215c13d810701ee06dc153825904ae219c43984cb016a15ac07f41b7822600e408885f913da022425d85b101ff15c424240f7822a044c02b8801041a084443c88730aea02d2079c0d90226015c44280390222215c13d81170f5208c407984510822103437c889701ee03fc04481d9036e01fc31f82030e8a11ba0dbc1150226200408b81b70f51080e07b811300ae2214118825d0bf6044442b827b022a200423a82bd020e1904323817d054e173c10c85350b3a065a0ecc1110226015c42b81170f520b04157806510de063c02b81130222215c08b87a900ce2254032886f007203fc04480f701b2221427084f70e4a09bc27840ff8226) (q (ReplayFast.packedGroup 6 0x17cc2fa849101bd00f63a18111020e044c23085d3007a217203ec113022e04443d2810700fa11841a4834f10a2134c42c407d8222044c03f406180b200e402b8019017a044408a811301861fcc10c81170f4a17f4083807d0db2018403fc409080e217426a885080c300e4089811100ae0064061810700b217f405e81170f4a04543f9821900fa1b641d982bd0582018442e803d0dbe0eac2688859033e130c05a86af0926210c12b884880fb09640cc86b080c3016401c8057003202f408881150226030c3f982190766045c3d285fd020e09742e986b10e82067c0cc86e710b21b641a484d310a1006e02c803900ae006405e8111022a044c06187f304320ecc08b87a50bfa041c2d5842f04fa006c42e840904ba174c3a087430dce1ac41a4834f0332214442c84d30db1006e00c827d00ae10bc2d58059007202f408881150226030c3f98219022e1e942fe81070036101c42884cf09aa216436c819f04b2160435884950e9a213c2f285e309c6157c42982d910a9006e01c8057003202f4061803d04fa10bc2d585dd00b2044408a81130fe60ecc2fe82bd020e0adc157861b0e8a178c2ae85610abe212c42a801b08ea11ac1d2403d8226045c08887a506920d3c42884cf10b1006e102853114c62b9200cc0590bfa015c01c81170222041c08987fd0766086400c8a5f003602e420587b30aa2022421780ab00ae044408980390032297c00d80b90aa2022421781170f66102c29a80590ffa0ecc2fe8107119e00f4188834900860ac437383dd07b20bf43a08a2d15ce234c2e680610a461ec426582db090900f602b8039003602e408881130032297c2a88089085e045c3d980bb081601643fe8219076617f4468803d01ea044408b87b3020e23641a78ad2807b04443b48117159e1eca00dc05700720444089884d022e1e9c3fe801b001e03043b189248037044408980390032297c2a8808900ae213421881170f4e14d402c87fd04320ecc2fe8107003600f4443807d053e066443284d309a221fc2cc87b080fb044c08387fd022e1e9c088884d086200f4443828701e60d2405b854510fd00f60cf834f01e5006e01c801914be015c1e783cd07162b9a00cc0590072015c3fe8219076617f408b81070226026421880b90f4e0064443819f069e006c432803d01e6102420387b109aa21fa01ec11300ae00e404c80b9022e1e9c3b180c1159e1ff200dc11300ae00e404c80b90ffa01f420384051106006c01c8057013202e408981170f4e0064443834f033e1d8c06080590ffa08641d9807f01da02b432b8623010200f4492401b8226006c43f407f822e044c3d3834f033e022a00dc11702261e9c00d82cd10f901f608b811300ae00e404c80b90f4e0064443834f033e1d8c21880c100b21ff410c83b30bfa041c230845b159e036403f4019822e044c02b8039013202e43d3843100b21ff410c83b30bfa11ac0888107055e03fc00c886100fa118436f86e70cb61b143a080af10ca0664077887f099e02a43d888690b4616943578089050617cc27a886c815f03fc08b81130f4e1ff410c83b3057a0b0426887b1042621c409580af00360564255887c81df045c08987a7008a0c5a054c0ff0226134c26788690ba61ec203ec0570072026405c81130032218408b87a700b21ff410c85fd02220d241a2834d10fe220443e84d309562194054819901120a1c07880b6803300e402b80b901fe045c08987a7086201643fe8219076617f42358111020e0abc07b8349068a21fc44084cf0f6200642d185a500f9006605c8113022e1e9c08387fd086203fc07b834910fe133c3d884d310d200640cd80b70ba603bc39e8261015903fe0898409080e1ec4267887e81ef00640cd80f381b2118422d807e816f045c08987a7020e11641a4887f09a6133c43487b10d621d0c2e9409980b200e402b87fd04320ecc08b811102261ecc426840b013222a400c80b701e60d241a788d111b203d626986d904c6010417240b78222026445481170f66016402b803908d60abc05b8349069e227446888d90bea17cc26284cf01c102de3fe8111022e1ecc00c8113109a102c10c83b30bfa11ac08382b708e20abc56687430e2a11841ea842d0dea234c3d885db0b6202d446c80a909e6387c24485f4816b125c1d340998222045c3d98039022611e41608099157606640ca86d9116e134c468834901e602d427a851c8133015c0888113109a102c08b87b300b200e43fe8219076617f40838099011210bc05588cf016e03c40798349069e0d1446888d911a6134c26789030db21ec445b82630ba60a1474540f38072015c0888113011203c4217884d081601643fe83b30bfa11d423582bd020e0adc23882af022a1b9c3a086f50f62176c25d8a650b8e14bc296810d040a0e942aa40f1856e11c42d185db155902de08881170f66041c24984ab016d02ae00d834d15a5026602b81110226213420581170f66016401c87fd076617f408380990156124c05a80b78986236205ac46b055e145425185f501ae17ca055c2bd0582055a04cc1110072015c02c846b055e0f4c216842b11a6235404c80a911b22b2c2fa85f30af615fc70f40a988f20b04279851c8133044421588d508aa11ac15784930132144c46c8515094617d42f9857b1c3d026608883d50226213420581170f66) (ReplayFast.packedGroup 6 0x11c415785310a5e0fe400c80cd04a113ce157846b09c217d40c2847906860b040c584f108ea0af40888115041213cc41188b912a624ac04d8a6f14ae15842ef81f7129e29cc52d8e610b3913ce15e82af0412045c08883310c8a2b544bf893689e313c416082b713a205da278c2c1056e0cb40bb43b185960b24564424b84960ec2277c147028a2a3a14dcaa315ba0a6c54044e388d60444089847107f60fe42dd80ca89a30f1c6da44cd84960062265c00114710cae264832b1d1e0b1a264c38d071e0b1a261c52b039512d611484b18352055a254c96900fa0bd40db812e88df090411e8ca2850706fc237808f01a103f614180fc894f0b2c30c44a58972145c48341ff8bae12ec52f85bf087e105c1fd41df83fe077c0e542318596002411844a38a4a073224ec48b0909124e20b843f058d032601680c8891b12346588ca707ae3292246ce3307ba0f6c68843a7874e352c65b83dd1a6d0e9e1d383db07ae32d21d3c3a7198111be298837688c71adc37f899688c314c40e541e38a4a078c0e589330399117e291843906e911761e1859a88b714842ac8553078608942cf4459891e0d042f544578a2a115626d84d704ef09dc210c4210bb5114e20b83b508760b1a21cc43905a91146126828b01990d4e3f4831b06a60c3a21cc2d70fd20dda21bc31f05a510c60bf81851a8910be11e8b4c885b07b4097429780620a5a0cac2c9032910ae164898483730b2c73240c586d6364451e407380e60f1c1168700818705fc017829c814f028c05381b8818304c4061812c817f124418b40a783a2029a052c3970182029434d8e7d017e031432586cd021102fe53880bf0149105606a81d1012d104e14f8c2c8823175c718440f83ee28f2205c515095d0a4e260829282bb07d437789251b7a36440ae813a881321ec2b4419f845a067a203c4891c49100e2c984b48803368c6dd894c87ab151c26c416187aa07440dd86950d2e36446d18161026d0f560978131027a05a442f813687a7147c150cdbb093606ec15085ac835f07e450c40c181821862043c1af010d0f3e2ca853e83f7177c0fd43cd8a2a12ca106c20d0b5d030e0e8813d1ba503061cb864f0da60302052c39703f2184c732864d1b7602940618e7c879707e41cb88388777148470f43b38c2e376a133c23b03ee099a1a7c39706ce07d41a743b187f600621d6c029173d0eae01a802d1879032607680c884cb06140b3425b83ea08f4132424f847a00bc12d40f5855e11c415b824f01e90ea6018891a874f0f646a0437f806618d21bec2411bf50a8e0fc82a281830304538426384c6161a0a8ca4b072e05420bec6ef1b2205f21a7c6cd0daa364434e8139057e39da1a6c5930f950d261ed8b82833f0e5c0cf8e7c868b00c40158b9a8667340428f8cfe864700cc0c086190d061a4473a43178982389218ac1811ce90bbe2978e0e85cb24140dd42db898237ba158cde703ea16f415f8138854f15642a9822511890a966cf89851b461a7407042a398da07d465f42a18b9207442ac429f847607d46cb429d83ea255a14dc0331bea363a12dcdf51bf506f612d81bc8533379c51e4297866223f2149c3f70619037e20980de804f009c5cf4231805e1864118428d86621c42143c23d0379052601a8148850b0e5c0fc87210cf909fe11d8d8e84f716541cb847284df0e5c06c426d83ea376a133c17f0c190306060810884cb060430642638b1a0a444ad421f843e1682130c23d02cd0976006802902d636a205ac141016904ae0958dd50431096e06486610d3509660fa8a3c84af05fc72e423983ea08d609f823386fe049a118c691083908660a08218844737f4538421983ea04e210ac23d02c9084e0168924842334240a28cf4841b1a7439a40ef87b200d407742038282051c5b041dd87b6263a0edc43d1d2107661ec8a9d0d1907260718092836f08942d041a784460eec70b41a181aa031a0cfcddd06cd06760f885bc833709b42ed4199822a044c048419781960ffa0cac23b1b9505f60c08a4a82b306041b64155827e0504593415383ae39da053c0a70129008e04a80a7004505466f8836682930f646da412b83ae189a087c03712490436375867481ff0f5c4c740f7806608ec71f8dc681eb0ff400c40f3834e0622078c6d512e903be368836881c300cc4c440df821e0ac206cc2cb138902f6248895c817700cc52140b985e224d202cc48700b102de2918db0816b00344f040af843a25ea028c00900a102b625f884481570d3c0a840a9897a2a6a04cc1550576054a045c4b90a05022625c8292810314c470d401b851a006a03fc3bf154101f61e186b480c314c40e640598a2a12c202bc40308c6100201ec1a1031100e60ba812c803716e421f85f2803311ac0888113055e00e402b8019017a030c00d808900c200f42288455085a214c02c885d04ba174c39f83ab00fa17cc2fa84bb01c101f6089811702221e9427084f302a2216202cc111022600e400d808900ae006406180bd00c200f421688530856215403e80df00b101f623582af09f615fc2fa4059856e11c402c4061856e11c42d18abd00b315442ed403d8072006411a8111022600e400d808900b2015c00c80bd022a030c3f983b3022e1e942fe846b055e018438a807d0db209640cc803d08b21024203885d10a2133c42c850f09c2))))) (q (q (q (ReplayFast.packedGroup 6 0x283451080650596264a025c48b040900661818a1c802f004c00c854b0226045c07c8991002e065c0dc804b00ee14440098199022e044408982b70582045433d83fd0496145c048893102d606fc0bb87bf01361eba0dcc00f0401065e009854b0226045c07c800f057a0adc16082af03722882025c0130a96045c08980f91322005c03b8117022a004c3d183f70026152c1fe822d0226045408b87930e9e03e44c8800f0aaa1e64025831d0f3d006628383b113aa04cc08b8113022a0244049805b03a20dec00c8a41143e065c28b816b0a99065e56481150226024c1c8809103a20ec40078199057a0adc0f78ab90752270456e81f9032e2b8a14dc3a11cfd092e00781b8840306e44ff40fb8082283207ac2ef002500660078364802f003c0dc8a40802b14b41b8401381f60adc15784cd08d611c4009801708ea11ac15e82c101ea0fc41d2803b002a120424581570031005607a846b08ea005c1f883a5007600542d98201040b0bd4169830505d1080623c82c10a3a011a00ac015090900ee19f88b0802b03ec00a84c1007503ee49880fa833b13bc50089f9028227ea07dc46b08ea005c28383a5057a0b042b8852f029e0a7400cc2bd055e082423582c10bea062c102898b01f6092c100819d09ca0062125c475057a167c157846b0bea0664125883d125e263448484e5092e2baa125c475057a167c157846b0bea044412588b5119a232c272855f15f1092e23a82bd0b3e066408a809d0a9213c440e849715e103ee0cc8111022a03ec286883a840b11e4160851d0916387a00cc1990222045400c8572833b06640ce8aaa840306640888115107a028404f8816833b07f457c40fb8332044408a883b0142027c40a40198332044408a83f8802f141c07a80170402067407a846b08e20fec0568019137a08b454082cb001e03ec4c9419d81ea003c2358471033a08141d883fb003202b4116829a840b03d400b820189220b6a0cec0330596003c49240f5856e0abc283856e808f0c7425e84d6807f0f5c180403b8a0e03d200bc507007d005623584710027141c1fd400f8226045c287800f00260054006857a802b004c2c08a1280270af415b82c1055e141c49880151436288417a801305aa0dec0cc8a29069e285a00ac9310a0e005400489ff13fa066423a846b057a0abc10283a514120e5c0fc8046802b24c428380138912004a007c57f001e00540cc847508d60af408b811102260abc08a85071262005c10283a50075005e4988507002e00fe248824a807700fc023809d0e1e00ec3cd40178012005a023c117022621dc01d87d4807f066408b811102260454050872300761e8200bc1150226024c1bd809103a224c42838111019a032c1e3822d13fe0b9c4fe40158afe04642a98a1b13de066415e82c1055e285c100815703ea0052007c57f007e003c16a837b033228042838931072227fc4fe8a07050a2824248801381ae13ea007c111022a005c0078013101500fe2bf81190006066423a82bd02260adc16082af022a15e41c9803f124e154c2838391143628842d083971452124404881d109f606742a2403f8a26045c0888113008e1e9401f8850808f045c088804700761eda2bcc58305c215e22c1c2e1022e044408a87b91022003c4f7457f8afe00342c0c00b13dd15fe15e82b705820abc50a857b801227e22bcc1170222044c3dc803b10a915de09e857582fe29fc20e45739176026c4124571856e0abc2b7c25107f915b61cb81b88ad7044c08a87f70086207a2aac1691d0d154e4988a128aa312e470943fd803211ac088811308e2032c1fe41998332283c08b81130a1d066651885510aa600940cc81d10a0e298416580070c321b5434d8369078e006411681bb14b624c412e8a548aa70dec4934551801227d2288c11102261444066454d801a36a22a5c3f305dd1526417809d13191516293858c802f045c08881150f6a005c3ca41238282048a29fc617026d13be29f84ef154d150615e82c1093a055c097453f827e0514549451792622a42263c4c71bf5144e0898115059a024a288c3f307ee13ea1b2c6d106c9143e07c813313b1141e08981150712024a281c31d05a51406005813f1b550c5e6e3800b1c7d092e07a8317049513f617a82d489f727a407ac46b01e913e60bf8dfe832f02b4498819689ef0cc40c2899689e320bc415855f1061005608b8115002a1ef4007881c802b045c08a801500221e6a162c5950589132e20e84c79b2628f2126c2b708e20abc2da85db11da09321fcc09f0142201a177c1110226033214ec48f05dd04ce1fc84c7053a13c40b4817509ee092c2968e1f0922123c5558abf14462be454381f7047604ca263c46b056e11c415784f887f313c4498829d08d60af408b811108f20abc263803d07f22aac55f834302fe080453481f512561f1c03388b487f313ec1fc44c789f60a7452383f9891e11ac088811308e203341fc84e31c3d0a760b484c709ee23ac14e424b88d60adc23882af04950a7651f8a37147628c4164818103ea132c14e44fb8222044c15b82af0de224a227cc25107fe006227bc93109e1131e2788931032e131c279c49101ad131e235847909c20d0c23a82c109e6147424584c7090a13dc0cb852d074a380a0cbc46b0222044c15b8471055e09340cb801889ef11ac0888113056e) (q (ReplayFast.packedGroup 6 0x1a1451e44af83ee08f426341bf83a239ec0df435b86b6020a256c4b9105912ae017817f0a7d0156198818500a9070e2ca81c2894714ec2b4406b828a01aa24ec00b001a2c2a24bcc01006a308a034c069085510262ca839703f2102454b447b83ee11ea249c23b019112261ec8296890f07dc0a0847b9ba228ca11ac1f7046911e618881d884c300dc130408d811a079c1e282d488eb05140f942918522025a233c3e101390ef60eb8452851b00c40c3828c846b002c11a4117877a045a22bcba102d6306216dc0e305b60334233844b00be0b341744453828e002c09341e38052078a0ffc1ff082d09ee165827a85470a8c2294427806a180a0ccc03103310fce25c8456814b0b2c052427384e604c2122c52f048902561c8809484430884213411387e6044a238c02f14d511ae01b816288b312fc22c440b890e102a154c419055103be16480ee855f16342228588807320fc1968175007226041578e2904e5021e1af808684e704b416b82d304e6137c26e84b9055d11a616587d68147331c0fa8cb8803b364432580a3003a04e20edc0330476076c6d344638476264a22fc03711f9116e0fb81f919010e761ce809c83df07bc1e0445398c207dc636443981ea3682219c3ef0139105e29084bb093a105a213c1a90b1d105e2eb840d08b61b5a206c491077506b60d6851c87fb106421d809c87f70b2c2b343f989220e84174435386a60fde1f5809c85230a441ba420d841a39f21fac3311c6e0be21dfc33d067202741df81a287e300bc0c28260879b0c440a443b189160bd425783bf09f902e619e833902ee0bbc05c82d68083175c16984110082135a1d2c5ab09d90e6e2fc8e34872b10cc21a891086e30c6404e436f88ba166c1c082d486cb05041194065867201921aec1ed1c0210b425a855686a70de41bb8351873e0e0c04e434f88d2271a1a1c1e101fa072a19fc53103890cee29681c4840b0d04102401f8c56007a195c1e513750c3e0f08e40861b079425181cb045a07c4263430b800207d472b430588760ffa181c14b02590be60188950855310f41a8809c84cb0bd424583a10a520ba427e80df06f1029e3268dbb014d03f61448131025e087407e418985520ad40c4422b805e09920d1c52906ee0dd41f0839b0139044e1c48e0709060c3416a82cd06ee0dcc2418112812b14942ab86d7012a08ac1e2414f834639540a741c18b2a3aa20dfc1bf038221aa113c22702ad0bbe16982d506a205da173c427012504160b484ca81a3033408280d085b7038c399810501990b160fb82c483df0ad415d81ee858f11a42a141a587120692138c27101250a460d38092848b09142e38291039d0b0621e8342857b0e0c16b42b789ae29b426d42af836212ac1ae428b85f20b52082c28b020901f6256807d0b3e147c2ac428388623092134c3d71b6909566dd8995093606ec1b4853d0b5909361c0809c82670e1c099424b890e0f32112cb5d16ce075c5a74211842204fc0a38d2c840b0cec04e4201873e02720f1c16b001a2b7a0edc6910cc2031a0e2c389031506e61fa8e6d0506228a06fc43d082e0e0404e80df14b1067601b8029178d066619884630605065e17b82d283230dd40ed8378831f14b470f418b83160dd2007c00f03c5062e007843882ef003c264416d801e0caa099c00f08bd045e0078492822b003c2294113801e0d4a088c00f1551041e007897281fb003c13440b9801e02e2029c00f00a503ee00787fe81eb003c3fd40df801e11ea04ec00f058d026e007825480d300c4003405b801e019402d809080cb0c64185405b88a60c3a025c31d0e9222c2021c31d05ad01060d6835c80370f5c4a440199406036200bc12d025e0b4c16a84d3096612dc24483bf0a9e08942ce401382da06c4096400f801e0f1c07a400f91d6005c1c9819900860274025800f002611ac088811308f204cc1a18091019a032c00d82bd0582055c157818b022e044c02d812d00c9003e08b800f057a044408982c1055e04cc0c480fb02ae04b402d819d0f5a229c3b38843114a001c02086bf141a01a400c404b8076044c0cc809d0726004c08882c1055e064404d804b0199026e23c82c10a3a0af40ab8113022e03e40098111019a032c00d8065049a011a032c4790582147415e8157022e044408982b7033a05dc3d688a7115e210c456809b1149010e2358479008601941a180fb02660b04157818901bd03ee0098111022613f406680dd06de138a06fc115022e0af408982c102ae016c096819d0fea1e5c40c881b100a01044c1406582660e4c16082af0312276403280918916380a032c2bd022e044408982c1022a055c096819d0fea1e5c40c870301f5010e0098111022600ec065822d0026152c089811701f20454059800f0332044408382c1055e063c05483f70036010c3b088030fe61e4c3fc85f9086a019400389f11482293c07e8a0d0daa1cd403d83950b5a19bc1b4840d0c35010e00985110036066415e8117055e045425e831d01be0284021879b038a121424882088087004c288822d0226045c07c8115056e0b040488041008615ac4148177037e07142a040df8026152c089811701f20bec0cc82bd02220adc16082af022a1e5440b880d0bf210d402180df072a288204dc04109ca288a048c0130a96044c08b80f9001e0af415b82c1055e) (ReplayFast.packedGroup 6 0x8e40028cc3043e3192002c003059204cc66a8cd3123e1cec030837b0702037c0e881b705d20d3c178800519ad08e60bc8cd319a232d41648ca5059608e466142cb99a205e427382c980060e8466b8c6503fa0e4c66982c912de3352164c3a1073e0e641c382a706fe0272158c003076509560018476847302dc66a812b18c9087e00182b0831b0ac463241799c1a334207ec00b0471018623080fd00c1059e0018dce829306140018606822f2f2c5e3814917a104566af82571b0d03d60018dfe8157000c12a8dce810f0f5c17a82d309fa0c441bd83011c2a259203fc003053101d60b58574804300dc0b3401d82ea12b200ac587043e1642001c1790005001624885290b0e045c7024003802a007416980870592012c165801500fe02ac68882d316f20bac6b6801d00ea03d40028003025a0c240b4802102c6368c31640ab80960b241658d6d003a01d407a800316f2051c055816b17b620fc17580210c5e1a0c19040ab81ea00141b8816280f338a4139401d8592012c165811516f230f407a8015003a29146b683090eda1dbc3b9875300f201dc18986c10d8e1b24389818d01ea1db416484e101561dd448184f50ee20e5419a411580960b2416580f5002a04f41798a4505d62de46b681150a16127c37e8df3064319cc69b4115822a012c16482cb002a04f461e84b909b605a42ba8d36822b012c07a8321007204541fe4321802a291404c42f3802a0b4a177c4bd09b90b465b08b8502822d520d1c52903460f9c1bb42c586aa22c2160c4bd08a903d600a8daf01ea0b2c1604065842e0192160c4e107690af651788b083230e0c1a8843906a60644174421787020bcc1684065842e01941ef833d0579085e16c848306ea0b4c178844306f103d607a8179802a36ba07ac2c9059603d461e817f1a6d03d6165803b074501fe522801585920b2c18e8015187a34dc0bf831d05920b2c00a807f003a0bd404880f51ade0d0417740f585920c7400a82cb003a01fc69b8091065e03d431b863b0cfe1c1409b84eb027a142c4c540f5863a0b24165801500fe007427e832501221384160848b19160cbc61e800500e2085c08a82db19a101fe19682c9063a0b2c00a8b791ada0d6c08a817900fe06c426980f5013105e618e82c9059600540bc407f80fe04f400a831d05920b2c6b682eb16f2045400180210c5e1a0c61e84b51a6d01fe1ad8015063a04543ad82c9059635b43ab833909321d4c04c822905aa055c03f81a9026105e61848752802b005400e8e09080a0d5c16682f307ee0dca041c40506e60fac1bf8e8f0139005600e831d002a10c41c48419087a394200ace0901220bac1ab82cd05e6005448f831d059202dc202837506e6390c24084830a5210fc103836f065a020c16287ab09fe05e42678321188a360c5c0842917c10c8618e82c90642106c2ca839d187e2dec03b8bdc88370b246ae8c911b0a34f466a81f90d650b1618e82c9083e0c84162841b1b0a16546be441f863a0b246228d7b1702360469f8be100ee1112162cd7716fa356c6bf82c51a75093620f824c81eb399c098401581ea0052202c419080911160018475028a18a2221c38108cd10c61c48372885301dc1ce43bf892214a41df82628837177c190878b0ac61e02202c41f06e50ff60c6875486731d6c3ab84950eb90c863c887890aca1dfa184c1451a6d071624081c485b30c241cf839906420ce416c835105a10c261cf83990642063c1cf83990642119c18443df80ca119c18343b583020a0a1d1c43118950e761ce8758854f148c153841b07150e763ae85370ebd0dfe17882d483430e8c1ce40978342025a19bc2f51c5d0b7e17a86d6842b07f4263418f85e20b4a064c48b1c910216116822a80f709041bf865f0191019e245818e809f14b41f18e26803b0ed416482cb072602a4271831106520cb419283fd013a10a41d18443088a111c10a839f17b6322c2748d71003a0b7c17a82cd1ada11745bc85950f0a1e343c8876b09ca1e1c26684050ef60f7c04286db0eba1b2c03d8067066d007616582c917b600140018d3703fa2de40418c3d022a1d44076875719a200740668631009d13a617086d689cb0b24165878d0f2216942ef878f1ade133c74b44e385c20b4a266c2c9059605e43d584e91add045616482cb17b62de403b8c3c815312f40218065022a02a215ec2bd01390ede175883e876b0edc1da82d4842b0e7c6b94149829208545e484cd178a2f3c13d8ba8899b052410a8bc9179e0b242668bd308fa1b4c0f0812f027a070417582d506f62592266c149042a2f245e784e5072e2ea20a4cbcf0592138c5e984cd067e2f2423e82ed0da61b8c14e84ed17620f644e6814889db157473688a3097606fa272c2c908fa1b4c4b787c503e239b45d844cd899a2f12271c2c908fa1b4c35e84cd178a0cfc5e483d706d20f5c26bc37b1b8513361648bcf130a19e45dc83bd161108565e7833f178a0b2417d833b17a6261430e8215027a07041758e08842b04b40b4819d0429031616480310189132e29481c4813f1874259401f813e007a264c37b014d013e06a804e88cf0f9c23343718d121822190c32106e1095e11e825685cf0b9c13843038606026a090c1211b7d0f861f383e1049a247a25fc14109f112de16480310c3112d60bf8672812b079404a44b39bf6))) (q (ReplayFast.packedGroup 6 0x25419b81671b2226540a0852b03be03645a68b2f07460f5c0f88109017a028408188aa892b2d1429582c288eb32a459d814501ea05fc5ff445f877a10fe33c830887c7021c002843f07c62d0c19c800b096e301a1f1c01f010e0f8c1f4c133074214a41a38375070208e474843e3810e14a41d08005068e0dd41e383e907c60e0404e82f107f20cbc22f443f8996329a182c18701e908e621f8014803f11d400f8305000a021c06b823887e70fcc16b4239892a0a9c66782391699128e30a830888eb007c1828005010e035c1b0848d1946035c658846f08ea02ac65644759946147c23a83110c9112660058d98860b007c0438485060a14ac00282a705862d3224ac2a718dd12162958e1e803f021c06b8485092a09946708cc50932007c66e44998a3e0ae466d825b18cd125604384850a560994189448584ca329a23ec61d061111de6678b4d18de08e60fa823888eb11bc34686bb132a29d4150447385be1a0a1a7cce508c63032001c003069d119e00189a088c7000c25f412180060482230c003095511760018daa8387000c0e14447800627ca222c0031bcd01a600180688887000c4b7443d8006118a21cc00314b9070600181c08863000c6d24429800615f20f1c00303c5107e0018992862f000c18b441b80061df220cc0031331030e00180c2854b000c152417d800605f2191c0030645093e001824e8427000c1094417800636a212ec00304b903de00180f68817000c54f4405800623ea201c00312590ffe001847287bf000c37b43b980062942094c00302510dae001836a8763000c307439f8006184a176c00305d90de60018d9e8673000c23e433780061bba16fc0030c31001e00180068503000c14042cf800636f214cc0031bad0866001892481fb000c0a08e8c810f021c07e8b3c83570dec27e40fd810e03f4650410f878e10c207ec003000a002c0874087800603f40d58caf05323334043821919cd021e6668005059e337c0438cf2859f0cdc67781d71696000c09f800b0c010a6607e81ab19e632bc04a8cef000a0cfc66f8b4b00060f5c09f800b130a373c11c8679093607c409381d1038e08b46f485ac810f303c018808683570a640d582df0006261434e82cf1692054c59f42df85be0b3c5a28353167d0b3e1bc823883570a6419c83df05320ce407e81ab012a0264001800b027e0d8402b8005059e26141eb82390cf207c41dc812686b709a44e580fe867306ac19c829884970b54205824b071a37e219cc0030672373c4ca84fd165e0dec7444339800604fc11c8dff03fa05fc5f642cf801604fc678823318dd06ae14c82cf06b60ce4001829901fa0b3c0d58cd9130a05046f98e8118cd06ae2988daf0712381c0d5891f073e0ffa1adc299059e0d6c0998cd906a633121adc52502660c4a167c2cf06b50e2e09e840286b70bd416f8e0919ba331400fcb43003e319a167c33f168604fc16381fd18cd085e24282f5098a146c10b8191059d0c4e1618b42860b001465882a787ae00dc6da8311148908d64c5870d076237e205bc387016e0e2c153830481fb0c4c11a83bb01f908d670f852f062608d41dd833886ab000c6e4835a86730ce41bc82cb06a908d61898005046a101207eccef1696105c66681d701fa31b220bc52f0585101625d83bb1bde33bc66681d7006e2d2c1b7c0030a0108d6189800506de08d219ccb490672332a161c003130a19e409f800b04720b0c093436f89760eec6f7800305ea20fc202841706de2cfa20bc13f001608cc23d8c62880b000c6658b49176a04fc005802b0c2e3a0a11ac33b168612ec1dd8def19ba33140eb823487fb0dfc07d4313995e0ff46548e1f0a5e328c0fb831316750ff6002800316760bd441f8baf0056002449243f786f603fa1f3c4b318110f7e0018b45097e2c6a1dcc1d1038e08b439885610aca24541dc8912876b149415c43b38006261430e8df3076609865a38b3f030209821d9c003027e3a0c6ff818119910e761ce8ca28327000c0c080371b4a23f42d5819284331bbc6c8821918d90e8e6ec8b44873b12bc5ff4395847a0e0e0018dca86f307dc0fe8c6286ef251433f437183ee05e21b7c1d715b50d6e663815319c90d566638c6305e70504179435383ee0cf60a082c68533317c00181fd05322ffa19cc13f03ee0b1a19ac391082d0c8601c84b9122d06360f68e010722156a011c003047a00bc18b40058006008c002815d1986063465a430f8bde08da0aec52b06860c3a002cca5004632d45a0800b18ca0014669806319860366001813f130a0b1c33c81f108a6074426140638006057200fc1d701f900166328ca51682001465a84fd06f63014001800b027e27cc37782c7124a0364031801e8613000c4c242f383fa0b1a011ccd7196a2d040118309198607dc1798cd306270514163430985e6078409781310352055c15582b3043a393c0e342f3996a001427e837b18ca05440bf8c0480472d04652800b196a04fc66b82f319863a0c34186810c5e36ec73b81d103ae33541c886d705d6008a179cb41194a002c65a813f000a335c04a8cd518ca08ce1cb81fd1d0208cc34186810da614142518e8885d307c416342cb83ae06da164c003058e0afc2de42c78006266a11cc003027e266a0dbc0030b7905e6001853881bf000c163400599a207146688179196a) (q (ReplayFast.packedGroup 6 0x19c174817f088e2dc2062c0670446031414e804b004e00844518e6d03e207441198141087e049a119c17918a503160258027004239b40f880c48447019c0258223185e0ba46ac42238096009c0108e6d03e2228c0e8822306ca30fa111ce6d03e2228c0e88365053a00bc1588d7683ff07f403f40679b32019a0c8c027009607fc010406780ce012c0c882b9185d07fe73681f100fd064602581910572355a0c8c04b03220ae46ad80ad117e357c6ae8c85046604fc5b641918096009c01081ff09c200bc0c841ff9cda07c401782b081df0f6401a800701de1afc26b41f384463a020edc3311cd506fe0a081be832b2ca423d8b2a804f0cec01340fb961a014e1c48053064e03ea0c8c41b16d90296245852d04ca0bd41fe8387070208d40c883591489009e013800b014a065459241bf83ea0b1a0cac0a5004e002c000804b164604e61ec8087810e36d2052c0a5004e002c09c817f06162cda09cc0a5004e002c09c829d16dd04e60258027014a002c0008b7916de2e1c0bf852f07be18ec35e83f50861047608e80f4821b32342438c9081ab002c0068b11160e04ac58940a5821a0294013800b02720f6406a815388c62dc209cc10d148a07cc27e40d582fe08ec0ed8dfb01aa368c367410d89e6012c01380a50272002c006804b021904e60bf800b16f60db43408dbb066a12ca086ca45065a2c32052c0a5004d03de0a08304814b14bc0008362804f084c013804b187a0294618823b032a0a64626840d189d0296013804b042603dc62483ab05be029207bcc3d09160ae41dd8c31032a3132052c6830271009e6cc8027009600cc0524027804e012c086832d05ae0dec07780f68273050409c40f7805a129c3488683085605fc1b68d5904fe03dc6bb89551af1043601684a70d360ae40a980c8816704fc16840a589e602cc622810d185e02945fa410d988a12ec29782b9053a30fc620814106e207340e781ff03a2310c093810d037d0dc6116835283e70dec23c4153835603ba09cc13906e21172064c4bb0916032420382350a2a12cc0f98d5b1b02054c6bf44b396da2dfc0a98b80804f012c0138218883707cc6ad4027806a00b40134417961e078c5c3415f801a04ea08fc1b7023e0b1a09dc02902d6106c0bf86830d2204ec0af81b5082d0a4e18e8292895b009410c42b989160ae2255c03b183512560048bc0890b002410c436382fe0d8c03f447f8a5e027e19b83091b22027a215c0330a5e10aa20ec52f083910ae25383de842311841088b50883b05e41b1c6850861025e1bd8363012d078e0c081e2882308ec09043df8d061a4425940b5989202d45d0437183a20dc21dec4c102210ece260805b89fa02e402d411d823a06621cec18101e90dc60f88e4c86ab00cc11d8353830210c2189c03304310ba60a0846083e7002c09f847303e507ee0a08466833311f420e40fd803e015c23b837101fa123c24a4057800a0c4c0cc84e10042015c6604199862600140108477003e07ec248819919e60f5c14b8c0e833306640a083371b2207cc2708c1107ae0f7c11683b30282120417481ce833333a41eb8ce90302066460441fb800a07140108477003e120424683531962177c654803703020e740fd822d039e203c0f881c319590c4e0e28ca708ee336400f8cb7028212441848df309020c4c1aa4353892232ba020c48f19b5008600f8041004205662478cba8043010400f8021076e007c020815906e2123c248835319d50ede2478cc886e3123c655415988ee007c07ec48f19c50106020801f000a00840e28477090203f46598cb9006e10ac33c861d0d3a056411681ff197a0ef459e41599b8e059465e816902d610441968bb081fb010400f849101fa05621aaccdf1cf233120acc0050042071423b801f0902331c6738037030207dc1aa871f045a07fa020c01f0922328465783710043008400f849108ee3284247847f02b232e465f84671762010465e83b703810106196804082b311dc0108cb91942051c59e40218042121400f848f066e36440ac849588c6302a242c477003e120401082c316890086002801f091e32ac2488caf08ee32a40e2848108fe0bb41bc86e31b460604010822d1c5a1fbc0ff8484838b071400f43e7803e0c246f9861d197212041f38cc70922339c65c81f700fe3022242c1bf195911de245801e88eb07dc03f437186e2328a094c16b025111be11e8120885f08f401b812087f707e416743e383f209521a5c39706950ea60068218874b0e5c22143a387ae0fea1a7c3d707510ae62978e1e82430c2410c861d02420592130c2df0d35094e0c2843083bf0c2430e83370dfe0614115829706620e92081c4030611028e11e843081431c6c19b401f800a007c650803706720ee459e40879396263a02bc3d719760a5c600401f810e015c050801f000a040c05182ed1b9a077c1a78383077a10ba0efc499167d042600582188207007c05080570146328c19b8d91167638ac0fa8c5e810f035c04340a39952339466381d7036e028c6344057810e02841f1801f0132147c1b080050206015c08481df05720c2430e8477093209820efc25300ae2cec658848d028a11bc486410984a632a45a28ce9198e04fc1eb823d1219040e28f8e1e81b31b9419b40bd865a0b5a050c08707c6007c04c8361000a11d424a848500ae) (ReplayFast.packedGroup 6 0x311c11e8015000230bc5fa84191845018600a800100c231145fa8c2f03aa0a6c6208005053e308a030c01500022fd400a8001185e07e412681d500020054620817d184500560278001014a02dc64285310266018400a818b19220744649808506f6000c64640b7814a000405b84cb192502de052804f0002041463f40a5867e029200ac4f3002902162988084814b000419d8015014a045469f40a5800202941848df3149a34a2052c33b009e00040fc811f04aa3502027c1a51c1a00040278063002a311460b8c3f184605041848df31d022fd2027c04b014a000402784cb1a2d013e706804f014a00046898c7503fa0b1c0a28b52814b069402780270002005405280b71abe14c41618b80816f38340138015000235ec0998c930256360a052c04f004e00540528531010a029429885510002013c0ff8c8f01ee3232052ce0d009e000409981ff021a3212027c0a501f602dc05280fb009e00042658d3e81f704ec16c83e10e75013e2ae80a50a62013c042c1330325013e052804f000203ec0528d3b061218740008d410bbe34e4298808503e2070c0998d3c81f7000405281b901f50296052810f016e068c680410f814a074c089803b05b2256467e8cf51a06328463885df047e043c10641d3814a02de0008cf6814b02dc052811300ca0c7c12c81a385b201944ac831b0276074c1fc82cd0345096665f8bd1005a0ea2052c0b7014a000400a8d871abe04cc6c180231701029600080a51a5234e40998d3d038b117c5af40b7816e069618e8064816f02dc0008133034a34a46a083951a7902de0e282591c1a168c2ae8001016e090469483831a7909660008d41000203ee07d8213038903ee005800d01f5021604281ce849b095462341bd830a06f2125c25518b508d664d84af1939082e12d8bee837b090420f41a7861218741f840e9847a00bc074419583fa10a2074c2611cf9018e6118027182d014e63a802718fd013e29885508003013c2988d99000236bc703831109a1013e03180530a5a013c0d283891c0e082c1488271073203a41598e1680a7014c03140d197e630e461a817d1841018e17d8063002b124413283e909220e8409982650a520d1c1ba83e507d60e04068801505e20fe410285f304c60aac2d040c18d3205a40604093969a12bc5a5408383ee0b22031c063064236bc049838901ce04c404682e680c7018c6cc82fb024e01fc1c48daf010613f418881c5016e069c0058155032a2c820d3c427183d01fe03f8d98824f049c58e8009173101fe609800b163d018e6cc807f00c632245998009175636bc0418311084e318a0c3c26718dd04160fb81050181018e0c3832100c5061e03f80631b32061c6d780e701260c4406081f70546109c64f4187966200245d4407f80c6396c03f806306423664070cb5d00122f1203fc0e103ea01fa08fc0c101270e246d780e704ea3714046809281c3018c08f818706f2059c6d180831b76038466041879b3204865b5800917a5047e03183211b320f8c5b4800917a1029e59e80091761018e6cc8063014e31cc0058b32814f029c08f8c7d095e31ea08fc00b167204760fb811e814f31c40058b3080c7366408e81bd00c6030c6858d0f1a1a0cc40c383771495018e03180a71a4603b6222826c814f0bec00081f501da029c07e4083871236bc39781c9034e020a053c3891b5e020c1c980a702cd04766cc8133024206f408e82351a1a34240fe82c7028a2d4211ac1330242002c5ba82f316e10476099812109c2018c12b8a991a4e349408e8d2084672f0c0048b5a837b36640de8cf500162d720dec1bd1a060f8c68041bd9b3204cc005842f172a07e41658b9281db03b411f83dd0379072e3418691062902be09784b10261020629881e10102072c14480ae840314540ad41e783ce04ba0eac48f1b81064e0ea815a82df0cc40c9415382de1132090c15b09fa048428c81528243056c28c812083d30bec0f440af815e0822073c3891b5e039c747837f0402020a114c69b0d2208f44a64217852e33f20f4c031092d0756245821683a700ec1df41b58a4a0c32073c46d01cd02ce08c80b283231b5c125418f863a0b020adc48b0469054e1c0835082870c74177413b8632063a013c119004d01f6114807c8217042c3494135806610f2091c02f087104860488a450682093427e40e781ce0e12068c09d07ca0dcc21180d0823b07dc0db82cf0886070c16381d503a609f421a81430735027e013809f1a0e306401383371b22096463b409f804e14bc04f8c1880cf07a41e2406383ea047a013c02700ce018c000800b023a2c9c0aa8120804f012c0138021019204d2090c12101ea0bb416381b502b637340914135823a049c031411d80c6030e0bf811c80c7366402580c300c6019a064c32d107e038c17b805e8187019c064817f005e030c16f8683081e0db42798c988193012c064411b88e6103a064c17f005e06cc09d82df0d061a4420780c908d637ec08d813505ea13cc41f8b1481930b7c34d80c880c7018c5fa4135805e0dba08dc11b036a04d2033c0670016064459080670322002c24e815304470cb4522419180ce012c0138021032239b41248125024f002c0068b04824b365414a80c587de0a3a033c0670096009c01080c5024e30cc0a0846705da2e746e6812502d20cb44804127818a)))) (q (q (ReplayFast.packedGroup 6 0x123c70f401b8022013c00d8cf700bb0c74324401b9a0600bc1eb8535012a19241c88cf5062208f4180801b0d7636ec24d82a1050e16bc2b28332809f004402e8cf71a0631c4008803b19fa0614081804f00f63282027cb4f009e00245dc405d8022340c1eb82170022340c1eb8cff00ba33d411e80aa80bb00442478d0318e2036c1d18d0080ab2ee40048b4e8023015419a801080ab004402e8055036a192436b82f500ce02b4074831f018203b2074cd15034e3412056cd19063e08ca033c067049e0842033cb5b0266348202ac2fb00ba004404a80ad00aa019c09c80fc80ab03b4119823d04ae0f5c02a8c78815b00c4074405d8022255401d802f0022000402e8d19023603f4246837d0d221a3c33086d31b7625d41bd80ad018e341208dc03b1a3206d4682824f00ce0472074c0070d7e1b5425b868301d20f5c4b289cb060103a65ad8115096a3482073c3d7000e1b5435f89cd0601017601d80110206017407e83cd0c9102b6407832b03ca0a2412882b302c1017602e806701da08cc11e84af1bf60e441eb80e707a61a3a02ec48f0769014e41f832d01c601740a98900804b39b41248124802303a4008804b004a3454017847f1a0a0d5401080c5023a13cc08d8d16804b0044074805300962ef4012847f015a341468b811d0235014e00880e9009605fc062802108fe341409a830b00a503b60dc8b5081d3073c0768031002203a42798309043237cc20780e6839f03b40188011148a0c440d681cf051a13cc285815a839f2efc5ab81bb801204520d6c2f5015a064209cc3d9006223f41bc83310cba31e42498d0a818b038c06281ac81db0044025803101da04e401040ed802211fc0d640e988fe34245a883091be612d2008c0ed037600c45ad817f061237cc07a8219067218ec25a80111a42162c17a8019865e03a400c41bb837603b20e5c329071e0b5a0ddc3d70062021a076c0ed031e00bc682817f061210c46f9822d147a07c40e78c750a5606ea0dec31f05a637b416e837b1cb228aa0c7c03b00860c740c78a45057a011c15a84208377292c68b40ed837a06ec69180ed18f906f601d81bc83870f5402c40c1805e030411941bf82ee0a2c04e41bd9a3206ee01780c0828700340a24047808e0b140a141b980122eea063c23b018e10540dd40738c6e01ca0d6c32d107e062c07181ad089a01720d7c32d07e5019e1c886d70e5e019c0e441ad857607ba0d2c4710e0e13da0d1c0370759047608e8b5280c30cc40304195801a002c586419386120e0c30e80b717bd050e0a181ad008d062e1968648806b00d409c4187806a021a0bec03706b505e66ba810f1acd058613583c082b311f405b405780ae33b2095c12b1a0d02de01480b6828b00a40944141820e136a078c40b01e101ee1ed807a82670514230412b821e344208fc327032d04760048bbc80c3009403040f9897a1952062ce6d1b2a031433d40739b461ae403940e7892a2d62030c00900ee18141b5405f80521212027c31f01c603e402f835f05a500ae030802b009e009c08780e70016045401884fd07ee317208ac0070daa1afc52284fd06220dec08a40e987260242073c0e700622caa073c02706b62e52030c04f0056009c08780e900c204fc74186830da613f41bd8e8912ca2ff2030c10f009e03a401582f509162c641cb80608057013c01580e7021200c462a81bf17f5039e5c681bf167100ae0278027021e0bec0fb80e901ce0cf40aa8c5717f200d401583d703e606bc1f38ba301d608b414a411586ce0bfc1c98114809f0474027800b067212dc615411d809e2da208ac32f0121013e24c810f163e2cc4018811516c6013c1ad8b6a822b06cc17a84fd0dae0dec11283ca809f0e5c2048b670a420e44027411380120b7a087c001021a33e463b8c1904ae027c68f410d806e12640864073806e0be4198818500e608aa086c00116c2009c2378b88820b007c02b83b681f700c40158b9c81ef07e41cb839f099211a2074c03101cf047410c40418002007c02b804081a3007c02b8158818305fc05140bb82fe058205bc16b02c9029603480498662048c02480b0814300cc208409383ea0302042c2a519ed02060ed86bd039501960a280f480c30c246f981fd1d020e2c050404f83f206dc1a683fe806700dc0198004802b0adc21284d88003132c0008081009d000600081a300c20054000803b01ce302c030801501ce300c030801501ce3004151817880c30054000803b01a20054000803b00c2316422d833b0495018600a8061047e01945fd829917e1019611f83fb04b630aa030c01500c22fec05d8bf080c3005419d8412802b000401d804f0226021400a8cbb1992087c6354015810a00040d18113002a3334659819518c50056042800105b201940d1811305460c7c4ac802f00c2005405282b10012024a052c0a70431021600081a305b2019418f89590076021405280b7190e35a46978241042902de05b8257046902de5b28bcd1902353c00480e8814b36346a884751ad502160008065063e00b404280a5016e03861208352816f00b407081bc814b08fc0168252810b000416c806503460c7c4ac8113009e021469a8bd916ee00241914085810a0a7c0c38c9e810b0484109406181ce31b46378c63095e318200acbb11766095c5db4001867e000400a8c2f00c2) (q (ReplayFast.packedGroup 6 0x20e345812e8103000c51381c080fb05b414a84410e6501ee399822d00cd01ae69e834f1aa901a6000810f1a6d019e0b38dbb006e0b942514047863a011c16b827704e50196232843b0471018e1cf83b1047a100202ec0e308a21cca020c1eb02e204c2013c4a5120e145473340178bee025c3e24015800200540138011002e010400a802100ba00ec035405d802a0ecc00bc041002a00cc010801709e6019c61b8c3918622fcc6198e1d0749005e00a8021008200cc02784fd148a0bd41bd8311003a06b4279807b002e056c0bb814b09a604c40f5808f0136017407d806903b2018c1f781010199018e07d806900ca0204601405d9abe355c6428c2f02fe054202cc38d1d1d015e2648e88808704ec2608043063a05dc1f683068083020c02082c903ea019c5fd401d803a00e2020c4f3002900f605e832d02ea0ebc4c040338a4200cc1c8835c80670e4436b842d03da3a1200ec32d003900c60838302804314bc03e401f8392023439740158002005200dc07b037d0056018804b003e00440108015013e014c019806308de30c42318d62802b0054010801f0022088c01e8d571aea30f412b801a807b00f40868d6502de30c201ecd8b03c62fa200ac01f0029008601e801100421924188818b061201040604021807a007c008805d0042015c02c80ad047a064a02bc05707ae016c04340578126022c0614021817a014c1bd8057006600841eb846f030e0412010c0350041017600f803d0022022402d805d00b211bc056cd5903f62f52045c1fb174d01761ad830900ba035410c405d80ba100c61d40898176004202bc00503ba311c2318d7c807b007c0088015007a015a02ccd61188e057c5f1403d817a014c1bd8477006602d200ac07b039606fc25c80dd0a2a00540c5803d089208dc0c4814f00b2151c53384d8807b145425c8089011600f40a781c2802b145406e84b9035e14cc187818914ce005203ac0d9093d007e02580ad0022007c059807500b6030c0fd8463173e0d6c5d340c38126314c0f18ba2813f027c0b5845708c62f92059c01f015a00441e880930165030602d80c103f62e7c1348ba6818330fc1348c568167055423382c7174a07f45cb40418186100a00fc0ad00220104029801f00660c2430e80b3189631440708c068167118c6fd8d890482336200fc0bd06f6004402980330672030405982c3016a120400f40c18066030c25340b3964600d458d4041815a004441f80bd012a0cb425c845500a6142c05d82ed06121b8430e82eb0166127c0208d8906fa312205dc0bd06f6014c019848f003e02d610c898f00160f641a440ad809602b4008822300f6072c0df8465012a031403ac075027e105a03ac39d189601d45f340ad8022088c03d81cb037e119404a80c500af016c5228311067202b41348057043102b61dc8b9103c62c5a049c02f0125027e17681991b9a02d2049c0c3043101ee192819680cb2dcc5eb8d5b013e3322012c3911c021b5c216864903da063426a8024806300c418e8649031d00c601880930642019402d80bb015a01ec0338c308177016c056807b00ce0d6c61740ad815a08f411480bb05be2e5c0048b18815b019c5f940938642078409780af043a071c116813102d2016c251407d83c201f2032c32100b6024a018c2f509fa291436b838d071e02b40188321002e0c9409e814b02ee0314522831100b6019403480c704ae030464540c797ee096c62540c184ae020464b4069986235940408d5680cb016c27e837b00ca08f415382290da625d41b38369000a0e4c1e3809108960334047813102d21a640fa8bf5175a08c459a4065948a0c4427e804f00d205fc1bd8065026e07ac04786830cfe026c35e86d31b4625d46fd822d0182001408080ca81830f5c3464031815a291418884fd071e0e3417a86d70642005c192813d02ee03140608d7518a2362c01880808183016c06080c7192a2e0c5f180090809031e5228311022a031c0048b2d01022e42063cba701022faa062c48b0402145410285ef1d2d030661d8b7717b2002423040ad85ea1b5c522815d03c2056c055c4d30261027e00480ee80d70cdc0338d91164230d40358c328127019c5968485174d01f61a181cc80f708f40494069854e30ba02ace01085a01540d4822680cf05fc0cc89c901e90196098812f02d215da031c00102f1017624e80ec80af065408e40218042015a02dc02f034500ae08c802a80ab07b4729404f829a079a012c3c300f9006e0008c8a8023004400d80011831006e008801b0096009460a8063006e0c2419c82190cc61a743698127018a2ffc1ec85f706f6031a012c0110036009460d8011182606040258063006e1072012c29d0037004460f801b182a0094324817d063a305a012c011183e304c0128c17041612aa012c011183a08f41eb80aa8037004404a801b031e305a00dc01102fa307a008c001002233e404f80010022006c688805d0002004400d818f1a21006e000801116aa00040088d1f19f2006c0b78d1c8037000400882fb0256025467c817f07a208040328d1a8023006c19a80110036009467b803b098233fc02d8cfb05da1b8c2798047008634042e4837b079d0096008801b19fe009467a8b4f00d200245dc822319f631c413d84f31a010096008806900aa004400d852f05f60094068848919fa) (ReplayFast.packedGroup 6 0x702025c00f0055012604a8006808b003c65c404180ca28aa01fc0151a5d00e6237802a804f05a4013403380a62f32018c10916b900b60298bc880570004014c029000a352c0158035198100a60008d4b0de6265400b802b198200b40de8028805700ac00b4027897204c4013812c8057014c5e98121095900a609082188047017c5ae401b8292005a007c29309e60054002800f0056003c0148293002a001424c8b5c801f004419d800e8027017c5e6400f8036005419a80070396014c1498005005212ec27980590046045c04e8031001e03ac009848f0a1203cc22c4013802e014c0ce80330072002403b83790c6e01b4037828306620bf4640856d1a9d003e01881cb0046016404e8053002a0a4c19a801b09e6045c0148007000a12ec01f8243001e026c009814108b20c4401cc01700a60674019800906f21ae40ed8d451a5e320407b8d4e801f00fc00a80170396008c02c809d001e014c1498335003613cc08b8029000e258c0b4804105a60c4426984590071010617182dd05c2387c2db844e807f008c02c800f01a500c60e5802300b20274007801b05560ab412385ed007e02bc0ab85c1011e1ce4096401b8396013c00d83ef00820224018810101a501061218247006100e6140803396ba2cc40198b79161e02945c3403380b600cc5c78b81162a012410c403380b609ec0198b8b16f62c4431c86bb0d1e0614198807103b60114238403383f20e5c4ca8056805312ec4518e6d09e6086c02c8023001e0914104402385e20c94169401d802a0012007ce470865002e004802900ee05ec0c1810b0099001e00e8d53001e35345b3800b19fe00f45e780090076001401b85510002351c0738007073e355436a852f1a62320c1cb8e8903f2132200ec00f1a9a2d9c0058cff007a2f3c004803b000a00dc0008d4709e60072005c01716ce002c081400f801e33fc5b3800b062632f40078cff002e2d9c017800b076201cc00fc04b000900760738d54801f13840078b67000a00e45e78017030a0182007c00f003a34c414980011a8e32f44e9804300090076010800f802e003c0008d46801f2d9c007804b00d5003e270800900722f3a002c07f00aa34a4007801d19ee001402a8d29001e007467b801f1a7a075c011825d178d008e064800e803f003c00e802319ed003e00f800f1a79007e69c80551a52007c0e28cf6803f34e429a80551a520bb4370803306f60b5c16a8357008206dc0f88c7f04f6007c69f849109520abc5af816d00f501061bd82d505d6074429d8082806734e402a8d29006634fc1428c7e8067263c1e3836109e60e9c6a080551a522d7c00b8041005e018c0048bc6803b00745e380011a6e06745af8c7f00aa00240198d2901ee34fa02ec123002d00ce12f8d4116be00f45e3808d00aa34a2007c023001e33da011c18b178e06740b580230d22059403e83351a81008e0c58bc7033a044c5af400f96be062c5e380090232003c0198d28800b0284002401f80ea2d7c00f8005010a08ec18b81591a7a062c5e3401f80ea2d7c00b801f19ee002c07b8d3f0a3e149c69e80231a81007e5af805d06f613f400f8d39178e022c0468d4080bb01742908527011634fc69c83cb148a056c0e880aa80bb01d40d98b5f1a8208a404686d3178e01741b4408b8a42149c69e827b1a7d015602a807f800234da02ac0551a7e0ce43698c7f16be3a241bd80bd00f501560008d3702ba015203ec22d047a203c6944075805e005a02ac05509e6350202accf700aa2d7c005852b00ea01f202acb5f19ee14ac0d9809500fe015469e407f801601f60a28bc68067005c0178cf705be08a40198d4080f72f1c004819d043101d627e801701160dec078847680ab33dc29a8d291a72051c41f832d05d6070469f830900ea19e4285860908a605a40e88e2909be39040e5819a808f00545b0403f8202033a00bc04b002e02540498bf1007e308a00bcc21008e005c5f8404789fa0dec03e809f1845005e0008c251842309c0238c2b040e005c1cb81f90126015458f8011013200ac0a389090152308a023c04700f6308c0008c2502ce26540de8b9b00be2c7a023c49101260154008804701f2308a023cb1f001600dc0238335185900fe01f8c270356024404b8c2a808f00040738c24807f005c615807b1842057403f4017800230942ae83790b2a011c0b3830905da197435c8c23163e265433c86e100f6308405684a105d600fc008845303a202cc61688a30fde30040f4822d002d02ce0008c2506962fc201fc001184a0b4c0108311006e00fc61640ad827a051c00881e1025d011e61585350076027c6138b1f0a060bac0e081470022010c023409f85ea140a04bc00104de3092048cb1f03560bd403d8c2100023094295815d05a60044188800b03b230040458145173501ee03d81ab00fb0bd40008c2505a62fc418881d91802024408f808b00fa067c6154091963e00046128b9b068a06ea045c2f505aa0e3c16980590916047c0d0809105520b6a03dc1b3184e01ec1bd8b1f0002309419c845f0d7a1b4c00889cf1802007c5cd8345022501ee6108b1f0a6a01ec5cd8009011501ee61380930002309422f898f00220f1c1ec807b1801024e00a8c28811b00a4004806280bb0f1c020c04100b9022e1a28218808702e402140898bb205cc0f580e504f1))) (q (ReplayFast.packedGroup 4 0x37c65f822f0792083c3198da300a6058c00b800b022d003e00a800705a60bac16b837b00062914011800f0442399c0d88078801f00540074027802a0744097800f815e08747268d3313a6003c65f4023800200546a48d430007000c15f81c0803f005401582d706f603fc00e4019803e005400b801900020bd41888015003a02c419881911a89006617a8311003a0064058401f8622007c011801500ea086400e8035002a00f400780a68047000400a8047007a017c08b401f8002005400b8075003a2464198801f008e35141bc8db50c660e9c016802700a1007e134802a80372da402f8bd0801b0054659805300462f12002c00d0036001401b801f001e00e2006c01b000a00dc00680308037005c00d800d003e014c5e2816b0076048c697401b803e006c11e804a803700ec00f83090c3a02dc00d8032803f00040068119003e34ac65b823b00d200ec00d8d44803f007c08c82fb006a0342006c043000a00dc0068087000a04641ec83d700960342021c043012a063a006c01f000200346a483d11a8a13cc00b81df00550036006832d107e01240008a45009a350a006c001179200342958142801b00045e4800d006e352409480011792013c6a2816b0a5e00ac0d28016809f000424783d1076a08046a1820308cd013600082eb0406) (q (ReplayFast.packedGroup 3 0x2f2400480071b320072003c09f0022009400580070022005400b8185000602fc015802f02ba028c0a482410019002e09d80030922044421b816d09060b7402040078022005400b800300762d9405f802b005e2f34004806302ba00fa001c011002a000c0128007013e063c1de800b001e2d8c02f8bca801f005400b812302d204c409681d1027a020400d400b8076004c5b24003804a007400a800700320b4c16b8a4505d60dec011801f0006008469689d30089000e00a8007148a0b4c17582d706f6008c00e8003004e003c096816900160a7402e8d4e801700545b48ab1000e01d400e8d3313a6019c4c781b706f2) (ReplayFast.packedGroup 1 0xa80050002000c2488009000e007401b801506b6035c01440098002004400a8b61007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22809 : (runProg 6 (evenMask 217) (s22809,get4 s22809 0) p22809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h67 h74 h85 h98 h99 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u113 (R u98 Z2554 98) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s22809 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4916,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1407 u75 75) u83 83),(R Z6006 u68 68),(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2346,(R (R Z7069 u71 71) u83 83),Z2346,Z2346⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z379,Z5140,Z379,Z379⟩,⟨(R u32 Z1579 32),Z6322,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2512 113),(R (R Z7328 u75 75) u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3503⟩,⟨⟨Z766,Z5334,Z766,Z766⟩,⟨(R Z1896 u53 53),Z6710,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2835,(R Z7499 u83 83),Z2835,Z2835⟩,Z3821⟩,⟨⟨(R u21 Z1161 21),Z5679,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u98 Z2164 98),(R Z6861 u68 68),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3043,Z7813,Z3043,Z3043⟩,Z4511⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4968,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1450 96),Z6076,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2386 112),(R (R Z7096 u71 71) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3333⟩,⟨⟨Z531,Z5186,Z531,Z531⟩,⟨(R u32 Z1636 32),(R Z6420 u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7398 u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3566⟩,⟨⟨Z900,Z5459,Z900,Z900⟩,⟨(R u118 Z1958 118),(R (R Z6737 u68 68) u71 71),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2924 113),Z7556,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3856⟩,⟨⟨(R u96 Z1229 96),Z5724,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u99 Z2229 99),(R Z6894 u71 71),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3104,Z4745⟩⟩,⟨⟨⟨Z261,Z5056,Z261,Z261⟩,⟨(R u21 Z1486 21),(R Z6142 u71 71),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2431 112),(R Z7148 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3393⟩,⟨⟨Z633,Z5242,Z633,Z633⟩,⟨(R u96 Z1655 96),Z6520,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2724 113),(R Z7422 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3671⟩,⟨⟨Z993,Z5540,Z993,Z993⟩,⟨(R u99 Z2020 99),(R Z6785 u68 68),(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7611 u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3878⟩,⟨⟨Z1284,Z5801,Z1284,Z1284⟩,⟨(R u112 Z2281 112),Z6957,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3154,Z4802⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5077,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1532 32),(R Z6266 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2471 48),(R (R Z7294 u75 75) u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3447⟩,⟨⟨(R Z697 u10 10),Z5272,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u99 (R u67 Z1800 67) 99),Z6644,(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨Z2787,Z7473,Z2787,Z2787⟩,Z3759⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5580,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2083,(R (R Z6811 u68 68) u83 83),Z2083,Z2083⟩,⟨Z3006,Z7711,Z3006,Z3006⟩,Z4051⟩,⟨⟨(R u74 Z1341 74),Z5871,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2326,Z7014,Z2326,Z2326⟩,Z3228,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4926,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1411 u75 75) u83 83),(R Z6022 u68 68),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u48 Z2351 48),(R Z7076 u71 71),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3317⟩,⟨⟨(R Z405 u68 68),Z5145,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1599 96),Z6338,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2603 113),(R Z7352 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3517⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5357,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6718 u68 68) u83 83),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2839,Z7516,Z2839,Z2839⟩,Z3826⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5692,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R Z6868 u68 68),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z3047,Z7822,Z3047,Z3047⟩,Z4683⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4993,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1457 96),Z6094,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2401,(R (R Z7104 u71 71) u83 83),Z2401,Z2401⟩,Z3351⟩,⟨⟨(R Z586 u10 10),Z5197,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1643 96),(R Z6428 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2672,Z7405,Z2672,Z2672⟩,Z3616⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5522,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R (R Z6745 u68 68) u71 71),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u113 Z2933 113),(R Z7580 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3863⟩,⟨⟨(R u96 Z1238 96),Z5743,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2249 48),(R (R Z6919 u75 75) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3115,Z4763⟩⟩,⟨⟨⟨Z266,Z5060,Z266,Z266⟩,⟨Z1511,(R Z6156 u71 71),Z1511,Z1511⟩,⟨(R u112 Z2435 112),(R Z7152 u71 71),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3399⟩,⟨⟨(R Z644 u9 9),Z5254,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6602,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 Z2768 118),Z7440,(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3680⟩,⟨⟨Z1014,Z5549,Z1014,Z1014⟩,⟨(R u48 Z2045 48),(R Z6790 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2979,(R Z7616 u83 83),Z2979,Z2979⟩,Z3884⟩,⟨⟨(R Z1302 u81 81),Z5816,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2300,(R Z6964 u83 83),Z2300,Z2300⟩,Z3158,Z4815⟩⟩,⟨⟨⟨Z310,Z5100,Z310,Z310⟩,⟨(R u96 Z1547 96),(R Z6278 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2475 112),(R Z7301 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3454⟩,⟨⟨Z721,Z5298,Z721,Z721⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6652,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2807,Z7478,Z2807,Z2807⟩,Z3763⟩,⟨⟨Z1095,Z5584,Z1095,Z1095⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6816 u68 68) u83 83),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7728,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4211⟩,⟨⟨(R u74 Z1349 74),Z5938,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2333,Z7021,Z2333,Z2333⟩,Z3248,Z4895⟩⟩⟩,⟨⟨⟨⟨Z153,Z4931,Z153,Z153⟩,⟨(R u32 Z1425 32),Z6042,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2362 48),(R Z7081 u71 71),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3322⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5160,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1605 96),Z6374,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7374 u75 75),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3524⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5396,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1924,(R Z6725 u68 68),Z1924,Z1924⟩,⟨Z2865,Z7539,Z2865,Z2865⟩,Z3830⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5700,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R u98 (R u74 Z2182 74) 98),(R Z6880 u68 68),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3051,Z4727⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5001,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u21 Z1475 21),(R (R Z6106 u71 71) u75 75),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2405 48),(R Z7121 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3373⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5211,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1647 96),(R Z6443 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2676 u114 114),Z7410,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3620⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5528,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1993,(R (R (R Z6766 u68 68) u75 75) u83 83),Z1993,Z1993⟩,⟨(R u113 Z2939 113),(R Z7585 u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3869⟩,⟨⟨(R u96 Z1245 96),Z5748,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2260 48),(R Z6933 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3132,Z4772⟩⟩,⟨⟨⟨Z270,Z5064,Z270,Z270⟩,⟨(R Z1516 u85 85),(R Z6168 u71 71),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2456 48),(R Z7157 u71 71),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3432⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5259,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6616,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u118 Z2775 118),Z7461,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3703⟩,⟨⟨(R Z1037 u83 83),Z5564,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u112 Z2058 112),(R Z6795 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2991,(R Z7629 u83 83),Z2991,Z2991⟩,Z3983⟩,⟨⟨Z1307,Z5855,Z1307,Z1307⟩,⟨Z2307,(R Z6969 u83 83),Z2307,Z2307⟩,Z3181,Z4827⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5116,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1557 96),(R Z6288 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2480 112),(R (R Z7307 u75 75) u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3465⟩,⟨⟨Z737,Z5304,Z737,Z737⟩,⟨(R u99 (R u98 Z1845 98) 99),Z6666,(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,⟨Z2820,Z7487,Z2820,Z2820⟩,Z3769⟩,⟨⟨Z1138,Z5603,Z1138,Z1138⟩,⟨(R Z2130 u97 97),(R Z6833 u68 68),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3030,Z7800,Z3030,Z3030⟩,Z4283⟩,⟨⟨Z1360,(R (R Z5958 u68 68) u71 71),Z1360,Z1360⟩,⟨Z2338,(R (R (R Z7055 u71 71) u75 75) u83 83),Z2338,Z2338⟩,Z3260,Z4903⟩⟩⟩,⟨⟨⟨⟨Z158,Z4937,Z158,Z158⟩,⟨(R u32 Z1432 32),(R Z6052 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2376 112),(R Z7088 u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3326⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5178,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1628 32),Z6397,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2647,(R Z7386 u75 75),Z2647,Z2647⟩,Z3559⟩,⟨⟨Z883,Z5414,Z883,Z883⟩,⟨(R u98 Z1951 98),(R (R (R Z6732 u68 68) u71 71) u75 75),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2872,Z7545,Z2872,Z2872⟩,Z3847⟩,⟨⟨(R u32 Z1215 32),Z5706,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u99 Z2217 99),(R Z6887 u71 71),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3080,Z4736⟩⟩,⟨⟨⟨Z247,Z5028,Z247,Z247⟩,⟨Z1482,(R (R Z6120 u71 71) u83 83),Z1482,Z1482⟩,⟨(R u48 Z2411 48),(R Z7126 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3386⟩,⟨⟨Z622,Z5227,Z622,Z622⟩,⟨(R u96 Z1651 96),Z6506,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7417 u83 83),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3665⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5534,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u99 Z2004 99),(R (R Z6777 u68 68) u75 75),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2959,(R Z7606 u83 83),Z2959,Z2959⟩,Z3874⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5752,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2274 112),(R Z6946 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3147,Z4778⟩⟩,⟨⟨⟨Z293,Z5069,Z293,Z293⟩,⟨(R u32 Z1521 32),(R (R Z6244 u75 75) u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2462 48),(R Z7168 u71 71),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3437⟩,⟨⟨Z680,Z5264,Z680,Z680⟩,⟨(R u99 Z1796 99),Z6628,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7468,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3710⟩,⟨⟨(R Z1041 u68 68),Z5576,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u112 Z2070 112),(R Z6804 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2997 u114 114),Z7706,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4023⟩,⟨⟨Z1329,Z5866,Z1329,Z1329⟩,⟨Z2313,Z6991,Z2313,Z2313⟩,(R u118 Z3193 118),Z4850⟩⟩,⟨⟨⟨Z360,Z5133,Z360,Z360⟩,⟨Z1570,(R Z6298 u83 83),Z1570,Z1570⟩,⟨(R u112 Z2485 112),(R Z7316 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3496⟩,⟨⟨Z741,Z5312,Z741,Z741⟩,⟨(R u98 Z1858 98),Z6694,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2827,(R Z7494 u83 83),Z2827,Z2827⟩,Z3793⟩,⟨⟨Z1148,Z5660,Z1148,Z1148⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6856 u68 68),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3035,Z7805,Z3035,Z3035⟩,Z4379⟩,⟨⟨Z1376,(R Z5974 u68 68),Z1376,Z1376⟩,⟨Z2342,(R (R Z7062 u71 71) u75 75),Z2342,Z2342⟩,(R u48 (R u32 Z3274 32) 48),Z4907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4920,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1408 u83 83),(R Z6008 u68 68),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2347,(R Z7071 u71 71),Z2347,Z2347⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z401 u68 68) u71 71),Z5141,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u32 Z1580 32),Z6324,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2515 113),(R (R Z7329 u75 75) u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3505⟩,⟨⟨(R Z774 u71 71),Z5336,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R Z1897 u53 53),Z6712,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2836,(R Z7500 u83 83),Z2836,Z2836⟩,Z3823⟩,⟨⟨(R u21 Z1162 21),Z5684,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u98 Z2167 98),(R Z6862 u68 68),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3044,Z7815,Z3044,Z3044⟩,Z4535⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4971,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1451 96),Z6086,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2387 112),(R (R Z7099 u71 71) u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3335⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5189,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1638 32),(R Z6422 u83 83),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2661,Z7400,Z2661,Z2661⟩,Z3613⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5499,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u118 Z1960 118),(R (R Z6740 u68 68) u71 71),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2927 113),Z7563,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3859⟩,⟨⟨(R u96 Z1232 96),Z5727,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u99 Z2232 99),(R Z6895 u71 71),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3105,Z4746⟩⟩,⟨⟨⟨Z262,Z5057,Z262,Z262⟩,⟨Z1502,(R Z6144 u71 71),Z1502,Z1502⟩,⟨(R u112 Z2432 112),(R Z7149 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3394⟩,⟨⟨Z634,Z5247,Z634,Z634⟩,⟨(R u96 Z1656 96),Z6524,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 Z2762 118),Z7436,(R u118 Z2762 118),(R u118 Z2762 118)⟩,Z3672⟩,⟨⟨Z996,Z5541,Z996,Z996⟩,⟨(R Z2027 u71 71),(R Z6786 u68 68),(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7612 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3879⟩,⟨⟨Z1287,Z5810,Z1287,Z1287⟩,⟨(R u112 Z2285 112),Z6958,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3155,Z4808⟩⟩,⟨⟨⟨Z303,Z5083,Z303,Z303⟩,⟨(R u32 Z1533 32),(R Z6268 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2472 112),(R Z7296 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3449⟩,⟨⟨(R u74 Z702 74),Z5280,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u99 (R u67 Z1801 67) 99),Z6646,(R u99 (R u67 Z1801 67) 99),(R u99 (R u67 Z1801 67) 99)⟩,⟨Z2795,Z7475,Z2795,Z2795⟩,Z3760⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5581,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2084,(R (R Z6812 u68 68) u83 83),Z2084,Z2084⟩,⟨Z3009,Z7712,Z3009,Z3009⟩,Z4147⟩,⟨⟨Z1342,Z5872,Z1342,Z1342⟩,⟨Z2327,Z7015,Z2327,Z2327⟩,Z3234,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4927,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1412 u75 75) u83 83),(R Z6026 u68 68),(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨(R u48 Z2352 48),(R Z7078 u71 71),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3319⟩,⟨⟨(R u74 Z497 74),Z5146,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1601 96),Z6342,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7370 u75 75),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3519⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5362,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6720 u68 68),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2840,Z7518,Z2840,Z2840⟩,Z3827⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5694,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u74 Z2172 74),(R Z6870 u68 68),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3048,Z7829,Z3048,Z3048⟩,Z4691⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4996,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1458 96),Z6096,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2402 48),(R (R Z7105 u71 71) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3352⟩,⟨⟨(R Z588 u10 10),Z5203,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1644 96),(R Z6434 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2673,Z7407,Z2673,Z2673⟩,Z3617⟩,⟨⟨Z920,Z5524,Z920,Z920⟩,⟨(R u98 Z1968 98),(R (R Z6746 u68 68) u71 71),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2934 113),(R Z7581 u83 83),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3864⟩,⟨⟨(R u96 Z1241 96),Z5744,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2254 48),(R Z6921 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3121,Z4767⟩⟩,⟨⟨⟨Z267,Z5061,Z267,Z267⟩,⟨(R Z1513 u85 85),(R Z6160 u71 71),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2436 112),(R Z7154 u71 71),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3424⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5255,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6604,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 Z2769 118),Z7441,(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3684⟩,⟨⟨Z1028,Z5558,Z1028,Z1028⟩,⟨(R u48 Z2047 48),(R Z6791 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,(R Z7617 u83 83),Z2984,Z2984⟩,Z3885⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5834,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2301,(R Z6965 u83 83),Z2301,Z2301⟩,Z3165,Z4822⟩⟩,⟨⟨⟨Z320,Z5101,Z320,Z320⟩,⟨(R u96 Z1548 96),(R Z6280 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2476 112),(R Z7303 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3455⟩,⟨⟨Z724,Z5299,Z724,Z724⟩,⟨Z1818,Z6658,Z1818,Z1818⟩,⟨(R (R Z2810 u51 51) u53 53),Z7484,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3764⟩,⟨⟨(R u21 Z1101 21),Z5585,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6817 u68 68) u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3026,Z7729,Z3026,Z3026⟩,Z4243⟩,⟨⟨(R u74 Z1350 74),Z5943,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2334,Z7033,Z2334,Z2334⟩,Z3251,Z4896⟩⟩⟩,⟨⟨⟨⟨Z154,Z4932,Z154,Z154⟩,⟨(R u32 Z1426 32),Z6046,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2363 48),(R (R Z7082 u71 71) u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3323⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5164,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1607 96),Z6378,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2628,(R Z7375 u75 75),Z2628,Z2628⟩,Z3525⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5403,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1947 u34 34) u54 54),(R Z6728 u68 68),(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨(R Z2866 u54 54),Z7540,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3831⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z5701,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨Z2189,(R Z6882 u68 68),Z2189,Z2189⟩,Z3052,Z4733⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5007,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1476,(R (R Z6108 u71 71) u75 75),Z1476,Z1476⟩,⟨(R u48 Z2406 48),(R Z7122 u71 71),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3375⟩,⟨⟨Z618,Z5217,Z618,Z618⟩,⟨(R u96 Z1648 96),(R Z6444 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2677 u114 114),(R Z7412 u83 83),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3653⟩,⟨⟨Z941,Z5529,Z941,Z941⟩,⟨Z1997,(R (R Z6768 u68 68) u75 75),Z1997,Z1997⟩,⟨Z2942,(R Z7586 u83 83),Z2942,Z2942⟩,Z3870⟩,⟨⟨Z1254,Z5749,Z1254,Z1254⟩,⟨(R u48 Z2261 48),Z6935,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3137,Z4773⟩⟩,⟨⟨⟨Z287,Z5065,Z287,Z287⟩,⟨(R Z1517 u85 85),(R Z6234 u75 75),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2457 48),(R Z7159 u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3433⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5260,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6620,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u118 Z2776 118),Z7462,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3704⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5565,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R u112 Z2061 112),(R Z6798 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2993 u114 114),(R Z7630 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3987⟩,⟨⟨Z1311,Z5859,Z1311,Z1311⟩,⟨Z2310,(R Z6970 u83 83),Z2310,Z2310⟩,(R Z3182 u54 54),Z4841⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5122,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1558 96),(R Z6290 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2482 112),(R Z7309 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3488⟩,⟨⟨Z738,Z5305,Z738,Z738⟩,⟨(R u99 (R u98 Z1846 98) 99),Z6668,(R u99 (R u98 Z1846 98) 99),(R u99 (R u98 Z1846 98) 99)⟩,⟨Z2821,Z7488,Z2821,Z2821⟩,Z3771⟩,⟨⟨(R u118 Z1139 118),Z5624,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6835 u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3031,Z7801,Z3031,Z3031⟩,Z4291⟩,⟨⟨Z1369,(R (R Z5960 u68 68) u71 71),Z1369,Z1369⟩,⟨Z2339,(R (R Z7057 u71 71) u75 75),Z2339,Z2339⟩,Z3261,Z4904⟩⟩⟩,⟨⟨⟨⟨Z159,Z4938,Z159,Z159⟩,⟨(R u96 Z1440 96),Z6058,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2377 112),(R Z7091 u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3327⟩,⟨⟨Z518,Z5183,Z518,Z518⟩,⟨(R u32 Z1629 32),Z6400,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2648,(R Z7393 u75 75),Z2648,Z2648⟩,Z3560⟩,⟨⟨Z894,Z5416,Z894,Z894⟩,⟨(R u98 Z1955 98),(R (R Z6733 u68 68) u71 71),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 Z2878 118),Z7546,(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3852⟩,⟨⟨(R u32 Z1218 32),Z5707,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2218,(R (R Z6888 u71 71) u83 83),Z2218,Z2218⟩,Z3099,Z4739⟩⟩,⟨⟨⟨Z258,Z5043,Z258,Z258⟩,⟨(R u21 Z1483 21),(R Z6126 u71 71),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2428 112),(R Z7127 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3388⟩,⟨⟨Z627,Z5229,Z627,Z627⟩,⟨(R u96 Z1652 96),Z6508,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7419 u83 83),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3666⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5537,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u99 Z2009 99),(R Z6779 u68 68),(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2962,(R Z7608 u83 83),Z2962,Z2962⟩,Z3875⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5785,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2275 112),Z6948,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3150,Z4779⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5070,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1522 32),(R Z6250 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2465 48),(R Z7169 u71 71),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3439⟩,⟨⟨(R Z693 u10 10),Z5265,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u99 Z1797 99),Z6632,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7470,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3738⟩,⟨⟨(R u21 Z1044 21),Z5577,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u112 Z2071 112),(R Z6805 u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2998 u114 114),Z7708,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4035⟩,⟨⟨(R Z1330 u10 10),Z5867,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2314,Z7009,Z2314,Z2314⟩,Z3207,Z4852⟩⟩,⟨⟨⟨Z366,Z5137,Z366,Z366⟩,⟨(R u32 Z1575 32),Z6306,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2487 112),(R Z7318 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3498⟩,⟨⟨Z747,Z5328,Z747,Z747⟩,⟨Z1871,Z6696,Z1871,Z1871⟩,⟨Z2830,(R Z7495 u83 83),Z2830,Z2830⟩,Z3794⟩,⟨⟨(R u21 Z1151 21),Z5661,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2136,(R Z6857 u68 68),Z2136,Z2136⟩,⟨Z3037,Z7806,Z3037,Z3037⟩,Z4411⟩,⟨⟨Z1378,(R (R Z5978 u68 68) u83 83),Z1378,Z1378⟩,⟨Z2343,(R (R Z7066 u71 71) u75 75),Z2343,Z2343⟩,(R u48 (R u32 Z3280 32) 48),Z4909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4921,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1409 u75 75),(R Z6014 u68 68),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u48 Z2349 48),(R Z7074 u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z403 u71 71),Z5143,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u32 Z1581 32),Z6326,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7345 u75 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3506⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5337,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨Z1899,(R (R Z6713 u68 68) u71 71),Z1899,Z1899⟩,⟨Z2837,Z7514,Z2837,Z2837⟩,Z3824⟩,⟨⟨(R u21 Z1164 21),Z5686,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u74 Z2169 74),(R Z6863 u68 68),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3045,Z7816,Z3045,Z3045⟩,Z4639⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4973,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1452 96),Z6090,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2388 112),(R (R Z7100 u71 71) u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3337⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5193,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1640 32),(R Z6424 u83 83),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2664,Z7403,Z2664,Z2664⟩,Z3614⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5505,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u118 (R u98 Z1962 98) 118),(R (R Z6741 u68 68) u71 71),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u113 Z2928 113),Z7565,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3860⟩,⟨⟨(R u96 Z1235 96),Z5731,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2238 u75 75),(R Z6899 u71 71),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3108,Z4751⟩⟩,⟨⟨⟨Z263,Z5058,Z263,Z263⟩,⟨Z1505,(R Z6148 u71 71),Z1505,Z1505⟩,⟨(R u112 Z2433 112),(R Z7150 u71 71),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3395⟩,⟨⟨Z638,Z5250,Z638,Z638⟩,⟨(R u96 Z1657 96),Z6528,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 Z2763 118),Z7437,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3675⟩,⟨⟨Z999,Z5547,Z999,Z999⟩,⟨(R u48 Z2039 48),(R Z6787 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7614 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3880⟩,⟨⟨Z1293,Z5813,Z1293,Z1293⟩,⟨(R u112 Z2286 112),(R Z6960 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3156,Z4812⟩⟩,⟨⟨⟨Z308,Z5091,Z308,Z308⟩,⟨(R u32 Z1534 32),(R Z6270 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2473 112),(R Z7299 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3451⟩,⟨⟨(R u74 Z703 74),Z5287,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u99 (R u67 Z1809 67) 99),Z6648,(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨Z2796,Z7476,Z2796,Z2796⟩,Z3761⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5582,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R Z2105 u9 9),(R (R Z6814 u68 68) u83 83),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3018,Z7714,Z3018,Z3018⟩,Z4171⟩,⟨⟨(R u74 Z1343 74),Z5879,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2328,Z7016,Z2328,Z2328⟩,Z3235,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4928,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1419 32),(R Z6030 u71 71),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2360 48),(R Z7079 u71 71),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3320⟩,⟨⟨(R u74 Z501 74),Z5147,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1602 96),Z6346,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2612 113),(R Z7371 u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3521⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5368,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6723 u68 68),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R Z2862 u54 54),Z7520,(R Z2862 u54 54),(R Z2862 u54 54)⟩,Z3828⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z5695,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z6872 u68 68),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3049,Z7851,Z3049,Z3049⟩,Z4699⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4998,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1466,Z6098,Z1466,Z1466⟩,⟨(R u48 Z2403 48),(R (R Z7106 u71 71) u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3353⟩,⟨⟨Z590,Z5204,Z590,Z590⟩,⟨(R u96 Z1645 96),(R Z6436 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2674,Z7408,Z2674,Z2674⟩,Z3618⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5525,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R (R Z6747 u68 68) u71 71),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u113 Z2936 113),(R Z7582 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3866⟩,⟨⟨(R u96 Z1242 96),Z5745,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2255 48),(R Z6924 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R (R Z3130 u53 53) u57 57),Z4768⟩⟩,⟨⟨⟨Z268,Z5062,Z268,Z268⟩,⟨(R Z1514 u85 85),(R Z6164 u71 71),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2437 112),(R Z7155 u71 71),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3427⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5257,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u98 Z1749 98),Z6606,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u118 Z2770 118),Z7442,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3699⟩,⟨⟨Z1030,Z5562,Z1030,Z1030⟩,⟨(R u48 Z2048 48),(R Z6792 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,(R Z7627 u83 83),Z2985,Z2985⟩,Z3886⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5837,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2302,(R Z6967 u83 83),Z2302,Z2302⟩,(R Z3179 u54 54),Z4824⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5104,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1549 96),(R Z6284 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2477 112),(R Z7305 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3456⟩,⟨⟨Z735,Z5302,Z735,Z735⟩,⟨(R (R Z1839 u34 34) u35 35),Z6660,(R (R Z1839 u34 34) u35 35),(R (R Z1839 u34 34) u35 35)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7485,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3765⟩,⟨⟨(R u118 Z1134 118),Z5586,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2112,(R Z6831 u68 68),Z2112,Z2112⟩,⟨Z3028,Z7797,Z3028,Z3028⟩,Z4259⟩,⟨⟨(R u74 Z1353 74),Z5951,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2335,(R (R Z7053 u71 71) u75 75),Z2335,Z2335⟩,Z3253,Z4897⟩⟩⟩,⟨⟨⟨⟨Z155,Z4933,Z155,Z155⟩,⟨(R u32 Z1430 32),Z6048,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2364 48),(R Z7084 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3324⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5167,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1608 96),Z6390,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2645,(R Z7376 u75 75),Z2645,Z2645⟩,Z3555⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5409,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1948 u54 54),(R Z6729 u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2867 118),Z7542,(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3832⟩,⟨⟨(R u32 Z1209 32),Z5702,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2193,(R Z6883 u68 68),Z2193,Z2193⟩,Z3054,Z4734⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5010,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u21 Z1480 21),(R Z6110 u71 71),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2407 48),(R Z7124 u71 71),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3384⟩,⟨⟨Z620,Z5223,Z620,Z620⟩,⟨(R u96 Z1649 96),(R Z6448 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2678 u114 114),(R Z7415 u83 83),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3658⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5530,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1998 u35 35),(R (R Z6771 u68 68) u75 75),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2946,(R Z7587 u83 83),Z2946,Z2946⟩,Z3872⟩,⟨⟨Z1255,Z5750,Z1255,Z1255⟩,⟨(R u112 Z2269 112),Z6943,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3141,Z4774⟩⟩,⟨⟨⟨Z288,Z5067,Z288,Z288⟩,⟨(R Z1518 u85 85),(R Z6238 u75 75),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2458 48),(R Z7161 u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3434⟩,⟨⟨Z671,Z5262,Z671,Z671⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6622,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u118 Z2780 118),Z7465,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3706⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5573,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R u112 Z2064 112),(R Z6799 u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2994 u114 114),(R Z7631 u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3995⟩,⟨⟨Z1314,Z5863,Z1314,Z1314⟩,⟨Z2311,Z6984,Z2311,Z2311⟩,(R Z3184 u54 54),Z4843⟩⟩,⟨⟨⟨Z353,Z5127,Z353,Z353⟩,⟨(R u96 Z1559 96),(R Z6292 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2483 112),(R Z7312 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3493⟩,⟨⟨Z739,Z5306,Z739,Z739⟩,⟨(R u99 (R u98 Z1847 98) 99),Z6672,(R u99 (R u98 Z1847 98) 99),(R u99 (R u98 Z1847 98) 99)⟩,⟨Z2822,(R Z7490 u83 83),Z2822,Z2822⟩,Z3773⟩,⟨⟨(R u118 Z1140 118),Z5649,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6837 u68 68),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3032,Z7802,Z3032,Z3032⟩,Z4299⟩,⟨⟨Z1374,(R (R Z5966 u68 68) u75 75),Z1374,Z1374⟩,⟨Z2340,(R (R Z7060 u71 71) u75 75),Z2340,Z2340⟩,Z3262,Z4905⟩⟩⟩,⟨⟨⟨⟨Z161,Z4940,Z161,Z161⟩,⟨(R u96 Z1444 96),Z6070,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2378 112),(R Z7092 u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3328⟩,⟨⟨Z519,Z5184,Z519,Z519⟩,⟨(R u32 Z1632 32),(R Z6408 u83 83),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7394 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3561⟩,⟨⟨Z895,Z5417,Z895,Z895⟩,⟨(R u118 (R u98 Z1956 98) 118),(R (R Z6734 u68 68) u71 71),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2891,Z7548,Z2891,Z2891⟩,Z3854⟩,⟨⟨(R u32 Z1219 32),Z5712,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2223 99),(R Z6890 u71 71),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3101,Z4740⟩⟩,⟨⟨⟨Z259,Z5046,Z259,Z259⟩,⟨(R u21 Z1484 21),(R Z6128 u71 71),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2429 112),(R Z7145 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3390⟩,⟨⟨Z628,Z5230,Z628,Z628⟩,⟨(R u96 Z1653 96),Z6512,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7420 u83 83),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3668⟩,⟨⟨Z989,Z5538,Z989,Z989⟩,⟨(R u99 Z2014 99),(R (R Z6780 u68 68) u83 83),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2965,(R Z7609 u83 83),Z2965,Z2965⟩,Z3876⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5788,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2279 112),Z6951,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3152,Z4787⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5071,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1523 32),(R Z6252 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2466 48),(R Z7172 u71 71),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3445⟩,⟨⟨(R Z694 u10 10),Z5266,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u99 (R u67 Z1798 67) 99),Z6638,(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7471,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3756⟩,⟨⟨(R u21 Z1056 21),Z5578,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u112 Z2073 112),(R (R Z6807 u68 68) u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,Z7709,Z2999,Z2999⟩,Z4039⟩,⟨⟨(R Z1333 u10 10),Z5868,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2315,Z7010,Z2315,Z2315⟩,Z3211,Z4854⟩⟩,⟨⟨⟨Z377,Z5138,Z377,Z377⟩,⟨(R u32 Z1576 32),Z6318,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z7319 u75 75),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3500⟩,⟨⟨Z748,Z5330,Z748,Z748⟩,⟨Z1873,Z6700,Z1873,Z1873⟩,⟨Z2833,(R Z7497 u83 83),Z2833,Z2833⟩,Z3800⟩,⟨⟨Z1155,Z5662,Z1155,Z1155⟩,⟨(R Z2159 u10 10),(R Z6859 u68 68),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3041,Z7807,Z3041,Z3041⟩,Z4419⟩,⟨⟨Z1380,(R Z5986 u68 68),Z1380,Z1380⟩,⟨Z2344,(R (R Z7067 u71 71) u75 75),Z2344,Z2344⟩,(R u48 (R u32 Z3283 32) 48),Z4910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z4923,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R (R Z1410 u75 75) u83 83),(R Z6018 u68 68),(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨(R u48 Z2350 48),(R Z7075 u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z404 u68 68) u71 71),Z5144,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u32 Z1582 32),Z6334,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2602 113),(R Z7349 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3514⟩,⟨⟨Z777,Z5339,Z777,Z777⟩,⟨(R Z1918 u97 97),(R (R Z6715 u68 68) u75 75),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2838,Z7515,Z2838,Z2838⟩,Z3825⟩,⟨⟨Z1167,Z5689,Z1167,Z1167⟩,⟨(R u98 Z2170 98),(R Z6865 u68 68),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3046,Z7817,Z3046,Z3046⟩,Z4663⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4978,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1456 96),Z6092,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2389 112),(R (R Z7101 u71 71) u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3339⟩,⟨⟨Z565,Z5194,Z565,Z565⟩,⟨(R u32 Z1642 32),(R Z6426 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2671,Z7404,Z2671,Z2671⟩,Z3615⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5520,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u98 Z1963 98),(R (R Z6742 u68 68) u71 71),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2930 113),Z7566,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3861⟩,⟨⟨(R u96 Z1236 96),Z5733,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2248 48),(R Z6900 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3109,Z4757⟩⟩,⟨⟨⟨Z265,Z5059,Z265,Z265⟩,⟨Z1508,(R Z6154 u71 71),Z1508,Z1508⟩,⟨(R u112 Z2434 112),(R Z7151 u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3397⟩,⟨⟨(R Z643 u9 9),Z5253,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1658 96),Z6532,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 Z2764 118),Z7438,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3677⟩,⟨⟨Z1005,Z5548,Z1005,Z1005⟩,⟨(R u48 Z2044 48),(R Z6789 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2973,(R Z7615 u83 83),Z2973,Z2973⟩,Z3881⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5815,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2295,(R Z6963 u83 83),Z2295,Z2295⟩,Z3157,Z4814⟩⟩,⟨⟨⟨Z309,Z5097,Z309,Z309⟩,⟨(R u32 Z1535 32),(R Z6272 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2474 112),(R Z7300 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3452⟩,⟨⟨(R u74 Z704 74),Z5293,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u99 (R u67 Z1811 67) 99),Z6650,(R u99 (R u67 Z1811 67) 99),(R u99 (R u67 Z1811 67) 99)⟩,⟨Z2797,Z7477,Z2797,Z2797⟩,Z3762⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5583,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6815 u68 68) u83 83),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7717,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4191⟩,⟨⟨(R u74 Z1347 74),Z5895,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2332,Z7018,Z2332,Z2332⟩,Z3236,Z4875⟩⟩⟩,⟨⟨⟨⟨Z152,Z4929,Z152,Z152⟩,⟨(R u32 Z1420 32),(R Z6038 u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2361 48),(R Z7080 u71 71),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3321⟩,⟨⟨(R u74 Z504 74),Z5152,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1604 96),(R Z6350 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z7373 u75 75),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3522⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5389,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6724 u68 68),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R Z2864 u54 54),Z7521,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3829⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5697,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u98 (R u74 Z2180 74) 98),(R Z6879 u68 68),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3050,Z4723⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4999,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1471 21),Z6100,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2404 48),(R Z7120 u71 71),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3357⟩,⟨⟨(R Z591 u10 10),Z5207,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1646 96),(R Z6440 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2675 u114 114),Z7409,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3619⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5526,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1977,(R (R Z6764 u68 68) u75 75),Z1977,Z1977⟩,⟨(R u113 Z2937 113),(R Z7584 u83 83),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3868⟩,⟨⟨(R u96 Z1244 96),Z5746,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2259 48),Z6932,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R (R Z3131 u53 53) u57 57),Z4769⟩⟩,⟨⟨⟨Z269,Z5063,Z269,Z269⟩,⟨Z1515,(R Z6166 u71 71),Z1515,Z1515⟩,⟨Z2453,(R Z7156 u71 71),Z2453,Z2453⟩,Z3428⟩,⟨⟨(R Z668 u69 69),Z5258,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6608,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u118 Z2774 118),Z7443,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3701⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5563,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u48 Z2050 48),(R (R Z6793 u68 68) u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,(R Z7628 u83 83),Z2988,Z2988⟩,Z3975⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5849,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2305,(R Z6968 u83 83),Z2305,Z2305⟩,(R Z3180 u54 54),Z4825⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5110,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1556 96),(R Z6286 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2479 112),(R Z7306 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3460⟩,⟨⟨Z736,Z5303,Z736,Z736⟩,⟨(R Z1844 u34 34),Z6664,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2819,Z7486,Z2819,Z2819⟩,Z3767⟩,⟨⟨(R u118 Z1137 118),Z5597,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2115,(R Z6832 u68 68),Z2115,Z2115⟩,⟨Z3029,Z7799,Z3029,Z3029⟩,Z4279⟩,⟨⟨Z1355,(R Z5954 u68 68),Z1355,Z1355⟩,⟨Z2337,(R (R Z7054 u71 71) u75 75),Z2337,Z2337⟩,Z3254,Z4900⟩⟩⟩,⟨⟨⟨⟨Z156,Z4936,Z156,Z156⟩,⟨(R u32 Z1431 32),(R Z6050 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2375 112),(R Z7087 u71 71),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3325⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5173,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1627 32),Z6392,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2646,(R Z7379 u75 75),Z2646,Z2646⟩,Z3557⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5412,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z6730 u68 68),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 Z2870 118),Z7544,(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3842⟩,⟨⟨(R u32 Z1210 32),Z5704,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2205,(R (R Z6885 u71 71) u75 75),Z2205,Z2205⟩,Z3078,Z4735⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5011,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u21 Z1481 21),(R (R Z6118 u71 71) u83 83),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2410 48),(R Z7125 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3385⟩,⟨⟨Z621,Z5224,Z621,Z621⟩,⟨(R u96 Z1650 96),Z6504,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2680 u114 114),(R Z7416 u83 83),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3663⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5531,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1999 u35 35),(R (R Z6772 u68 68) u75 75),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2958,(R Z7605 u83 83),Z2958,Z2958⟩,Z3873⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5751,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2273 112),Z6945,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3144,Z4775⟩⟩,⟨⟨⟨Z289,Z5068,Z289,Z289⟩,⟨(R u32 Z1520 32),(R (R Z6242 u75 75) u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2461 48),(R Z7162 u71 71),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3436⟩,⟨⟨Z679,Z5263,Z679,Z679⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6624,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7466,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3708⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5574,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R u112 Z2067 112),(R Z6802 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2996 u114 114),Z7705,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4011⟩,⟨⟨Z1316,Z5864,Z1316,Z1316⟩,⟨Z2312,Z6988,Z2312,Z2312⟩,(R u118 Z3189 118),Z4848⟩⟩,⟨⟨⟨Z354,Z5132,Z354,Z354⟩,⟨(R u96 Z1560 96),Z6294,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2484 112),(R Z7313 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3495⟩,⟨⟨Z740,Z5309,Z740,Z740⟩,⟨(R u98 Z1856 98),Z6692,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2823,(R Z7493 u83 83),Z2823,Z2823⟩,Z3774⟩,⟨⟨(R Z1142 u85 85),Z5658,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6838 u68 68),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3034,Z7804,Z3034,Z3034⟩,Z4375⟩,⟨⟨Z1375,(R Z5970 u68 68),Z1375,Z1375⟩,⟨Z2341,(R (R Z7061 u71 71) u75 75),Z2341,Z2341⟩,Z3264,Z4906⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z4957,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u96 Z1446 96),Z6074,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2385 112),(R Z7094 u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3331⟩,⟨⟨Z522,Z5185,Z522,Z522⟩,⟨(R u32 Z1633 32),(R Z6418 u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7397 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3564⟩,⟨⟨Z897,Z5453,Z897,Z897⟩,⟨(R u98 Z1957 98),(R (R (R Z6735 u68 68) u71 71) u83 83),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2921 113),Z7551,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3855⟩,⟨⟨(R u32 Z1221 32),Z5720,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u99 Z2226 99),(R Z6893 u71 71),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3103,Z4742⟩⟩,⟨⟨⟨Z260,Z5053,Z260,Z260⟩,⟨Z1485,(R Z6138 u71 71),Z1485,Z1485⟩,⟨(R u112 Z2430 112),(R Z7146 u71 71),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3392⟩,⟨⟨Z632,Z5231,Z632,Z632⟩,⟨(R u96 Z1654 96),Z6518,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2718 113),(R Z7421 u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3670⟩,⟨⟨Z992,Z5539,Z992,Z992⟩,⟨(R u99 Z2015 99),(R Z6782 u68 68),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7610 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3877⟩,⟨⟨Z1281,Z5795,Z1281,Z1281⟩,⟨(R u112 Z2280 112),Z6955,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3153,Z4801⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5072,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1531 32),(R Z6262 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2468 48),(R Z7293 u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3446⟩,⟨⟨Z695,Z5267,Z695,Z695⟩,⟨(R u99 Z1799 99),Z6640,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7472,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3758⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5579,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u112 Z2074 112),(R (R Z6810 u68 68) u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,Z7710,Z3005,Z3005⟩,Z4043⟩,⟨⟨(R u74 Z1336 74),Z5870,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2316,Z7013,Z2316,Z2316⟩,Z3222,Z4855⟩⟩,⟨⟨⟨Z378,Z5139,Z378,Z378⟩,⟨(R u32 Z1578 32),Z6320,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2511 113),(R (R Z7324 u75 75) u83 83),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3501⟩,⟨⟨Z749,Z5332,Z749,Z749⟩,⟨(R Z1894 u53 53),Z6708,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2834,(R Z7498 u83 83),Z2834,Z2834⟩,Z3820⟩,⟨⟨(R u21 Z1160 21),Z5671,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z6860 u68 68),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3042,Z7812,Z3042,Z3042⟩,Z4503⟩,⟨⟨Z1390,(R Z6002 u68 68),Z1390,Z1390⟩,⟨Z2345,(R Z7068 u71 71),Z2345,Z2345⟩,(R u48 (R u32 Z3284 32) 48),Z4915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22809 ok22809)
