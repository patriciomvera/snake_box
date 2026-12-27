import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s16823 : Store4 := (node (node (node (node (node (lf 1106053) (lf 16845889723) (lf 16577798375) (lf 909804095509020684)) (node (lf 7600842263877932630150) (lf 57729259987013) (lf 1144050661371592886) (lf 1126034056791621646)) (node (lf 1319065) (lf 999913480378728590) (lf 3309861) (lf 137449959620630)) (node (lf 1433647) (lf 16711885001) (lf 7600743184681767469072) (lf 7453367402570055188518))) (node (node (lf 13356032135) (lf 16980091053) (lf 9150666052579047833768) (lf 1125991175703281676)) (node (lf 7674638256168252833928) (lf 7969930299079227113608) (lf 139105067032763) (lf 891797393312530452)) (node (lf 1368103) (lf 5839167571) (lf 3342661) (lf 945866977925742614)) (node (lf 11879686289) (lf 9224362949183415074970) (lf 16778534932) (lf 1126035160329797706))) (node (node (lf 1155211) (lf 1564849) (lf 140753663295664) (lf 747675606019391502)) (node (lf 2080612379) (lf 8634058123378647646346) (lf 8523800639) (lf 945863679390810132)) (node (lf 97318121824421) (lf 119311307530437) (lf 3318163) (lf 9002749782979330211866)) (node (lf 16443220149) (lf 14967070927) (lf 909801896485748744) (lf 16443220149))) (node (node (lf 112710479093893) (lf 8412634141899923931268) (lf 1135043461982748884) (lf 7453223274187839537166)) (node (lf 990895282853224602) (lf 990906280989720716) (lf 3211529) (lf 137455463219220)) (node (lf 12550791341) (lf 122609976631495) (lf 3211631) (lf 8560181047596826542106)) (node (lf 3825639449) (lf 9445732885817342951584) (lf 1125990075923202056) (lf 3825639449)))) (node (node (node (lf 106661890015364) (lf 16845856923) (lf 16577781927) (lf 137448348893196)) (node (lf 9346855575561) (lf 114912455614661) (lf 66528440393833) (lf 91262015422484)) (node (lf 160531650773029) (lf 5436448785) (lf 3227943) (lf 137450093854742)) (node (lf 97318524477583) (lf 12765570287955625000986) (lf 6862900449926877265948) (lf 1126035157913878566))) (node (node (lf 1188989886728962057) (lf 12819325103) (lf 1925323) (lf 693632409685622798)) (node (lf 221207) (lf 8560262142083443753096) (lf 1144052860663447770) (lf 1098962979258581012)) (node (lf 100617059377319) (lf 7718232147) (lf 3293511) (lf 137452510068758)) (node (lf 16174686353) (lf 14832853205) (lf 115457378631702) (lf 1126035163148370036))) (node (node (lf 13624270987) (lf 9445588753034933305504) (lf 2007157) (lf 945833992576483342)) (node (lf 6107160603) (lf 42336231399437) (lf 1056893) (lf 909835981346619412)) (node (lf 97318121824393) (lf 134704738771141) (lf 3162467) (lf 7305658335394219212826)) (node (lf 65424633159703) (lf 17114587351) (lf 137448080441352) (lf 65424633159703))) (node (node (lf 7527046286980775231620) (lf 1468220762757857351) (lf 2023543) (lf 8560172033800502018062)) (node (lf 86441664369572614550798358) (lf 5302214671) (lf 3326221) (lf 891797393312530454)) (node (lf 128655344124076) (lf 1108007568621101266) (lf 3277173) (lf 8560235090792355086362)) (node (lf 16711622839) (lf 1876163) (lf 1126015364691017736) (lf 16711622839)))) (node (node (node (lf 11074117765) (lf 12685107381) (lf 62129453998121) (lf 7305604284502109274124)) (node (lf 114908697059469) (lf 128107132035271) (lf 136905641238745) (lf 115454224023572)) (node (lf 99517145063557) (lf 14027448465) (lf 3359031) (lf 1044942872669356054)) (node (lf 855780697969049742) (lf 122610245066955) (lf 7600896313666168111132) (lf 1126015368717549636))) (node (node (lf 6198790635083801870468) (lf 12819292319) (lf 200118633070636) (lf 909805195020632078)) (node (lf 5838675991) (lf 181425459003467) (lf 1144052309766652090) (lf 945846087204503572)) (node (lf 1035923583082487942) (lf 117661972979906) (lf 3244363) (lf 137454523580438)) (node (lf 1523892) (lf 14832804045) (lf 5682227753418909384712) (lf 1523892))) (node (node (lf 1207006484530069517) (lf 1728707) (lf 13724936101522781667380) (lf 137448483110926)) (node (lf 981886983952629915) (lf 114912724082829) (lf 2105593) (lf 1044946171204288532)) (node (lf 128104447402121) (lf 1098999269854716100) (lf 3309923) (lf 1125991176642805786)) (node (lf 135802102669479) (lf 17114587295) (lf 1044909887320145928) (lf 135802102669479))) (node (node (lf 43433863553039) (lf 118211393167559) (lf 13798705064518622036022) (lf 8560181040999756775438)) (node (lf 8191210140627843104910) (lf 114912858267791) (lf 3457297) (lf 1098962979258581014)) (node (lf 1417261) (lf 5973385241) (lf 3449251) (lf 9076843004048964386842)) (node (lf 12416524441) (lf 128658297356482) (lf 76967290503180) (lf 12416524441)))) (node (node (node (lf 11208302727) (lf 12685058221) (lf 9150666052579048063176) (lf 9076491715581447454732)) (node (lf 114908697043081) (lf 128107132035269) (lf 9445854497302006923448) (lf 16777396244)) (node (lf 1026919682631073957) (lf 16174948553) (lf 3178821) (lf 909835981346619414)) (node (lf 11879702697) (lf 120410684874907) (lf 7600977379558972555294) (lf 1126015368851767366))) (node (node (lf 7379454317793767399558) (lf 17114325151) (lf 201219084238894) (lf 1107963581577723918)) (node (lf 84628054252200188107210772) (lf 129207314784459) (lf 1153060609606975676) (lf 909818389160312852)) (node (lf 22542605918217) (lf 64327135158341) (lf 3490133) (lf 7231862351899992031258)) (node (lf 11363716799950966136852) (lf 16980353181) (lf 8559928836122088685576) (lf 11363716799950966136852))) (node (node (lf 112709673787525) (lf 178126521466949) (lf 139104664461525) (lf 7748326143371455447054)) (node (lf 33537051025421) (lf 114912724033677) (lf 3482023) (lf 1108000964973576212)) (node (lf 6789194545579406164104) (lf 65426780905495) (lf 3309929) (lf 9002893898167406329882)) (node (lf 1107989974287311014) (lf 1827025) (lf 7305604282303086018568) (lf 1107989974287311014))) (node (node (lf 96217938911367) (lf 8486430125394151096454) (lf 140204310323383) (lf 1126010967047094286)) (node (lf 270361) (lf 122609439662223) (lf 3522847) (lf 891802890870751254)) (node (lf 11611185293) (lf 14564384921) (lf 3506557) (lf 7305658340891777351716)) (node (lf 16845873339) (lf 16443547845) (lf 1044912086343385100) (lf 16845873339))))) (node (node (node (node (lf 1138821) (lf 16845889723) (lf 15638257863) (lf 945832893064855564)) (node (lf 7600842271574581174410) (lf 40136939708425) (lf 1117028512710705334) (lf 1126035156303265806)) (node (lf 1319057) (lf 999913480378695822) (lf 3326245) (lf 909818389160312854)) (node (lf 3154436111) (lf 14564270233) (lf 6420178589958019465240) (lf 8560199068592405823526))) (node (node (lf 891803995215036551) (lf 16980091037) (lf 9150666052578913616040) (lf 1126015364959453196)) (node (lf 188437) (lf 8560226109437932765320) (lf 140204578791643) (lf 909811792090447892)) (node (lf 161631296618535) (lf 6107603027) (lf 3162439) (lf 1044946171204288534)) (node (lf 16174686381) (lf 6241869901) (lf 17249026068) (lf 1126027464285159506))) (node (node (lf 13624254603) (lf 1548473) (lf 7986913395) (lf 882783596853772302)) (node (lf 3959660571) (lf 8634058124478159274122) (lf 1153061709118619838) (lf 1044942872669356052)) (node (lf 101716168335525) (lf 121510330785989) (lf 3440993) (lf 9076536759274302636058)) (node (lf 16443154597) (lf 17114587355) (lf 945830694041583624) (lf 16443154597))) (node (node (lf 6346382602072256233604) (lf 8412670170696942895236) (lf 1135043461982748852) (lf 1125990076325855246)) (node (lf 8117414157133615939724) (lf 1695823) (lf 3293449) (lf 738675003700232214)) (node (lf 15772115119) (lf 135804653068499) (lf 3244399) (lf 9002902905366661087258)) (node (lf 12416639157) (lf 2900082) (lf 7453232278088559411208) (lf 12416639157)))) (node (node (node (lf 9463472261) (lf 16845856923) (lf 15503777959) (lf 6051225687487578062860)) (node (lf 82209907429036952849072140) (lf 119310502125765) (lf 136905775554793) (lf 107756703105044)) (node (lf 160532187643941) (lf 14027448525) (lf 3309863) (lf 891820483057057814)) (node (lf 12819226791) (lf 121510733439179) (lf 7600770212876601507868) (lf 7453376426261984362564))) (node (node (lf 92918464454791) (lf 12819325087) (lf 7583932461) (lf 747675606019375118)) (node (lf 679959) (lf 1663051) (lf 1144052860663447738) (lf 1107970178647539732)) (node (lf 127005875364007) (lf 7718264915) (lf 3342663) (lf 1044950569250865174)) (node (lf 12550856885) (lf 14832853197) (lf 16778534934) (lf 12550856885))) (node (node (lf 1269899) (lf 1614019) (lf 64329148440629) (lf 1044913185855029262)) (node (lf 6107389979) (lf 5167996941) (lf 1056881) (lf 945864778902454292)) (node (lf 128104984289447) (lf 134705007206597) (lf 3195235) (lf 7748380193164053757978)) (node (lf 11437512784544570728470) (lf 14967038111) (lf 882780298318888968) (lf 11437512784544570728470))) (node (node (lf 1171471) (lf 179225630408775) (lf 66528440377399) (lf 9076680867865308987406)) (node (lf 122606218076303) (lf 5302181903) (lf 3211535) (lf 909811792090447894)) (node (lf 128654538801290) (lf 1108007568621101254) (lf 3211639) (lf 9002956948562189631514)) (node (lf 12416622761) (lf 1925351) (lf 9076842994153359736840) (lf 12416622761)))) (node (node (node (lf 13221601413) (lf 12685107373) (lf 1621361844068098088) (lf 7748326142271943819276)) (node (lf 97316511015049) (lf 114912455614601) (lf 136905641238713) (lf 127550328324116)) (node (lf 99517413499013) (lf 14027432137) (lf 3522871) (lf 1098986069003108374)) (node (lf 3288719377) (lf 138003676356819) (lf 8043618171436002656284) (lf 1126034060415500356))) (node (node (lf 7379382255801213173892) (lf 17114325175) (lf 200119438377004) (lf 945833992576466958)) (node (lf 47832447000599) (lf 181425459019851) (lf 2072701) (lf 1107975676205760532)) (node (lf 1035927981128999046) (lf 119860996235458) (lf 3293515) (lf 137455328985110)) (node (lf 1523894) (lf 16980353237) (lf 639585915219591176) (lf 1523894))) (node (node (lf 1207006484530167821) (lf 1613893) (lf 136905641205973) (lf 6051225688587089690638)) (node (lf 981886983818403978) (lf 121509793849541) (lf 2105585) (lf 1098989367538040852)) (node (lf 97318121808009) (lf 1761367) (lf 3342691) (lf 7305793443383040573466)) (node (lf 12819292327) (lf 106390194915959185433296928) (lf 1098953083653898248) (lf 12819292327))) (node (node (lf 43433863667727) (lf 118211393151111) (lf 13798732086116386258998) (lf 1126008768023805966)) (node (lf 999903581619609742) (lf 122609439695047) (lf 3408153) (lf 1107970178647539734)) (node (lf 3020201997) (lf 14564384981) (lf 3187075) (lf 1126027460527063066)) (node (lf 16711622825) (lf 16443580645) (lf 747674506507747340) (lf 16711622825)))) (node (node (node (lf 13355786375) (lf 12685058205) (lf 9150666052579048063144) (lf 1125984578633416716)) (node (lf 7674566190327676371080) (lf 114912455598217) (lf 9445854496202495295672) (lf 738675003700232212)) (node (lf 1026915284316102788) (lf 14027399313) (lf 3195205) (lf 945864778902454294)) (node (lf 11879702673) (lf 138003407855771) (lf 10804707348) (lf 1126015369120202826))) (node (node (lf 7379454317793767399556) (lf 96718788214909369626001440) (lf 1974385) (lf 137448483094542)) (node (lf 101165808427144) (lf 8634058124478226456770) (lf 1153060609606779068) (lf 945847186716147732)) (node (lf 57727112241189) (lf 46734814781461) (lf 3490135) (lf 7305649328194964455450)) (node (lf 12416622757) (lf 6376087583) (lf 1125977981295116296) (lf 12416622757))) (node (node (lf 95118293082253) (lf 117111747289221) (lf 139104664461493) (lf 8559982882616152113166)) (node (lf 85837127663781805736280084) (lf 121509793800333) (lf 3514795) (lf 137453047005204)) (node (lf 8560118009301034123428) (lf 103367511432038939215151126) (lf 3195245) (lf 9076680874462378754074)) (node (lf 3825655861) (lf 1810649) (lf 7748326140072920563720) (lf 3825655861))) (node (node (lf 113810124955783) (lf 8486466154191170060422) (lf 140204310192311) (lf 8560235084195285319694)) (node (lf 270353) (lf 999913480378728646) (lf 3178789) (lf 909817289648668694)) (node (lf 97318390243469) (lf 14564368585) (lf 3383707) (lf 1126007669988556836)) (node (lf 12685107355) (lf 16443547813) (lf 1098955282677137420) (lf 12685107355))))) (node (node (node (node (lf 1138823) (lf 1532059) (lf 15638257831) (lf 1044912086343401484)) (node (lf 7600842271574581174406) (lf 57729259986953) (lf 1144050110474928310) (lf 84664140349460)) (node (lf 1351717) (lf 999912930287337614) (lf 3162407) (lf 945847186716147734)) (node (lf 11879702695) (lf 1794139) (lf 7600770210677578252312) (lf 1126027461332369446))) (node (node (lf 1122313) (lf 4228309039) (lf 16846250187) (lf 1126035156169048076)) (node (lf 221205) (lf 8560262138234951729288) (lf 140204578660539) (lf 945840589646282772)) (node (lf 161631833489447) (lf 7718215763) (lf 3211591) (lf 1098989367538040854)) (node (lf 11879653521) (lf 6241820749) (lf 88521021014038) (lf 1126034061355024466))) (node (node (lf 10403045515) (lf 1548465) (lf 7852679251) (lf 891790796242731022)) (node (lf 6107144219) (lf 1679437) (lf 1153061709118423230) (lf 1098986069003108372)) (node (lf 92919941079177) (lf 134705007206611) (lf 3473761) (lf 1125990077131161626)) (node (lf 1098981675520925860) (lf 14967070879) (lf 1044909887320129544) (lf 1098981675520925860))) (node (node (lf 7526974222789667537028) (lf 8412670172895966150788) (lf 1117027413064843444) (lf 7305793436785970806798)) (node (lf 990895282853224588) (lf 5302214727) (lf 3326217) (lf 747682203089190934)) (node (lf 15772115083) (lf 135804116164807) (lf 3285391) (lf 9076689881661633511450)) (node (lf 12416639145) (lf 1892581) (lf 1126008767621152776) (lf 12416639145)))) (node (node (node (lf 11074084997) (lf 4094074925) (lf 1108013067185733798) (lf 6125012663782550487052)) (node (lf 79724190736521) (lf 128106595147973) (lf 136905775456473) (lf 108856348950548)) (node (lf 160532187676709) (lf 14027448521) (lf 3326247) (lf 909834881834975254)) (node (lf 11745419407) (lf 138003542139091) (lf 8043492070646436053020) (lf 9076689904751377694788))) (node (node (lf 92918464454789) (lf 17114325179) (lf 8389238829) (lf 882783596853755918)) (node (lf 679963) (lf 1486237360290627659) (lf 1144052860663316666) (lf 137449288450068)) (node (lf 819750800968704134) (lf 120410953392339) (lf 3162443) (lf 1108000964973576214)) (node (lf 12483739828) (lf 16980353243) (lf 17249026070) (lf 12483739828))) (node (node (lf 13624369291) (lf 1630403) (lf 13724936103172250681396) (lf 1098956382188781582)) (node (lf 837756402579759242) (lf 5167947789) (lf 2105599) (lf 137452241600532)) (node (lf 101716168335497) (lf 990910679573217476) (lf 3228003) (lf 9002758790178584969242)) (node (lf 12416639143) (lf 17114587343) (lf 909801896485765128) (lf 12416639143))) (node (node (lf 25840603766799) (lf 179226167279687) (lf 65428660084791) (lf 1126007668512161806)) (node (lf 855771900802187406) (lf 114912858300615) (lf 3244303) (lf 945840589646282774)) (node (lf 128655344107658) (lf 5973401685) (lf 3252619) (lf 9076743924857162055706)) (node (lf 12416622745) (lf 1892547) (lf 1126027459319103496) (lf 12416622745)))) (node (node (node (lf 13221798021) (lf 12685107357) (lf 1621357445551554600) (lf 8559982881516640485388)) (node (lf 114908697059465) (lf 128107668906183) (lf 9445854497302812360920) (lf 134148203397140)) (node (lf 125906229502117) (lf 16174948557) (lf 3350935) (lf 1107993268392067094)) (node (lf 7583703087) (lf 122610245066907) (lf 7600896314765679738910) (lf 8560199086184591867974))) (node (node (lf 7379454313395251101828) (lf 12819226783) (lf 8523472943) (lf 1044913185855012878)) (node (lf 5838921751) (lf 120410416455883) (lf 14020102025498824769596) (lf 137449959620628)) (node (lf 1035927981531652230) (lf 119861130453186) (lf 3342667) (lf 137455463219222)) (node (lf 1482805) (lf 14832803997) (lf 7305550239107557474312) (lf 1482805))) (node (node (lf 112709673787531) (lf 178125984563269) (lf 136905641205941) (lf 7231817309306648477710)) (node (lf 981886983952621706) (lf 112713566560397) (lf 3318163) (lf 1107996566926999572)) (node (lf 128104984289445) (lf 65426781003847) (lf 3178857) (lf 7748515301152875118618)) (node (lf 16577454263) (lf 1827037) (lf 137448080457736) (lf 16577454263))) (node (node (lf 1216014783430770703) (lf 8486466157489772093634) (lf 136905775440055) (lf 8560199055398266290190)) (node (lf 270367) (lf 113813078204559) (lf 3424537) (lf 137449288450070)) (node (lf 11879686309) (lf 14564384969) (lf 3219847) (lf 1126034057596928026)) (node (lf 1548475) (lf 15638241477) (lf 882782497342128140) (lf 1548475)))) (node (node (node (lf 11208351879) (lf 16980091061) (lf 8855486620552901755048) (lf 7305658327697637818380)) (node (lf 7674638256168252850316) (lf 128107668906181) (lf 139105067163867) (lf 747682203089190932)) (node (lf 1026919682362613892) (lf 16174948497) (lf 3227973) (lf 1107994367903711254)) (node (lf 16174686383) (lf 138003407790235) (lf 88521021014036) (lf 1126027463748288586))) (node (node (lf 9597722763) (lf 1564861) (lf 925801) (lf 693632409685639182)) (node (lf 118759605141657) (lf 8043708269824413548682) (lf 1153060609204125884) (lf 137450093854740)) (node (lf 57727112241161) (lf 64327135043605) (lf 3539287) (lf 7748371185964799000602)) (node (lf 16443187381) (lf 6376054863) (lf 74768267247624) (lf 16443187381))) (node (node (lf 112711552868493) (lf 8412670172896167502018) (lf 139104664330421) (lf 9076491716680959082510)) (node (lf 121508719730843) (lf 990906280989769924) (lf 3547567) (lf 137454523580436)) (node (lf 8560118009301034123400) (lf 119311441748167) (lf 3244397) (lf 1126007669317468186)) (node (lf 3825655833) (lf 1810641) (lf 8559982879317617229832) (lf 3825655833))) (node (node (lf 6420178585566483398790) (lf 8486466157489704943750) (lf 1144050661371723990) (lf 1126015365093670926)) (node (lf 1319071) (lf 8191291231262545068174) (lf 3195173) (lf 945846087204503574)) (node (lf 103915460010125) (lf 16711885013) (lf 5829855753602429288464) (lf 1126008769500200996)) (node (lf 1564859) (lf 15369543845) (lf 137448348876812) (lf 1564859))))) (node (node (node (node (lf 1597579) (lf 2056379) (lf 16577781959) (lf 1098955282677153804)) (node (lf 7600842271574514024582) (lf 57729259970569) (lf 2039929) (lf 90162369576980)) (node (lf 1315079681447624741) (lf 5436465229) (lf 3211559) (lf 1107976775717404694)) (node (lf 11879702671) (lf 50033349713947) (lf 7600842268271616311320) (lf 1126034058402234406))) (node (node (lf 1188989886728896521) (lf 12819325111) (lf 2056427) (lf 78066802130958)) (node (lf 679957) (lf 8560262142083443769480) (lf 138004481663163) (lf 1044919782924828692)) (node (lf 161631833538599) (lf 6107619411) (lf 3227975) (lf 1107996566926999574)) (node (lf 16174686377) (lf 8389369885) (lf 115459526115350) (lf 1126035160866668626))) (node (node (lf 1171595) (lf 1515697) (lf 7986896979) (lf 909805195020648462)) (node (lf 3959676955) (lf 5167996997) (lf 1153061708849987774) (lf 137452107366420)) (node (lf 128104447402149) (lf 134704470319301) (lf 3514795) (lf 7231871359099246788634)) (node (lf 1499191) (lf 14967038159) (lf 1098953083653881864) (lf 1499191))) (node (node (lf 7527046280383705464964) (lf 1630279) (lf 1135041811574325428) (lf 7748515294555805351950)) (node (lf 17044242358287) (lf 43435743043599) (lf 3293453) (lf 882790193923571734)) (node (lf 102266259734666) (lf 999917878962176198) (lf 3178869) (lf 1126008768829112346)) (node (lf 12416639129) (lf 1925349) (lf 1126010966644441096) (lf 12416639129)))) (node (node (node (lf 13221568645) (lf 8389107741) (lf 1908841) (lf 7231817308207136849932)) (node (lf 97316511015053) (lf 110514274869385) (lf 136905775456441) (lf 111055640641556)) (node (lf 99517413531813) (lf 16174948559) (lf 3506485) (lf 945863679390810134)) (node (lf 12819226767) (lf 121510733439131) (lf 7379454319987958022172) (lf 1126008771647684676))) (node (node (lf 110510650499205) (lf 12819292335) (lf 200119438671948) (lf 891790796242714638)) (node (lf 46732801155093) (lf 181424653697099) (lf 1135045110511911098) (lf 891802890870751252)) (node (lf 1035927981531660455) (lf 981902380739748034) (lf 3195211) (lf 137453047005206)) (node (lf 1491124) (lf 14832853149) (lf 630578715964833800) (lf 1491124))) (node (node (lf 1663115) (lf 1663171) (lf 13724918087124272185396) (lf 1107963581577740302)) (node (lf 981871590655615114) (lf 114912724082885) (lf 2105597) (lf 945866977925742612)) (node (lf 128105521160359) (lf 1098999269854716114) (lf 3260771) (lf 9076545766473557393434)) (node (lf 16577405111) (lf 14966972575) (lf 945830694041600008) (lf 16577405111))) (node (node (lf 43432789811215) (lf 179226167328839) (lf 13798732086666477846582) (lf 7748524301755060109326)) (node (lf 999903581619609754) (lf 114912858300559) (lf 3326223) (lf 1044919782924828694)) (node (lf 128655344124042) (lf 5973401625) (lf 3277175) (lf 1126015365898977306)) (node (lf 16711622837) (lf 1925315) (lf 1125977981563551756) (lf 16711622837)))) (node (node (node (lf 9597689991) (lf 16980091067) (lf 1621361843598065704) (lf 9002704739286475030540)) (node (lf 97316510998665) (lf 128106595147913) (lf 9445854497302812229816) (lf 135247849242644)) (node (lf 810742502202318980) (lf 14027432081) (lf 3375425) (lf 137452107366422)) (node (lf 11879702701) (lf 138003407855819) (lf 8043618172535514284062) (lf 9076707920249398837318))) (node (node (lf 7379454317793297612932) (lf 17114325167) (lf 201218144714798) (lf 1098956382188765198)) (node (lf 13745439023113) (lf 129206509478091) (lf 139105067245757) (lf 891803990382395412)) (node (lf 1384489) (lf 1744981) (lf 3391829) (lf 6125057707475405668378)) (node (lf 64324987297813) (lf 14832738461) (lf 7453124191697502322696) (lf 64324987297813))) (node (node (lf 95117487743109) (lf 178126521434181) (lf 136905641074869) (lf 7305604285601620901902)) (node (lf 15944730714125) (lf 121509793849485) (lf 3350935) (lf 137452510068756)) (node (lf 128104447385737) (lf 47834326425623) (lf 3211625) (lf 8560172040397571784730)) (node (lf 16577388711) (lf 1827033) (lf 7231817306008113594376) (lf 16577388711))) (node (node (lf 96216999387275) (lf 7896134315035445444742) (lf 136905775308983) (lf 9076707889463073259534)) (node (lf 270365) (lf 122609439694991) (lf 3490077) (lf 747687700647411734)) (node (lf 11879686285) (lf 16711885015) (lf 3416479) (lf 1126035157108572186)) (node (lf 12685107355) (lf 15638241445) (lf 909804095509004300) (lf 12685107355)))) (node (node (node (lf 13355835527) (lf 12684992669) (lf 9150634525732254580904) (lf 7453232280287582666764)) (node (lf 7674638256168252850312) (lf 128106595131529) (lf 139105067163835) (lf 882790193923571732)) (node (lf 1026919682631049348) (lf 1728595) (lf 3293509) (lf 137452241600534)) (node (lf 11879686313) (lf 9224371956933029609626) (lf 115459526115348) (lf 1126034060818153546))) (node (node (lf 10403029131) (lf 1564857) (lf 132506789224625) (lf 738668406630432782)) (node (lf 1269787) (lf 8634004080183119200394) (lf 2089087) (lf 909834881834975252)) (node (lf 57727112224777) (lf 102762974726248130400632852) (lf 3539291) (lf 8560027925209495666714)) (node (lf 12685058213) (lf 14967070935) (lf 882780298318872584) (lf 12685058213))) (node (node (lf 95118293049477) (lf 7822338331541218279556) (lf 134705544077493) (lf 1125984578767634446)) (node (lf 846764701413228684) (lf 990906280989769868) (lf 3178761) (lf 137455328985108)) (node (lf 8560118009301034107016) (lf 135804250415315) (lf 3309933) (lf 7748524308352129875994)) (node (lf 8120639543) (lf 1777873) (lf 1125984578364981256) (lf 8120639543))) (node (node (lf 7600770206283894702214) (lf 1646665) (lf 1144050661371723958) (lf 1126027459721756686)) (node (lf 1319069) (lf 936862535504150670) (lf 3227941) (lf 1107975676205760534)) (node (lf 846773498580074636) (lf 14564368537) (lf 6420151563962208682000) (lf 1126027461198151716)) (node (lf 12819325083) (lf 1099005867796758692) (lf 747674506507763724) (lf 12819325083))))))
set_option maxRecDepth 524288 in
private def p16823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x226621e8414912f0fcc1f848958042220a449c00f051e15da448c28904f1223e201828d04f1223609c810891171ecc4424889801e1342443c30b04c1220e2018882910b0b941374883851a09ea440c7b304d921fe163842290fb0fd400984d104c20dcc1d883e090f7107420c81f310f30ddc24b487784960fd41f848758f8a0aba191c25906460ac2439c28504d921c615782e304f209fc43545d9850e1762227c489089d1f3617387cd055d21be13f826c83f307e40d8409f862e027a436c0ab0ddd21660a08130907f0b6c132483d846203ca028c2cb0112014241dc28304d920de163833b04b120ce09f8108904b0e14257480384f209fc12a47d38fa60aba28ec51d0aae10ca2bac24b001114e6125853888e312242a5856b08e115ce05586e4885f12cc21d842e8adb070c2b3456987fa00541324567841206c22b2c2af04fe0b14130454785960aba2a2c1e303b115060da810c81eb0b9c13740e981ea03a2037c24b106501b6037806c8a77013442c44c9801e151207cc1eb1005036e07b80da817303e405c44b5899212d228ac5470a7513a628a84e889cb145427244e78a82139a271c54109c515762b285688aaf15b42ae45558aea155a270c57509c115462b985668a8715cc2aa43e38aa20f8a1e9c54307a51f7612587dc8b0b017c41f44cd87821612152c4cd0549133e267883a900f040c41e47ff82062092131c01504c51fe6127883689a700443fc44d18496201a050c1030141026e081809a813f040c04f40e181fe0382130c24b04c10276081809c81bf03fc06f40e381fe038a15fc24f057d03ce07e80f281df03f4077444189a6110212fc24b04bd0996125826486630944198432f84a20cba12ec24b04b909ee126827a84ef093413b4279849a09e2199c25106650aee12782ba8587093c16140bd820202f215ec24f05790b0612782c0897b133c25e449b89a2126a263c4cd098d12662688498892f134424b449589a21252078c0fd01e1131626684c48987133426144bb899e12ea25cc4cf097114fe125853e8a2f013c3ff423b8a2e08ea3d7c01f04f9158e09d8124860b0f8c3d7856285ff0c141ec82fe90d70b1c12a48698a4a13f22a4c54907c520c602388308f6b012c102816e89ab135415983850f6a0cd612883348f6b0d4c3da4867903a09b23e5c7cb056521960c6801d0269207e40f826a90c7207412a4861838e06ba42fc047010d13be28a84ee90bb0d64137485b827a049242cc399058515be2b2856e90af006c00448118032002202bc05702fd13ee08683e3102213ea42ac0150235214e2b6856290a31eb428d484f8a320962426c52904dd153e2a783e29097141c09248498a5e10e42b0c5750ac1211e3f88126908b141c09345538aa60f8a2a5c54b07c5210e008811a90830a0412a403b828a046a01cc03b000200e222cc45907e120fe10f80e4907b068404e42a58786131a151c2a307be0a9241dc22309751616185858490730c4c1d583e0904b0c6c04e40e581fe039229fc00f07ea209227cc3d507b20b7a1c4c375078e0c341f040e981d20e2429f84f8906f010c15e483582fe059a286c50d024920ce16f825e906306340b744f1851a13c22bdc40107e115e6126800f051e098227bc5790a8e13da2b8c4030551151614780368a730fe41f8426387fa098a289c049001113d62b884f48a23010400444f187ea106226dc4db0a71137626e851289b315ec288408b87a6022c2a284d909e114fe26e853e905f013c004456b8aea15aa416c3fb08c520ae021800890530fec08e482783b206ba412c29f04c1205640a810a8f7b011c3de482380321f5e00580088f671ecc1f1442387c61f5c157442188460f94210482184da207e12b881d8f86148a40dc25910331484281810c902f1fd409248158a02147e2a0851e9027102c1f8451987c61464408c5730a91203e10281ac901b012c004480b841206ca3f7c04501a9161e01f800889bf15cc26f450d8a1a1fbc1364583808a002213ec24d04f901be038806f0b050a2e125830d0782161c14583e1056a0dec132458787520eac1324585856a0bf2036c58500da161a145c30d05160f82404c2b505bd15de1258262821f043c0af428b85160bf229bc5770a6d201e1fa8262900b08040e981b2900708640cf82488177040405d40ed81fa08ac07648018f5a14ba276c56d09d91ffe127842905851ff6213820702dd09d612682748ff7092c14682748ff301040bc80628fef0fec1f845298a8214a23fac7db0a091f7601e87dc8fe71f2c13544d789ae14323f8c50d04de1fbe26b852a89d715d427547ed801e1ef23dbc7b707c514c62b685308a07135c28147eb884e0fc23f4c24f00260b5413247e7851a1062283c3e30a0e15d42a547e58276042a3f1c183024d1f8621384cf099a1f7e10384aa8fbb004c00447db8ae613ea3ecc4d505611f5e3d785308f6f154429982b28a9b15343db47d5858e0ac43e9c7c504a914ce2a0853289ab14cc1f184d50aa11f4601e801f00111f3e17282b30f9b09bc3e5c5250a5d1f2616387c7856209643e2c52d0f8715cc28c47c18392049206bc1730596035c02947bf807a1ef600b80088f7700f400447b9858e09623dbc44307c51ed61f1826f0f67152c292c5750a491ec62a683e28f5f15b42a647ad8aea141a3d5c40908fd) (ReplayFast.packedGroup 6 0xebc4a949fd83ee06c24fdc1f503610f464f983d093f3063409849f7879603ba4c7c429131d27d60f7845709350d2e1a4834b07c127ce13d830d04f927c6160830b058527be0df81b093db003c12f4921851e24824f5c205126d27a60e1846693cf00343de49e587320cd20c3c18f030e092241fc013107d278e1f3846103de119a4f0c1b113bf078c0d9497385aa0af22b8c3d707b209f42b882769053089c08f89731051256618588f3066a256419949dd86821342131c24b04c5276e10081d503651efe00587be93b3100443b49d788060a341fa841c93ab05cc08447f58fea04224e9c48b08c50ab629882ac896b083c25a49d187e6122c20f49cf8f861f6c12b80af021526fe0f581e30265021619e82870912095c4df84168107020c0028084939b07dc12449cb819a27261d780e4938f0a5c00d8278900f00c401b831b100d27160d783e9842206ca1e9c03700620dd418d83e0861306640ce83e882bb0c241d283d281e307940cc812902b903b607880ed036503c6118896f01e20f1419a49c386f60dcc13d43a1881600841d0839f07820d8413e417d87aa0f74180417b82f605f412449c184660f2423d84c6937f147c2ac49bd80920bd415f49bb880a10724dcc40907e126de26f802680770514006801907ee1014470811d007626d6099822f03c6168a4d9c4b9097a0f541d684c709610f46154827a847308e41e880f093630eb425d41118002044409849af82d6000c002813107ca046a4d6c4bb08cd26960bc89a493570fdc20087ea934b05ac0b68949134926a6214822f044e24d24bcc3bf12f1269600881791086267408f8211134921d61648874934f10a449b816b045226960cc824893470edc07249a1876a03924cfc28704a926760bc8011108607ac08f499b866a0ccc1b9836a92b700844ad49998112009a4cbc3b107c1265608d82190239264e0a38405023600040994991804209f24c7c04f057d263601d814507ca04ca4c5c30b060126261bb849a930f0f3426244e589ca14824c2c28304a9260e00c814d02592436205890c930302dc014495d92ba105a4bfc3c1078e0cd24bec3970669084e0b7821302d525ee0a8891692f30dd441c497785d20aca4bac04f0852102c0108935026205ac113897383ca25a24b8c16f12d205aa4b7c23112db0f2c079496b845603ca49bc429126d25a60cf82130491259e19e825692c7051c202841e820700744b141018206040400c800d028a00c24b2c10301fa258e0c6807c92c309fc01c495f84d62576294855892b7102c13c495986e6255e1e383e092ab0e5c16040578342015a4a9c21f01c1254623b88c8929f0ddc24c494d838206b21f4c3ed07d2106a4a5c39706652526020816b045205b24a3c3b5066523ce1d583b10665168e2d188f28777168c1dd487d8b4621f2469c5a311a522d62d188b49073168c41c43898b460e22145c5a3051503e62d180f887c3168c1f042498b4609224a2c2c505c60afa4a1c42907e10c161828438902b205412b47e185aa14fa2d6c2f50585168e2d187e10b59168e3f085a29283109c105816c927f04f4091491d884e247249ec04b01a921d643a87b888470b24211493b804204ca208c411021115060b885408a0f141c3f1450d8272143249cc04d07320b0249bc04f02d924d6027816e9267010c16a82be92630ba421147f385ce1fca497c02104f5210e0bc884288e3110c238403b801a00ea496c5510a9124ae09d81229253110c1f145a38146168a493c1c7124b06d40d747d780361f5a073c0e700e900be017807e9033206412a49238306048a490c01b04f5044e08981b0923f146412b456f8ade11ca237c46f0adf15bc2a7491d8096082c0b7491b902e042248cc2e50fe71fcc1574917803204c2431c28110c5245640e826a90c7218c135491383d21262488c3a9073d243e0ce8440921b008409a490b86f60dcc13a490984fe1072483c19b014124161aa826e92070d54442490185ca0aba47fc4e90a6923f619b8330919706c440288d111e2232c1ea84c691f70cdc19748f987360cd247bc1c3036122fe16388be8b0f09442c348f581de021a479c219032e0922478c4b109560eb446548ef8912105a226c489089923b60df81f88347068c22048eb8f620f8c29885290ac9238620288e091d30b9c15748e785061772472c35504d9238e187827891c3051c098486b850e21aa46fc1c3035d1eee00887ba91bb0cf43dc48db855e10ac21b48d987ca09e246bc2b3070a0cd41a9888491ab0cdc3dc4889853e2222401c2c71005234e199833106ba22d2468c4af095608cc15248cf81521d4a466c4b10952085c25e48cb843a12f2464c1e9092d231e1598385066523161a283328acb0b9c2b2826a91870b1c460c7b107c614c428f88bf85620e14199833704b10eee1488295116a0cd41998361068a0f82074c3bb01d122f61fa828d04c1200e43f83e305c6147c40148bb87360cca325c3f9068e0992320c64b014618d2315c641014618aa453c353114d22e60f98496916f0f2419a445f88be0ffa45ac38d07260f82459c375066122c625784bd047a131a457c1c90ac522b61d9833291570d0c19948a9868e0cc2453c38506690c8e3d883e30a62147c19148a5811e018a451c0ab0dc522862948884913f0b94211489d861e110244dc0ab0c89)) (q (ReplayFast.packedGroup 6 0x75c20484848a8b06cc2a281b0879f012c53880cc80b7068402d817e87730334118c231036504460a0811080fb01f41e7808081c70ee407140e1876a0382088c175135e0fac1f38110957b08140258166835306a404e49af82ea06144d74abb8002070c0d78829905206c24e7c4df0272273c0144ab9866200041fc8978833b08bc0ce824893ef051c1fb811d023200044fb88e092b30fac4ac4ab786e6255a55ac3a906e60efc1f0497992f215da559c1e303d2118a4bcc26512f20cca4cbc57704c20dcc4cb48e38522238c20c4ab1878a034a557c2d504c12ab60b9810c94cf04e4533407b80f60352030c06113451436141850c946b102451a4203808e080a248c40309212556212895493a70fcc4e94aa187e62a82555c2510fd5292e2138a4a858301341604a6f809a29ba2aec4030ab9144e127801f0a2520be127882e8fa309343e8402d805a155a428c85114252aa617082bc936b04ec48d49a58632068a088c1190222046a4b2c3f71369108620284208407109c2028202921301044d2415782ae003408e47af85ea1eba21dc43b0a4a1eb413589090245080e4b2818d106227e40b58203029e25a2160c425058129be2128a6e954f0c545514aa5883e2a8e0d38440936b10144da4aa18916118254fc40112852a7618d82a8921304dc484415b834a056a21dc43b086d2a6e26b87e295331ddc223876e952f1cbc2238734886310c40844a9587921312248c2950922106253cca7908f92a4e0da8a6c85871094161498189161192272c287027a284c2728980952305e408f45158a2a143a547c48b08f92a36213816e94231194508846295170a4422049b591c2051c08e89b502352a2611684c6950f119c23081ef129d0cbe515832e950b09fc13b4411859a05cc2084a83850e2602540c2c710e10be617c82f107c121c628f853310e129fe17487b685830e741604a35830a062c51a4a7d88b612aa53dc18312551086210855c94f3120c119898685630b2c06b88ff056129de0f4849a94eb08ac0774a7385ce1f2c07a4a07887a281a1e7c3cf01dd1fd609d87f512550e0e19d838281bf037c10a8a71843e05b2216c2cd1081041e3ed8106836f0cf40db842c94df0e741614833850620ca536c4b3148d29ae243841694d304d40f2813094cf06d4085491582762262419c9151309155e098813503ca057a27fc28304d510461f187b10a92147c2ab87db08220952218c4ff086110ae419842b04a907c60f88034817702ec0184a07886e281c4954a6583360922208c4110861298e0eb848294c30d5c137481d846a03ba1c1c257103a0e0a52fc2810fb61f0c2a18109108210ae215841487070d5c13640bb817602f41c18034869b0dcc1a6406380c6019c1db80e092a30f044884421804224bc0a88917026625442104a5d87ce07f40d9822f02dd296e0fa821902d9027e031809f00d129660f7849a94af18bc05186448b730a042dc4a55814618ea529c333066a0dcc1a84a5189c61402527c1d7025d293610c8211126d292e103816c9493091c0c84a47821a10cc27fc55709fd2916054865093bf071410389de8c9b08bc2d146338c66028c324444d8966113231bc6370146193216bc4c709510b4616882d6921b089c4864a4187ca2902486c2291219290e10a80e094830d744e18330947f0b1c44f4957858627c44ab4a358492074451a4a3d87aa0f5c1a84a3b87ba0f7c1a84a35829a04ca210c271146a09c444e842094730cc419a83a906a104061ae8295020128de11b84c4946b067421045b9850616e2519c0a70156189a518c519106d28be0f9849a945b075c0d7489b8506095a337c89b0cdd28ae1d483b1058125664ac82c094530a041364a2785062082512c2070361193e055864e92ab0e5c4aa895992b20b0a511c37d066128861d483e0909f154c0e384d70249157600d829704f5153e10281b088a3214412b442d8a9e154c427855d0a061144216810c943f147c3dc4a1d858e213a40ac13b0502205216bc2d707c1286e32c8a198152192250bc1cf035d28560558650939b089c4e6415d81f60572414c3fb1051269e02789a6889b110c226444f8886113a505c30b141525d64ba890c8b2710042c9458d8802163225ac3a7096927e600e89f893d30fec4f449dd853a27724b9c04312e5079e0f380bc93ef065c2204955884a25524c6c0191319264e1fb899292cb011c4b24103808e040a4b1c3f712c524f6102893c8a77094429d44c9803613222cbc22d0b2d27d611889f6938f0df44fa499188162642497c403138d0406205892e8077040401d495186ee25424a0c04b128124d621489348b0b0ed42c244cf8772133a4a1c24f1285284e143825683e307c405e4a118442283e1d984ba902709344094a0d937e06ba505c3dd07be0c34130825f07f20d3a423c2eb0306211a504c35904d910e60c187e30872281e4298508940b19c4172867494070fac1f282cf04c20c3415f4597894a14de1e184c489e714dc27944d980860b0207fc365066903f61a3833281a303f407f80d109b21694051859c8b270fcc24584188b1b0fcc245841a89b3163406584d88b1b136407e80ff0b1a03142c4458d819213662c980c301fa03fc063858c847708ec26c81ca8b2703f42cb80ff0182164a500c0a5015a1ac24ffc19702fd0ebe1d780e092a7) (ReplayFast.packedGroup 6 0xbac4264a2985022b74514436984f60da413c4ad5862a265a12dc3f9068e097412d857691f70a0c13482b306a60e1447d825694c71fa416a8043114b0f9c15f47a9872a2bba3d2c3bf073d130e01e88a482ab09240bd8155023508de3d284470f51044e56a82370226102410384c28227044c11b8a8b161e131454a84c307ae075c531899311be126a587c20715a92bd636480a30e312b5611b8a8b036206fc08882488d0b02ac0538684951f27bc1244995815a0a9605280a90d210886374812981461a82089c2371516065c124822102c2168c08981ad03ae04a415284c3132a0f9c2574a8b839a2b52424c84912ed00d60a880348b5b01242d649a98002268e2038365122f0cd4198827d84fa27cc1e083a913860f82408c365147116760ee80b3017115e61c084968abb100c20f8a8b08350dfe1e3899685170fd4007855d111215e4497837307620f1c57183e083db0a3420183f506ca09ec13a80010b3a0a2c19a411f8086255208ec227023e04740f2896880ab10045474035880a245c00c824b053e003c29f8035062e204403b805515e9079e05e837f03ce07b24c2c207126b06c449a81b287970ccc198838b06be0f8210ac39905aa0b3c169804d06820f8406783cb13c9033e06a80cf042a268a166c2cd130924de17482c9055d24d60f18935126e26a42d14b0d83562342038c0710245239e205893a8fa70b243e945d98bb20a0447345d98bb21d82585c137102d2c260278954960f1d541fe873c902f205c0854a47859a05cc52348c185922302582c33506620e1419b87c892d7033c4b580d296070f8c580c5290a3e09b456ec35311fa095a4a0c331070a2b72431c2e710c5161602588bb07362504105858501a51fce16387f2928b14a428f826b128a095255bc399156e0cd2510c5251109219e510833489f705cc27d48418502219c4204ab787ce0e640268ab6885b0a04433842c94fb0a1c09f8a5f0a4609b2038c071004d13361f381ab14f90bf61e08001099a097c18682fd15ff0cc41c5838895fb0cd455bcab706652bee0d889e10b452be6025880b0c9a153a51ac01914692bde10084b1046606ca57ac19b01391f9e1e0830089a30aec15e83e7000609920f9c3f50b3a1f9c4eb800103e621e444140d181a2237a14ec29d09a12bce1f3846095e30ec418983e090130c2c4044aef86c60cd2108c21104520922576c2c910c510c60b982cb087a10c2575c34107c121ee1f383eb10f51f5e1f787d691cb111c3d988e495730d1c55c4ae9848a08f40c8816695cf0cb423348b386f622ca27bc68701561ac206dc4f701b515c61e08570910f102c4c889f307820f82145c3c107520d0417c83e10516221a1e2c3c507960cd2572c42709890f3e10281b283f707ec1e7414d82ee06140b34149829205341244ae386162b8614c826095bf0f1c130830b132d25461988951066925e61a3890c90fb0fd413082d910f924364bc83308fe31fc40914829836606bc48682110491034606888289577034455d497981a225e2532c0d114c9265e0688996833b03440ce4ab781a22ada4abc0d112ad2ae60688ab892b303444ac464d81a21932562c0d115892ad60688ab492cb03444b2490981a2242251ac0d114690be606882f892ab03444aa42d181a20b421a5c0d1069505ee068817a939b03444e643d381a20f4a0c3c0d1030d25c60688970934f03444d3496981a225a24bac0d112e9168e06885a2877703441dd487d81a221f2469c0d111a522d606888b49073034441c438981a20e22145c0d1051503e606880f887c303441f0424981a20922520c8f10361288606883e504fa0f044f983311482288242ac2cf10aa236600182be90ab0a2416782bf04c2001446c47fb84960fe44dc45a188061fea2cdc40708f912761fe885481a3034424e44a786ca23e224ec59b0b4111de1f388a9068e0ccc253849d08ee06ca530c7b314c111de23b84608b37028c2cd4add866e1f1a525c04114952b6e10381b2905f04e408545ab801e20ba12dc25b0665169620288768b3f04e4091459d851a1342068c59f01a216722cdc59b0b3e169406885aa825f051c202812e81a308241cd80d095b30b9c135459d8b4a166c054859c95af0bac13745a78242008a2d2c0a3014a16922cfc5a70b3e166a2d3c59f014e169a2cfc0ab0146167a0abc3f702ad0d3e1d8834e95ab06ec0d74ad387ea107a1b4c3c706d1290e1da8a4294b3070c1fd846484630b243e3422b845608c205eca5901790fa60eb83e91459293e2048a4e915b0cd41998373078e0daa25cc4b9097a0e3445640878092021a4c4c94f145a271c0e189890661253e24c894f14452b460998199026926c625c89b1118a12ea45bc4c7054a22da0f6c1ed035d29661bc837f06611eae3d589af06ee2962567c1a501412b36117822903652b2e10c81b094cb08bc532431d844e07620d4c31d03512b26020817902cd296e0ba8153023520a60e1882881cb086c0724859843626820c4c18910b119360f18a4b0c9a1ff24fdc3e70082296c4fd4ac781461b5a042c13d01092b161d483c307c12b0e21384b08f03074c077416f8852013c0fe818b02dd187e3c082cd0c3d2ade5158ab6921f0c3c48742b587560ad41cf4ac1809e10a40b54abf8376285a538c3ab073d04660e183fb023104460c28110935f))) (q (q (ReplayFast.packedGroup 6 0x2242268c36106ba0b4c496853709a10aee42a853705752abe1c48aae9057004c41549a7809214dc1f088f3057925a64b48934876b0bd41da496983d607d40fe8969134d0a6e00780170536025401949ed80020982466c3f9150e0eb407e406f801e0a3c466825f11e601ba16dc3e1107e0b6c1fa82a685b7004c1a182da907f0d0c41f430b851215dc12e800106152336144801b112627b41f2830b86162242458c8cd0afe22c258cc403051a0fd41e94a8d851a096a47ac9ff1519028603f80a1120e090447a42d385a62c625adc3650afd236612e8265061a23621d5c9bd075616b2237c207036606c447881c708dd2d660e38ada96af277c56d821d16192c6e58d890095a314d4568494186ca250407f488788160cc44438334852b100c4f9829504f52d5620480ff06ca221c1984959809a0e644ac4b53814e1a5a5a8c0ab0e2d2d3e0548716969b02ac37a4b4b814a1b6a5a4c3330a6f0e4429b4b47932a1a92595c0a316552d161f082e1077e0aea5a1c0a70d552bfe05386a88dcf02ac05686e6906b1c3c0548754882b04f420a4295852a0f820a1c22f044e090411e8834828305040a1824895431b6c051872e9527028c36d498193022a4c5504433858e10ca18ec1c314b2237c0d8898109260c72108c00504210d3e2bb834f04c128ae1f38a2b036508061f38201036606c41198a2b899a23c21bdc35501e908de221823685f70f9c4bf82fb06f62bfc199437b94560dec1f04a75878a29d25a0c0ad0d092cfe0fa8b3e82ff05fc0b44b3f843205a2049c249030e005c023809300f9297e52f8504967b04ec4254b3b830a07d412448878042221a248c5490aa61f6c26b8490967315140f18b2f847a0712575c39107162bac1984869909221a4439495d827e0a144ae8872935f006459240b1816200a22ffc32d0b2e26ba2f9c5f3014617fa571c04f15f911be25f846e9453001443344f382762b8c27987ff8a5628a22b3c13b0392205a03bc979165d00de0028003006e00c403b819b0ffd14763dc82c70a3912b619a805588020152160c1b3138212b20fcc4b9043a07e2030c0030412159c160839d00c2034a59bc333036221640694b3586a621ba433c36510cd2cce005882a95c7135c281849094bb0f9c0258a5d142d2b4629088be889b06d42268b0c94ff0f9458a41eb83ca07ac0d7437587ce0fac0a7848f09060f2420f836786ea0d9a506c24114fd20ae127882a93330a1c4cc407380e606ba244c3e515c511be244844308dd20a60108ad1141a20a2598c2eb10b92cbe0fc81af039a0922553c2e510b90bde17b83e094ff069403e42db85b6097a1c3c38714fd106620f8aa7083114de1c583e0885f0b1c3dc8255066e09fc21740558916015424182330a6d118e231846706fa244a578c40715c70084569ca2d0423075c10849c38272205a27cc3ab09f20e7a0cbc1970336018a443c3a91386221a49dc1471275019e03381b086ff0084205800f12420a3c569837f04f12b4e5058890909304fc08541e18736078205cc37101711eae1748848841f075c3d540db841e036a443c021110d0ee60ff83b893132a2c4c4407383d601ca2cec36f0b390536020814c90130eac4044ab587ea2b8a0c4c01d03112abe0098aae856b0f0415a4a5b801a296a4f7c1f513dd080e00e820293030fcc4c04aa386f62bc24bdc40512f528c624583f308c208744c043c989060f2423f4593888e28c216bcaf705ad0d2e13084010696164c24583d915462b4a552cb1f15692a261bb83e0926710a449948b58926092231ec173111912d60cd894903210b7618b82df05ba01642bb43d3954a106204dc09b00650e9e1878300813b0dd418d83e081370f841bc809d013606941e940db896a0e9c06d45a3916a0cd22c0c627014a18f22bfc3c9151115f625783c30955043e11485a280e7067c087406d80da16042be80730afd2cb605286e68d231a44595c0a50dd910be550842f0b252ca6203836504e92c9e4a9839507c12c9651681d708120842591c1af066a0cc424084850802271a590c3bf06d60f6c1cf4afb95b619363268a24942f012c10287b515f605b24bcc1bd038209223e8c00b0fa10cbe203804f08520d944be8a7912da0e2c197496d85e60bb41f0837d0795247637280a50d112076124817b02a6045a2c2c1bd142d0a761be829c89e71484281851b0f5a1246092892702150ed61cc804d057a0bcc1768333066a25ac1b983b507c107ce201828d07ea1064248848d06fa07ca21bc3590392211a040c2eb1246060c2848853086d01fe03f881d010108d6001820b87f225e20f0c25100961614105891d0012035403c81e080a305cc02841e1846a25b205cc0af03c20cfc27980b895db0bac57640618436018258fc3d907be0d9a510ca210a352c761c4826096372884297487d802621f258cc2cf07c1259e1408966962f04ec40b44818366165c24041a789160f9c1f58593083e069c0ac4b15835e084610881b2955301341c883d907aa2aa242ac2ed10a92a5646f891314b126fe241847f045a2a52108cad1026a26fc1084b13809225524a9c335066624b61b0844f86860f8208ec443125a113a033c11d035d0196032895300cd2b9e2508ae69623075c4054b0f868e004c1fc890c95bb22dc254446587ca11921a5c5770b260c541a5484d87c6) (ReplayFast.packedGroup 6 0x2b144888289094a2ca40d882e3036a0acc4e1852f0f5a06a23e0c0db05511dd622287748f4b0b945304615800e1f043a6455b8cbe156c2ef4561937e06ca003c0070e99156e3df861a88831f6c3f242a988a61bb213ec365066a0cc44a8891104fa2ca448583d900360aa2003cb41000e110439e851d8ad61da2229c0a30d4911060038451088215ac3ab44418d46001c228844108a5117e51284cd15b5114e2b588d50ec1110601c800715560d9419880ff07fe117c229847d094a06c220fc0470082194c576860a800f1a8c003841f0eaa11043af847b884e2b6c10381c70c9a06c402388f10cb212fc173843888831a8c56d81c70c9a212c023850b085f1f8c32c441f800e00e43518aab07ce10bc0fc8afb040e0c2402384af097e107c32a442f8d460f9c56d830908f62c1220fc38503061eaa070c0e106650c260fc87de800f00e4351848b07e6299c3aa873d0fd6109c003851d02e205ac0c08309085e1eb409181370b1a107c18c8440885f146c2ad842e8a3b0b1c4c083370a3a206c25981b513a513c64618ada8877158421d403988fe00e43a6425b868e096c454825d077e29c215ac28d07ea2ae41a38a8d111e0ad412e41f393ae13c40f988b889f70d1c45480fd119a1e9201cc45110aa00e42b58770807321542288039088e2b6c10381c70c9a06c402081b5167a13ec30a48af801e006c490828f15be09e201cc85500720804438c76902ca1daa2b5c56b15b500e601c855f87f2157a435cb430ed9215601c87c187ea157e12587ea88df0ccc1988433870a0d4c3e743398616234a0b2c42708dd036e4f688a880730ce43ae8339169a00e2029c2c910e100e651b803906721d4201cc33900721dbc0e383390d46114402980db0ee624943b3813b14bd036e3b988550276142c282851f0fb621ac4ea88ae80a71a8c19c8451117e110c3ec81650d460b1c12888970dea1f042ef801b0fae186c0b98ad1150213a4051855f00a6036c21947d780821f5a3e0c1c70272270c3e081b50a1606c428f822703ea1ee40ec89b1066e278a457c5df15ce186a01cc339007222bc2284857858e23a22b1c041143906a62b185dc80730ce4351874500722a640d4875f0a961494241caa70dd906a61f1884b0dda072424185db125e215c171800b0846184a01cc7450d4600e40b2c8d50ecd00e645f82510fb21bd40d781b3138a0fcc44b81bd039206d40fe8165017a205c4e181370bbe0a5c3eb8093083a06a401c48bf87c614cc2a487c3117e1a8a573c84b143b002c42b49258ac61dca457c6f5124a1dca42ac6f5115e1dca23fc47f0dc91f6622187748e9b1bd42c9c0a30d5915ae0e38b1708b706d4512433995b60ce422d83ff118511ce09d849088b7230c21382070362116c586433995b6071c351874d06721d6c22384270a9615ac57382070c9a06c44788041097e183c23982cb064e1f6219ccb430d462b9c2238a1d0b260ce4354484b800a2a023fec0ab0dd11d363a682010ed91d363a682010ea91d3635187fd0e96299c425874c8ffb2b6c42a81c70d462b9c100875f0ed60b1c22189290a9614cc3d688e9024e19640c080470ff92b9e1f988c391861faa533c3f3155523561638901163614b41a987c311aa0cc2461c0070c9921563518ae710aa08043a548559186110c2fb82010ed509ee00f885504f5230e2a9854907c6140c3e18533040e230c0d888bf14ce176a573c73d04032aac10382010a892a262b9874a94ef0d54223888a946f1bcc05186aa924b24942b348c3858e006c438484b8886230a2fbc24d084e225a241c139109511fe051869c879306d44e14367881211fc24183c9146e04d458f83670bed28164bc81b093270f2450247f185d6060c3f8498d8272152c2a487ad0fb623860928927105d128e1e184a3122105860a381c3157604640d8816111c1051619a81b30b2e2c8a006c00d01a1043e0a28019131a043c096412f825e043c4c94a0f808e2bea502c47f045a2b924f6c36506c20d741fc8347119a0c2c1f0485190a2216a42ac85504f11bae51e891088cf0fe41a380fd1152119c1df8ae7075a0e7a351c6eb01461a8a42bc24d10ad0e361c688c48fe70a043f9487f85d221fa451c3f10946088a371c35311511a6e451873c8bff0cd42ff833088a31a6c05186e283e304941408450806707c401949ad8492052c0ec434d865a0d323caca0505d60ba43ca4957877e2a22452c3c3090921561ae82f885270a4c1f042fb814a1b5a111c47d14ee1212071c22301c50bb614482ed10aa0afc17d47af8f5e0bd4024832d05790f2e1e5839106650c6e0218064842f085c507430d87f20d1c454838904b90bde021834305ee0c344cb806506360c444528260861b0d041a1833512ae25cc1c482fb87ce098217bc399156e0cd458e897284bf097c132830d05f50bbe17782f6857f000400182bf07d609e21dac04d07320ed415e4843871622aa2d1c343125a168c593895104e91ebe3d789bc89770ff4421449988ca126412181ef1359119623284bb08c1265e1a085368f5f0fac3d744bb843a12ea4b6c40712da29e214ec8831632000414e4575801e15d2067c2d5009a033a2fbc001132d13460b985f6889f0dcc22742bb86ba0d8416989ed05760f9c26849ed86ba0bb44968b4889a30d841ae82d305760fac268828913da)) (q (ReplayFast.packedGroup 6 0x87400382a90702029c20684090ae5103622386aa8703056c351800704ca08741c082a904ce048420683eb040e2b6c23c84b1070a0ca43e7438182b6001c1c08447085d1086210876508161d3a217cb43080e1ff21c0c21d000e0e0410e873d04ca1da409d86a3086210cc30943818e96102c3af415b8d46001c10e815b070210bc204874b0e921e94372442f8d4608741c0842f089a1d943d286f2889b1a8c10e8381085e152c29289030ff910be2a585250eda120c3af438182b6001c205821d151107ae10e869a82b7056c153813b109e2b6a0adc54b0f5a0e02019c01b11260a3c007834103ce00cc26481eb02b5087610e874c883f09943b9821d8d46001c132841f054e108c21783eb040e2bec56d8a2503c6113420484790e8e12ac11a821d0389113656d8a2515f6000c10383eb11a2113420583bb041611742378752889b11ec3a3442f885e1024203874905020b943e9860d0867010457d442f885e10cc20644418082208a219c3eb040e2b6c512812b036a05a40b8810d0a062b42217c40b07d6081c57d8adb144a010446881b507da1832211c2a70d46001c1328a25036a2b6c0e38b17083f1cfc1f58afb15b6289402384230e76107c39c823513be08f41228b3f02560642211cafb0082182c02386530006289456d83eb080e102c3a1873707020ba428585050a6615441578937089a0b1439c864b0e81108620484070e910c4e1718a85123d0a9e13286a701461bba135c92b08821412132c007080a1004201826b04ca1d3c3a482a70d450996003840104d61a8c202840308660994435840106262a6421042658806100423b82650eda2b6c0e3864d008e19743f188470f5a0ca42a5426584ca100420184770d46108c22184470ed6081c20083eb15b606c40e388d1036a11744e188890bb5108e10383e30a9614a43d6888506aa06cc0e3864d0fc6011c32c42658802100c23b86a304ca1db43ad82e515b6071c32680470082197430c88470652108a132c401080611dc10386a304ca111c3aa820707d62b6c0d8864d11a206d402084b3148e184a132c3e30a9614a43d6888506aa06cc3aa8265038e10ba23bc7650ebe111c2a587ad15b6071c32687e3008e195a219c7370e861cf439d874506aa221429584d7070109ae135874c82c70b940b1426b800e10041f5826b08f6100c20087650d461d6c1728afb008211bc30c833710e909ae003840107d611ec1354367915210cc07e426b8d46001c200840306ce11dc135844308fd122614184ff139e148a23fc2e507d6081c57d8adb144a0104468846f066e11743ac88750c2d09ae351800708020d9c201826b08ef0fac23b875308f72bec512823516ad11de1f5820715f62b6c512804111a206d430883ed8966291a1b3c4050e6e100c39d83670a160e0657d8adb008e071c3f1865286cf0b94294853311ad0c4e2018766854f29dc3a5426585ca0fb44c683e3084614a448185db0f7e184a0d6c0a30c51058e43a833708dd04d622188c08267092c0eb8265003229fc09a813313720d9c0c58a3502c625340d68a2f041e0f5c262426583ae2b4c0d781b30ac2001400081ef138e07f459d8a4f12e20f9c2bb826506260e0415342b586ea0ad40d789c503890ad61fa82b4800f001c3a6445f86b211c2210c54b0a4a0b94442885d06aa1bb20b2c497119207bc0d74145849207d45658166820727e443282f1159e27d40814007800e10e40a28421084e21dc22f84270a722bfc43681651685117e213853910e21db2210c4270a720eea15ac48b06cd0a5e15a80da84531aac35384710d51080e37986ef08e21bc20a2c685028905460a8897b08420a5c49783f3121e10720a2c1450551057e2448812828b080c003845f02be1ce423b875703ae28b413e8b25028a06d43a9801906a621a42eb415f88be080c23b80070d46075c516827d164a05140d981b5003200741a985d902be158424381ef1676293c09b8229021613f4292855504da105c3b042298e7e1cec3f9865282bf08fc120822902be293a23bc45f0406001c0eb83e9036615840fe848f0297092459d814b149d117e00384390405114645382b28873075c56d42038552080c3a6402d8206063402389f9034a00b400443ff86a621ca101c203000e2aac1ff83c39556201445b845e84071d3400386a3078610e4228876d0eaa1dac3af82c7125214cc10188e90cb111461dd843987e613c21e1c0070d4600842fb83bb0eda1d543b5844310050eee21381f9144a2c3456d407782020fcc402888707760e341b0895b07c20c3c4dd814b00ed0c261f0829104f509ae17284d4835309ac40f8527066e14c4463400788fe2d040034081957208d42ba403981b60d9407f833106820f0c48840078c2a001c01c86a308a206a423b80810ebe11ec3b740818c2a001c12586a3061210e40128773027610f421887670102156a1e1c3c3044510e635183090c2a1dcc2ef813b0ece0a1428e43098c2a001c2ee800f049615ac351876105ca109c56d83090f7a071c25f84390cb5177630a856b0bba2b6c51283c9838e0f2223bc24b07f20fc423b82a88a3b0b944af889888ef0fe4105847701fa22a4007825b06c60d7c15383dd073d06a601c80070c2a11443e081a90a3a1dba252c207148106a6351836501fe24840a28331070a071c1a082230786) (ReplayFast.packedGroup 6 0x842058b15026207840e3888706a62d5403b822882fb129c010840b162a04c40f081c7110e0d4c5aa8077045215dc1014131894e00842058b15038e221c1a98b5500ee16442b68077094e2d54205888706a6008458a81c7026208a2088c11113de0922098c4a7081600844438b1502fa04c44b786108c27028c3704611840a012c49e89ef139505f615584a70042102c58a81c7110e0d4c5aa817d0c220874054856d8ada1cd2308c4a7004201dc2058887162a25bc5aa81cd099d182e052869708e21a522cdc0a50d2d08a605180a9045115b62388732894f0e842b684a702c1162e20384b28adb0e84213817f07760e820bfca2515b6081c57d81c3038215140208241045e05fa24cc35d093112f62cc83eb06190a2619a833104ea0ea41ca890b07c20a2451c44338bae1d42189c74f01521c1a13ec3130f6d00e601c827c87371e1c2218788861b08142a783cf03f215144f0822f1592162a185c13f15050c062cc854f079e271c0ea8ae50b3507e6102854f009606742a28b37037e27241dc419d840a0f3c0a18544829f0f5c18041318022161a080c385086501de03b810102c204c40a788f882c3247405180a90d39053e2b6839b03f104c603b81010e120c34080c3f70806051c0808021061604c44b289a902c22a2c0a7860b083627dc0df819c840307b44d4840301a212ca03bc40f02fa08045aa807707750806207817d08060802000c2bb000112561ea84bc84b70fe412d42f780260bda232c3e508c90a761ef829c86eb0d1c46641d183a20dd2122c1991419065e1228196829f053c24a460d8eea1dba0f9c40303e50b3e16788d88c17100c471418b83162cea2fbc341125917762058828819f0e64067448189020cd22b8c3bf0ae105462028150869b0ea41a642118812084211bc469046d176e12880088bb310a457143a784a21fda196c32d15490c2e202893a80b7087c02d42ed859e0bb2061c10501850c262c48917051b0d74184400183da100c14681f306c20002146c3f508062ae41854001851a00041d3888e851b0a341fa8ad51179107e20181f316322274123849682fb05f420f87848b47071410c8ae88b330f3c50b822f0f69162e06d8b2f0a89107e2058021162a0734443896f16aa0aac26785a3083d133e102804b0a9e297449e80cd065a133c10d8a87038905f60be83a18e120c3605186bc82fb0aac5aa830d0556162c20f8a45055602a42cc895b02fa0e8419983370e2e0b1c3dc87c5055d1666443840300422c54054896f06c2040413f827105220f84479871705d21f5416380c90b31162e2018021162a074c443836116aa0aac50b85d912b60c04187858b10f51766443840300422c544b7836102020a441f0838f1279175e05487088b8702a438045a381521cc22c5c1d3039a162a2cac6ff01461aca2c8c73101461b722c6cb27071e254a2c5c3f3137626b40e089fc861b0084205830c829f125c464814f11cd16261c788c4897b0e3c4a3896a8617220c447834706c20c2c180430d912a223c1b0817d13160c04187830d03e50eb657c84bc817f1f8c05f83ac85e30bc4448458383c2056e054815a8aff22cc54e836100fd15de05286928aeb0b94193424f849e26942c6430988060d8418444c3898609222b9c5c30146173a2b5c0a7015616f2193c54b0f6e1494193826e8ab70c9419587c68aa3028c38d44d58d82028c38744af8e42028c36740c3941e030a21fc45d0a52147c21f883a88bb04e422e440d881a056a254c4a90afe12ba264c98d0b99131612587ec897b02b40ad434b87e60a7c007834a851716cc145862e896b09fc127437b83060ba450342c186f6111c3d9420990a6236c08641e183c223e20fcc20903f20b02061c9850186116e57c815a855f0ba4157443f86a623f444d41a985060b940d440c381860f3605280a90c4d038e2138afb144a081c56d8b0d0082038c060420195f608045148aaa8187030c1e680a5015216f4349843f0a0a1f6c22d8848887f2d6442d44338a6625da1e6c995087e0f34219813912461fc428583530a660cd41c289768867030c219443f932a261409082d70956100c19c80a9014a1a2c163894104010ce620183f503da0a3419c8347068207cc2d1843f062a227445e8001111d12ce1b280ff10220cc41ef87e7121512ae05480a50d19120e052868e88ff0294054868a818726545128adb03c6071c0da8afb008200140018207084e205c09b80bd006e201c0b440c18182162c061859488770b1c3e6835316090f364c282d6875b20044bb439d945606c216bc0a501521a3a063c4ab075a12f2060c0c701821642127c40113a1025e04b806284730bac0c1843a8197071c3f140c5838e06d440b40bf817e0e1406580c9018a12c4257823901c6162203dc40305ad01861e6839d14de01241278061041201ec2c1447b936e148a1e6ca6f009a0e74212820908f60f34258447b9016082441e80d4882b0a1420a4477827a2662217c2831289017602e842e88bb140428588e0889b0e5c07e4431884a0e5c07e84308867029405485bc80e304e427f828300e110c60fc8af715b910be25a816a8703252c4be8397084a03fc1b0838085af25f41b0839701fe252c212824f05ae11640fc440d81521c6a1c0c8b1076612bc5ad84a885530aa40ad8b4c85530874154415b82b6)))) (q (q (q (ReplayFast.packedGroup 6 0x6342ee89f9005a155c4fa819f157901ee000801f049a102c2ee89f9005a01ec0e9814913ea0116022838f03ee0374069427b8c0a11c430342478002007c2bf41eb814a087204ac001008e07ac00f82f5085226f42d683ab072214ec170809500fd085e0088a90829f0ce40a741eb898a00020a7c001003e085c201814f0b1a100c14b8001003e085c201814f083e223a0dbc00100920bd41cb82c280f7000400f807a82ff000400f830880f701ec48b414f803e0bc203dc36106ba0004149827a800305fc0a78001019601ec37a814f0b2605fe101814f930a000203dc001009e10a403d8399076a2adc29d89f112120bcc4b583b705c103a605286a280030a7400080e903c2120c35140e98002078407440ff85ae1a8a019c021081600cc4c840e981521a8a03dc07b0196053a06dc3f901b60d1c45483750931032e17682bb15d60cd203dc14f00f6032c4c28662819705fc0a7807b0196090c32f40cb80f605fc522407b829e090c03d814f130a170c3a2407b829e0934074840300f603fc0f58429061e225c21980cb0eee02a439a40cb819607cc0db8716847f02a43bb42018b361bca0dbc733036e1a620f5c0ff08060e641da804d156e08fc199833506ba0d844b58aa305a2106442c8b3702ca124c0d781ff03b103fe03d840306ca03fc198838b12da2ca4485820081d3053c1868381085224d42cc81eb03fa0c4c07484290b321dc40c1892b0fea14140b887db15821f940c881b5048e209a1c0c30d02fe053c49a81fd0852166419784290b3210cc23480a903921dcc58b89b5036a05c40d78ac1149207621bdc399009a2bf2186c17f029e08fc186832f82fa1bd2187c02108162c540e68935031625d2186c0a9047e164a182c0a90eb905fe0a78061018605fc0b042b7856e1c0a180c79d08e21e7a14ec001053a1ca215bc0a30d710a760008ac68513028c36a414f8002053c0f0872900020a22148c4430f3d0a260f08ac684eb02a437d414f843a09d400082fb000202a40a74275910e00842058b1513820004054872904e72aac103839c84872adc4ac8942847f2adc1da8399110e204c1998361056e2a8c4ad422391e60f82100c2910a6d07ae203836501fe0cbc1988391131e09d44858838835b15e420d417f872e1094126840b0042204c433897d129612a422c8380829f1bec061870280eb0cd43758330806727cc0a783d0800300cc1558001040207aa000c17f0002194403a81e1000201de05481ac80eb000452a405b91be070c1fd81b1044e01d201cc05b0d050006000840706ca01dc174818301fe0e1401c82b2840326a41b28407049a0cd419880d104020ce41fe8341114508064d480d10b1505fe0bf8076800301dc000817f8242109c0bf83ba800300cc155800103d726a4068820103d5000601980770002237c0e181b1044e0fec090807583b2090c4d88ab2800301dc01980750002088c39a822307fa005403381b5121a0cdc09087330d32047405284bd0ddd088e30980cb8392032a0f6c0a301521aaa065c0a300aa141a05fcb2d0d15015622186de80731eac29784bf0f5a032c242403380ee00cc0618055007218fa02ac03303c20aac03b8423084e2b6c1038afb038e010405f4039855601dc01981e10152108a019c03301fe0d9419884070556015401c8395060107ae1b2840700720cc42598289068229e4111849b047e261a02ac03301fe101c15581ed09660d9402a41318a9e0f241e74033806619440198a54816f27840e2406d8096067202dc4430d0100ce019807700b61654155829d0242153c1e7804b03f206d40e38a1d13862c5c2f5403380b600cc03b8121055601b425e84fa80db00cc02d807700da1c041bd873080db0aac090806d015207ac2cc854f009607e40de81c1143a253c4d88af3066e1dfc3bd86b509ca1782036c1c902420aac054821d0a9e012c0fc81b5143a159c4e185ec80b7032403b805b0065017e305870080b7093420182ab112e0fcc09081310e0202a4003854f040a0f3c02581f913c215143eb80bd048208ac11783b902b22af402d855d00be115c2c3833104e601b435a80b70bc104c6201824d0556225c098830502fa0992182c1210a9e0f3c0fc81b5038e1f5c4e185d482630aac09881c90806093444b81210a9e07e40da87d7138615da14ec21d01d302a42cd4033806603263098734806701dc06480e902420aac01984bd0b860872019c12105560a7418283e507d600cc2cc821d03e6263405285bc860b04840f9854b0f5a0c3410e80a514f61a4a14ec12105560a5605484bd043903a60748077052a1c02074c07701920a5438b81f3131a1244460813b0c0a158c2e840c9800201d603b829d0e6a0c7c0f9855307c613bc29982e903060c144bb82af00ea13041d180c901d10a763098077052b072414a81c90f262a6c56842958886141a0f9c4430e65000600081f3053a1684187841e842f0f6c1eb835d052904c6054826480ef01dc253840b00422d544438b1506ba244c09883c3074e070c54a81b1105a127c10b461581520872305c0a30d6915de05185c88787129c205813116aa0f0c253840b00ee2d544438021162a25bc0e682ab0406133c10e456d81461b1a101c0a902fb029434c4131894e00842058b15026207840e3888706a62d5403b817d0ada182c101456d894e) (ReplayFast.packedGroup 6 0xa7614d82bf053a0fe412580ab0fd6102438e844705750afe57c840c857702ac22d82b3870e1c6214ec439052d0a6e205855f15e20a5e103842711962b6a14ac5210ffd0a4e1738546851f004c47540f981f20b9c193428d8916118451889b0810b021439341e787ea079a02ccb0900b109f612581b68427151c47f8050839b2124528830a82ff0e6455b89e511562abc4b940658852010c00982d5126620ac0bf84d912720bf44cb831100c905fe21482d5126613641e0817e834304fc14383e30aa6152428f85030a8610aa0c6c05109d2154a0b6c20b0026109c2d283f9046a03f445483470ff62a1c25b84a111ea05b20a4c40504a2225a047c08f00c505161728546825b15d407cc32906561f3a03ec1490c0101ce0548a96803b011c0c6801d01f205141f58405106205ac10981fd00fa068412481cd130601cc096414581f2011c0c6801d10ca27e453481d3048a051213dc0a5055109e65a582a884ef02b4003408d81461c82018c08d001600c213ac0a70d9909c60568a9884bf265454c424784be02ac123425f8d1a029c38d424781461b2a118c0a30db108a605380ab0d31089e22386e0835b06b420e421587f20d2412e40498002012407f4201818201bc000808683e70064599417f802624cc5058302818301bc133805f03c2283c57d8207130a2894076821d05fe01040bf80c103e507e61be847c83ef158422a820e81f306342cc83cf0a9e2af41f581d301f227e2060c46f10b203020f9c98504e907b602582050a9e27842d1419d85060b2448c4059833a10a402c41e7802624341a080c9066a0e5416d81d985b22b82064c363019221f20dbc0130a21067613383f9068e03f4454884312860e441b5837708c9062605482a882ff0b94175866082cb0014592414f8a5614d429088fa826b0a0c5814103803a2c9207fc39906660cd41b9836b078e2aa206ec21b0199036e4bc81ae81af280415440cb8f6613fa064c299089d02fe5928a2d07d210240eb8ab90ac202860f781c4813713b427585270a5e1592037c06f09ed025620083f5001e0a7c29f834b083212341a7406f814e01ba042c2eb1209016e021805a809301341cc80490109021e37c80a30d5d021619a833300b6085459b82bd03ee0f1c4d0896a80930e64199833506e601341a18215009101ee358806f81461bf202dc2d500260bdc12f8a6280b30d1c1fc82cf0795012617782bc805f02b4154402d85920c8a00fc00f051e006c000892104f20f1c1b483df06f20f6c04d40018002007c4d18001003e00bc0658049029e011c50785db01b6005401684bd043a01643d082910152016a02cc001141e0164037873480b300bc0658001003e011c2ed8015029e012401684bd043a283c06d87dd00de07cc1f184e700f6029402c407b8be61bdc06b868880df00bc0658001003e011c2ed8015029e012414a802d805a221a02dc6fb09921c0a02cc5bd131a1a1a024c001003e00bc3ee80cb00de0a3c1a1834103ce0be414d85f704ed00be017804903c20322024c1ed040100be000801f049a01ec3dd80950242011c02c89e7005e0d741b081f9010e0934000801f00f61eec04a812103f201640178353141e02fc02d804902061ca2024c001141e0164017807b012a048402d835303920c04000801f0092078404280a106a60cd451c8385116609dc17182b3014614c402a87b0814302fc000801f049a01ec3dd80950392028405180551181021603d804901ba237c04a8121038606c411381d903d229640f08337038e02fc042859110a21752042c0a30b2221442e4404981ba025409080bf0002007c126807b0f760624042819d06a6012407f812103120592042c0dd017e01ec04a8121031206dc09a86a301521734391868f010a1c9209ac07b012a04840c480bf0002007c12687bb02fe000400f810306a60cd41988385066e09f411884430c0d040e0818229014a04d43784229826a1a520bfc001003e01ec04a8121031205fc1a9833514720e14459827705c60acc05480a30a62153435440a1814602820c4c18900b5037606e807a82cb000400f824d0f7605fc0f988c1020718142f8860704f60cf4493811c814317e423885fa812b02fc000801f049a01ec3dd804700b2279c017835d06c202540fc8103010f100c1fb828d07ba021c0b280a08207283c02d839b07c6147c11487830bc6187c4cf409586c2000412689e7003e1eec205818d0bba0254081878110bd021e1a2831c80930d841ae8001003e012417a8513134e021c03f8317057d08a6460862082cb09c40b283d2833b000419a833100ea0e2c3d78a3b05c102fe05f87170ada02fe0f080bf014602a434f4189941e00020bfc1c904510376000824d13cd02de54581d30221025600f840b15162c540c489cd03a62a3a03dc00100b200bc03d828d012a100c00082050a9e05fc02280b6805f000400f80470bb6283c19a8331122e0ea41f5859912a20e7c13b83c5005e15c203dc0590002283c03d812101ba025604a821c8293104439140958002283c101408784e2091a03dc001141e01ec01680dd086501ee02c8001008e1f4403d819d043a000450785d680b3000400f80470bb60bd4214898f0a2e24d42cc839114ea01fc0438059062e025448340dd840a15144f0822b099d034e1f58598805b000400f824d0816)) (q (ReplayFast.packedGroup 6 0x1f600f808500fa1942042c019003e26141e6821c80b7000433940498092007c00c81010ca10126024801903c2007c52a404980920aac30a80188093007c00c8049020219e2024c01900fa000402d804880fb007c03b406587be22cc16f821480430cc44e38480803f019400f801900420784121807d06a600d619a839506620ea410283cf0a9e012c04281d3107a25e401a80cc810b08141e7854f0096278441e80dd038901f603e87288043006401080e506a6075c0d98a2d036a102400f84390ac207bc0c580be8043006400f806501da008400082ff055205f417580e2804300640328021065d019603280ad010903960eb85ff0365033e516840903ae07842b081ef07d2033c2374085831200640328a2d0422255404240bf949e04dc08584fd0a4a2b5a026ca2d04222554204800107321254577804d12d6016c0724065803e0064032811f025608141e7854f009627840e9849502660d4c19a8395107a02fc066413380fa0a22095c189023f00641218065130a08fa032c01f00320d6403282ab031201f61e7807d14e50196032811f003e00642c18189079e153c0e981b5040a0d64598884d0a460a443ed8a05021a0614028411f803e0064010824306b210a4054884d0fb205243b98a7d085a177c0f9861a80cb00640328583158d04060b683ba80cb00640108243003e00641828359015201643ec884c804300041cb894b023e10944be8431133622b41b983d50041007e080801f00c9040600f812a80fb0e1419a896f1279007e00c801f0872201445b820700fa2b0c08085008257006400080a30d9902fe10d8249006b0534072401f8032007c01a8032809b0cd41998373092a28b40eb856108ae0d4201ac01f003200d4026401f803e006405f8001130a1c6205fc1e1031225540b280be80fb2b6c5128273040e109c095807c817f094c00083971296047c212897d0952266c4568373076600861ec8b44803f008400f8065803200ce000871e8043007c00c802108d228b4019821112a900860008719000210c4385401f8032000400f802100ca1e2c05f879680cb019400c40cf88ae0712050cab90141019605489350bb2165c1cc8429000204843a984210eca16944a18a2d03ae07da010c019003e0084026c00101461b22010c469000200841cc804d133622b415e83c5019e1e3a01ac4290b32008605480010ecd007e0f0801f004228b410889550c290086000878d08621e5a00fc1e108d218540008431119d006600c801f0042192200fc035003e075c4ca8064803f0064099801f0e5904ce01a8019003e02a41548231015b075c1e7407d8a8205a200fc01f006a0064010807d0e4211a454b887e80fb00640108469003e081c2138afb15b606c402088d1036a0fb4301402180322a4c01a815a803328cc010812d006a006421c80ab0e51006600c803500fa1e82019c0330e31006614e801880fb00d41d64021803200d405580210e3a075c0568065879e0aa2010c021164a2d4a019c021164a1c9a00cc0190816111c01a80d3055202ac1594019806600d400f801902a2111c0558132803300cc223801f006a02ac099844700ca007c00c84471005019600f824d088200d403e4033806600d4069802e806702ac0198447003e00d4032813390fe1c62032c01f006a0194223887e80cb057c39440338156111c01a8033057609d2019c44708d2007c01a82530066019401083e31502179c0d0872280cb09343f5829715b6081c4e084cd036100d601a8065026600d4397413380c21a42032c035152600d403080a908a500d64c28228803f00d426a8035046e007c01a86e716222d4200fc01f006a0194055870d05821c52032c03500ca1e440308834810b075c204804f02de10a42b081af036607bc0c58971149d019601a8b5100c21b9c01ac01f010a019401a80190496003c406814b04f100d6133803502660064125800f101a26141548207084e092c054872108822b6c0d8860311a206d40b982cb14d90196042801f00ca04fc33e8af914320aa209fc267027e07ec0e88a5d15262a5c2e78721031a0a3c30141fb83ae04cc15a821e83a30aa45a5813f95f2109c2d282a90152173c3958721050a04fc28e4065810a007c1338429130a01940fd821f03a2286a10fc9d9026507ee214804f040a27ac3da89ff149a07ec10f880f156220f20e8c25f07c614a439780a916621db2042c085001e0064125880d03a200ba109c4470d050746042814b803216aa07cc67512ba16da042c01f04ce02140eb813313b207440d989c503fa052a042c01f05360afc042864f015603e439340858536021420282131429021600f829b057e02ac22382c107c614a404242bf880a0fd44a1429d888e0d54426429b803e02ac053869706aa111c42688e50b660a1431a413383ae102456d8132803f007c337801f05362854319429b8536199c11bc0ab0c85084e2138539052d007e00f829d0f32007c14e8274803f0084592829d003e2d443c841b7830201460b88abc803f0c3c14e801f0f4e0084126879b05d206dc11b83f906fe17a41098050836f24c41658051836e188a00fc29d003e02ac39a401f861e0a7405584470aa613a4010824d036e102c00f86090baa0144394415f82be09342028427112e0a5a0afc42702bd0a764c2829d075a1c3c0adcaf902b5) (ReplayFast.packedGroup 6 0x15ea034c22900d21b6c34c837b00eb02a435640698452029405186f506f61cba00ec01d0031018e35b80a50e910186051870480bf000c02f402380461a3405286e880bb000c100405b82722382027c0770b01010e31184470c4900fe06180a30e5100f6164855a805700ac36d40378006030201acb41006d007e061801e80230b9c295853508a203d2002c7e9068205fc42182d505de25cc4cb80910635000e001801100c22d04001801100c20012001c011040e23dc008842713de081c063803f0006131c4d9857c800700440018427040e2be401e84f115b606c40e3811502d206045a08105024e142c28f8995006a2c1a01fc23315b500f6045847915b500de5958b46806b1a8c35288dd0ed500ae22286de802308a40018aa0800b000c5a38b2b000700440018005040a18444f0822b078a09240ba8abd030e03ca002c1bf13f9000e00180010442046c001c003002a0ff4068812100561d34001801507fa034409080050057081c56d88c3011608cc23c8544800b000c1fe8015121a001402785d91286280c4cb4005800600541fe801105f602942fe82cb12322c6c13f835304c213e419a4003800200ac00187530d4200dc4768985084e081c51286a303861d8c19e84b9104a1f22001c02b002200dc4768985084e2bec1038adb141e28943518003000a071c0e181bb011608cc124817502d206040cc819b024e142c2948533017600d40768654806f00ac3a64035806a0b9427f403582c616c2015c11b002200ac4768985084e2bec1038adb141e28940018005038e070c0dd8043011608cc124817502d206040cc8a65024e2704285833109c6147c05d833708fe02a4067402b806a00f401b8035000200fc052802b01a22aec46f83fb0386000c0e381b113de07f44d889e9156620b42318337049211d40ba8943023204dc12281f1024a1e542e286d109ae053a01fc0a50d861b142df813d11be070c14281c713de216c4d885050a8629ac4164037806e003401f403787ee00d4052847f00ba016c49a8969153e27bc0fe80370b8e0154078405b80c6016c285853301521a3c164890080c7171c0ce86d280bb00442fe4037838600da02dc3f711be070c0e381b113de04940fe8137006f04640ba88b5142100d60088449006a080c476842715f6081c56d8a250376022c119824902ea054c0b480bd006d00fe00083f702ae010c52d81bf037609240fe81b3126a075403a8b2100f900d6008803f00b6017401a898515b6071c05286d101aa170201ac011007e016c02e80010546112405285fd00c6013c4b4842901be1724141842f0ab202a436e8035027a035420a82250b1e23bc20b84cb032a03dc06c81df0475018e368807506a610b202ec05d15b6283c0e380a500c60b2403480d510660b9c31a40698592171443185b280c716bc06a85f880bb0aac22480a500ea0d4c2fe82c910821b7202dc03f0022016c05286bf0bb20e5c363405b969e283c05285bf0bea1b0c044862c807f004422483f70086016c01f80a50b921b5c54f8055026900fe22482ab00ea0d4c052803f035216ba02dc449169e010e12889ab077500fe1648b1a807b0034052802b81521a52011c0a902510046011803f0022297410289ef133a0f3c56480e5045e0922011c01100460ff403381bf037603840bc8041097609f4269802b034a092404f81fd031e2b22011c0110242008c02180e3126a05e45608a4d037607f40c381970321008e00880d10046038c0bc8041037e2bec03180e100ea040404c806906be0d8c1114023804605e452540238046004406881008047094402e8121000223b455f89db007a008c02d405d957e0004008812100ba06cc0d881d5037e00f401180410bb5017655f81170022034403a835f0936048407181fd03ea05e402081ab007a03840318069010a017208bc01107ee019c0df811703aa04760fe81b282370004255411780220fdc03381bb02a9044635680a90d3103861d780e0820301f40008b2100e901f61998a3d00f9023e1a681f906a100f601e801102f6023c12440ff8d06047433f40fb83fe06ca07cc015041503c628c82cc81db183c14986a2819f1ee406740e582ea046c0cc816681c7085c0bc804113f60f9c1fb8117129205ac0d781e5103a03c206ec65103921a0a01ac035127d035601a885a819f1c8c30085cd08ee191a063c0c70961022609e8285011102fe3cd80ad888a1e7a050c59904ed0226044847b15b1022e21384a4810f00040f3408587d6264a010c021035d015602a86e080fb00044cd405b80221442018ca8b0221005e00b8030809b03ec045404984a20fe41a380fd07e20b3c421846512ae22a201ac4d70529007e06080868033080400c803503ae06cc5928a2d036a26bc20483e9003e000403e81e1137e07bc05081c5091601340248644809b006400f8035135e03941a981d700fa0784516840907d206cc4df81ef038a122c243804d019e03e2024c6650b6a19c40e6862e806b007c00c807d006a078432840358032007c024807d03c20214336805b015a19dc10283cf009600d4172835312de09bc06a8527058e0e1415640ad86b219e44458205079e00e40b181d3140a05342f7405b8032007c03e81e100b502160008399066a0ccc1a9833701fe22b40f987f9058a19b412c851b0a4a19cc13682830b75))) (q (q (ReplayFast.packedGroup 6 0x43411c84fc8047166413d40018046000457a40238852166400080228083017400e4031814e0086002801d000608040618098802700740018201085200740618068800b004c002801d0006080406185c90d8e1a6401086d7048601d2010c0010d9a058c21d85fd00160032009c01d000a000c100800101861b34363828301220072002c01f003a000c10080c3000a004c007802100aa00c44c685ae806300740018201003e004c0078021018601540204021803a004c00780050042000c100801d018600c421489d90db900c600e80010186172402d85010a6617f436681450dad004e002801f003a000412880030402030c00983f5006200943de829f0a7e222416283b1009e012420082df062a107409b800d0032248c27c850b066a14cc1a982af0fe21b22027c05f0115012606180550f6214c4024828b113e18c2024c2af0dad00c600e80030402030c2e4801d000608040008005002601241fa80c3003e01542008943121a0d0c4ee812102720164006804700b613f43d68123024a06040e3803107c22ad414c8261062a013c20c841d0106123c0ac819f0482059c10280ee80b7030c31e85fc80b304e406189230a16141429485330fb6223426885650d99012600e80c3131a1722020c5490fb60074061863d0b91004e00e8021000601641004005800a0074001820101860084024801d000a01ac13e80010b4d0016006801d0006080401080c300c2010426285c907ea004c0028041098a20fc4ee805b07c2007c00e80030402030c09c806300aa24342008077010e032457780310946071c23e8817123607a40da8171036207540fa8a430985018e4c6801c80c3007402cc0c30db901260c180130002000c36e86cd0d320fd44ee805b0fc20bac21b883f07c21b5c37087a90136039c132400980820022010c01d0006080409d8021102e06d42a7801d01860442010c01d0006080406180490276249c08581c7036607f44e283cf035e13f42aa826b0306008401581bd0c76011c21e89150826121c23580590d8e13142e4841500c2089c4df84070d99018636586d9080e26fa02cc28701261722010c01d00060804493826b0306030c024813b0216140c0e384fd0a4a00340238001081e1b3414a86c7003e131402a85c907fe0082024c01d000611cc100403195de0d8c452401d803a012401881d30239007600e8049809201640538061009301241d0405f872225fc28b405b8026076200cc01903d9016635d80ab0d1101260f08160803f0d1c0008059003e012407e8331161e03e41df805b16420dac2c4806480b7040c00c404980b2012200fc01f0742016600f83471176016402d827f04c600640b0405b80b21134033805900be016405d805b058a0d1c45d800100fe018a02dc059017611341a388bb0002192c45480fd0ad2004c1a983850552006415b805b05ce1f2c134407f91d20b9c29785250dc609a2033c2b700bf03e400c4059961e0d1c45d8235157203f4198838d072601641c4809d00fd016e30e86b705621de202cc3f9046a2c4c1a3825d071a0b7455c80fd101222ec1c9807e803f0004001801f0006000402c86cd0efa012404080670bca06d409c805f038e016a02fc3cf03d5016e00188170ef90126214804880b3016c02c83670102179a02cc3f9068e012402c852b06660ae44548b3504b9016e02f813901890166040805f00b601641b385e680b7135c281805a809f0c5c16f403b872a03ac3f7400b80761efa004c00b001200ee01d8251006900ee1f78598807308bc07d4015842619f2006c0bb000200540068401007218dc1f9848b0ac20a34256832d12de24f402740398892005400680c70032051c04f400d801a0054067803b0c5602ec01c80010a9614943d686730d060374328812706b2217421a856e807700ec00c400d819e0204044800d0176000433686730cf2058c2f7400d8112033c0068201016e000400a83f30176010404b81b10a8a06d4566816702e2043427e85250ce619e43418aa70ca1025e005804103ea07f410289b101a205dc04b40d184922acc06d4089885202ec18f8a450111033e06880cf0c55034600a800100322a2c05b8405028e0fdc0d680d112c622cc18c82a103461272068c8791446125a067c0bb019e00e40018201131a02ec2dd40cf8002000c10080bb0ce616ec09c843f0cda0316454805906a6019c0da88170216071c27e83cf0a4a21bc12d40678a9e119c0d84015802a18ac001820100ce04ec3204067802a18ac062804e802b02ec00c8989002a10240eb8560802b0064067801507fa019c4868337036a02dc31b80bb01fd033e05d80d50c56006454580b70c6e036406f81af0366271408780cf0b72034401c8135123e0cf42d940df81b2035431580b70c6e071c0eb80df0cd2190c22f866a81bf02ec33f80d50c5602dc05d81d70072152c29280d90a921f0c31b828112ce189c504863881b3000452b40b7803202dc46f40d5817619b400182010176000433984f30cfd03160018201079e03142a740d1841e044c1168141149d033e05d866c818f02ec31580030ca202a40f6865e81770784027409f95162c940eb8a2d149e2aec0d98113025e083a04cc69901561b6a048cb0108b901f6001807c8117003c4ee82d30a7d022633e837b0cbd0216052800680fb030c100407784a2) (ReplayFast.packedGroup 5 0x135c014882f021204941b881dd089608340024011803a00dc019801109fa20bc0da802710c21432013c283008609541d2854b09fa20bc0138139016a049428584e30161009e2258139017200a427184df0a16148c2cf812504da08940ed846d06da0ef401d401185c60a0c00e8033006e010c12a82c5131e0e9418381390a4a13843d6826d00e200a4013859f024a0db41de80b303260114026815d059213d4008859c808b00042d4404382720a0c28d85210a3e149427087ad0a060f8c1368029024a20bc084844b06da0ef405780b303ba11b4106835b0a2a06e201bc0330506007401b8a270272247c44d881f0a360ef427087ad0052167c092836f01660774112846d00770d6c0e584dd0a7900de01b801c80670a0c019891f00660a0c194882080670c9414183211101007e00e8031002600cc03e801f0002011c26284d4806700040198551004100ce0008017000601bc000807d147e007c00580430592240429687db006606c40da8aac8067000403e8003040a01cc154401f800217a200bc001095d0046000808c801f01f43d0400d8002091a002c1b9067e136c287400180820004155800f000a007c02a800d00220074019803900060294154854f079e29740da81e30382071c0c380bd162e2af43888817138604dc2e5824f002d003e02a800d008e003c00e80390082000415580030076011426285d3014a012609882a8808b004400780390e25004600e803300820004025854f079e06d40e38045001a004428184d700910116027801d0082012c2a781b5079e071c40b8137008a07040de8001000609440c387bd017a2af4163817100ae258440c405580960f3c0e3801d0066000454d8010809f00740198041087e00e406185d48097007401080010556000c0f540458042007400082ab000609ec020800f003a00cc01c8001000600642a783cf036a071c4e181630ba6002c303403b801e00e434a400f8002007400182ab001e0aa401c8041018605f2007c00f04a6112400e80330002000c090854f079e081406985990032071c0f1803b038a08f410c80450a8a2b9455e8a530302023c09383310a160d4c450400f809601042248039003a030c001825100aa153c1e78205003206d40e381cf1386071410c821b157a033403c880d009e003c2ea40558892007400181210a9e0f3c1028b38809f00e400e804101861c5a019c039003a01040618032809304340db8126807f153c1e781b5038e04340db88448073028c01040018026000400e80030182001401f801c802f00741e78017038e2c2a00bc01d00060484069820500960f3c2a2803902862af400b8171001a)) (q (ReplayFast.packedGroup 4 0x5c1f580a5000e08142a783cf13c206d40e081c7030e049455e850502e2041a00bc01d0006008a008c0a50041003e0128001008e1314005c00500621352004c01d0aa62114281818100a20432002c0050082004c012800b00620034000800f002e00d400084070036002400e807d0a9e06d431180530a022ab2007c0210036002400e80030242029403682a88017099c0128013005a007c00e8003006600bc000802d0016007403e80210022153c1e7833b036a071c40a8817026e003c05f80290f3a12d41c1400f801e18241ab8a21106d00ce01c8001003a01f4397402d800200b400e800300660a941544033805a007403e8a5d01a6153c1e781b5038e2c5c000879b0cfa1e8c11c852f10ad00b6055812d0053007403e8728804f00042b94025800215ac2b940118a921f6c01f801c801f00f40164005803a000c1008029004e0014009801d00fa00440128003024211744c6851f088e02b412b8a13001e09fc3ce8585034d00a60148010804f0044013802986760082013c01d0082287c22e4005803a000c1008001000a007403e80110b3209c40314005802600740088005001a000c20380a08023004c0008041003a030c001872f01520122002c01d0006030401b80330506007409c8011091213fc06588330a4614ac1d284df0fb6) (q (ReplayFast.packedGroup 3 0x1c007800500260084018827b00020074001820107f2004c03e80d30a9e0f3c0da81c7162e00243cd87a305d6060c3f182390a1213f429782088013000400e800304022c5c03e867b0012270c00a80950b75001600e807d000a2d44000800509a9003e003800f0042004c00b80e8801f001c0078020802f00740018018801f007400182010556029400c8001003a01f4001801e800f00340078007003a000c00b802107d6004c042801d000604c406040178b32000400e801300fa000c00b801b014a007e153860d08e5006e000801d00fa00ac4c6401780020074009800301ad001e009800d0042007400180c10272) (ReplayFast.packedGroup 1 0x1001600c4002801d0026000c00882a90002034c52e88af003a000c03d854f079e06d40e389c3004d001600e8003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16823 : (runProg 6 (evenMask 217) (s16823,get4 s16823 0) p16823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h55 h61 h74 h75 h85 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s16823 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u89 Z1505 89),(R u113 Z2603 113),(R Z6924 u75 75)⟩,⟨Z349,Z1821,(R Z3048 u121 121),(R Z7171 u61 61)⟩,⟨(R u112 (R u96 Z822 96) 112),(R Z2027 u119 119),Z3495,(R (R Z7319 u61 61) u75 75)⟩,⟨Z1148,(R u112 Z2285 112),Z4743,Z7589⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1560 96),Z2679,(R Z6970 u61 61)⟩,⟨Z405,Z1866,Z3141,(R Z7193 u74 74)⟩,⟨Z936,(R u9 Z2087 9),Z3641,(R Z7370 u75 75)⟩,⟨(R u96 Z1241 96),Z2346,(R (R Z6230 u61 61) u74 74),(R Z7817 u61 61)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),(R u96 Z1645 96),(R (R Z2890 u118 118) u119 119),(R Z7055 u75 75)⟩,⟨(R u9 Z619 9),Z1922,(R u55 Z3229 55),(R Z7250 u74 74)⟩,⟨Z1016,Z2164,Z3756,Z7408⟩,⟨(R u89 Z1340 89),(R u112 Z2429 112),(R Z6756 u74 74),(R u89 Z1340 89)⟩⟩,⟨⟨Z291,Z1761,(R Z2993 u121 121),Z7087⟩,⟨(R Z720 u74 74),(R Z1976 u118 118),Z3352,(R (R Z7292 u61 61) u74 74)⟩,⟨(R u85 Z1070 85),Z2226,Z3820,Z7455⟩,⟨(R u32 Z1425 32),(R u112 Z2487 112),(R Z6805 u61 61),(R u32 Z1425 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R u89 Z1511 89),(R u113 Z2616 113),(R (R Z6931 u61 61) u75 75)⟩,⟨Z354,Z1845,Z3054,(R (R Z7175 u74 74) u75 75)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u48 Z2045 48),Z3501,(R (R Z7331 u61 61) u75 75)⟩,⟨Z1180,(R Z2318 u61 61),Z5062,(R Z7632 u61 61)⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),(R u96 Z1600 96),(R u113 (R u85 Z2726 85) 113),(R Z7038 u74 74)⟩,⟨(R u9 (R u1 Z417 1) 9),Z1870,(R Z3152 u121 121),(R Z7199 u74 74)⟩,⟨Z967,(R u9 Z2099 9),Z3649,(R (R Z7376 u61 61) u75 75)⟩,⟨(R u96 Z1247 96),(R u112 Z2375 112),(R Z6267 u75 75),(R Z7852 u61 61)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1658 96),Z2946,(R Z7061 u75 75)⟩,⟨(R u9 Z631 9),Z1931,(R u48 (R u32 Z3280 32) 48),(R Z7257 u74 74)⟩,⟨Z1021,Z2176,Z3765,Z7414⟩,⟨Z1380,(R u112 Z2433 112),(R (R Z6763 u61 61) u74 74),Z1380⟩⟩,⟨⟨Z298,(R (R Z1787 u3 3) u33 33),Z2999,Z7131⟩,⟨Z747,(R u55 Z1993 55),Z3380,(R Z7298 u75 75)⟩,⟨(R u85 (R Z1090 u81 81) 85),(R Z2238 u75 75),Z3847,Z7468⟩,⟨(R u96 Z1446 96),(R u113 Z2509 113),(R Z6868 u61 61),(R u96 Z1446 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1546 96),Z2647,Z6937⟩,⟨Z383,Z1850,Z3092,(R (R Z7181 u74 74) u75 75)⟩,⟨Z923,(R u112 Z2065 112),Z3572,(R Z7356 u75 75)⟩,⟨(R Z1199 u119 119),Z2332,Z5140,(R Z7753 u61 61)⟩⟩,⟨⟨Z188,(R u96 Z1604 96),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R Z7045 u74 74)⟩,⟨(R u9 Z516 9),(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z3157 u121 121),(R Z7208 u74 74)⟩,⟨(R Z985 u81 81),(R (R Z2133 u73 73) u121 121),Z3665,(R (R Z7387 u61 61) u75 75)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R u112 Z2385 112),Z6716,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R u113 (R u65 Z1705 65) 113),(R Z2971 u50 50),(R (R Z7067 u61 61) u75 75)⟩,⟨(R Z667 u73 73),Z1954,(R u112 (R u96 Z3309 96) 112),(R Z7266 u74 74)⟩,⟨Z1025,(R Z2188 u74 74),Z3773,(R Z7422 u61 61)⟩,⟨Z1395,(R u112 Z2437 112),(R Z6773 u75 75),Z1395⟩⟩,⟨⟨Z310,Z1796,(R Z3023 u51 51),Z7139⟩,⟨Z774,Z2010,Z3395,(R Z7304 u75 75)⟩,⟨Z1095,(R u48 Z2255 48),Z3861,Z7477⟩,⟨(R u96 Z1456 96),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z6901 u74 74) u75 75),(R u96 Z1456 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1556 96),Z2675,Z6944⟩,⟨Z392,Z1856,Z3103,(R (R (R Z7187 u61 61) u74 74) u75 75)⟩,⟨(R Z931 u81 81),(R u112 Z2073 112),Z3632,(R Z7362 u75 75)⟩,⟨(R u96 Z1232 96),Z2339,Z5277,(R Z7781 u61 61)⟩⟩,⟨⟨Z192,(R u96 Z1608 96),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z7051 u74 74)⟩,⟨Z588,Z1905,(R Z3206 u118 118),(R Z7219 u74 74)⟩,⟨Z992,Z2144,Z3713,Z7401⟩,⟨(R Z1330 u25 25),(R u112 Z2390 112),Z6742,(R Z1330 u25 25)⟩⟩,⟨⟨Z286,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2989,Z7075⟩,⟨Z679,Z1963,Z3335,(R Z7276 u74 74)⟩,⟨Z1036,Z2209,Z3799,Z7450⟩,⟨(R Z1411 u75 75),(R u112 Z2474 112),Z6784,(R Z1411 u75 75)⟩⟩,⟨⟨Z343,Z1814,Z3043,(R Z7151 u61 61)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2021,Z3467,(R Z7311 u75 75)⟩,⟨(R u85 Z1127 85),(R u112 Z2275 112),Z3878,Z7492⟩,⟨(R u89 Z1499 89),(R u113 Z2556 113),(R Z6911 u74 74),(R u89 Z1499 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u85 Z1507 85),(R u113 Z2604 113),(R Z6925 u75 75)⟩,⟨Z350,Z1822,(R Z3049 u121 121),(R Z7172 u61 61)⟩,⟨(R u112 (R u96 Z823 96) 112),(R Z2028 u119 119),Z3496,(R Z7324 u75 75)⟩,⟨(R u55 Z1167 55),(R u112 Z2286 112),Z4923,Z7606⟩⟩,⟨⟨(R Z139 u75 75),(R u96 Z1561 96),Z2680,(R Z7021 u61 61)⟩,⟨(R u9 (R u1 Z408 1) 9),Z1867,Z3145,(R Z7194 u74 74)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u9 Z2090 9),Z3642,(R Z7371 u75 75)⟩,⟨(R u96 Z1242 96),(R u48 Z2350 48),(R (R Z6232 u61 61) u74 74),(R Z7822 u61 61)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1648 96),(R u49 Z2895 49),(R Z7058 u75 75)⟩,⟨(R u9 Z624 9),Z1923,(R Z3259 u119 119),(R Z7251 u74 74)⟩,⟨Z1017,Z2167,Z3760,Z7409⟩,⟨(R u89 Z1342 89),(R u112 Z2430 112),(R Z6757 u74 74),(R u89 Z1342 89)⟩⟩,⟨⟨Z294,Z1762,(R Z2994 u121 121),(R Z7094 u61 61)⟩,⟨Z721,Z1977,Z3357,(R Z7293 u75 75)⟩,⟨(R u85 Z1083 85),Z2227,Z3821,Z7458⟩,⟨(R u96 Z1440 96),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6810,(R u96 Z1440 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1512 85),(R u113 Z2617 113),Z6932⟩,⟨Z377,Z1846,Z3080,(R (R Z7178 u74 74) u75 75)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 Z2058 112),Z3505,(R Z7353 u75 75)⟩,⟨(R u85 Z1185 85),Z2326,Z5065,Z7733⟩⟩,⟨⟨Z173,(R u96 Z1601 96),(R u54 Z2750 54),(R Z7040 u74 74)⟩,⟨(R u9 (R u1 Z421 1) 9),Z1871,(R Z3153 u121 121),(R Z7200 u74 74)⟩,⟨Z980,(R u9 Z2102 9),Z3651,(R Z7377 u75 75)⟩,⟨(R u89 Z1281 89),(R u112 Z2376 112),(R (R Z6290 u61 61) u75 75),(R u89 Z1281 89)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),(R u113 (R u65 Z1695 65) 113),Z2956,(R Z7062 u75 75)⟩,⟨(R u9 Z637 9),(R u54 Z1934 54),(R u48 (R u32 Z3284 32) 48),(R Z7258 u74 74)⟩,⟨Z1022,Z2179,Z3767,Z7416⟩,⟨(R Z1383 u25 25),(R u112 Z2434 112),(R Z6769 u75 75),(R Z1383 u25 25)⟩⟩,⟨⟨Z300,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3003,Z7135⟩,⟨Z765,(R u55 Z1996 55),Z3384,(R Z7299 u75 75)⟩,⟨(R u85 (R Z1091 u81 81) 85),(R Z2240 u75 75),Z3852,Z7471⟩,⟨(R u96 Z1450 96),(R u113 Z2511 113),Z6872,(R u96 Z1450 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 Z1547 96),(R (R Z2650 u50 50) u51 51),Z6939⟩,⟨Z385,Z1851,Z3093,(R (R Z7182 u74 74) u75 75)⟩,⟨Z926,(R u112 Z2067 112),Z3579,(R Z7359 u75 75)⟩,⟨(R u32 Z1209 32),Z2333,Z5143,(R Z7767 u61 61)⟩⟩,⟨⟨Z189,(R u96 Z1605 96),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R Z7046 u74 74)⟩,⟨Z522,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3158,(R Z7213 u74 74)⟩,⟨(R Z986 u81 81),(R (R Z2134 u73 73) u121 121),Z3668,(R (R Z7396 u61 61) u75 75)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R u112 Z2386 112),(R Z6731 u74 74),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1712,Z2986,Z7068⟩,⟨(R Z669 u73 73),Z1955,(R u112 (R u96 Z3310 96) 112),(R Z7269 u74 74)⟩,⟨Z1027,Z2189,Z3774,Z7444⟩,⟨(R u89 Z1397 89),(R u48 Z2471 48),(R Z6776 u75 75),(R u89 Z1397 89)⟩⟩,⟨⟨Z320,Z1809,(R Z3025 u51 51),(R Z7144 u61 61)⟩,⟨(R Z775 u75 75),Z2014,Z3433,(R Z7305 u75 75)⟩,⟨(R u54 Z1114 54),(R u112 Z2269 112),Z3866,(R Z7478 u61 61)⟩,⟨(R u96 Z1457 96),(R u113 Z2550 113),(R Z6904 u74 74),(R u96 Z1457 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1557 96),Z2676,(R Z6945 u61 61)⟩,⟨Z401,Z1857,Z3104,(R Z7188 u74 74)⟩,⟨(R Z932 u81 81),(R u112 Z2074 112),Z3633,(R Z7363 u75 75)⟩,⟨(R u96 Z1235 96),Z2340,(R (R Z6170 u74 74) u75 75),(R Z7802 u61 61)⟩⟩,⟨⟨Z193,(R u32 Z1642 32),Z2840,(R (R Z7052 u61 61) u74 74)⟩,⟨(R (R Z612 u74 74) u75 75),Z1918,(R Z3208 u118 118),(R Z7220 u74 74)⟩,⟨Z993,Z2145,Z3722,Z7402⟩,⟨(R u89 Z1335 89),(R u48 Z2405 48),(R Z6747 u61 61),(R u89 Z1335 89)⟩⟩,⟨⟨Z287,Z1756,Z2990,Z7076⟩,⟨Z694,Z1968,Z3337,(R (R Z7277 u61 61) u74 74)⟩,⟨Z1037,Z2212,Z3811,Z7451⟩,⟨(R u32 Z1414 32),(R u112 Z2477 112),Z6786,(R u32 Z1414 32)⟩⟩,⟨⟨Z344,Z1815,Z3044,Z7152⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z2024 u119 119),Z3488,(R Z7312 u75 75)⟩,⟨Z1133,(R u112 Z2279 112),Z3881,(R Z7530 u61 61)⟩,⟨(R u85 Z1500 85),(R u113 Z2557 113),(R Z6914 u74 74),(R u85 Z1500 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u89 (R u85 Z1509 85) 89),(R u113 Z2605 113),(R Z6926 u75 75)⟩,⟨Z351,Z1828,(R Z3051 u121 121),(R (R Z7173 u74 74) u75 75)⟩,⟨Z883,(R Z2029 u119 119),Z3498,(R Z7325 u75 75)⟩,⟨(R u85 Z1175 85),Z2295,Z4929,(R Z7622 u61 61)⟩⟩,⟨⟨Z141,(R u32 Z1577 32),(R u113 Z2724 113),(R Z7036 u61 61)⟩,⟨(R u9 (R u1 Z411 1) 9),Z1868,Z3147,(R Z7195 u74 74)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u9 Z2093 9),Z3644,(R Z7374 u75 75)⟩,⟨(R u96 Z1244 96),(R u48 Z2359 48),(R Z6234 u75 75),(R Z7831 u61 61)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1649 96),(R u49 Z2901 49),(R Z7059 u75 75)⟩,⟨(R u9 Z625 9),Z1924,(R Z3261 u119 119),(R Z7254 u74 74)⟩,⟨Z1018,Z2168,Z3761,(R Z7410 u61 61)⟩,⟨(R Z1359 u74 74),(R u112 Z2431 112),(R Z6758 u74 74),(R Z1359 u74 74)⟩⟩,⟨⟨Z295,Z1763,(R Z2996 u121 121),Z7128⟩,⟨(R Z723 u74 74),(R u55 Z1989 55),Z3359,(R Z7294 u75 75)⟩,⟨(R u85 Z1088 85),Z2229,Z3823,Z7459⟩,⟨(R u96 Z1444 96),(R u113 Z2506 113),(R Z6855 u61 61),(R u96 Z1444 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1530 32),(R Z2626 u119 119),Z6933⟩,⟨Z380,Z1847,Z3086,(R (R Z7179 u74 74) u75 75)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u112 Z2061 112),Z3506,(R Z7354 u75 75)⟩,⟨(R u85 Z1186 85),Z2327,Z5068,Z7739⟩⟩,⟨⟨Z179,(R u96 Z1602 96),(R u54 Z2754 54),(R Z7043 u74 74)⟩,⟨(R u9 (R u1 Z424 1) 9),(R (R Z1892 u33 33) u53 53),(R Z3154 u121 121),(R (R Z7201 u61 61) u74 74)⟩,⟨(R Z983 u81 81),Z2110,Z3661,(R Z7381 u75 75)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u112 Z2377 112),(R (R Z6292 u61 61) u75 75),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩⟩,⟨⟨(R u65 Z238 65),(R u113 (R u65 Z1701 65) 113),(R Z2968 u50 50),(R Z7065 u75 75)⟩,⟨(R Z665 u73 73),(R u54 Z1943 54),(R u112 (R u96 Z3300 96) 112),(R (R Z7264 u61 61) u74 74)⟩,⟨Z1023,(R Z2184 u74 74),Z3769,Z7420⟩,⟨(R u89 Z1388 89),(R u112 Z2435 112),(R Z6771 u75 75),(R u89 Z1388 89)⟩⟩,⟨⟨Z308,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3015,(R Z7136 u61 61)⟩,⟨(R Z771 u75 75),Z2004,Z3385,(R Z7300 u75 75)⟩,⟨(R u85 (R Z1093 u81 81) 85),(R u48 Z2243 48),Z3854,Z7472⟩,⟨(R u96 Z1451 96),(R u113 Z2513 113),(R Z6873 u61 61),(R u96 Z1451 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u96 Z1548 96),(R (R Z2651 u50 50) u51 51),Z6940⟩,⟨Z386,Z1852,Z3099,(R (R Z7185 u74 74) u75 75)⟩,⟨Z927,(R u112 Z2070 112),Z3613,(R Z7360 u75 75)⟩,⟨(R u32 Z1210 32),Z2334,Z5260,Z7770⟩⟩,⟨⟨Z190,(R u96 Z1606 96),(R u55 Z2807 55),(R Z7047 u74 74)⟩,⟨(R u9 Z528 9),Z1899,(R Z3181 u61 61),(R (R Z7214 u61 61) u74 74)⟩,⟨(R Z988 u81 81),(R (R Z2135 u73 73) u121 121),Z3670,(R (R Z7397 u61 61) u75 75)⟩,⟨Z1307,(R u112 Z2387 112),Z6739,Z1307⟩⟩,⟨⟨Z277,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2987,Z7072⟩,⟨(R Z670 u73 73),Z1957,Z3326,(R Z7270 u74 74)⟩,⟨Z1028,Z2203,Z3793,Z7446⟩,⟨(R u89 Z1399 89),(R u112 Z2472 112),(R (R Z6778 u61 61) u75 75),(R u89 Z1399 89)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z1812,Z3034,Z7146⟩,⟨(R u48 (R u32 Z787 32) 48),Z2016,Z3434,(R (R Z7306 u61 61) u75 75)⟩,⟨(R u85 Z1122 85),(R u112 Z2273 112),Z3868,(R Z7487 u61 61)⟩,⟨(R u89 (R u85 Z1497 85) 89),(R u113 Z2551 113),(R Z6907 u74 74),(R u89 (R u85 Z1497 85) 89)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1558 96),Z2677,Z6962⟩,⟨Z403,Z1858,Z3139,(R Z7189 u74 74)⟩,⟨(R Z933 u81 81),(R u112 Z2076 112),Z3635,(R Z7368 u75 75)⟩,⟨(R u96 Z1236 96),Z2341,(R Z6174 u74 74),(R Z7807 u61 61)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1643 96),(R u55 (R u54 Z2841 54) 55),(R Z7053 u75 75)⟩,⟨(R (R Z614 u74 74) u75 75),Z1919,(R Z3210 u118 118),(R (R Z7226 u61 61) u74 74)⟩,⟨Z999,Z2156,Z3724,Z7404⟩,⟨(R u89 Z1337 89),(R u48 Z2406 48),(R (R Z6748 u74 74) u75 75),(R u89 Z1337 89)⟩⟩,⟨⟨Z289,Z1759,Z2991,Z7080⟩,⟨Z707,(R Z1971 u118 118),Z3339,(R (R Z7282 u61 61) u74 74)⟩,⟨Z1040,Z2217,Z3813,(R Z7452 u61 61)⟩,⟨(R u32 Z1419 32),(R u112 Z2478 112),Z6787,(R u32 Z1419 32)⟩⟩,⟨⟨Z347,Z1817,(R Z3046 u121 121),(R Z7157 u61 61)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2025,Z3489,(R Z7313 u75 75)⟩,⟨Z1138,(R u112 Z2280 112),Z4734,(R Z7538 u61 61)⟩,⟨(R u89 (R u85 Z1503 85) 89),(R u113 Z2558 113),(R (R Z6916 u61 61) u74 74),(R u89 (R u85 Z1503 85) 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u89 (R u85 Z1510 85) 89),(R u113 Z2615 113),(R Z6929 u75 75)⟩,⟨Z352,Z1834,Z3052,(R (R Z7174 u74 74) u75 75)⟩,⟨(R (R Z905 u17 17) u50 50),(R u48 Z2032 48),Z3500,(R Z7330 u75 75)⟩,⟨(R u85 Z1177 85),Z2313,Z4971,(R Z7631 u61 61)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R u96 Z1599 96),(R u113 (R u85 Z2725 85) 113),(R (R Z7037 u74 74) u75 75)⟩,⟨(R u9 (R u1 Z415 1) 9),Z1869,Z3151,(R Z7196 u74 74)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u9 Z2096 9),Z3645,(R Z7375 u75 75)⟩,⟨(R u96 Z1245 96),(R u48 Z2364 48),(R Z6266 u75 75),(R Z7832 u61 61)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R u96 Z1652 96),(R u49 Z2907 49),(R Z7060 u75 75)⟩,⟨(R u9 Z630 9),(R u54 Z1930 54),(R Z3262 u119 119),(R (R Z7256 u61 61) u74 74)⟩,⟨Z1019,Z2170,Z3763,Z7413⟩,⟨Z1360,(R u112 Z2432 112),(R Z6761 u74 74),Z1360⟩⟩,⟨⟨Z296,Z1765,(R Z2997 u121 121),Z7130⟩,⟨Z735,Z1990,Z3378,(R Z7297 u75 75)⟩,⟨(R u85 (R Z1089 u81 81) 85),(R Z2237 u75 75),Z3842,(R Z7460 u61 61)⟩,⟨(R u96 Z1445 96),(R u113 Z2507 113),(R Z6862 u61 61),(R u96 Z1445 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1535 32),Z2628,Z6936⟩,⟨Z382,Z1848,Z3087,(R (R Z7180 u74 74) u75 75)⟩,⟨Z920,(R u112 Z2064 112),Z3569,(R Z7355 u75 75)⟩,⟨(R u85 Z1188 85),Z2328,Z5078,(R Z7740 u61 61)⟩⟩,⟨⟨Z180,(R u96 Z1603 96),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R Z7044 u74 74)⟩,⟨Z475,(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z3156 u121 121),(R Z7206 u74 74)⟩,⟨(R Z984 u81 81),(R Z2130 u121 121),Z3663,(R (R Z7382 u61 61) u75 75)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R u112 Z2378 112),(R Z6714 u74 74),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R u113 (R u65 Z1704 65) 113),(R Z2970 u50 50),(R Z7066 u75 75)⟩,⟨(R Z666 u73 73),Z1951,(R u112 (R u96 Z3306 96) 112),(R Z7265 u74 74)⟩,⟨Z1024,(R Z2185 u74 74),Z3771,Z7421⟩,⟨(R u89 Z1390 89),(R u112 Z2436 112),(R Z6772 u75 75),(R u89 Z1390 89)⟩⟩,⟨⟨Z309,(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z3021 u51 51),Z7138⟩,⟨(R Z773 u75 75),Z2007,Z3390,(R Z7301 u75 75)⟩,⟨(R u85 (R Z1094 u81 81) 85),(R u48 Z2249 48),Z3855,(R Z7473 u61 61)⟩,⟨(R u96 Z1452 96),(R u113 Z2516 113),(R Z6900 u61 61),(R u96 Z1452 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1549 96),(R (R Z2652 u50 50) u51 51),Z6943⟩,⟨Z391,Z1854,Z3101,(R (R Z7186 u74 74) u75 75)⟩,⟨(R Z930 u81 81),(R u112 Z2071 112),Z3614,(R (R Z7361 u61 61) u75 75)⟩,⟨(R u96 Z1229 96),Z2338,Z5263,Z7774⟩⟩,⟨⟨Z191,(R u96 Z1607 96),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7050 u74 74)⟩,⟨Z567,Z1900,Z3191,(R Z7218 u74 74)⟩,⟨Z989,Z2136,Z3708,Z7398⟩,⟨Z1327,(R u112 Z2389 112),Z6740,Z1327⟩⟩,⟨⟨Z285,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2988,Z7073⟩,⟨Z676,Z1959,Z3328,(R (R Z7271 u61 61) u74 74)⟩,⟨Z1031,Z2204,Z3794,Z7447⟩,⟨(R u89 Z1401 89),(R u112 Z2473 112),Z6783,(R u89 Z1401 89)⟩⟩,⟨⟨Z329,Z1813,Z3035,Z7150⟩,⟨(R u48 (R u32 Z793 32) 48),Z2018,Z3456,(R Z7307 u75 75)⟩,⟨(R u85 Z1124 85),(R u112 Z2274 112),Z3875,(R Z7488 u61 61)⟩,⟨(R u89 Z1498 89),(R u113 Z2552 113),(R Z6909 u74 74),(R u89 Z1498 89)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1559 96),Z2678,Z6963⟩,⟨Z404,Z1860,Z3140,(R Z7192 u74 74)⟩,⟨(R Z934 u81 81),Z2083,Z3639,(R (R Z7369 u61 61) u75 75)⟩,⟨(R u96 Z1238 96),Z2345,(R Z6206 u74 74),(R Z7816 u61 61)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1644 96),Z2885,(R Z7054 u75 75)⟩,⟨Z618,Z1920,Z3211,(R Z7249 u74 74)⟩,⟨Z1005,Z2159,Z3741,Z7405⟩,⟨(R u89 Z1338 89),(R u112 Z2428 112),(R Z6754 u74 74),(R u89 Z1338 89)⟩⟩,⟨⟨Z290,Z1760,Z2992,(R Z7081 u61 61)⟩,⟨(R Z718 u74 74),(R Z1974 u118 118),Z3351,(R (R Z7291 u61 61) u74 74)⟩,⟨Z1041,Z2218,Z3816,Z7454⟩,⟨(R u32 Z1420 32),(R u112 Z2481 112),(R Z6792 u61 61),(R u32 Z1420 32)⟩⟩,⟨⟨Z348,Z1818,(R Z3047 u121 121),(R Z7162 u61 61)⟩,⟨(R u112 (R u96 Z819 96) 112),(R Z2026 u119 119),Z3491,(R Z7318 u75 75)⟩,⟨(R Z1147 u118 118),(R u112 Z2281 112),Z4737,(R Z7556 u61 61)⟩,⟨(R u89 Z1504 89),(R Z2574 u118 118),(R Z6919 u75 75),(R u89 Z1504 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16823 ok16823)
