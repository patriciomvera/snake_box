import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s25198 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 927840490224205876) (lf 1138823) (lf 1138823)) (node (lf 7010555477762724118670) (lf 1125984578634203148) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16443449557) (lf 8560036937906308562980) (lf 16443449557) (lf 16443449557)) (lf 2072701)) (node (node (lf 43433863553039) (lf 9298086840443081441308) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622761) (lf 7231871352502177021966) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 9224416979728653418564) (lf 16846119067) (lf 16846119067)) (lf 3227941)) (node (node (lf 86322065875085) (lf 15570313320) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548465) (lf 107762072518724) (lf 1548465) (lf 1548465)) (lf 7047274567) (lf 3162467)) (node (node (lf 57727112241161) (lf 6125057697579801018376) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 127556637229126) (lf 120410416455883) (lf 120410416455883)) (lf 16175136944) (lf 819744752580083736))) (node (node (node (lf 1188989885655154697) (lf 1135007172595253302) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879653521) (lf 765688909715030028) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 9224254832549881741348) (lf 1761367) (lf 1761367)) (lf 2056383)) (node (node (lf 7600842271574581174410) (lf 7379508371979579588652) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1126004373065261226) (lf 9002920913168100835342) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16980353237) (lf 9224480056511715786868) (lf 16980353237) (lf 16980353237)) (lf 3457327)) (node (node (lf 122606218076303) (lf 1044943972181000225) (lf 122606218076303) (lf 122606218076303)) (node (lf 125358017413317) (lf 137448886583404) (lf 125358017413317) (lf 125358017413317)) (lf 136905372803301) (lf 3408241)) (node (node (lf 6789194545579406164104) (lf 9224137723566407106568) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551661581) (lf 16778215532) (lf 59928551661581) (lf 59928551661581)) (lf 136905641074869) (lf 1134996726765027356))) (node (node (node (lf 10403029131) (lf 1135019267223158860) (lf 10403029131) (lf 10403029131)) (node (lf 101716973625493) (lf 1098955282677858316) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 8560054953404329705510) (lf 5973385289) (lf 5973385289)) (lf 3293449)) (node (node (lf 117108525703317) (lf 8855419034664868462636) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091067) (lf 16375775348) (lf 16980091067) (lf 16980091067)) (lf 14967070879) (lf 3260741)) (node (node (lf 1351717) (lf 639585921125171208) (lf 1351717) (lf 1351717)) (node (lf 117661570236615) (lf 108862657576996) (lf 117661570236615) (lf 117661570236615)) (lf 8255266891) (lf 3449251)) (node (node (lf 26941055131685) (lf 7231763265011608305676) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232104501263) (lf 91269800755238) (lf 52232104501263) (lf 52232104501263)) (lf 16712130743) (lf 900812295390167080))) (node (node (node (lf 95117487743115) (lf 7379472327789397770256) (lf 95117487743115) (lf 95117487743115)) (node (lf 135252682408119) (lf 127552879132686) (lf 135252682408119) (lf 135252682408119)) (node (lf 9150562459341049888920) (lf 9224254835848416624682) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3424537)) (node (node (lf 972878685320454292) (lf 747686058225090572) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325087) (lf 909817294615035940) (lf 12819325087) (lf 12819325087)) (lf 876647) (lf 3391821)) (node (node (lf 56628540153895) (lf 93467615510536) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502125705) (lf 107763548586026) (lf 119310502125705) (lf 119310502125705)) (lf 13429788191944845393964) (lf 734173610343907344)) (node (node (lf 846773498580123788) (lf 90169349013516) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7583965261) (lf 1044943975536721990) (lf 7583965261) (lf 7583965261)) (lf 136905641238745) (lf 981879287706239020)))) (node (node (node (node (lf 9597689991) (lf 1080962877555081268) (lf 9597689991) (lf 9597689991)) (node (lf 3288703017) (lf 7453223273088327909388) (lf 3288703017) (lf 3288703017)) (node (lf 14832803989) (lf 7231889378995314442276) (lf 14832803989) (lf 14832803989)) (lf 114852675792886373586534460)) (node (node (lf 96216999387275) (lf 6641602572536254922782) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622825) (lf 7305676343195658960910) (lf 16711622825) (lf 16711622825)) (node (lf 6241869853) (lf 9224480030123436720196) (lf 6241869853) (lf 6241869853)) (lf 3162407)) (node (node (lf 121506572230797) (lf 108862456938566) (lf 121506572230797) (lf 121506572230797)) (node (lf 1450145) (lf 909835986312708166) (lf 1450145) (lf 1450145)) (lf 6912794663) (lf 3309923)) (node (node (lf 101716168335525) (lf 8560027915313891016712) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053955576194228362) (lf 137452242026566) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 8255365235) (lf 954852741401444376))) (node (node (node (lf 92918464454791) (lf 954865386523361338) (lf 92918464454791) (lf 92918464454791)) (node (lf 450613) (lf 7453367388276404027404) (lf 450613) (lf 450613)) (node (lf 16577667287) (lf 9224263839749136498724) (lf 16577667287) (lf 16577667287)) (lf 1056893)) (node (node (lf 44531361898509) (lf 7896017206044386557996) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126004372998013082) (lf 9076897040647423164430) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16980353181) (lf 3309875)) (node (node (lf 999903581619609742) (lf 76974940848136) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 47834058006599) (lf 11409768490) (lf 47834058006599) (lf 47834058006599)) (lf 136905372803273) (lf 3178869)) (node (node (lf 8560118009301034123400) (lf 8560181037701221892104) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793849485) (lf 747687708432056356) (lf 121509793849485) (lf 121509793849485)) (lf 1117027413064843444) (lf 819744752982736926))) (node (node (node (lf 11476787339) (lf 1117009266760155220) (lf 11476787339) (lf 11476787339)) (node (lf 846777897163456660) (lf 765693310043242510) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5973286937) (lf 8560172046994641551398) (lf 5973286937) (lf 5973286937)) (lf 3293453)) (node (node (lf 954862087519273109) (lf 9298113875234985246772) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12684992669) (lf 91269801082918) (lf 12684992669) (lf 12684992669)) (lf 1827023) (lf 3211591)) (node (node (lf 160532187643941) (lf 738671711876317192) (lf 160532187643941) (lf 160532187643941)) (node (lf 1646665) (lf 134151425392676) (lf 1646665) (lf 1646665)) (lf 1925323) (lf 3187075)) (node (node (lf 59926672416805) (lf 639588120148426764) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972619) (lf 882798995788300330) (lf 14966972619) (lf 14966972619)) (lf 2039929) (lf 963862690173468712))) (node (node (node (lf 95118293082253) (lf 8855211853688846254096) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655849) (lf 137448483930126) (lf 3825655849) (lf 3825655849)) (node (lf 1558312547588472923) (lf 8560199070791429079082) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 3391773)) (node (node (lf 120407194837147) (lf 10805788820) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564855) (lf 1044926382948024358) (lf 1564855) (lf 1564855)) (lf 1925349) (lf 3490133)) (node (node (lf 1324114369164197927) (lf 127552476479496) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 128107668906121) (lf 11409391658) (lf 128107668906121) (lf 128107668906121)) (lf 1974447) (lf 810737552788455440)) (node (node (lf 34637770743847) (lf 108861046964236) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583965201) (lf 111061010055242) (lf 7583965201) (lf 7583965201)) (lf 1121530463204868280) (lf 810743601377476654)))) (node (node (node (node (lf 13355835527) (lf 900819991971561526) (lf 13355835527) (lf 13355835527)) (node (lf 7583703057) (lf 6272640659568023879692) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771141) (lf 765702103854563364) (lf 134704738771141) (lf 134704738771141)) (lf 139105000128732)) (node (node (lf 113810124972175) (lf 6641602578033813061672) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124075) (lf 8560172033800502018062) (lf 4094124075) (lf 4094124075)) (node (lf 8389369933) (lf 9224471024023693590598) (lf 8389369933) (lf 8389369933)) (lf 3326247)) (node (node (lf 8117414157133615939732) (lf 882796790993436705) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459212463857270853) (lf 1107994369917370438) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 57731273269289) (lf 3309929)) (node (node (lf 128105521160359) (lf 9002758780282980319240) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388921925) (lf 135253487173706) (lf 44535388921925) (lf 44535388921925)) (lf 68727597867093) (lf 810737553593761820))) (node (node (node (lf 110512261177481) (lf 1116994973108994106) (lf 110512261177481) (lf 110512261177481)) (node (lf 483383) (lf 9224254819355742208012) (lf 483383) (lf 483383)) (node (lf 16577650887) (lf 9224281854147646013476) (lf 16577650887) (lf 16577650887)) (lf 3318163)) (node (node (lf 82209907429036952849072136) (lf 7379535393577343860780) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074925) (lf 11007066148) (lf 4094074925) (lf 4094074925)) (lf 6376087631) (lf 3440961)) (node (node (lf 270353) (lf 78074452492296) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 15570518120) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1117024664621449384) (lf 3342709)) (node (node (lf 1342130966965354539) (lf 9003056017858387312648) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 112713499443340) (lf 1044925283839049764) (lf 112713499443340) (lf 112713499443340)) (lf 66528440148023) (lf 954852741804097566))) (node (node (node (lf 13624500363) (lf 1117024659922944112) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675319459988) (lf 1125981280233537550) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711885015) (lf 9003056034351061729318) (lf 16711885015) (lf 16711885015)) (lf 3293455)) (node (node (lf 1261038684137005064) (lf 9298113888429124780108) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 4228341815) (lf 111061010382922) (lf 4228341815) (lf 4228341815)) (lf 106390194915959185433296928) (lf 3424585)) (node (node (lf 125906229469349) (lf 891794099207192584) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166948361) (lf 107763280150566) (lf 48933166948361) (lf 48933166948361)) (lf 15772246187) (lf 3309947)) (node (node (lf 97318390292621) (lf 765693309909024780) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893165199) (lf 1098971777902477354) (lf 13893165199) (lf 13893165199)) (lf 113643749955258445950812216) (lf 1134999476013858856))) (node (node (node (lf 774704907479523466) (lf 6862900449926877265948) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639541) (lf 891797398144729102) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139083) (lf 9224416965435002257450) (lf 138003542139083) (lf 138003542139083)) (lf 3522845)) (node (node (lf 981871590655615114) (lf 11141390374) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 466993) (lf 891806194640404522) (lf 466993) (lf 466993)) (lf 16443580645) (lf 3318163)) (node (node (lf 819747502366670982) (lf 137448081276936) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1044953874296242312) (lf 108864805060676) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 131957100495022) (lf 927831143100301328)) (node (node (lf 11879702699) (lf 134149814779916) (lf 11879702699) (lf 11879702699)) (node (lf 1786068) (lf 1099005862762938472) (lf 1786068) (lf 1786068)) (lf 13946297033705831350330) (lf 927837191689322542)))) (node (node (node (node (lf 22541666230281) (lf 963870386754863158) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686383) (lf 747674511205515276) (lf 16174686383) (lf 16174686383)) (node (lf 121510330671253) (lf 7305793448880598712356) (lf 121510330671253) (lf 121510330671253)) (lf 139104597278908)) (node (node (lf 113811198828687) (lf 9298077839840896450600) (lf 113811198828687) (lf 113811198828687)) (node (lf 103916399583387) (lf 7453376396575170412558) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 1126010965705195594) (lf 14832853197) (lf 14832853197)) (lf 3260715)) (node (node (lf 1288063580436160526) (lf 1044926383820439590) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 125907840344261) (lf 1126010967450140746) (lf 125907840344261) (lf 125907840344261)) (lf 66527500509225) (lf 3309933)) (node (node (lf 101716168319113) (lf 7453250292487068925960) (lf 101716168319113) (lf 101716168319113)) (node (lf 42336231399437) (lf 135255500439656) (lf 42336231399437) (lf 42336231399437)) (lf 13724936103172250681428) (lf 954852741669879836))) (node (node (node (lf 900812294115631238) (lf 1117002669690388552) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1482805) (lf 9002902897670079692812) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 9224471005331995918372) (lf 5973401685) (lf 5973401685)) (lf 3514795)) (node (node (lf 720655664502898824) (lf 8855337969871575646252) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8389107741) (lf 13288767558) (lf 8389107741) (lf 8389107741)) (lf 6375989279) (lf 3547567)) (node (node (lf 1319057) (lf 6272532570977943535624) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 16778477690) (lf 118211393167559) (lf 118211393167559)) (lf 1925227) (lf 3342711)) (node (node (lf 8633859947400709554314) (lf 693632417335984140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523139599) (lf 765703206453198886) (lf 44535523139599) (lf 44535523139599)) (lf 13798705064518622036022) (lf 783718705078321192))) (node (node (node (lf 42334217805837) (lf 7526974222785304559632) (lf 42334217805837) (lf 42334217805837)) (node (lf 7986405415) (lf 93468018163726) (lf 7986405415) (lf 7986405415)) (node (lf 14564368537) (lf 8560172049193664806954) (lf 14564368537) (lf 14564368537)) (lf 3490065)) (node (node (lf 101715094446217) (lf 882794046778015752) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309023) (lf 747687708029403172) (lf 4228309023) (lf 4228309023)) (lf 1810649) (lf 3244363)) (node (node (lf 1026919682362613922) (lf 1125981279830884360) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 119310502125765) (lf 11140956198) (lf 119310502125765) (lf 119310502125765)) (lf 68726792233005) (lf 3506557)) (node (node (lf 103915460010125) (lf 81373256581132) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 1044942876025094212) (lf 5436465225) (lf 5436465225)) (lf 136905775554777) (lf 900814494413422636))) (node (node (node (lf 918828892453732493) (lf 9150422815860589019164) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639157) (lf 6272631653468280750094) (lf 12416639157) (lf 12416639157)) (node (lf 16846151899) (lf 8560181070686570725444) (lf 16846151899) (lf 16846151899)) (lf 3490079)) (node (node (lf 1286173) (lf 13288874054) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 1125993375264096298) (lf 1564857) (lf 1564857)) (lf 16443547813) (lf 3473761)) (node (node (lf 31338833174565) (lf 891797397742075912) (lf 31338833174565) (lf 31338833174565)) (node (lf 1486237360290627659) (lf 134153572876356) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 13577380161132188794928) (lf 756694357796782104)) (node (node (lf 12819226795) (lf 765696608443908108) (lf 12819226795) (lf 12819226795)) (node (lf 64327672045637) (lf 6272640672762163413028) (lf 64327672045637) (lf 64327672045637)) (lf 16980598971) (lf 819754099167117364))))) (node (node (node (node (node (lf 1335431) (lf 954862087988478004) (lf 1335431) (lf 1335431)) (node (lf 3288719405) (lf 6272631652368769122316) (lf 3288719405) (lf 3288719405)) (node (lf 14564368533) (lf 747687705345048612) (lf 14564368533) (lf 14564368533)) (lf 68727732084845)) (node (node (lf 43433863667727) (lf 9298113862040845713436) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622745) (lf 8560036925811680657422) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029609626) (lf 1098986069003436100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260709)) (node (node (lf 103914386186389) (lf 1319020) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548449) (lf 1098986071150985284) (lf 1548449) (lf 1548449)) (lf 7047274535) (lf 3195235)) (node (node (lf 26940786647049) (lf 6272631650169745866760) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314784459) (lf 13288439878) (lf 129207314784459) (lf 129207314784459)) (lf 7986913395) (lf 837759151089598488))) (node (node (node (lf 1188989886728896521) (lf 900822190994817082) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686377) (lf 9002776796880513089548) (lf 16174686377) (lf 16174686377)) (node (lf 65427317907527) (lf 8560181053094384680996) (lf 65427317907527) (lf 65427317907527)) (lf 2023647)) (node (node (lf 7600842271574581174406) (lf 7527082324569524437036) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1126004373065261210) (lf 9224281842053018107918) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14832803997) (lf 3162419)) (node (node (lf 855771900802187406) (lf 1044943973859000390) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125358554284229) (lf 1126034057194324084) (lf 125358554284229) (lf 125358554284229)) (lf 132506789388489) (lf 3457393)) (node (node (lf 8560118009301034123428) (lf 7305793433487435923464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114897932) (lf 135256305746036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104664461525) (lf 756694358199435294))) (node (node (node (lf 11476770955) (lf 954876381639639118) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 1125976880844734476) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901717) (lf 765703203366191142) (lf 8120901717) (lf 8120901717)) (lf 3326217)) (node (node (lf 117110136348821) (lf 9150666019036560490540) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058221) (lf 16509993078) (lf 12685058221) (lf 12685058221)) (lf 14967038159) (lf 3293509)) (node (node (lf 29140078370853) (lf 9224011622776840503304) (lf 29140078370853) (lf 29140078370853)) (node (lf 113263121064070) (lf 111061680865316) (lf 113263121064070) (lf 113263121064070)) (lf 8255266859) (lf 3473785)) (node (node (lf 24741897609229) (lf 7305550241306580729868) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322848423588720590862) (lf 1098969578879221798) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 136905775308983) (lf 918826693899681832))) (node (node (node (lf 112709673787531) (lf 7527046280379342618640) (lf 112709673787531) (lf 112709673787531)) (node (lf 135252279746726) (lf 9530343438) (lf 135252279746726) (lf 135252279746726)) (node (lf 1794139) (lf 7453376411968333201450) (lf 1794139) (lf 1794139)) (lf 3490073)) (node (node (lf 972878685320454280) (lf 1044923633632083980) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564859) (lf 1044925283436396580) (lf 1564859) (lf 1564859)) (lf 942183) (lf 3359055)) (node (node (lf 56628540203047) (lf 107761266884616) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147913) (lf 108863060230186) (lf 128106595147913) (lf 128106595147913)) (lf 1974507) (lf 756694357259911184)) (node (node (lf 846771849111306380) (lf 91268860657676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448785) (lf 108861986799686) (lf 5436448785) (lf 5436448785)) (lf 1121531563521933528) (lf 1080958479508570156)))) (node (node (node (node (lf 11208302727) (lf 1116991674574110772) (lf 11208302727) (lf 11208302727)) (node (lf 7583703085) (lf 8560027917512914272268) (lf 7583703085) (lf 7583703085)) (node (lf 16443416773) (lf 7305676355290286866468) (lf 16443416773) (lf 16443416773)) (lf 139105067245789)) (node (node (lf 113809185431691) (lf 7527046288075924013086) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622809) (lf 7453250295785603809294) (lf 16711622809) (lf 16711622809)) (node (lf 6241820749) (lf 909835983628353606) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 103914386137229) (lf 108861986971718) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295642878112) (lf 1044943975134068806) (lf 855787295642878112) (lf 855787295642878112)) (lf 1908841) (lf 3342691)) (node (node (lf 92919941079177) (lf 7231871349203642138632) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173263995018) (lf 127556905664586) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 974963) (lf 756694358065217564))) (node (node (node (lf 110510650499207) (lf 963872585778118714) (lf 110510650499207) (lf 110510650499207)) (node (lf 483381) (lf 8560172032700990390284) (lf 483381) (lf 483381)) (node (lf 135804250415303) (lf 8560199067492894195748) (lf 135804250415303) (lf 135804250415303)) (lf 1056889)) (node (node (lf 82208726765350394861289480) (lf 8043591158634331406380) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1548349) (lf 9224470993237368012814) (lf 1548349) (lf 1548349)) (lf 9298154428528259072156) (lf 3326259)) (node (node (lf 270367) (lf 6124949611188743929864) (lf 270367) (lf 270367)) (node (lf 56630151028807) (lf 13154598980) (lf 56630151028807) (lf 56630151028807)) (lf 136905372803241) (lf 3228021)) (node (node (lf 1400875) (lf 8560199052099731406856) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 765702106941571108) (lf 121509793800333) (lf 121509793800333)) (lf 1135041811574325428) (lf 837759151492251678))) (node (node (node (lf 13624270987) (lf 1135023665269669972) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675520925860) (lf 882786900355088398) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901657) (lf 9002893904764476096550) (lf 8120901657) (lf 8120901657)) (lf 3326221)) (node (node (lf 116560313385109) (lf 9150503894947532996662) (lf 116560313385109) (lf 116560313385109)) (node (lf 16980091053) (lf 93468824338474) (lf 16980091053) (lf 16980091053)) (lf 14966972575) (lf 3227975)) (node (node (lf 160532187676709) (lf 747678911131074568) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259987013) (lf 135250937036836) (lf 57729259987013) (lf 57729259987013)) (lf 1925291) (lf 3219847)) (node (node (lf 59927477723173) (lf 9933258764) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893197967) (lf 891806195043057706) (lf 13893197967) (lf 13893197967)) (lf 66528440393833) (lf 981877088682983464))) (node (node (node (lf 112710479126669) (lf 9150359758868735950864) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655833) (lf 738675010813853710) (lf 3825655833) (lf 3825655833)) (node (lf 14832853195) (lf 909820590465564714) (lf 14832853195) (lf 14832853195)) (lf 3440925)) (node (node (lf 120409073885339) (lf 10335977601) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 91269398102054) (lf 12819226783) (lf 12819226783)) (lf 1876131) (lf 3359063)) (node (node (lf 100617059377319) (lf 9127690248) (lf 100617059377319) (lf 100617059377319)) (node (lf 972888033719779464) (lf 134151828045866) (lf 972888033719779464) (lf 972888033719779464)) (lf 16174932143) (lf 819744752043212816)) (node (node (lf 25841409253391) (lf 111060070252556) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698602709) (lf 1098989370088521802) (lf 14698602709) (lf 14698602709)) (lf 2056315) (lf 819750800632234030)))) (node (node (node (node (lf 13356032135) (lf 918834390481076278) (lf 13356032135) (lf 13356032135)) (node (lf 11879702701) (lf 7231871351402665394188) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 9002776810074652622884) (lf 119311307415701) (lf 119311307415701)) (lf 139105000128700)) (node (node (lf 113811198713999) (lf 7527046293573482151976) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228341803) (lf 882783599538503694) (lf 4228341803) (lf 4228341803)) (node (lf 6241755165) (lf 1044946171472969802) (lf 6241755165) (lf 6241755165)) (lf 3162411)) (node (node (lf 8117414157133615939724) (lf 882796797234806822) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178125984563269) (lf 1126008768426885190) (lf 178125984563269) (lf 178125984563269)) (lf 66528037642313) (lf 3342697)) (node (node (lf 128104447402121) (lf 9224119709167897591816) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162635) (lf 137452510462026) (lf 59928820162635) (lf 59928820162635)) (lf 68727597867061) (lf 837759151358033948))) (node (node (node (lf 110512261243017) (lf 1135009371618508858) (lf 110512261243017) (lf 110512261243017)) (node (lf 942135) (lf 7453376395475658784780) (lf 942135) (lf 942135)) (node (lf 135804653068487) (lf 1044925280752042020) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 82209907429036952849055752) (lf 7527172396562072010796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107765) (lf 11141283878) (lf 8389107765) (lf 8389107765)) (lf 6376087583) (lf 3473729)) (node (node (lf 1319071) (lf 693632417067548680) (lf 1319071) (lf 1319071)) (node (lf 1468229558850879559) (lf 1261676) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 1080992018976014504) (lf 3211639)) (node (node (lf 1342130966965370923) (lf 9224416946743304585224) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120960038027404) (lf 90170289127460) (lf 120960038027404) (lf 120960038027404)) (lf 65427854778423) (lf 981874339568369694))) (node (node (node (lf 1155085) (lf 1135039058432458864) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 10335928334) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 9224480013630762303526) (lf 14564384921) (lf 14564384921)) (lf 3408145)) (node (node (lf 1261056277933719577) (lf 9298122895628379537484) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4228341807) (lf 10335977580) (lf 4228341807) (lf 4228341807)) (lf 1827037) (lf 3539273)) (node (node (lf 125906229502117) (lf 1044916486538067976) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 108862791794726) (lf 57729259970569) (lf 57729259970569)) (lf 68727060930637) (lf 3391869)) (node (node (lf 103915460059301) (lf 882786900220870668) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972559) (lf 1125993375666749482) (lf 14966972559) (lf 14966972559)) (lf 113643749955258445145505848) (lf 783720904101576748))) (node (node (node (lf 918820095555379338) (lf 7526983236581629083676) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825541145) (lf 1044919785475604494) (lf 3825541145) (lf 3825541145)) (node (lf 121510733373595) (lf 1098971775352274986) (lf 121510733373595) (lf 121510733373595)) (lf 3359007)) (node (node (lf 981886983952629915) (lf 11408850977) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1056825) (lf 909820593149919274) (lf 1056825) (lf 1056825)) (lf 15638241477) (lf 3375457)) (node (node (lf 819750800901554310) (lf 738675010411200520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 111063828348996) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 954852740864573456)) (node (node (lf 11879702695) (lf 135249326424076) (lf 11879702695) (lf 11879702695)) (node (lf 1786070) (lf 1126027460527210600) (lf 1786070) (lf 1786070)) (lf 114248065300118170422165562) (lf 954858789453594670)))) (node (node (node (node (lf 40133852274697) (lf 981884785264377910) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686313) (lf 7231889365801174908940) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206549) (lf 7453367401470543560740) (lf 134705007206549) (lf 134705007206549)) (lf 2056439)) (node (node (lf 6420178585566483398790) (lf 6641611587432091074604) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015911211163) (lf 8560181040999756775438) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353243) (lf 9224471026222716846154) (lf 16980353243) (lf 16980353243)) (lf 3309867)) (node (node (lf 1288081174635479071) (lf 891806193365336106) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 125908377215173) (lf 1108013061615042664) (lf 125908377215173) (lf 125908377215173)) (lf 13282196226605860044840) (lf 3342701)) (node (node (lf 128105521160357) (lf 8560054936911655288840) (lf 128105521160357) (lf 128105521160357)) (node (lf 59929625469003) (lf 137454523727976) (lf 59929625469003) (lf 59929625469003)) (lf 13724936103172250681396) (lf 981874339434151964))) (node (node (node (lf 900812294652502150) (lf 981896879892283468) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4094074917) (lf 909804097791148044) (lf 4094074917) (lf 4094074917)) (node (lf 5973401673) (lf 9224480012531250675748) (lf 5973401673) (lf 5973401673)) (lf 3547567)) (node (node (lf 792721505079378060) (lf 9150485875051465343020) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12685107381) (lf 13557203018) (lf 12685107381) (lf 12685107381)) (lf 14967070935) (lf 3178821)) (node (node (lf 1351843) (lf 7231763262812585050120) (lf 1351843) (lf 1351843)) (node (lf 113812943986823) (lf 91270471270436) (lf 113812943986823) (lf 113812943986823)) (lf 8255283307) (lf 3375481)) (node (node (lf 8633913990596238000266) (lf 6051171644292049518604) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523106831) (lf 882796796765044774) (lf 44535523106831) (lf 44535523106831)) (lf 113038991888536552793096246) (lf 810740302842593320))) (node (node (node (lf 1207006483456327693) (lf 6420241635954756255760) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 135802102669479) (lf 107761669537806) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 882798992701292586) (lf 16711885001) (lf 16711885001)) (lf 3522833)) (node (node (lf 119307280490633) (lf 81373256753164) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228243487) (lf 765702106538917924) (lf 4228243487) (lf 4228243487)) (lf 1810593) (lf 3260747)) (node (node (lf 1026919682631049378) (lf 10335879176) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128106595147973) (lf 134151559610406) (lf 128106595147973) (lf 128106595147973)) (lf 13429788193594314408012) (lf 3539325)) (node (node (lf 6936768500368374268044) (lf 1098959682335047692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965263) (lf 107762475171908) (lf 7583965263) (lf 7583965263)) (lf 136905775554745) (lf 918828892922937388))) (node (node (node (lf 1171471) (lf 9297996768450533867548) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 7231862345302922264590) (lf 12416639145) (lf 12416639145)) (node (lf 14967070875) (lf 909834884116725828) (lf 14967070875) (lf 14967070875)) (lf 3522847)) (node (node (lf 1279055281669775372) (lf 13557309514) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1564849) (lf 891820488291565636) (lf 1564849) (lf 1564849)) (lf 15369543845) (lf 3490145)) (node (node (lf 22542605918217) (lf 1044919785072951304) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246156383649867) (lf 135253084520516) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 13577380161131920359472) (lf 774708756306296856)) (node (node (lf 11745452175) (lf 882790198755753996) (lf 11745452175) (lf 11745452175)) (node (lf 1531287651155116117) (lf 7231871364596804927524) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 139105067163867) (lf 837768497676632116))))) (node (node (node (node (node (lf 1335435) (lf 963869287243235380) (lf 1335435) (lf 1335435)) (node (lf 3288719401) (lf 7231862344203410636812) (lf 3288719401) (lf 3288719401)) (node (lf 14832804037) (lf 9076545771971115532324) (lf 14832804037) (lf 14832804037)) (lf 114852675792889672658288700)) (node (node (lf 1216014783430656015) (lf 9298140883638609985564) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622837) (lf 9076545759876487626766) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 1126007667170312260) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 121506572230805) (lf 16375881844) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515697) (lf 1107993270405742660) (lf 1515697) (lf 1515697)) (lf 7986798663) (lf 3228003)) (node (node (lf 57727112224777) (lf 7231862342004387381256) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398221003) (lf 134153707094086) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 8255348851) (lf 900809545872900120))) (node (node (node (lf 1188989886728962057) (lf 918836589504331834) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686353) (lf 9224137725765430362124) (lf 16174686353) (lf 16174686353)) (node (lf 1540295950055702615) (lf 891802893421166628) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 2023615)) (node (node (lf 7600842271574514024582) (lf 7600869300864496861228) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9224227824150619963546) (lf 9076842997451894620174) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16980353229) (lf 3227955)) (node (node (lf 999903581619609754) (lf 5239505895649074839560) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125358554316997) (lf 11007115300) (lf 125358554316997) (lf 125358554316997)) (lf 132506789388457) (lf 3482023)) (node (node (lf 8560081976655523119240) (lf 8560172030501967134728) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 121509793849541) (lf 137455329034356) (lf 121509793849541) (lf 121509793849541)) (lf 1135043461982748884) (lf 783715955963707422))) (node (node (node (lf 13624254603) (lf 1117005968225271886) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 9933275150) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385241) (lf 9076563787469136674854) (lf 5973385241) (lf 5973385241)) (lf 3178765)) (node (node (lf 98966516727957) (lf 9298077843139431333934) (lf 98966516727957) (lf 98966516727957)) (node (lf 12685058205) (lf 16778428538) (lf 12685058205) (lf 12685058205)) (lf 1827031) (lf 3342661)) (node (node (lf 1315079681447624741) (lf 9933225992) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117661167575174) (lf 127554355527716) (lf 117661167575174) (lf 117661167575174)) (lf 7181262891) (lf 3506553)) (node (node (lf 59926403964965) (lf 7453124193896525578252) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198023) (lf 1107976778133979174) (lf 13893198023) (lf 13893198023)) (lf 16577650871) (lf 927833893154439208))) (node (node (node (lf 112710479093899) (lf 7895981161854204739600) (lf 112710479093899) (lf 112710479093899)) (node (lf 135252682399910) (lf 134149948997646) (lf 135252682399910) (lf 135252682399910)) (node (lf 67626206978123) (lf 891806191956049962) (lf 67626206978123) (lf 67626206978123)) (lf 3522841)) (node (node (lf 7969822190145161560200) (lf 10805690382) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819292335) (lf 90169886474276) (lf 12819292335) (lf 12819292335)) (lf 942187) (lf 3457359)) (node (node (lf 1324114368627277863) (lf 108860778528776) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 128107668906181) (lf 111062083518506) (lf 128107668906181) (lf 128107668906181)) (lf 16175161519) (lf 774708755769425936)) (node (node (lf 1433647) (lf 93467883945996) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 1098987171065266246) (lf 7583965257) (lf 7583965257)) (lf 1121531563521802424) (lf 1116987276527599660)))) (node (node (node (node (lf 13355786375) (lf 1135006073083625524) (lf 13355786375) (lf 13355786375)) (node (lf 3288670225) (lf 738667311950757900) (lf 3288670225) (lf 3288670225)) (node (lf 14295802005) (lf 7453250307880231714852) (lf 14295802005) (lf 14295802005)) (lf 139105067049149)) (node (node (lf 87420906365063) (lf 7600833264370896437278) (lf 87420906365063) (lf 87420906365063)) (node (lf 9150418326558640242840) (lf 765690009226657806) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369941) (lf 9224281872839343685702) (lf 8389369941) (lf 8389369941)) (lf 3227943)) (node (node (lf 121506572181645) (lf 882795697723179044) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 108861584146502) (lf 1613893) (lf 1613893)) (lf 62129454243913) (lf 3178857)) (node (node (lf 128104447402149) (lf 7305658325498614562824) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053962173398212746) (lf 13556875338) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1007731) (lf 774708756574732316))) (node (node (node (lf 92919001391241) (lf 981886984287633466) (lf 92919001391241) (lf 92919001391241)) (node (lf 7718002741) (lf 882782500026875916) (lf 7718002741) (lf 7718002741)) (node (lf 14967038151) (lf 909817291930681380) (lf 14967038151) (lf 14967038151)) (lf 1056881)) (node (node (lf 82209907356971112272592904) (lf 8855247897879028072492) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094124077) (lf 9224480000436622770190) (lf 4094124077) (lf 4094124077)) (lf 1826911) (lf 3350935)) (node (node (lf 270365) (lf 6272523563778688778248) (lf 270365) (lf 270365)) (node (lf 56630687899719) (lf 13288816710) (lf 56630687899719) (lf 56630687899719)) (lf 132506789159081) (lf 3277173)) (node (node (lf 32438747504683) (lf 909801898767892488) (lf 32438747504683) (lf 32438747504683)) (node (lf 120960038027460) (lf 882795697253416996) (lf 120960038027460) (lf 120960038027460)) (lf 2023543) (lf 918823944785068062))) (node (node (node (lf 11476885643) (lf 1080983768276009050) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675520925844) (lf 891794099609845774) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14564384981) (lf 8560181054193896308774) (lf 14564384981) (lf 14564384981)) (lf 3211535)) (node (node (lf 116560313417877) (lf 9298077847537477845046) (lf 116560313417877) (lf 116560313417877)) (node (lf 16980091037) (lf 107762475499588) (lf 16980091037) (lf 16980091037)) (lf 1826975) (lf 3293511)) (node (node (lf 99517413531813) (lf 765693309640589320) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 137449960325156) (lf 40136939708425) (lf 40136939708425)) (lf 16846250187) (lf 3244411)) (node (node (lf 59926403915789) (lf 84672328597516) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 1044928582373933098) (lf 14966972615) (lf 14966972615)) (lf 66528440295481) (lf 1080956280485314600))) (node (node (node (lf 112711552868493) (lf 6862891440528599253016) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 765696608578125838) (lf 8120639543) (lf 8120639543)) (node (lf 16846135515) (lf 9002920928561263624234) (lf 16846135515) (lf 16846135515)) (lf 3473693)) (node (node (lf 120409073901723) (lf 1319066) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564847) (lf 1098969578476568614) (lf 1564847) (lf 1564847)) (lf 1925283) (lf 3539287)) (node (node (lf 819750800968704162) (lf 134149546344456) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1044945627757707400) (lf 135251339690026) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1925295) (lf 900809545336029200)) (node (node (lf 34637770711055) (lf 127552744914956) (lf 34637770711055) (lf 34637770711055)) (node (lf 14631485652) (lf 1126010967852793930) (lf 14631485652) (lf 14631485652)) (lf 68727731871803) (lf 837765199141748782)))) (node (node (node (node (lf 891803995215036551) (lf 927841589735833654) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11879702697) (lf 7305658327697637818380) (lf 11879702697) (lf 11879702697)) (node (lf 134704738771093) (lf 9076563786369625047076) (lf 134704738771093) (lf 134704738771093)) (lf 1139548161054572732)) (node (node (lf 96217938911367) (lf 8855211866882985787432) (lf 96217938911367) (lf 96217938911367)) (node (lf 8254906427) (lf 9076680867865308987406) (lf 8254906427) (lf 8254906427)) (node (lf 8389369885) (lf 9224416983027188301898) (lf 8389369885) (lf 8389369885)) (lf 3195179)) (node (node (lf 8117414157133615890572) (lf 891803990382395425) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 178126521434181) (lf 111060607402058) (lf 178126521434181) (lf 178126521434181)) (lf 66528037642281) (lf 3178861)) (node (node (lf 97318121808009) (lf 7231889363602151653384) (lf 97318121808009) (lf 97318121808009)) (node (lf 51132458688581) (lf 15570141288) (lf 51132458688581) (lf 51132458688581)) (lf 66528305913909) (lf 900809546141335580))) (node (node (node (lf 756688309946753158) (lf 954873083104755784) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 942139) (lf 8560181039900245147660) (lf 942139) (lf 942139)) (node (lf 1108007568621101254) (lf 9224416962136467374116) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3449251)) (node (node (lf 79724190736521) (lf 7896107278036934131756) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094009373) (lf 11409719338) (lf 4094009373) (lf 4094009373)) (lf 6376054863) (lf 3506497)) (node (node (lf 1319069) (lf 6051171642093026263048) (lf 1319069) (lf 1319069)) (node (lf 1468229559387750471) (lf 16375824500) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1117020815994978472) (lf 3252619)) (node (node (lf 6862972516324592599178) (lf 9224479997138087886856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120960037978252) (lf 1098968479367594020) (lf 120960037978252) (lf 120960037978252)) (lf 13798705064518622167126) (lf 1116982328389730334))) (node (node (node (lf 24740957921293) (lf 1135043456478969976) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655847) (lf 90169483231246) (lf 3825655847) (lf 3825655847)) (node (lf 14564368585) (lf 7305793452179133595690) (lf 14564368585) (lf 14564368585)) (lf 3440913)) (node (node (lf 10330573028833030774792) (lf 9298276018015710412876) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341791) (lf 134150754566260) (lf 4228341791) (lf 4228341791)) (lf 1827033) (lf 3162443)) (node (node (lf 810742502202319010) (lf 1098959682066612232) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99135754527527676485877768) (lf 111061815083046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68727060930605) (lf 3416479)) (node (node (lf 95119232770189) (lf 891794099475628044) (lf 95119232770189) (lf 95119232770189)) (node (lf 999912930287337614) (lf 891820488694218820) (lf 999912930287337614) (lf 999912930287337614)) (lf 113643749955257345633878072) (lf 810742501865848876))) (node (node (node (lf 918828891648401546) (lf 6641602571436743295004) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639529) (lf 84671925682190) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139035) (lf 1125993373519151146) (lf 138003542139035) (lf 138003542139035)) (lf 3440927)) (node (node (lf 981886983818403978) (lf 11409825834) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 96718788214909369626001440) (lf 93468421357610) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 15638241445) (lf 3408225)) (node (node (lf 1384489) (lf 765696608175472648) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 127556503011396) (lf 50033081294923) (lf 50033081294923)) (lf 13577380161132188991568) (lf 981874338628845584)) (node (node (lf 96218744414351) (lf 137448349712396) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 137449289236588) (lf 1744981) (lf 1744981)) (lf 16980599019) (lf 981880387217866798)))) (node (node (node (node (lf 40134926016521) (lf 1080963977066709046) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686289) (lf 7305676342096147333132) (lf 11879686289) (lf 11879686289)) (node (lf 134704470204565) (lf 8560172045895129923620) (lf 134704470204565) (lf 134704470204565)) (lf 16846348511)) (node (node (lf 7600770206283894702214) (lf 7600842279266732589100) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 138001260044443) (lf 8560199055398266290190) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853149) (lf 1126034055449444460) (lf 14832853149) (lf 14832853149)) (lf 3326251)) (node (node (lf 10551960982613844549646) (lf 909820591874850858) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 125908377247941) (lf 1126027460124557416) (lf 125908377247941) (lf 125908377247941)) (lf 13282160193960348811304) (lf 3285391)) (node (node (lf 128104447385737) (lf 765686710691774472) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710733) (lf 16375513196) (lf 59928551710733) (lf 59928551710733)) (lf 13724918087124272185396) (lf 1080953531236483100))) (node (node (node (lf 900812294652559497) (lf 1080976071694614604) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7852171301) (lf 9002920912068589207564) (lf 7852171301) (lf 7852171301)) (node (lf 8120901719) (lf 7231889380094826070054) (lf 8120901719) (lf 8120901719)) (lf 3178761)) (node (node (lf 792721505079378056) (lf 8043708252224643252268) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12685107373) (lf 15570468968) (lf 12685107373) (lf 12685107373)) (lf 14967070927) (lf 3195205)) (node (node (lf 1368227) (lf 7305550239107557474312) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 93469494558756) (lf 118210990497927) (lf 118210990497927)) (lf 7315742795) (lf 3408249)) (node (node (lf 8633913991695749628042) (lf 6124958620587021942796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43435743043599) (lf 891803996019802150) (lf 43435743043599) (lf 43435743043599)) (lf 13798700558169410289718) (lf 819747502097350696))) (node (node (node (lf 1207006484530069517) (lf 6641602564839673528336) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 104465954168998) (lf 108861181181966) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564270233) (lf 9002893906963499352106) (lf 14564270233) (lf 14564270233)) (lf 3375385)) (node (node (lf 828750302635262088) (lf 10805673996) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819325111) (lf 882795696850763812) (lf 12819325111) (lf 12819325111)) (lf 1777825) (lf 3293515)) (node (node (lf 1368103) (lf 90169080578056) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 135251071254566) (lf 110514274869385) (lf 110514274869385)) (lf 13429788193594314407980) (lf 3383707)) (node (node (lf 846773498580123812) (lf 1125981280099319820) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465169) (lf 1098986071553638468) (lf 5436465169) (lf 5436465169)) (lf 136905775456473) (lf 927836092177694764))) (node (node (node (lf 25840603766799) (lf 7822338307344378200092) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639129) (lf 8560027918612425900046) (lf 12416639129) (lf 12416639129)) (node (lf 16846119115) (lf 9002920942854914785348) (lf 16846119115) (lf 16846119115)) (lf 3178789)) (node (node (lf 1279072875734892573) (lf 15570108449) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1564833) (lf 909834886801080388) (lf 1564833) (lf 1564833)) (lf 1099005867796758692) (lf 3514795)) (node (node (lf 57727112241189) (lf 84671523029000) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246157188956235) (lf 137452107808836) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 111225898279994892218925104) (lf 783715955561054232)) (node (node (lf 12819226791) (lf 1044919785341386764) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262711230532) (lf 7305658340891777351716) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 16846119099) (lf 900818892459933748))))) (node (node (node (node (node (lf 10872766598) (lf 981883685752750132) (lf 10872766598) (lf 10872766598)) (node (lf 7583703087) (lf 7305649320498383061004) (lf 7583703087) (lf 7583703087)) (node (lf 16443482325) (lf 9224119724561060380708) (lf 16443482325) (lf 16443482325)) (lf 114852675792889672121417788)) (node (node (lf 1216014783430770703) (lf 6420241643651337650206) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416524441) (lf 7231889366900686536718) (lf 12416524441) (lf 12416524441)) (node (lf 6241869909) (lf 9224471022924181962820) (lf 6241869909) (lf 6241869909)) (lf 3326245)) (node (node (lf 103914386186381) (lf 16778535034) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515681) (lf 1126007668915257412) (lf 1515681) (lf 1515681)) (lf 7986798631) (lf 3260771)) (node (node (lf 97318121824421) (lf 7305649318299359805448) (lf 97318121824421) (lf 97318121824421)) (node (lf 981897982156300426) (lf 135253218738246) (lf 981897982156300426) (lf 981897982156300426)) (lf 958579) (lf 927831143637172248))) (node (node (node (lf 84122371432583) (lf 927843788759089210) (lf 84122371432583) (lf 84122371432583)) (node (lf 3959873589) (lf 7305793435686459179020) (lf 3959873589) (lf 3959873589)) (node (lf 14564384967) (lf 9076689887159191650340) (lf 14564384967) (lf 14564384967)) (lf 137455464071358)) (node (node (lf 9346855575561) (lf 7822230229749414133804) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126003273486385306) (lf 1125977980356362254) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 14832738461) (lf 3277107)) (node (node (lf 8191210140627843104910) (lf 666609719791681544) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 11141333030) (lf 1630279) (lf 1630279)) (lf 128108474212521) (lf 3506545)) (node (node (lf 8560118005452542083208) (lf 7453376393276635529224) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 112713566560397) (lf 137455463252086) (lf 112713566560397) (lf 112713566560397)) (lf 1135043461982748852) (lf 810737553727979550))) (node (node (node (lf 10403045515) (lf 1080980469741125716) (lf 10403045515) (lf 10403045515)) (node (lf 134702322458773) (lf 738671712278970382) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901705) (lf 7305793449980110340134) (lf 8120901705) (lf 8120901705)) (lf 3244301)) (node (node (lf 116558702772373) (lf 9298077846437966217268) (lf 116558702772373) (lf 116558702772373)) (node (lf 16980091061) (lf 90170289455140) (lf 16980091061) (lf 16980091061)) (lf 14967038111) (lf 3162439)) (node (node (lf 160531650773029) (lf 84672328564744) (lf 160531650773029) (lf 160531650773029)) (node (lf 117661570228358) (lf 11006738468) (lf 117661570228358) (lf 117661570228358)) (lf 2056427) (lf 3162491)) (node (node (lf 59926403964941) (lf 8559928838321111941132) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 1125991176643493926) (lf 113813078204559) (lf 113813078204559)) (lf 136356019486902) (lf 954855490918711336))) (node (node (node (lf 112711552835723) (lf 8043555114444149587984) (lf 112711552835723) (lf 112711552835723)) (node (lf 1515577) (lf 135249460641806) (lf 1515577) (lf 1515577)) (node (lf 67626341195851) (lf 9224263843047671382058) (lf 67626341195851) (lf 67626341195851)) (lf 3375389)) (node (node (lf 102815008792731) (lf 1319060) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292319) (lf 1098968478964940836) (lf 12819292319) (lf 12819292319)) (lf 194621209395302) (lf 3391829)) (node (node (lf 1324114369164148775) (lf 111059801817096) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 128106595131529) (lf 127554758180906) (lf 128106595131529) (lf 128106595131529)) (lf 1974479) (lf 783715955024183312)) (node (node (lf 26941189349415) (lf 107761535320076) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436416017) (lf 1126008768829538374) (lf 5436416017) (lf 5436416017)) (lf 1121531562716496056) (lf 1135001675037114412)))) (node (node (node (node (lf 11208351879) (lf 837769597188259894) (lf 11208351879) (lf 11208351879)) (node (lf 7583703081) (lf 9224110704167666089996) (lf 7583703081) (lf 7583703081)) (node (lf 16443416725) (lf 8560054952304818077732) (lf 16443416725) (lf 16443416725)) (lf 139104664395965)) (node (node (lf 96217938927759) (lf 8043555122140730982430) (lf 96217938927759) (lf 96217938927759)) (node (lf 1531963) (lf 9224137726864941989902) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 1126008766681940038) (lf 6241820701) (lf 6241820701)) (lf 3309863)) (node (node (lf 8117288054694580748428) (lf 1044925284308811812) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 1098987170662613062) (lf 46734412161093) (lf 46734412161093)) (lf 66527500755017) (lf 3211625)) (node (node (lf 128104984289447) (lf 8560036922513145774088) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 134153975529546) (lf 1679437) (lf 1679437)) (lf 2007157) (lf 783715955829489692))) (node (node (node (lf 110511187435657) (lf 1080966176089964602) (lf 110511187435657) (lf 110511187435657)) (node (lf 942133) (lf 9002893890470824935436) (lf 942133) (lf 942133)) (node (lf 16577716439) (lf 9076707901557701165092) (lf 16577716439) (lf 16577716439)) (lf 3252619)) (node (node (lf 82209907429036952849072140) (lf 9150395803058917769260) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124061) (lf 1261716) (lf 4094124061) (lf 4094124061)) (lf 6376087639) (lf 3375425)) (node (node (lf 270361) (lf 666610819303325704) (lf 270361) (lf 270361)) (node (lf 12027736550504854519879) (lf 13557252170) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 1117024664621449416) (lf 3309941)) (node (node (lf 1342130966160048171) (lf 9224281838754483224584) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 990904631520952460) (lf 891802896508174372) (lf 990904631520952460) (lf 990904631520952460)) (lf 66528440279095) (lf 927831144039825438))) (node (node (node (lf 13624369291) (lf 1135026963804553306) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476296204436) (lf 1107966881724022798) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564384969) (lf 9002902911963730853926) (lf 14564384969) (lf 14564384969)) (lf 3244303)) (node (node (lf 1253401) (lf 9298077849736501100602) (lf 1253401) (lf 1253401)) (node (lf 9298010295745849426076) (lf 108861987127366) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 761937) (lf 3342663)) (node (node (lf 125905692598437) (lf 882786899952435208) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 93469628776486) (lf 57729259986953) (lf 57729259986953)) (lf 16846250155) (lf 3277179)) (node (node (lf 97318390292645) (lf 738671712144752652) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439662223) (lf 93468824010794) (lf 122609439662223) (lf 122609439662223)) (lf 66528306077785) (lf 1116985077504344104))) (node (node (node (lf 112711552966797) (lf 6641602569237720039448) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 882790198889971726) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 9224281857446180896810) (lf 14832853147) (lf 14832853147)) (lf 3490077)) (node (node (lf 837756402579759242) (lf 11007172644) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564831) (lf 882798995385647146) (lf 1564831) (lf 1564831)) (lf 15705342114) (lf 3359067)) (node (node (lf 783718705347707014) (lf 135249057988616) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1044953874296258696) (lf 137450362978346) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1695919) (lf 918823943845543952)) (node (node (lf 11142112670088899641358) (lf 9396125708) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1753300) (lf 127553684471912) (lf 1753300) (lf 1753300)) (lf 13946297033705831350362) (lf 900815593925050414)))) (node (node (node (node (lf 1122313) (lf 954863187500105782) (lf 1122313) (lf 1122313)) (node (lf 11879702673) (lf 8560036924712169029644) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206597) (lf 9224137738959569895460) (lf 134705007206597) (lf 134705007206597)) (lf 139104999932092)) (node (node (lf 113810124955783) (lf 7896107275837910876200) (lf 113810124955783) (lf 113810124955783)) (node (lf 8254873643) (lf 9224254820455253835790) (lf 8254873643) (lf 8254873643)) (node (lf 14832853205) (lf 1098989367538319434) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 1302559) (lf 891803996489564198) (lf 1302559) (lf 1302559)) (node (lf 178126521466949) (lf 1098989369685868618) (lf 178126521466949) (lf 178126521466949)) (lf 62129453998121) (lf 3244397)) (node (node (lf 128104984289445) (lf 7305676339897124077576) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551710789) (lf 134155988795496) (lf 59928551710789) (lf 59928551710789)) (lf 68727329169461) (lf 918823944650850332))) (node (node (node (lf 900803498022609030) (lf 1080973872671359048) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1378164162030911540) (lf 891789699281633292) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 1777753) (lf 1125990074984267812) (lf 1777753) (lf 1777753)) (lf 3482023)) (node (node (lf 97316511015053) (lf 8043681230626878980140) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107757) (lf 13154549828) (lf 8389107757) (lf 8389107757)) (lf 6376054815) (lf 3522881)) (node (node (lf 1319065) (lf 6124958618387998687240) (lf 1319065) (lf 1319065)) (node (lf 1468229559387799623) (lf 16510042230) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 1117024664621220008) (lf 3277175)) (node (node (lf 8633913991695816810658) (lf 78074720927756) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1695823) (lf 1125990077131866148) (lf 1695823) (lf 1695823)) (lf 13798705064518622167094) (lf 774711505823563816))) (node (node (node (lf 42333143965709) (lf 7526956208386795044880) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228309031) (lf 91268994875406) (lf 4228309031) (lf 4228309031)) (node (lf 16711885013) (lf 7453367404769078444074) (lf 16711885013) (lf 16711885013)) (lf 3457297)) (node (node (lf 10330573028833030774792) (lf 10805641224) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228309039) (lf 137449289449594) (lf 4228309039) (lf 4228309039)) (lf 1826977) (lf 3195211)) (node (node (lf 1026915284316102818) (lf 1107966881321369608) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135754527527676485861384) (lf 127554489745446) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 62129722466349) (lf 3473789)) (node (node (lf 103915460059277) (lf 909808497985142796) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465229) (lf 909834887203733572) (lf 5436465229) (lf 5436465229)) (lf 136905775554793) (lf 837764099630121004))) (node (node (node (lf 918828892453707914) (lf 9297933718055750565916) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639513) (lf 6125057700878335901710) (lf 8120639513) (lf 8120639513)) (node (lf 14967070923) (lf 9224471008630530801706) (lf 14967070923) (lf 14967070923)) (lf 3473695)) (node (node (lf 981886983952621706) (lf 13154656324) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564861) (lf 1098971777499824170) (lf 1564861) (lf 1564861)) (lf 16443547845) (lf 3440993)) (node (node (lf 26940786663461) (lf 882790198487318536) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829174317131) (lf 13154222148) (lf 58829174317131) (lf 58829174317131)) (lf 13577380161132188991536) (lf 734173610880778264)) (node (node (lf 11745452199) (lf 738675010679635980) (lf 11745452199) (lf 11745452199)) (node (lf 64327403610181) (lf 1126034057596977268) (lf 64327403610181) (lf 64327403610181)) (lf 16980599003) (lf 1116988376039227438)))) (node (node (node (node (lf 40134926082057) (lf 1116992774085738550) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686381) (lf 7453250294686092181516) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834291348) (lf 882795694166409252) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2056415)) (node (node (lf 7600842263877932630150) (lf 6862999537914772619308) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855787295844155546) (lf 909805197302775822) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832804045) (lf 1126035154961088620) (lf 14832804045) (lf 14832804045)) (lf 3359023)) (node (node (lf 105014032031887) (lf 1044942876494856260) (lf 105014032031887) (lf 105014032031887)) (node (lf 116561924391109) (lf 134150351650924) (lf 116561924391109) (lf 116561924391109)) (lf 13282196222757367775272) (lf 3375473)) (node (node (lf 128105521160329) (lf 9076563770976462258184) (lf 128105521160329) (lf 128105521160329)) (node (lf 59929625468997) (lf 16509747308) (lf 59929625468997) (lf 59929625468997)) (lf 13724936101522781667380) (lf 1116982328255512604))) (node (node (node (lf 9597722763) (lf 1117004868713644108) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299813) (lf 1044912086612508684) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973401625) (lf 7453250308979743342630) (lf 5973401625) (lf 5973401625)) (lf 3211529)) (node (node (lf 792721505079361672) (lf 9298113870836938735660) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12685107357) (lf 1212524) (lf 12685107357) (lf 12685107357)) (lf 1827035) (lf 3227973)) (node (node (lf 1400995) (lf 8559928836122088685576) (lf 1400995) (lf 1400995)) (node (lf 118211393151111) (lf 107763145932836) (lf 118211393151111) (lf 118211393151111)) (lf 7315742763) (lf 3424633)) (node (node (lf 1417261) (lf 6272532573176966791180) (lf 1417261) (lf 1417261)) (node (lf 52232104534031) (lf 1044926383350677542) (lf 52232104534031) (lf 52232104534031)) (lf 16712130775) (lf 837761900606865448))) (node (node (node (lf 1207006484530167821) (lf 6862963493724590800912) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1107989974287311014) (lf 111060204470286) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711884953) (lf 9076680883258471776298) (lf 16711884953) (lf 16711884953)) (lf 3408153)) (node (node (lf 972865490711117960) (lf 738678858970333196) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325103) (lf 891802896105521188) (lf 12819325103) (lf 12819325103)) (lf 122060556402848) (lf 3342667)) (node (node (lf 30239724216359) (lf 91268592222216) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906183) (lf 137450094542886) (lf 128107668906183) (lf 128107668906183)) (lf 13429734148749316948012) (lf 734170311808974864)) (node (node (lf 792728653582860428) (lf 10335911948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448841) (lf 1126007669317910596) (lf 5436448841) (lf 5436448841)) (lf 136905775456441) (lf 954857689941966892))) (node (node (node (lf 43432789811215) (lf 9298077833243826683932) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622839) (lf 738668411462385678) (lf 16711622839) (lf 16711622839)) (node (lf 14698504347) (lf 9224281871739832057924) (lf 14698504347) (lf 14698504347)) (lf 3195173)) (node (node (lf 10478164998020239958028) (lf 15570575464) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548473) (lf 1044942875622441028) (lf 1548473) (lf 1548473)) (lf 7986815079) (lf 3539297)) (node (node (lf 31338833174537) (lf 1125984578365767688) (lf 31338833174537) (lf 31338833174537)) (node (lf 1486246157188972619) (lf 111063962566726) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16175145137) (lf 810737553325326360)) (node (node (lf 11745419407) (lf 84671791464460) (lf 11745419407) (lf 11745419407)) (node (lf 14564368581) (lf 7453232293481722200100) (lf 14564368581) (lf 14564368581)) (lf 1135045110511911098) (lf 918833290969448500))))))
set_option maxRecDepth 524288 in
private def p25198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x462058c13101610476095811c9a7312f469c4def8a1205a26dfc1391b7d34f609d8d3c9b4b04c46d240fd891203f22bec62d0af902fe09c80be817304e405c40bd827202f2088c135022102ee09c80ba821f04d40874113826a044a094c133025104960998124836f04fc0db41b5827e06d26f6c54506f9328e3168ca281cb04dc07240df826e037a070c13701c105be09e816e82e304f40b84173827a05ca0b6c13d02d9055e09d815682b304ec0ac4155827605520adc13b02b5049e0998126837704fc0dd41bd827e06f20dcc13f037136f609c8dbc80df0b240374d1180a234426f5c6010bfd34be2b983b70ae11ade17a84d11a5e1ada6f4c15f028d1abe35782f49bcf0bd435c86b69bcb0f446f1c011068d37860be81669bbf15042a1853b18d537761cb8312997f04fc65f4dab8b16373234fc75d0d3d345633e81468e031c042734cb9827e01246d546318c620dfc2318cb907e51b7668a86dc9973108465c4ddb999e0dfa6b2cd65066537666b183128ca31bc43284dd78b9616ea6eac18102cd374e23f838c8e6f1c7439b474f8e3a1d3a6e8c00d000d32c66588cfe9b9f07140d84dcd872e339a6a7c14b0cfb139c6a7867c9b97329c35e4dc98d760c5a6e3c47f07e51c1e38384e69b8b33b40b3470b8e16139a381c70309cd370e1c78ce49a37151468d4cb786960c4a369c4e7196e0cca06bc12d04e6035a332c0d706aa1b4c3324dc18b4613ba6dfc21d017536f611280bc9b77126426f457b8c5a15ea6dcc2070af1045609a81149b6f0ae43034db58ce619726b9c4f31ae536ce22783a38986137a157c30f07be0e8a07ec12d055e03f26d8c43f01a536be09682b500aa03fa6d6c40f07e1195e13b844b09a2195c0694dab83ea06f26d4c043000d369e1d3804500e5196e32d86d38d721b4a358c48f0d61196639386fd0cb1369610883e9015d368e23f838a9b4313c427746cd89f21b326cfc35d0641362e09782770896034c6c585d49b3b125415c860901fa19ee3ac866f8dfa19ba31dc63b0cf5366e27b84ee99a7011c6694d99881a0c92334c12d0cd1365e2218d95825a09dc334c0d70cd203f26c9c4fb0645364609680fc9aff012c00346b1825e35fa330c7410cc1198e35882f48c6b04bc31a4639889604bc3a286390cc6034a374c6390dd1363e2a4838c9b1b09dc2e880d71b171d146c4c6fd0cc535ae0258d6a9b0f04ec0034d85857203fa6c1c42107dd35862c98d608caf19843a086f68c6f18dc32b46738eba19ca6c0c051000d35fe06b866901fd1cce3a587329afb094c2de406180c2001a6bdc045000d35e609d84f902b135de06185a49aeb35541894d7386ce0c826aacd55029132fe0248cbe9ae3002c0034d6f996e139a656c4e7195a0dea6b6c3131aaa051a334c6690eaa197a391c6370e4535ae00780069ad3013c00346358166195431a866101a9359e19a8d65862a358e66386c68afb08441f4857c9ac30acc3044d5f8e7a1d4e3aa87529abb32c40d84d5b862e35663628d578d0e052a34ec69d02cd355634286c38de21b0a6a9c63b0cc9354618986bb89ce1aec6a7c7490e01353602480069a9701340034d49854203da6a3c041000d18f63a4863c9a8b011c0034d438992137a6a0c52b0bd134fe24484af1a5934de69a8d369a5b349407f43fd89a234b41fe416b85ca05aa652c30505f2329269ec4f502b134ee24b8499064934e61c083d49a6734cc26f4d3782e6068269ac13b027a0682699c35907a934c602080709a5f18ec37f416b82d6097239fc6350e7d349626886690eaa1bd207dcd2501f501be09a84a700de044a696c6f50dcf1d5437346fb8c721bec268433b86760052695c4f3064534a62a784ee9a4f0b0c12540dd826e0372091c1330245349633782f50c721ad2691c4a50c31348609d82410312056268fc0c5019a116468c4d1d8a8a14f457a4d1b86f6336e66d81b081c704dc22e80e29a3304dc0714d178a7e30b268ac6f10ea11a2e273868b02c9344e65386d68d1b152c277464f8d1a1cd43274d118aa20e32687c54709dd34363aa86688d6718b42bd82f50e461c943594d0b8c5218b42ae4d09881a0fc23a6c7350e99341e1ad83409a0b010c0ea80709a0713e427746eb8eba1baa371c71f0eba1b8a680c6930e2b1d2438a46cd848e056a34bc6f10d9918be317869699ff07ac0d9469d99d61a22319c6330d3933f634e83130c661b1267dc54506fe336c0d94cf9999e0cca348c6330d2133de34883370c661b3a326c74b0c9933d61de853d19bf337c27346d98e6a1b62343c6330d0d33ce0e28cf1829633be675869299db139c345c68b0e961c0a675c7490cf919163a4864499d310340664ce78a7a3396318837c995b32b436c46a78e3a1a9a671c0b50012338601f809e99bf1c2466c837e99bb33241894cdb8d36336637886dc99af0e5c1be46318dba139c318870899ab00fc669c011000d334619b8ccf8d921b5a666c39719970df418b8cc98daa331e3a486ba998b00fc05a809e998705d40b24cc1807e32fe0048006997b00fc0034cbb872e0c5a65cc4e7066e32de38186c98e961b2234bc697036132be2738caf036532d639a86969967142465547058e0a139a658c4e7195f1a5c656c7350e0932ae0b48ca98d2a329e3a5868a994b04f409f820099470f9410785170af5) (q (ReplayFast.packedGroup 6 0x24661f985070842312a34fc54703ca2464231837f076e15c434f831f07fe160418489148d3f1604184869f1229246628383f3084237a248ac46d08f2137a197c3f3098a394c26f4145838a0d444898705196a06bc0f281b1051e1c0467587030e66139c34b870d0db2151c71d8e3d028a31246238a131c2a262c48a846306ea17fc300855d07e610842da8513065d245638286d906fe33d41db8cc5150105160e289130e0a1b642a38cb50e1a38ec1c781af03ca06c4147814506420c7c27b840507fe24542ff861f1cd524561ff84050a8e118c23c837f076e15c426f83090b011abe1848303026a04e40ee8078828b151c48987050e1a32d436c8e3b072607140d881af05a60794147870119d61c0c39984e70d2e05142b885730b02187c2ae83090c0217fc23684df0d3f0ffc2e6c44f07dd05161a485471a160dcc1db837f08c617fc30f860107aa157403d820703de1a7c38f857b07e6108419785b5122a173428a86af04760512489c50509fe31321a8c3511a4a2464489869b196a3364382850716a213cc1ad8343076e362a489c1c50362244c28387030e66312e12c85bc92270a3c21684270a8e312c489842d084e34ac1f58405081617fc735c6190606137a625c42d084e151c1ad8913922639b248cc3511a4a312c1a1844f1ce232d4382850709fe39bc48c842d1cd539c61a88d2518960d0c2278547038a06c40d7828f03ca15c42c0861f061239b626f846d0bfe12841f84c4b876e0ce42618c4b0d3632d466c870506f639bc1c784271ce1312e2618339076e151c0e281b1051e109c7368e6f0e061ccc2de85b504b231242e58c4a9cdf141c27f8c489cdb07140d8828f1cda0dec1bf838f08c617fc3008e710e0a1c0c380870d0e6633ac2ae85bd0b6a09640a385151cdd39c628384ff1cdf246426f8405063d39b636c87050a0e13fc48c8e6b89be11b4729c40507e10d460e28347068a0edc1a88e531cd50d461a3837306a20edc38286d91ccd34960e284211a4a394c1a38345076e39ae1af83631cd61a6c66c8e669cd706c40d7828f0a8e0f341e88dff1226137c23683ed094217fa6ffc50703d61c0449d8ceb1cad312e625891309be11b46ff4e6988160fba733c37f1a67118c1f94d25838a0dcc21083510e0a32d40d8870119d608ac0a543518a0e13fc1a38345123231241e683d11a6611b420283ec83e70d44692418f83e6063c0b74e49838a37cc1bd83b71c06094c2f585471c161a040a3814b02ea05bc0f281af0d261c542af85610ae6083c1ed82b30b7215ec2c98e489ccb03c409a810909bd1946328869a9cc717942984e138e0a384c3804e6186ce34aa72fc4f306b60c8272ec31300ba192c3624e5b8c6606ba72cc35d0645395e0bd81469c77071471d46798cf20bd272ac7330b7938fe0f581689bd337a42de490986ca13cc72285ff000a0c9471f84a11212137a729c35b068939466b78334989f391c6274e4f872e32b2726c6bb1bb9362e6c5837a9c97328c724c6050ea61c82723c23d0295391627984ee9c870e5c1898e419c161afa664ccc906f538fe2ff80f5026a12a426f4e3d838e0e7471dcdeb1c73118c1be4e37869e0cd26f5c1b10ac20a3c6f54e3586923772719c17502ad38c61a989789c5f172c2ce4cd1877a33441bd4e2d848606246bc4e2b89f6056a714c45f0195389e122815a9c4b06241304e238e7a1d4c302418783e6061c0b74e2187560c9270fc23902a93876053805c9c2b071470a4e1b94d634b45d74e198446160270bc1af03ca385a697c37b1a5e157a70bc0131afb35f40b94e15830a051a709ccb519d63782708c6490d35383e0ff816e9c1b0d0c1a483129c1732d436c870d1c1306bc1bd855f03ca34ba703c2cb0c31380e0b9817103ca05d47014e0586920edc1a14e03835e380667781469bff182c2ff4699835e157c0f285730ae116e62b881e5035e16e439b86989bfb1a1434d8de09bf70e5c6fcccdd06f537de0e283971be60dea6fac6bf0e1a15826f9c6d50dbe33ac6f8c6331bc3051c0d78dd382ea07940b74db98b9636de38187330b7536c62a38d029b3b18042b9855a9b2f071c1ce85609b1b0dec1a48d8b871e0c82681c13b1a053616020810101e935861ae800d006d34fe1ce837a9a5b0ef419b475d820203323aac5790def1c8c37b4665889219923a5c12d1a5903ee09680fa8e9304b469f47418a06378232bc12f0cad1cd63158d8c82d709ec0b546b1888a1ac2396c48f1b2d1ca60968d9c8e4b013c6e940d7888a035a38ec62d1b711c5e3158d8a8dfb04bc6d842af89160aba378c6291b6d1ae63158d608d5b04b46c245d58c5617522e9c62b0ba503fe09680fe815704c405540ad826202b22e8c62b0ba102ce09880b2815f04c405745778c5a15da2bac62d0ae9034e09780d281a304bc06840d5825e0352302c6290c09182631486088c0f18a430345798c5a15e2338c6b90ce119e637e86788d571ab4355464b8d5a192a321c6ad0c85192637886488c831bc432046e58e4a1b92350c7250d411b463a086d08dc31d5437046ef8eba1bba387c71d0e591c3639a87168c8f1cd432347098e961c3a31fc74b0c7d1bfe3a487288df31d2438644e78e12139a268c6ff09a11bde37c84d08deb1bdc26846f38dea134235ac6f309a10bd635a82f4823704ac08d41198256) (ReplayFast.packedGroup 6 0x113430f84348a4f149c1f945b9838a0e5c72083168a4f14140e2813d0a8e13bc2798df30a4d157628281c51be6151c09e84ef09e60fc4293c46309020df41cb8bd487271a4c6758e46830716b402f83190a8e04f46d081c503060d0c1a284271c0609fc1c9819104c31884130439b858e18621c9c16f031f15ac29b418380be071418c813d0a8e13bc6d08df30b5a24ec497823f031e0d2429388e302de05c40f28253035e1a4c675871506320d7c02f8547027a13bc279818311b108fe23183eb06fe0edc1a34183838a051c0c1814b00be04f42a384ef0632148c1af8da109e6142c0d583f3084210b419c85b916f208fc2c985610aba365c1cd83930af61c9c33780ff10ee128c250888106ea221243bc4df060604d40ee861910ed236646c891507e6253c216840909bd24ee1b1819306860d140b78171084e15ac29b827f84fe1792497c1c51be624bc0e28e03027a151c277835f0a4e05bc0fe83f1122a0c1c130492f86860edc484cd8b06fd0c662a3805f038a17ac2d68319001e004c005890905a61c142738701196a1b64386869719d638ec1c7892f18f238544d1869f127531e6548869f18f124be34b8a81081a35b470a892f0d3e25426b6c69714c21a7c5c04a8187e20fbc18f84791501242628284ff17010c6602f81c51c260c6402f8547038a141427f890918f237cc1cb8e0b06fa1afc18b83f5090e0fbc2108e48921313fc282831900be07146f989091ada0c7c1c7837d1b17118c1f84d6d881a2c2a48fc38f1c7124262a3813d09de16b418d83f108f22a041f7431980be071418c87050e0632d436c87331c2e10841a3890906890c6602f813d0a8e13bc27f831909fa247c1a488e316e934961db833906fe0dc4231845507d9247e0e28df306860d141db83cd084e37dc1bf891f08c6137c691c40707e1238e0e28e42863304f42a384ef038a06ac6f9831906860edc1bd838f073a348a18cc1ab06b20c6418d83f108c624546f686af073a238a691c5bd0d5e238a685c34d1bb933160b7852d0ae1328e1a481751ad923861de88e08b6f05cc12985b684cb18bc340426384ca0be413148e19b1a0cca02fc8e10a0e1c1436c805f072e0df4231850709ce1b0c48c405f80be2cfc470805f0a0e1c1465a86d90e1a313c3818cc504b2237c651842107de0fcc1ff8914998b096428381ab0e0a1b643818ca308420fbc1f983ff08c637b41c786af1229328e2838e54989f151c71e4c4b872e2ef638284e70db22646361897786fa249e231891987e2245e1fa83169223102c1914909876e0ce473348e180be2cea3a0ce4f09ce0edc3618e0c8e3f12041f846e988120fc22dec343079a0c7c20283ff09bd0cbe1f783f1084e245202fc5eb038a017c16984ff0bd607141cb832f0d0a1a043618cd9196a1c34189831706f60df40d7855f07b212c424382070af61c7c3778468865f07141cb814b028e0cbc34d86930d86336438a8313062e0df42b0855f0882121c2cb8ca307f61ba4393432f838a052c11581b085a70e5c38284e70e021b6438686c319d60df42b0855f06260c5c0a58147090e0acc2cb8e4a85231a6c0a2c6c319b20c4c702837a80bf07140a287410522141c38287010c8e32d436c870d19d606c40d782d303d6079c02f85bd065e002452d432f8a0e1c046758e5712c50a460a28741065e000c1488ceb0e0214141ee8c46852305143a0832f05211d0647081c50a0e1c1465a81af03d61c0c653890900121d0453049098a0e07143808ceb1cae1c0c65389690e8309643a048e1865e244c3808ceb09ce1a5c48988e100122d4c34f8a5691c3257c70a8b568d3f0ef467a86b3066d0cbe00181c500220034197869f0a0e1c1465a81af07ba37fa34fc32f16a20f762a38e44865f071419785070e0a1c0465a8ceb035e395c1a8c1eb12610cbe1978ceb06a21c02197c32f189238544c5435189fe2d5a197c1c50a8e366c19784ff1c2a1c0c4c887330b96252c2068d830b690cbe7238c50828b0d440a283dd0d0a1a046758cd9196a1c3438085050a0e311c48b854709e638ec1c7832507fe0cba1eec145038a0f7428387050c8e32d436c870d036206bc16981e700be16f434f46b3884234ca34fc5070e0a191c36c870d038a32d40d881af05a6079c02f81eb03ca1c0c3998e571232118c240837f076e33144bb45bd89e6071472b81ab0a8e38ec1c78d7306420c941b2840d124e1abc197c915065d0f761a881450523142c0e283dd1222311c2a385050e0a1c0c65a86d90e1a1ccc0d881af1c760a3c16983930d3e0fcc2ff84210c0216d42de855d04da081c14886b28d3f12045dd43dd89e607142a384ef000a0f7438d87150c661c040d88505051e24245de848101ea0fc42ff82cd0816348a1eec1c507ba1a7c65a87050a0a24241c7837d08c623841f8490989e60c94470c40b189d1a7e1ee84f30a8e06ac71d8e3d071e0c841928365080a187c26f86af11c10f762798547038a1b7c36c86330e0a06c4282828f177a12046f5861f071e242419041458d3e051202fc1c5073a017c02e8d97028e0dec2af812d05720f740be81790d652a0622784348d3f07142838705196a06bc0f581e50e0233ac38187330e1a1b642a38e3b1c7a0e3c34f8a8108c612041bf83b7189633165378cc513f5312e0e28e5712ed2a0628387030e66))) (q (q (ReplayFast.packedGroup 6 0x168c2318ded0aae156428d88d911090c461cb837d08c617fc30083110ab5168e27f85cb0b450c4627f83f307e210841fa85b50a260c422d1c5ff0c0216d42cc855d8842107e1fa83ec873728bc6a38bdc84c310840a8c48107e502a60548507016e1c0c653850704b205a2054c0b7121a017c0a8839701521c147278cb50db21c340d9837d189e118c1db8547072e0a3c2ff86010ab615cc2b8813b04c20ef42d1890f03fe29ca054c151072e151c05b85050736071c0d78e431c160a4434d869312321afc48989211246192466c8715062e07fc18e837b06fa157c2208487153602a410884b10dee15ea1cdc151072e017c48680b70aba0e6c34d8cd9132109861cb8547051e17fc30082610ac10e6e28281af036609860df828f0a8e340c1308a35142e07fc0fe89fd090217fc1f983f10c3e109c25081290c32107c08180f284c304ec6a38bbf17c20a3c1cb85471a06098436a837b06fa0edc2318347068617fc1f88427094218641cd841f05fe0b340aa80c50316038a130ccc70ade38d41a14151921a2dd205bc0b702a207ac27f87050db2139c361892f04c10cbe0df8e3284c3017c09d890d09fe1c1436c8cb50e1a313c1308a6f197a27ea0a8c05f121a13fc6d887050db232d43868c4f09ce1b0c0f28547027606ac0a8832f072e393c121837d076e118c2b886210ae6156c30085ff123e04ec6a28d4712ee24940c5816e865f13fc381873304c216dc5dd82619a8a351c4e0415183ca017c48684ff1b62098438286d9196a1c3462787030e66151c09d81ab02a20e5c727837d076e0ef423185710c4215cc2ad86010bfe0cbc6a3891f853e1a7e1808580865f13fc51c832f1429054627f87050db232d43868c4f0e061ccc273869700be04ec34f81510b6f16dc2e58bdc8d3f351c34f8a2684c313fc38286d9196a1c3462787030e6624342a3805f0276098449d83971c9e38241be83b7037e118c2b883471346187c213858102aa0c041828309123d25de6a28d47137924ee5098d471775054634f8c46816f02dc48681eb00be141c3828cb50db21c3462784e70d8604ec0a8892f872e25da2d1cd451a8e271a0a8ca2b197a2a4205bc15100be151c48681e51b62168c3828cb50db21c3462787030e6604ec05b8d7d08421c1436c893b072e34cc1be40b79892313450b8e4f077a0edc541857119c202dc2c045a38e061ccc27386c30e0a1c3436c8261189231441cb8e4f076e15c41a383430ae610841a4855b0b6a1644188426182de35f40c589a3084234941a2415183ca168c0df81c700be04ec2a384ef04c20544497491f89be1ba4126426182aa04ec2d6891f02e6062413049a39c3215c249dca2b1a8e2f6248cc6930e2a1a6c66c8d2e8b470794486805f0a8e16b4310855d073a382c35f85a31cde2efc24089188abb017c09d855d125f05bc48fcbbf1a8e285a2aec62100be16b448f855d177d247e09d8d470aba285a487ca831a8a2efa486c05f0276151c27d84ee91c717dc1f848df8586084c18548d982ea387a442c5cb0b3522063828703196a329c0d781bf1986055a43bc4db026a04e41d680728e831c1427386d90d2e2382357ca6f069a24ca34cc3bd06f516f61a6897a8b7306340b745a382de1576712817284870d4c6ee419b8336090c6bc45278daa331c65d4525837e055a18ec1c700b90c6627a819d06c614ca169c1c71c3908fe72d86de83070e5c3a0405f8306017c2d6823f001e004c005831909ce1a5c36182d316821a7c53d8d0b12690b4e27386970e0a1b64169840d15be1a7c52342d387e2247c540423f847e017c0c182d306320c7223cc5250ae10c7627386c3063a0fd465d8b3e863b1c0c39984e70d2e1c1436c83f107de118c210837d1afa0e5c0ff8c190d3e29ea18cc50516810b4e11f805f027a151c0c18e4505a61c142738cb50db21c3434b8c4f0632103418e432f8b9616da18ecadf139e1a7c65e8a468633017c09e8547030608fc72282d30e061ccc27383f107de12042108d7d03fe1a5c70d42d38a0a13fc611423f80be060c169870509ce1b643618319047e0c741fa8cbb0ab90c761f8847908c6335a11fc05f027a151c277831909fa0b4c38187330e0a1b6465a8183063a168c11f85ff07e60a3c21081b303ca35f218ec7050db20fc4231848106fa0e5c5d6431980be04f42a384ef05a61c1465a86d90e1a313c0c181ab065e0c7418d83190b790cbe1f8846306fa0e3c19783198d5e237a169c05f027a151c0c183191b42149c1fa855d072e0c5c14886bf0db208fc1bd83f3076e109c1a18cc503ca06cc14785ff09420b4c18186188abb151c09e8e45121a2b74204840305a5149e02f83190a8e04f4722818307e20fbc231846d084e11e41cb837d0daa331c18983490686060c4778d4288f32434197431989fe017c09e854709de060c23c84fd0632103c571447989fe243c23c831d063616f223cc4ff0633243c19742d3922a137c21683f28307071402f813d0bd616b42a384ef063213cc0c1800f0026149c16987050db211e443b83f308c612041bf8bd5077a29ba23cc52709ce1a5c1f8847909021a7c53745278a8e16b4282847907ea21dc2dc83f309022f5223cc547038a0dcc1f88463090211e41ea8bd5072e37b436a86df0e2a18cc34c418380be0c640e281831c2616b42ae852710ef) (ReplayFast.packedGroup 6 0x17e29e805e8e6b14f46cb46578c56195a108c12f0e6902be10880ae9d8b04ec76c4e1f856e387a719c53d1c65270627f89c08e5318a439446e788961b9a0d3c4951d8906960d3830503490d961b28ed09e0b09f407041f583ea3a0271ac54d1c6939de27a8e769c8301247204e17838e385a724c4f51c913c0e2a2837a9e03142419a46f1892a1bc2356c4950d5935061448d409daf0bbc76b4eb785de3ada758ce431d6109fe228827e9a5f01346974ea785c63a9a366c13b0d993bfe1a983149ddf0b2c25086168cb30bec182825c815f0fa405786591ddd3bf622385130ba53bee10982009df3081c2bd4ef7860a0c0412446e784ee174a32fc6e70cbd3bd6022838a9dbb012476e4ef388620fca778c3cb1b1d3bbe10885788eab08441f487549ddb102c1f84eeb826604d407988ec9427162c50948b1803622c2774c19d02ad3b9e27885d70a5d3b9627885d70a611ac613786b09d8f14ec7634ee383ca026a711ce230ba9153e2a785fe998718ac13b844b1986174a33cc26b0cf20472770c50902cd39461a58e509dbf00ec05e4417843a02fa208c411082e137a6e7c53f1b9d3b762a581fb03793b6e27282649b3313ec6cc49bd86ba26f276cc13f03be1f6a76bc4cd0c4d3b561ac83229c7337dc1f98e3907e13b4e270831306ee0cca768c3ff1a553b3e0c685329d9b235c0bd88ee9d97175c2d34ec9800613ba763c6030b0a16de2db856099b737b42a28cda948f291c6c846638cc2198a762c2b90c093b0e2788ec18bae14d275fc3b701391c46140827902e1028e1a985cb062a1c4428f40a18142000405141e386c600341a141df83be0c040f14e5d8732397275ec03b089e137a75dc21107d215ea75cc07d05b6047275bc4cd02513a8622a844d06891c4636187109b270ce47508321093e364a75ac3470ae2151c70d4e0f801e383a759c54907960e22755c63d004507f6005818b142a247c0c3815903fa3aac46f4eb18316002c27a85b902b22854757c17105ca09e446f4ead89f60562755c00b1d5609f40b84eab817600d274ac49b0c2d38160ea81b90376381474a4ea9842e024c05d4ea7897e17f43134ea589923a8e17486269d4336cc2618d93089a137a6ddc4bb1b753a7e1cc83129d2b07545408e891d2a056a74ec04d03753a5e00081bb0372055c0ad8e8f05763a5a74ac2bb1d293a6e2a581b89d33154460c81b91d2f0b7c74ac21506153a4e25381149d23128c08a4e8f82b60a040ab4e8d83320562745c35306253a260ea8a810502056a743c01306853a1605380229d07062c73c4e81801e07fc0b94e7f821601da73ec49f09bd39ee1228e0c9cf3055c16181589cef06340ab4e6b869a0c4a65cc4bd09860fca0fac04903ea003c2a58e6b197139d625f86269ce711f41f94e7183ee06e2737c54b037539b60c989189b77113c6dd4e67802605bc73381bc9cd705bc733c1b905ba09ec7254e5b898e04a271dc4cd1c76395617081289c77152c0fb84cd1c7606f4173804d024d30662a88c189c97086c15e830a9c93063429a4e43827204dc005818b0069390609c813303ea026a71ec2a101dd38ee0fb81bd000205ca71cc44d074538d623e838a9c670e5c1bd40ed85c21304076812484ff170c13f4e2588a2179a70fc49500b2156407f867b0c0d386e26282e90b8a189a70bc53f035d384e11280be8e27060428f871302cd148e291856509dd148e29185809c1b042c0624e0b838e0c7470881ae9c1311f41f84e05808606e416f81ba9c0312746ffc4a307e137de24c849f07e137ae03b8073043a02f26f4c4d9021a0aa620482a7819a031c1418d1884a30a9c17b82a8849f094417f824e9bb30e3c1db83889baf28ac2cd426584ca052a68acd150e3536a6361872e9aab355418a4da38fa21f342aa87b69b1b12040784d7d838e346a431c88b10c635b603f807d047d34ce05a80369a5f153c14e81ba8e8709dc22585d30af61c8c3a14d2983020592692c13f1b51345631981b09a1714240b24cf9852e32ba670c58909cd25de2a7897680eb010c03a465b86f6336434243558cb60d5266bc3991959331613a85d499871cfc37a4cbd802605c263cc041020201da628c517028d313e28083328da70d2c3694c4d80a206ec1c5828f08c617ca623c4eb000d19460278da2810f06cc3288086983301440dd4bd9808a0e9c1c44921877a24825eac1ff123d2efe20683ee975b004c1a24a8183aa055a53dc11501dd29be09f8d28948f199c51cc673023528d60048d448d1b04fc3464a2b8dfe1c02513c2970365285e0068038942b062c0ab423f8a8a08fa389c6910e2508fe11f837a942713fc38249fd827a13ba4fdcd59062527062c18dd6937b00341a249a39c0206c22bec57d0cb236924c8c6bb062925de026829d037924ee34e814692471c0c384851e924333e41bd491f83162466005816e9227070c68a490f9bb20cca369c5010da5043e0878113058a032a486c45908a60fba47fc4970905236616481e09103004c0b946f788aa11341a045b78e1a1c122dac217017d168e47f830a8a370fd46c5439b83d62202188c421016f0fd41f740a980be04ec2a380a909ea13ba054c0b7121a02a402f854709fe1c1436c87030e121ccc38086ff196a06bc0d9828f0a361c3462784e70d8604ec68183110735146e0df84ff0b96)) (q (ReplayFast.packedGroup 6 0x114241501b8b8e189a1aac447003a14641aa80b0a03313041f9501786520f0a3bdc77b000d405609e825c8ef71dec0d6877ca0271e0c003501189f6055a3d5c7ab000d403615f829e80d701ac8064d5f9abe17520cac1cf032a055a46cc21b11b138e60a4822902cd1c76391871c9af306346bc41f9892e38e20f8c1f903e10e8e79683a2870312641c084829f33026c7cc809ea01f1334092500d894e044a6a5c13f1a95402e11280baa0130fbc27b8dba9a7b063469e43a3889a0e8a6acc317039a3562803c497089a12ec26f4dbb9b760c8a714ce290b5140161cc837ca00714d429782231a69030e2d385a50b8e0b1413c80c3049140061288fff85420b840784ffd8a020cd26ddc3251b760fc27fdc4bf07e53fe613d81a09fef13ac14082850a693fd63fe88010652201273ec3230642113473e4f6b9ed637727f9c0ef098203d27f8c13d169d35c609e8d709fdf091c6bc493b8a0624ea7f6c1011eb53c461d08f108cf30b6433c40a389fe028a098c62d0261382e29f8e0a9fbb141c7ee418b8016062a71ac54d1c693b2e2788eca9bab140c6ea4fd589e23f527e4c53f1f9107fe00781fe9e97010c7a54f43827a3d0a720c3db1df134ce0048d3283eb07d40078e409fd734640654f579eae14d27f4c10101dd3f9e141824a9b0304fc6c04fe5878a0d0a49dc17d12753f8e1e283469fc3113c1b54fdf8472033c06545b989ea16e2702c0431c093aa60098ea88a6f097413d85369d53078c1b181931d5135ae09e8d6a9bc70f1c6f14fdd84b238fa7edc44d0b8d17c631485f09fb315242774fd78e9e1a0a7eac5d70b493d4e29d8f529fa73f4c646854518cd3f4e2a1854118c53b060ba8ec09d5305bc75480389fa315142a08b6e9f9f09ec12f4fcd807600dc11081a29f973f246ef8c749f93150c2a28c989f8f0e640e18cda9f8b0e644f74fc38b162d727c3c21d1ecd3bbe11e8f069c8708e47c34e2783a6389a0c5ce43031538be0fb854b1c5d3a062eb85a89c0b3a047024eb5883616aa741c3a10ac128560ea815a923f16a477785a68e230a6c0da418b9d06247c0c58a1502e2056410982e50e220c2a757c3d103c516e62dc818d02b23abc0ab48df8e22237a702c54b1c093a060ea8f5e83ff0f440ff8eb51d013f062d585a5050a38927dfc54d09dd3ef62818b529f7714f46664de18a7e37827dccb9509ea2d1a7dbcb9d09f22d1a7bcc3a1039a3de27dacb5b09e22d5a7d9c2bb04993ebe2a28faf1bf93ec60e281ae8a4f149c71940e185fe03827d7c39702890f3e1e784de9f5b0f341a34de1838a37827d5c53d0a7e2bca628ccc706261c546758c508cf7181433d86ac831f063c78d4ddb85ca0802696c3bd1bb634b27d4c4d502513e9e0c98e0e9f4b3e9427a84f9172d3e965a284f116913e8e5ca84f117393e862808f889f3f071c0d84f9d838e3e2a7cdcb3509e22cc26abc1cd1aad3e6626581249f2f278427d89e69f2b27c427b89e69f133e243804f93843e16027c8c3a1196d3e3e11e8af69423310c0e68a109f1b180c5cd4f8b8a7e06c20aac1a902a93e266638cb69f0f18047a64f858a7e150c61b4f8397a614ec5e74dfd838a37f27c0cb7909e62e5a0ccc199048205527bfc17d1dc13df61a5898888f313a40ff84791c1d3dee2c5858d18753c5e0c28f1699470d341994035806e328c01a4f7989ce1c1438086c30e1a33ac62883129c6f140471b4c018a12140460040dd81ba00d2628cc510abd3dde1a4831e9eeb07dc0b940dd81ba038422e80389aab0fd46aa4f73897a23fa7b8c349076e3a1a0c7c01303c6064c48c817104fe063a552c34908422eb2542ca850a0e140c5524a85950613fc5424f6f815e14727b6c101018d3dae29e86ba9ed313ac6e84f5d9eba092a7b3c2c303b93d9612582c5018d3d8e14184531a313d8635d8efe951f2a3c551854315153d7e09a813900e13cce1a58f329ebb0c0416282c31eb702f40384f598576092a7abc17502913d5616182bb18313ca61258283018d3c9e793853d1e513d4e30185f29ea315042914f4f821a031a7a6c14b0ac21c3434041f183e20c2a7a5c10b03ae01c27a4c4271d420fba726c53d069a39321d1c3a307193d1e02080f49e8b0ca452e4f438016351a7a0c10d01993cfe09b813501893cf624f849907d9063e19c818e9e77109c1af8bac9e731b1418b4f3782ea094c0b64f3589361842799c34d127d3c4e789814a9e6307dc0b74f2f869a0c52796c497093e0e2a06cc0d900753cae2a2837e9e5315145464f27953e14fc5454f25884e0fba791c35f1c7312fc26f4e3588fa38d471c838c9e43115c1f74f1f892e137a78ec54109cd3c6e006836306893c6621883ee9e2f05242ca851e9e2b1b0c66c892f8a7a24ba789c1bf18f13c4630185609e1f14f46254a8f8a8215145474f0d8a7a0e5c6e44f0b8a020d2c4c84f099e12150429d8a9e9e132a8c29e8aa69e0f0a5c6e74ed9852e06c26e7c1c519e2373a768c42104a63a662e485c687530ea426f4e519a32038c22983409be715141cd4679825e19e2626c55118991d562708df2826304c43aa45238a02394210cc2190a4502a629e80a89c9f14f47274e6580823992332c12f0cc9330e0978cc283fb390c0fe4d9389f6364a389c5030e25399e0288e989c5f399c44048858b0622126cbc5831c5d) (ReplayFast.packedGroup 6 0x1654560408f817a023c0488093110d023e446808f1139033e21b83e905e6005c06788c110c218b405e80bf00a61d2c25b84b5111e024445e40cf802e10dc09784af019e1d2426880530ce202fc07e88b110bd033e00b80cf0c5a230c45c8457003e006c064889510d223ac7a3866285e710dc0978423095e199426882f30cd119963388d5301fa0354137889e884710dc455826f0cd10fa621b812f0c5609dc1f480d51b1219843a286f5095e22dc46085131dfa108c33243e98c5617242108437002e0fa4029874b0e9212dc25a888f10c222f404880bc87d3005c05f886507d2218424484af0cae22ec00d886a90c322dc00d886687d322d445c83e910c122d600d83e510d1219645a801b10c925561808305049900d62068034922b12f424b890787fe105a482c1c31c8d240e0e1814a91f703c415f82a091f314046b348f7992e08f461648f5929208f44aa48f1936208f44c448ef8986224a476c3ef1ee60fca030c00d02763ba40ce806111d30d8c50b48e79f921dee6ef8fcb0a7a31ba043c1eb010d06b60d690130e2e20c20d6c8e70ef606b438b87e491cf1df438b87f6806b00d41f748e58a0233d246fc50919ee342a46ec181014500d601a8dba91af00d446f41f1806a07c2449c0351cf9104e01a8412911700d480f43a3806a0e8a43bc035201121ce01a90068b7300d42dc4863806a38ba1e7c035079d216e01a8e34875300d41d44859806a3c8a208c0350821215e01a8ebc8f5b00d46c9464f806a399a2d1c0351c95151e01a8e9689bf00d448a44db806a36ca26bc0351a85105e01a84de861700d418541f9806a07e21c1c035068e12f41f78f491e3d0de629d86030b0a1c1c3a785ee8613012c778430780da105a181c4ff1b910bf629e8cac854b11ec1f9429f8862054209cc5851ea504de0258eb2826b0e646f6406787ea332a01ac03500ce241420588f8806b21cc47d803511ee0e5c4814035806a21cc47d413383ee3a6a01ac067120a04e409a837306f221dc01a813300f20a7c2a38136853f00147af413789b6366c1d64133826e0a9401a837306f221dc47a8067120a04e409984db11ca151c14f813d1b360ebc431429f91ca0dcc1bc887711ea04e4099830905fa23c410081eb10b635b44434137826e0504152837306f221dc18384db06120a7c007800911e2068476683b3112504de1b9837910ee019c09b8904853f0de447a813902660a7c77584631bda1b7c31988ed1952011c771429f827204cc18182fd051e0a7c68d80471d7d0a9646e837911ea0dcc43b8067120a070c09bc8ef0d9a239a01ac37906060bf401a82a11dd500d61bc8373054a23d443b84d7027204cc09a84db026e118c6f686d50dbe191431985a301de40b4000901d11ca23741c181c31952387402e88d71ada020401a888b111a23dc6b08d388707019c48288ef0706239a2d1c30305fa0a821bcc64f06f20df436a868d12060de41b98067120a0c1c09c81350606136c18482fd09e213e427b85a311de23dc1d68c51037e073403c88dc8c9f118c81288ec86f314f44814067860e04e409a83030b1e36a41bc88dd00ce3414125406786f223740338045027204d443b807909b61eb432783ac8f5b0de446e8067008223a2033c139026a019c7af8da711ed0de61bc88e511da3cfc23180471b52163c1838133026a0c0c09b824d018e40bc3278d8d07ea23ec47b9035120d0de681b903106f21eb40298da9047204e409a84db026e031c2c388ed081a40ac47b88fb075e0efc1dc839910b2215c18b86c10e1e167c2ce84950cad40de1fa88f886f336a42c78307060609341bc88eca06b0e642a08cca86f340ac47c83f506f21b546639035062e103447b5035a06a23ea1bcc8fb06f240d61ce890291f304d409b88f8a0671b7c78148f9818e239a3d6c135026e40c406387ad10e740ac47647ada062103447d83f500a6136c47b83af07320c5c35f8cb50db223b405388d7026604d41bc83bd00fe020447c87ad10e6374402a804d195223d21bcc3791e06118c81288f4a06336a42c7830706060932815c133026a40aa816c133026a40b2817c47f1e7d40b602380eea05711fc02780f09b4f369c43b4db59b6a0462814c53d1a7d059e28381669e7f04cc09a8f3e921f243c67f4edb83863b6a033c139026a3d7c0338072a04f08e41478236a04b04cc09a804d01e1193e09a8137081a031a0b2c0850c9e05927f2c35b1a5536e627f8db89e7f011c0784e3d8026361a6d4cf3f11cd32a62a281ae8e27172c389490f995238fa43bd02510ee0a9409d854709de054c79f88e8854b135c18184db05fa0a9243bc303061221dc02081e090ef04cc09a830305fa363471e42a5854a120c77544dd869a14244874383848e3cfa033c067026604d418182fd070621dc77584dd1b1a0a7a26eceeb09ba135c099830305fa36a243bc30d10ee11fc474438380ce40941868877070604ec79f815309dd39960098fe48707137426b813306060bf41c1854d1cc94096181830903b939967758da99cca0a9201ac139026e00d2209c4130832137a6cbcda91b2d408e1449021843606a26bfc0091afd359e1a58d669c4b118c6d645e78bce389479046138c263a5469186168cc7088405f414d829a053c2d540d1825609ac33180d09dd313d4774501f889a128426f501d8082)))) (q (q (ReplayFast.packedGroup 6 0x121409e813b05fe068c285852b0a5a1e7c3ca844707c21e84250860f0c090f8613886b90b26357a144c0550f2205dc3d082b30f3a021c242813d0276181c24f879705120f8418082ff0346142c37885748c0f13ac2d58605819a045a144c0550f2205dc3d082b30f3a021c2428289018a033420d8287092e1e6c30284730f2617b411e8c9c8c0b1e5c1f087a109da17ac2ff860705c6182c3ab42898f3a1e5c1f080550f2205dc3d082b3010e121427584ed022e163c2d585a70c12125c14487570c0a17fc171860b8616085438e878e8c0b125c00284730aef03d4569408782ee021a149c2cb04ff04ec09f821f03b905de250812789360fc208fc60b022f08f458f40ab847a2c8a043c055090a0014276813f024e09fc796849f092e0a4c147811f101a1e443dd87ff100e0ae4096817702f205ec0be857704a211cc07882bd022e01dc3ea88e7038628ec07f83750cda021c40086370156272404887688aef01544068629090a17ac30387570eb61c8c6f381e90fd215a42bb8808823f0a4c13f849f023e050c332878d0c0a1f9a378c7210ea608f43044665800a04ec09f82bd042601cc2aac21d03b911ce002813f20010a4e13f812700aa0a4c3dd811f847a047a149c17902ee01542428555101a1e443fd82b9052611ca2aac55510661e4c302c23d0e511556002849701ea13b42ff823d052e2fdc20d8ad688e718a40968860887334346c8427f80aa11cc13f823d100509fe2398055019a13ac2d58127090a08f440687910f760ae42c8817902f6202c2aa87f904fe201421c805509b212143348f050efd15560bc8177025a0ae4314825710c111ce02a80cd09d616ac58f447183862862221c0550ffe203415c84850bd6387c37887d50eb2084c337805301fd0bce23784aa824f015409e812715d50b461c981b084d3101c2d541278812033202acdf700a9047e3e887290f15015613486f5024e199411c84eb000a0c94255807705e6047c3ed87e70f1a1f5c02a80570eca0b4422185530fc60894434444385a204fc221839908e231ac2398bce88e30a5c5fa84731931110e09f886685a311c423a82d117b60e645f442d187420e745eb4055824e1bd408f87e704d21e3415c82f30fae19943ed84eb000a01dc255832500aa163c24282d10bd619ea168c2b9090a21943f280ff0cde1d6414b8604852b0a5c500411f85e613ac09386f5000a09a403b866509560c9408f87a1108220cc02c8295084611cc1684423827604fc21181c514360e5c50f4423940a0e5c50442d1827604fc3a589f6852b219423a884c823f09a402a858f08461e5c39482d105e6108c1348797090a199437a8055000a049c03b84eb056e18a42d284d3027604fc2aa883d052a0a140e681c70ede089480585811756175c077811f0c4d0a5641287d9052e20943ec82950f2e04b4002813b027e3fc450181c90e9603fc077866f1dae0bd42e082551025108e37a82690cca12ac236848500aa163c15b85590c121d6433786650dea09a4002812700ee13ac25582f3064a110c432842308e62132221c79300b203fa179c6f504d21994255813f05a211bc12842d18dea1994134846d095509a6332820880ab199402a8209893a0fc202ac13b049e1bd433284ed018e0a0c12582bb00aa11b42ff405585e61fd409d8665049e031c141824b05760aac18082f70dea049c24284eb04d234ec710884f0fc220b431482090eea01546d788650cde1f643ac874884d337dc2214209825a121409e80bf005a09743e5881b04120b44134886185ea19bc6c8444385e604ec332824f018e0a0c12582bb05561bd40938005027e12ac03b88610886221c4358059039a071c4208c130c06305a435c48501fe1f64337875910d5221e4198559104921ae242874910820a5c3f2c13f14360e5c50f847313f11d2630187488fb304ec09f8a0f038a28923a4c13f0c0a0a5c511444390c2049c37a800500ee0bcc09d8665049e031c141824b05560c0411c84850fb61f9c3ef85530fc61604285886901fe19ac39f886b061e1f643a485290f6e1f942218591198921ae5178603146121a63ed813b027e015c1d0839d0eca02ec09b8c7f18ae3c1c60d4861824e001403b82f30276199412780c70506092c15d8301027e21843ed87df0fae219402b8765017e00bc3ec830f10cf321414b8c5a90c3049c37a800500ee199443084aa90cb04fc521829714410bce3fa86f5024e00143c6879b093201dc179886188de213609d813f0e962eca3fac6651b151bd624d86f48f671e6418787968e971d2c0e681c3179d1d2e4ff81c513f11d260198d348d5b0e5c4e9428580aa015c3ed4127827604fc1428127094a12a43a542858586199409d813f049e349c18282831e9e076a093c6651b16049c14284a709321e6a142c13b0586199427585a5050a0924109810d0e91049e2c780f9024e213c24c8749042704ec09f81de824f03e443082c309a6001409d813f0d5a19b433781df1ece18dc3ac874905f60874109821f034e12643ba87f5109a17ac6d282a100f601f407a81270f65218609f80530276077a42fc01701a91d2e0ef8749800a04ec09f80731f0e01da37ac13b0dd2348c12746658276101c204824e884704ec09f8423038612be635839918b5108e60f839918590fa609d8ef685e71e842ac8796825f) (q (ReplayFast.packedGroup 6 0x4f47e74285800a04fc12882df11f509a62628ffa8477100c1f7422585d2097a092c44d0e3e049210dc81906522042104c4c3082d077e2168fac838310b420b41a788aa17320bbc1eb015d049e42a884b0b2a203208fc0db018d02ae3e687cf0a261f02043c21b1a69016642283291071015602a8087027604fc02c840915b5016608f8055010e04ec02c840915c90166055805909da001402a8f2d093e021c09d81c7024e1f6c20c839d15c1049e055805909da001402a8f2d093e021c09d81c70fb60e841ce8c1a823f001402a849f094602ac02c80770812047a055c055092e102400284a301ea021c09d8ac680b30154251849f0cc90156093813b00aa13ac2d58087169202ac02c8087027e0fc4237846d04a2069c41985971051047e043813b139d02ae02a8087027604fc56d820901990166043805509d60014276813b027e05dc055828900b2129c24e84a30ffe0c941c58c09072e303202cc17701560154043813b027e01640668ada80b305dc0558055092e01640e040ab81560824055811f03be11b405583f083bf04fc128846f07e1047e02a80870ff6047c236846f034f0a5c09d8bb6823f01543fd880d010e0014276813b100e03d42ff85ed176d02ae0438055000a13b409d8497094601643fd80f50bfe0a5c5db405980aa203402a84a30f22127c3ff8087000a04ec33287d500ee156402c8a0c810f015400284ed027604fc04380ab0476047c0e287d503be069c24b849f09463cb43ff8073043a077415e87fb01ea17fc14b8bed072e2f7c20c8ad6834f02ac02a822509d604fc09d80870156015411d811f038a1f540ef8e21100616ac029880d09b2121409e838f0aa6202410f858103ba142c15582c9057a1e443fd829701fe19ac33786d10eb2069c2c8880b1a8214a43dd87fd061e11041ef835702f60bcc5dd423b8156021c02a84eb000a13b409d813f094a126c25083e10ffe0e2c19281df0faa0734211411f8156015408f82259bee1ffa08fc0550156203404384eb027604fc2a9855910121f5410f858103ba0b2415e81c1092e34ec2d58803044a0c3c3fe85291016164408f422598ba180c2368c608157021c02a84eb027e08f4055823b0572089413483750b560a142088a2286eb1024134c2b901560154275813f04d23e3a15cc23b0156021c02a813f094a128425483e1019a10444e8423b8156015400284ed027e08ec252849b094212a41c580cd15e508ee055823d00aa13ac00284ed027e089411d8f2d071616ac24e80cd1f1d08ee02a84eb027e2bcc75a8c6c844b02ac02a84eb027e129c24f80cd0b563e3a055cdf7010e071411e805509d608941f0837504760c942d5828516060e5c1f8846319b60a5c56a8475015508ee1ba8087044a0f84029853f047608f42428005027604fc1fa8497094601dc039821d03ba0af420383970572210433d8796880f101c00284a3092e03d411e840517b90dd6112823d000a13b409d813f06ea125c2518f2d00ee01cc10e81dd057a03d42038bea86eb08941f0823d00aa13ac27685ab050a2c5c2358ef4850b01547a04225810e071411e805509d60014276813b027e077c76284730fce154c3f18375044a0c942d5841b074231f41428b028837015400284ed147a276c142c38b093a0332112cec5000a13b47968225061a0e84221841b1479089609f813b03be128c3c684ed000a3cb4762841d050a1d941128e130b0235cc221841b18f9107651e8a29083a275a1bac13f0276021c0ef81c51d8a11cc3f385530fc608f402a8411072e12bc24b87e106ea159c3ee44af89d60c942d58a2e88e7021c02a84eb000a13b424d84a109520e2c19280cd08861044356444393ae0e8457e4411839a0e7476243e1800a04ec09f84a900ee01cc1658554857307141cb8cbb108220ec35f85ed0c5d021e15c84090572021c144813f080e3e3a15cc087057204fc57a42b9810e0a2402a84eb027e033425485ab047a31ca144c05509d60014276813f05120ae4066810d094e12743ff8325071612bc51042b9851204fc1f8846f15950a2602a8005027e127c25084a3092e1ffc3c881c107c21f5403b805914410706403880d000a13b409f87fb0bfe03d42f68bd2823f04fc2378bd0810f380402a84eb000a04ec09f808702ee0a2408f80cd1006070410d81df03ba388417f82bd1a6a104424c87ff00e600c43fe830f1601070602a8289023e03343ea81c31bee001403b89d8823f047c0bb80550512203415c8485000a13b4796849f092e1ffc403841107c21f5403b81c3038228ec1ba880101fe19b43918405145a159c1c8857910111046403880d000a13b43fd85ff01ea17b45fa43e1857a110c2394295827604fc15e81da8513015414480c502ee021c269800509da04ec09f8607022e3cb424f849708220a5403b821b03ba0af42bb428982ee021c02a84d309d6001427683e10b56106c2088f2d093e0a2414acb01162a0a544ec43e182ee021c02a84d3000a13b409d8607022e3cb424f8413051208f447b8c8314820a560e183991d890a26143800500ee01cc10d802d1a69047e0438055090a1e44144811f0f420a54285852b0a5a1e7c3ca844707c10a560438e190511047e04382890aea01543c88005093612842528293019a01dc3c6811f038611cc07a82950f2515d611180550f22) (ReplayFast.packedGroup 6 0x2cc23183f508760ff421c8acd15ae39cc7dd8ad0887702cc55f83f3016613dc29d843b08fe2adc1f783f507e6118c0598ccd157510ee0598aae8873118c0a8847f160e3eec58c43fd95a6054459043d989ae0d1a1e1c4bd1a720c7c1ea83ef08d6136a1d1c3f305e30e8c1f842df873a3b1a16ac2ef201d0b2e1ec86f48067165401942c187b6390437183c2842f085c05d42718546094416f81b8825b0e2c559412385da189a08dc2fb0c4d03f630180f38a7a071c14b8d150e69038e227841681af0b742d140cf89ca138c66840b3881e0fba047c441061e0ff2019c2710ba900be16582c7059a21d401784891156123c45387d5060207e422a845708b22284457886f006622b42c0856301ad00ce17b82cb058e0b3443a8489115612fc2fb86270b5a123c45384cf0faa144c3a18207113615b46e08f34805f0b3416582c710ea0b0444f82ff005e228401980e3016622b408d808f082e1284307849b0bd222ac457851301fa03cc452408f85960b1c01788a1016622b41f28033059a21d416082ab06020bdc26c808f08a2117c454886f019e17dc31385d90c21023e16582c7086e00bc45080b3115a0f9401980e3059a21d409682f7115e144c04786fb0d6a1d1439386ef0246189c2d6857b05e2174a091c2cb058e17ac2fb84691155023e16582c7005e228405988ad115e144c091803301c60b3443a82c105560c0417b8d831152114c43782d50bee22ac258808e85ab189c2d682d482470b2c163802f114202cc45683e500660bdc44584570246116445488af0bee21bc28986270b5a1d0c6618207096a226c2b788a487c7177420b42d58dce10e439e411b805e02cc01982f702360b5428582cb058e22ac07ec2cb058e00bc45080b3115a0f9416688750582227c2b7889b1df21c9c33780fc811f229c21b889f10ea22ac45088ad07ca04b443780cf01fa22a43368d0d08a21c8c37988af1d763be4259872d10ba005c047412385960b1c01788a1016622b41f28033059a21d416082ab0602222c09142d585960b1c01788a1016622b41f2803301c60b3443a82c1113e0aac18082f7114a046c45580f30942222c20b812391521164067886e8237126c2fb86271dce1842079c8a708820f9409680f2816700cc07182cb058e00bc45082cd10ea04b43ea82c1113e0c0405988af088e158c2b388a507b2160406b88ab01e712c4268867101f9035e24d85f71b421842059c30101661602064cd5301a502ce01982cb058e1f5418080c905ee035c05940e3858e0b2c3ea830105ee18b431588ad115e02cc064869f01af177431385f509dd0326290858081670bfc20b860f0bd2158c29084ee80670b1c16582c1113e0b3443a84d5095a134c01788a1025a00cc42e84cd111202cc06b80e309a20f6406440e3858e0b2c16082cd09aa134c45084d7097e131445280f311520ca41a0890a81af0b2c163843b098a22a2059c2ab060219c431d80ff00ae014c03d80ba80670b1c16582c1059a21d415580331b2101e62a283028067135426980b2805f0b3416582c710ea0b041558033005e217403c8d91082e02ce05984cd111201fc064c4d7114902ce3338673113e12b402b84cd111101e616382cb08ba21bc22d88af04ee113c45482cd10ea0aac03c8d9080631984069402f859a0b2c163887505560c04017886f006210dc22d844f115e22a413b8d95002e02fc02980ff00f319ac03bc6610df900c616382cb005e21bc01982cd05820aac180841700f202ec05f807b002e00c4448827310ea19a46c8843f0cce22a4339807680f300cc20b82c705961f540298079005602d46a382cb058e0aac166887505ee03fc33386730166048c44440b3895a0b2c16082c7023501e60198417095a0b1c16582cd10ea0b0444f82ab060202f403c808d11120b545234079807e1f540034077895a227c263888900af0b5408e402f85fe00bc0714033859a0b2c163887505fe0aac18084d9094a1834250849b1b2219ac3368d0d0cc218dc0198057005e0334072405790ea229c4378057017e02f401f807680af005c01880d7112100ce43a88a31156229c096807910ba015c1f18033019221bc4e689dd11b61114379846713ae1524328403381c6005c01980b3041a224208dc89f05aa046a390c26b01a91c7624f84168517117c14585e48deb12d480b46f18dea1bc463281cd14391bd66128a07038e302a378c1c5038628da368c42f07e51ae615d82df06150b96009816f197a3ab480882e511ad1ab602688628cf73d8c063465580263cec0efc1df082d18be0e387350c1717b40d84609881621da2bac13d0aea181e303895e8aeb04ec2ba87f88847116c20b40198032108c3af460784b225ba302c0550c0a09a420b460588a23c822e6c673023915e62639018816302c432a866101a915de5c7823d168515d64ae823d12d9155602a852b898a105a294cffb082d12be02a84d689530d5c1a6834f16e912165a5823d174511d600d87c088e704f409d896912ba05f44af4443830a2d5a211c01d0f09107656c818115c5106e0be898b0696263220cc17d129510464c38f7d1309101e3e287c106521f2200cc019003e1db21f0c13d027e3fc414b89928717096456143758f7a007c408435796e22e041a9896485e705ec4a24225827a09ec11242bd80aa0ae622984168513))) (q (q (ReplayFast.packedGroup 6 0x3e82267c397124112c61a981851ae9112e34b86c30666376418941318d1e1a2434b86410d861be41998ffd0046009418983150a3e147425a844b091604c2130c26107fa0bc425884cf0cd214ec2cd853b1f56153c58c459b9a1212045c944cf85e209845b944b184c20bc42588b7309e62e2a258c2f104c20ff42cd8b7309f62e3c2bb8b8d157612c4684840d09020fbc5c984cf0af5166e33482f104c22aec17882610b3634245b9459b85e209842cd83ef081a2dca2cdc2f104c22dcc21084810a020bc413083fd09f62e3c2bb8b4309622e4c38084e70c0633ac37f86970b3617640a4466985e209845c642f188fe0bc41f9454f8e3e1204697829d080a381c2a746378b1a161c64344cf8c06122627f8a2b11090bf628083bd05f909861fe84e904c23e0424484f309f62af45a28b95081a342411e871f08c62e6c7838b67009a133c0a581bf039a06ec4f6829901d63ca43ae44cf8c0614f42c386810e9a17ba244c3fd04c23e042c38373156e2dd427a8b77167e14f411e848916f6133c0a58ceb0e0214142838b7116a2183632a85f588de1ba2267cb77037e07344f38c791bee0eb2244c3fd04c23e042c38ab716ea2ddc27a8b3f047a12242178429099e17d41f844cf87fa09847c08587156e2dd45bb84f5167e08f4244843116e20fd4267861b16f9133e1fe82611f02161c5ba8b7709ea2cfc11e853d09d2180c783859f16c21cc4387804d0d0e1c1c0a58509037e39c45a844898a7a05441f983ef16fa118c1fa86030b3e1cbc3988cd90d0e0df40a5838f073a06fc63c89e684c31224267826116ee18dc5c1426187fa133c244826116f218dc5c242618a7a0ff426784b10912183427d8b7104c213fc2818b7b0baa2d42130c7010e061c1437f87330e9a09845bd843102a20fcc5be846306f109862e5866907ea16742cc82290c0616ec1308b7c8cd30fbc1f8871f0842118c5be89c104623d4a306c50b07fa13f43068b410c6f1034684862d87de11ec23785948c1b14f411e860d0e02353c67581cd038a05240be81850c5a18dc009863b801a257a31bc4eb1a8e001c02689e48c5b2d4c4f48f4312c9183611e84e909fe140c3068b53081a342438f846317123c1c5b1804d03ee06e40de81bf051e052c7eb8f528c1b18345ae860f881a3c62306c0131a123d2423d85f588de105a267c48907fa2adc55c8ac109f6161c5588abf047a14f426784ff0a0617a65618ab30bab10c42c7c0130a230e0c1f944cf8e02353c67581cd0292272c0c280411ed22512244c3fd0a02122455b8ac109f6161c5588abf047a14f43808d4f19d607340a489cb02fa06140208ab31ae22512244c3fd096212245bb8501081a34241f7871f08c610845d0854109ce339434b838f1eee3ff2258c58d0b0e2de45d2840d0e3d122629e850109d6139c34b8cd90912133c4f38d3f09620ef42318a5b07e6351421080091ffa0d3c4b144cf8962118c68444b1891214f4280870119d613ac4728ce5073a3e547cb89b7047a05246a2817d030a0024007892a8913140429e87050e9a139c34b83fd09d6040424484fb081a34243ae80c708c60a0c6728d27071e31e2244c1011a8e01045bc848907e603c46c28421098e3ff42fa8e548913010429e850108c612044728ce516fa296c1c78f5300e60a3c04680ee87fb13ac2c784f707fa108424484cf0a2217542f4853d156e36b4207846309022df42c684b116e2140469684e719ca296c34b839d1ffa3e542fac34f1982258a258c53d09d610c45bd84ff19ca0e742588f948bd30ff42ea82f10a2213dc5b945d98a323ff22eac51109ee2caa288c4cf09120ff421085110baa0e5c29e8441155e2cb46d6843108c62cdc1be86d91425175628884cf09120ff42108aaf165e36b423b846b08fa2ce42d18b2d0b2b109c20b4511899e12241fe842105e214442ca834b1ffa1b1c663831507ea1c7c5c985a38b1a14ec29145958a220ff417884cf091215ec27f858b16fe0bc427c84eb15762d0c6d6840f09022e4c29d8f79096227aa2bdcb910adb10c45bf4511899e12241fe8421072e14442c6858b088215b42188ab90ac62e222b6cba70ac62b0a220c34b088232da2b1c40f0e3d144629e84210a463c3c29e839709f213fc281856308622d0455c8b531b5a118c1be86d519d6331c121831312ca14447a18147039a27a22b1c53d072e2d2c5c38b5d00261ab40a28dfd16d9133e24483fd09e213e427b858f099e10c45ba8abd1f362d145cc8dad05e2162c2318b8b072e14f46e6837d0a0e33645ab80131bfa14863568b66899f13c427b8b7509e2133c598410f821e031a267c3fd09e20bc45c584f1099e103c55e44cf891213c427c83f10e3e118c29084cf1b9914862c68b9a899f0e5c29e83f108c60df436a8cc719b22e045a28e6b0a1225a45ab8d71001637f40268b668913163c7d183fd09ee13ac2448431157e2ccc5bb8b9f1b5a103c178871f09fe162c2318b8d17421504672839913de12c602081010eba374433d448989122cca252c2971f8d122627b848916ed1286273834f0d2e3ff2244c4f707fa10842448b830e3e0ff41788b8d07fa10845d0858d1ea112261fa840f160223e458642f189d211fc02782f088d30d2c7c884419ac63ff221dc453018d10e6281817d1276051c67582330e010ff627b83f307de) (ReplayFast.packedGroup 6 0x98c3568b6482a70bc40a883f307de2e4c23183f50c0614ec7a987510e8e1d3436186ff0e0a0c54287859880e70bc427a8b8b171a2e3c039815107de2e4c1fa86030a76167c397870f0d861c1c18a85030a020d245aa8bad16fd01ce17884f517162e345c7830d084201c41d889eb074211a41bb8b7f0ada15ec1fa84270bc6172c1f8871f1e6a2e4c30188d480e30bc427a8b8b09d601046a3810100e60fac3ae80c702a63d8c013807080e7040402084211b0a03c42638e55011a17bc0398b7f071e11021bbc421074211a418b8d970af5053e17883fd01f2146c1308b430aee053c1bb83f50812100c1c183eb0b5e27ac1d08d58870703e417883fd04c2146c0a783770812100c1f9837b88f6105a1bbc57716862e3c1f8871f0dea2e4c4f586030a760cae1d081cd1e99053e1788b8c81f3098419580f91f723edc2c3814f170614041bb834b174219a478e414f865603e47dc8261029e2e7c218815107e60fbc1c183f5002600345d08b5912d615042818f60829f0cac07c8fb904c20ff427f814f169211e459d837b08420fcc1f7838307ea003446e895c88f313ac0098d4713c20e645de85450d5a2cf21bdc4ff04b2270439c87370d221c1c0b485450a82079459e89771699053e19580f91f7213fc13083fd173a053c009800d16b225ac0c3c3530cdd053e2758d471b0e1bf40268bbd0a8a2da207cc4790656098418683fd09d63c542ce84fd0e3203e421881871e1e053c7d28b990a0e2d5c00986ad1a8e2d9c4f6873501523e320c3c58b0b0e2e8a0a7c59d08623c5438c869b072e14f4178830d09d613a4787850309fe2d7400986ad1a8e061c5b683b113e6160470b81c703ca157c0b785710a1a053c19c88b281f309842ce8421072e14f423c832b07fa0dec2c38f0f0a4e03e43168fa109fe2e1a316cb810a0a2e62293c527170214245ab45279f423ef21bdcfa508822e1207cc2610b3a10bc28d830d07fa11e427e8f150d3614f427580f91a8e361c6a2804d06f627b43898b670a4e071c0d883f5052e1c7c5cd437b8a36098418683fd08f213f42ce842f01f2361c02684eb1a8e3c5434d83970a7a3e844f48b63038e06c414b861b171103e621083970a7a0004005800f0c5a1b0435f86470db20df41bd84630df603e43898fa113d2259452e80a700b51c4e5c083bd14c11b06186831306ae148c73589688c5b003c00081010d8111e6195851b04c213ac28584f51f4a3ee42c38f0f1e2a1a6c23c89e10082351c080859d0c5a2d04282850916962cec217800f0d8317a41f586fa8c5b004c360459d87e60fbc23183f51f7511e627a84791682142c7dc83970a7a13d42ce83b70e261afc36c837d08c60fcc37484310caa18b2389c39719760c4c1fa834907de3a1c360c4310c5b2cec2838b4a8b3b14f469f86d5198e32ec1fa862d07e111e62858fb9072e14f427a8509167611e469f86d5198e39ac4ae8d711cda01340f28e17167911e627a83b7077a11e452a432b8a360ff4195858d0b16161c5d28ba302a21c7c21784290812105a195c51b04c20ff4195859d0a163e8c7878f150d0a1a6c36089f1039a052c0a3822b02ea3e2c5b5804d0e262e142848fb51c1e35c4532896d014e0d3472e4713809a3e8c0e684eb1ba225b472b86ad1f691b06178830d09d601046a386c1170a3da4009896d1bd23ed472b81bf075a31e2360cfa3072e14f42848fb51e86003c4b68a651cd60ef4664459d8282098418683fd09f90cae28d832b07e20fcc37484030b3a16be020810101e2131c20b459d84c2146c11e832b0e260fc41fa86fd062e1b1436086870e1e052c2cf87230b3a27bc78786030a0a27d430d89f28b3b098419583f107ea1bf418b83f30a3608f43628687029606fc360870f0b3a1aac66384030dd213a40e681c316d2013469781bb082e2e84147842f0a8208dc5cf85af0e011c8e4f481cd17051c4e1f884030dd207041f946fd872e3f1237dc0f11caa03d22f7c0410202361466a8e5501e10cae28d826108c612042f78fbb17421504665838f07320cac27589ef008204047b48cd51bd50cae13084630bde146c2408fbb174211bc23d832b0dea1bbe20184168bdf1204231823d0a3609841fa86f50bde27d437d8ba10a7a1bba37dc3f507de10c42408463174214f437d45ef8a360fd437a83ef08c608f41308541065610c437d89ef1e2a180c3a885ee8df70e645de837d0daa33ac0a581cd03862e7c5b48507009a218c5ac46f588de11ec08080c70de7243420b432b84c208f42a086ef09d227bc4f48f0f072e3c543018f0706561d442f989e5037e0a3c74e46ef87322ef41be86d519d6331c0a58313039a070c5c18b690a120d340268b591ae225aa2f4c1010eba3d0c33d451b85e209841fe8abb1582161c2f48ab1047a2afc1788abb0bd22ac42748f150d0a1cbc3a8814b037e07340e289cb156a010469781bb158a0a3c3018f530a36167a2f4c4f5157e2af4787854f0a0613fc2f48ab88dc719a427346b583863b6234fc58d0b0e326a318c3bd0c610dde0a8871f08420fd41bb84408d03011c0268f2686ef0d2c29183771ac919c62c68587194119be12c87128cdb0d4c0c28d548cd31a5c3618335016f108405b83148cb714fc2ecc1c71ab9019e1f7846300cd166e180830504950cae4fd814b0656196a2a7c53d072e)) (q (ReplayFast.packedGroup 6 0xdc5c382210346099c1408261087e03546c487450dd61ed420e87a684c3000c002878506520d2c3c38b7b1586132413046eb896e10fc06a865d0dd6109239ec11d1d7201fc3be856f0f0d1cde39b873987e6069c26f47378ba214a439a86e7000604f409d8345007600dc11081a30502000c00282590f521e0440f88110ff208f438b8513103a15a42b387eb014a20540418f448e6b005c2e386e709d604f409d8b4b168a09643d48781103e1ef425b843f04ee03542e5865d169219cc39a822103460a042d385f707e51cd63d48003027a001409f876b1d721fac176856f042a02741004529800605d4221803b00aa069c2944443827a11cc39a817b08851cd609e813b08e62cec0c08b448e6304f409d87310302061453b4731827a04ec53e817b15051b9e30d86e7105604f4131823110311cbe275813b058a09246bb824a8e5b2c9c12c8b368dcf17f41f945d1827a186c131455984561fe22abcadf047a2c3a20ec23d0ba10f7e18783de85bb0b7480a441b827e03ac80644198aae156442941178276045c572441182763d621efc13b027a10641ef818502f631221efc13d0276269420d841085e72acc1798ab085670f7c159841c8933126425d8416896325bc5a58b9909622dea31cc6390dcd1cae7ea8d9d1dcd1ca621883408e4f0dec32b4723897610d426c84828e3311bc20483ec8cf70d34780465f8cf60fba322c9bb038e29fa2d7c24701990c76814839d014e1b54322831c892700441a14491801200fc05a8f98891f004c0b742eb820234c20b3c25902cd09866238260853b0d6c2d74095827e013414e8977000e03dc04a82ea87f7071465442eb85d6396a159c17b030a2ba2137c26f07f6197c06942b1856622fc15888c885670adc15988a6891b1244249848d091e21fa249c49110fa12544684491891612442498882811f04ac0474419883210441a9834d18451c4e004803a8833261460e818117f50f7e4a984191291023e1ef848b011d1c3e0bd817d13351bfe2c3823d1bad1bd650f8a3b038a28221b6c997061a260c7f8813d133606941b6817d0d830d2c3e046a98a0605f40a7469d85e200d2347c04f08ee134c1da83868d131414670467f848e1b347f790230b5119a627980348caf0fcc1f88647885a101420b462d8a923f8c000871d0711178e27485a88b7b0be417f82a08b5f0d141a184f311dd168e27b8910883f0d34769833106fe1084231841f0629167e23f83a28b3b131c72a459988f61b422b6c3cd082d096e2788ec0831312ec241416d8312096c0b644cf8a7a133a031c19300c5157e21885108a4f0d1c25e84971d42105a22dc45b0bc908262798f1b1cc2367c0f1844d093e082222bc35b08620d047f2891507e5085e27a813b09dd022622b8fda80c7246400583671ae600e46b8808900c6085a28dc3a1038e1582287c3bd066514361f883ef08d61226214841688fb131c6e3447981ee03c415f8e9288d30e847354441842a068417c8200887313fc2c185cb1245104e0e18ca884bf09e412f82f704950ff612c8dd487af3a3c0f88e9a8753163429d8378873f05f41bc8383846608bc0a7437982fa0dde3818701194e33ac71c4303814e0e74705426188260c8a089ce870f5a2eb2032c06f094e361c0ad8065022504c6280834b0d1e1a2434b86410d861be46278ffd004a32dc28f83d7096a04c41cf865682270b1408940f98b1a33e2039c073069616f2039ce3117c101c6028885a805f3d94065402b80e20ff45578b350b0e00bc5978073165613cc27d8d09081a2cc45928b3308c60fbc11e802b09fe140407c402b8a7a339c3808d4f071e0e7467581bf038a0c7c4ef8149165234940c280750056256a039c07100e62cca0a9c17d04b2053e34e814880e701c40178b2f07fa2cd42c384e91e2a167478786850d5201cc59884f5164a08f40a58149037e07340e289df1652010c0dc81bb051e08dc0b081f7164d01ce2a784ff01f100be1fe8071166a161c0398b2b005e0fcc1f78e7308c60fd459c814f164a13d45998b310c0614ec0a9859f0b3208ac2f9875106f21b0c287831482a71cbc38786c30e0e0c54281850106922c9c7328b2c829f01c459983fd00e22cd411e8073165600bc7398b39155e0fbc20183f507e611dc2c386031e0e14ec2cf8b2906561cac39889df0e9a1a1c1d4814b037e3132039c3fd00e22cd42c38aaf09d213cc27d8d0916622c94599847d047a2ce4783853b1652360403984391a9e2c9c2808013165901ce02881bf039a30644ef8271074e39fa017c3fd00e22cd42c38aaf09d201cc5988b3309ea2c9411e802f1652014442d8b390c0614ec19589df1a4a053c0df8c1904e20bfc7aa8e0d1e9624340138d18829f10840a58f4d0cfe1a0c1c786c90e1e0e242cf83b7067e0c3c1988b2c805f0ff40388b35166213d4592823d16662abc27481c51e0e373c59c828f08fa17fc374802f0c3101ce0388b3308420ff40388b350b0e053c59c86030a76168c0398b2d045210c42448b36829f108442d8e09008a01441fa89df16520e84234853f060603e65968431166d01ce21083fd00e22cd42c3853b0b462cb42188db9166d01c61fe8261061a0bc428d80f9171e161c0a784f5171a2e2c039822b0452054c2108071076227ac1d0846916fe15b42bd84270bc613fc2e588cb0cb6) (ReplayFast.packedGroup 6 0x1144229844f018e093c05680d300fe14bc0d280df0ade023c42d842707a9023e17f813b049e13ac191800501de015424883cb075e186404782b081bf04f402b813b00b2145c02a81250066188420b845109d6113c03f852f034a114c22680c7015a093c0698323086e001407784ed027e17ac2b8885b07e208042fb8d3305620ebc047c08f03422b4a03fc0590a2e015409280570c42186c20b844d00060a2422980c7000a04f42b38569014a2914096807e81a71884019830b11c60b3a056c13b049e0c1411082230839020e314862b10a9015e02c813b0106093c05684ed04960b1c20885ff00ae0fac01740ad8106145c056812500b2015400182670c0a0a0c42b80e31fee037c06984430f79034e095803305b2110c3e087b70f9e1de4223862b01a6362408f82f5056e0ab43e885f90f7d047e10582030f9a15a43dc40df8f463fdc22140838a2e016406f808282230e8470540d58b2e049a041c0550ba2035418083050a2e105c02c8055027613542268453010600bc07f40d581aa174402c813b0222047c017844d0aa9047e31085d102220c2c02c851700060abc04182cd09d6114429a803b006604f409d85810566045a088c605051903fe38f8110815b016409e813b0b8a097a047c13b049e1ffc097883e810f0ae442b4083889a114c09d80c708a2015400184eb027a215c29a8429056604b43de403380b20154019844f0a5501fe3d4881501061faa019c07f043a04ec09f8087006603540d182ff03b9015e02a84530a5100ce275805900aa00cc29784510a5500ce109807f010e02d417684eb00b201541498517082e11442298069089a137c2d4806d091a047c21b850b002e014c092827f0cca0aac2b3803310021e9c3ff880d0972023a019c4eb064204ec02b803315ba08f458140578f0a1e54358883480671ecc07f86670cd619cc39f80330f621fcc4218829010612e402b4033861e00ca043c20d010e15f4056420d80b20154275820d0a6a1144294420d842601fc03684eb064201a402c8055041a1f043e18257098a105c226845108a6031c3e380ab061e2bfa12bc07f043a1602106c21300fe01a402c8055027a04ec2628417089a114c06382b2806700cc41f40ad89d604f409d81a50c0a14ba03fc1250006001403f81e5013601641f1844f08a600dc2758451027e174c29a8019015a08347c980aa841b266c0f5893e815b01641f18453089e000c01b85d3003213ac2288535027a263c055805907c6113c27584510006114c01b85d30a6a3e4a03fc00300b20f8c2278453006e114409284eb027a001405685d300fe14d400c820d131d02ae1ef80aa815b000c02c83e3089e114c01b8451024a00142e9807f015a083630e851907be15ac04e82ec815b01fc02c83e308a6113c00180370ba6006427584510a6a0db426a8893089a10dc1098053037e04942108005134a0834176807b013a0f2c1e8856b135626a411f88df071e0e441cb80ad04ad083600c87670fde1fdc3be87b9041a0f9c13a863480ff01641f1844f09d611440018453006e174c29a8125000a0edc04e82ed0f7201fc28c841885db04f409f82ed1df514663f787f70a321ee21b6c003089e114c01b84d509d6224c228813b027e174c30f853500320edc4ca834306d9187e001844f08a600dc22884eb027604fc2e985350032266c30e870f130518763e287b90ad602aa2e9c44f08a213ac09e813b034a021c297857d85fe09fa2a9c09d07a6105a294c517082d10ae21584168a2f131402c407d80fe1ebc3b8807d0fe11066398893e856320d442382b110062124289841885df105c22980bb0172088442b412580b2145c26382ef0249145e02c84c7055f015420b40ad815a15f43298837108e20f437082ae8a2b13ac7fb900289bf13ac09d80c70b4a093a20ec003006e13ac09e813b087a14d4159841c892b114420b40df80aa038a060c0c101bd11d602a848880b3054416a8058887b13ac09e813b1a6a0694111852e822f1eec6d18116803300643b184750ef110762758535000600ec09d87790f761f040558763003623c220cc60504ce1e644258849092a164c71143df87be214428b883887bf145428c883687b309dc31c43258a2a1d0a0d6c003000a06b2130ca9f15260e644e4425789d60c943b7876d07be1dca0d0c41904ad00b609e813b044200b40d042578fc6154c3f3408188861d8a03fc07f0f4a02043b0407f810601fc3b34165827a04fc5b68b5d03d6299a047c6291016200c3d387fd0b22023a02cc05901ab24341f1405980aa000c06a8059068a0d7c1ec4059883a174406a82610a161b9c27587390a6a137c02c843d02c9016626f841d09d6035439c852f0ba20984373813d04ae01645a9425784b22e1c02cc56700b105960ba813d027e16c41368b6d16ba2e1c2e982570a121cec33986390eee1e1425b8329023a1cf40f5816489bf107406a850b0ba204ec3c0881f07e60fbc2fb84df1042100411d824f0ff2164c38b43e380aa0f8a264c2591745107602a8f2107c7187c20b426180aa18741f185c681ab181406a41a3800604f409d8fcc81ab1b9c2e8813d027614a406a81a50f7a1e8c3e7877905b210f413681a30cba034a0d1c4b71471035609e80d502a22c9a06ac0170a5217442e386e7000604f409d87350e6e2e6439c83450076))))) (q (q (q (ReplayFast.packedGroup 6 0x17e47518627105e10dc41682f905f6081c2598033027e094440787ed05b601ac03d8003000a04ec08e86750cee198435081ef04aa057c3df802d1a6e217c809406b806604fc128835900d605942b787ec82cb00cc09f825106b20cb402a806b09860e3420b844d1052114427584db11de000c0028389202611744078823027a0f940b285fd04b2084c5a8830f10490f9641885ad0ace20bc10383e488bb00cc70d832d871a01ac1e4838d006604fc128845d07de12441ac882b1046144c019813d165a294c59c8b27065a10662c684188a2704fc59443e587ca144c3a1445d80063f8c1c6c06b0066015465c88ed0b2a0f521c4c38d00d60e242fe438d80d632e402a8003082e0f54229845d06890e2625e855880d701ac2ac8389000a13b425f838c8ab30154379452b88a614aa035c06b071300cc09f825100aa0d641c4882d097e120a23bca5916c60ef45b24389806604fc128882708c60e240198e1b07e50e26407813d165e1cb452983bd1de62cb2087c13d027e043a1acc033027e2ca4194c2971671043e32c8dda80d713b4002838d00aa11dc0358416821704f409d82b312a62544360894e80d713b4002838d08ee0e2401980550006069c194823b011e100c08780cb08521144085806b006e14542c8432989da00141c6803309d60ca420083ef08a216a42d282c71d290ca609f8003034e0d0c01983290ba204f409d824f06b23fd4113821b0cb20ba412e827b00763b7c00c88f48437086c40a4359865210a409e82630276093c09685588653000c0d38343006604fc128813d1046209c1ac85f7065220ac214861886b300cc09f8251027a10041ac861984c604b440745ff9e42105a08fc4eb023d124600284ed092117f600284ed074517e60198055097a120a2fbc13b049e00cc09f82510ba217ae2ab87fa8a1b2f3c14b8bf486b3143423b83f0823710345df831f06ba0d64206842d063e0ce432b8417093a020a050c3d1002215c476b86270236029405082fb03c600fc05f435987fe0d6418f45df89821b4224fc49f120d0c861ff83208ba72c345898603161d17465e5829717cd171616181e08937024404b803688f338ac7478fb288670e9c027869d08f10a1e2138647050d0e1e0258321082e37dc1c34405971e2e343018b9286df13dc7e0849b1dd90d5620b843306aa13cc1b74355880a0d522d1c13b027a0692219c4051c4110ae219842a8b2f0d6c2d14581817e198c70983051cc515f6729841687571b7c1d540678862019c77945298a520d1208dc11b0b01020e0668083018d14b62968e1888d70e842be43c589ea38121c2cdcb1d150a1e19083f084070e141e286f7040600046c7847707d60a1a1c2c38507e10c8623b8320870b11dc2358f25082d080e1e2854906863f8c21683eb04060e122c8c1230c4e15c417d85808afb33f470b455598b2317c3378c5c8a3b0604281851c81070a0c728407f810626fc03f8a788a530d7c20b451b83d6049228bc1c30d0e37c2262c35b041500760e18399003a104a21cc439154a0a22106c20d1c863f5202ec3970ac1007634d86930c921b0c675805d062600740a3449381761c4c05f44919e5a115420b448d82fa3712227c53f038a268a051c6f919d613fc1a981851e2e028a223c5890a821c2a222c47708d6241c1f7443f8a86150450f443b8a7a32ec1cb8df4883b386c75283468837152439244198a8632c220ac54304b20a5c4874411809e216a1f1ce691dda0f7e21084631a590ebe0198d0e87571b1449740c188b203021d4c45309310e463dc8006860f0a0435c41d783ae010c737406d80da36fa10cc449087e225a0fdc0470149064614b8a8c82db2a9c64783bd193104de0c884e90bbe14c4276816d04323922076c051061204dc1e58edd03f603b474d830701410e062838ced1c7d0de60208fe886db0d4c742436b86b2109c1a2435587560c7a138c5430a8a31fa0ddc27103750c8e32f80cc864311ac20b42f5872e32ec18983f506921caa176c23d05250b3e2bf8530856f11540fc42b18bae13c4157c36b0a690ab62068d2a852706140a4406589f601920a9c50702a50a3620a8e288513160c6dc409589020252143c3c50c5909be222826e81f3150c07c427f8a060ea213bc50306f109d60088d4c84d70f9c1aa40d587ea035212fc53f1f61095e29f851a83fb2f540fe4225809e1a02111c58b0ce1084e25e8380841b13c474040d784f6035a105c3d10925080e22a871c840307d471d41dd8a7e37f20e6c5d709e216941638e80834307ac1de8d0b1a263c0a097c1c50d0a391a095c5010e0d04962818d28823f15ac29740ff887a037e0d180d18ace14ba056c26b04ee207a02cc535088500ce02c83e308a213ac019844d11c61692041c645038607144e4407f8386073454640578b16017a019c07f00ae016402a84c500660bfc1438281082e113406580fe8067016430d860501be015c1128621098a01fc019812509d613b409d82af089a114c227802f087a093c056801703460c2c29782ab059a15a42ff80830902034456a80d581aa049c2c8880a81a31f7c3d888170f121fcc16c820301a1037e310807f08360164262805501a6105a03fc05900fe17f41f180d3889a0fc2047c44d087501fe00281250a2e015c019805900aa13ac09e813b0bd6188420b8437089a) (q (ReplayFast.packedGroup 6 0x40c00f8003027a001409d813f013a00dc0348441087a069403e83050502142c0ed80cb10e6171c52a8a59035a08f400d40ab81220154049841701a608ea049c02d000a15e407b4091805a01640818033027e020617182a080b301540628081082e023c1718058811f00b40028ff28103100c06340778c0a01dc0408055082e00cc3138429011e171c1078614811f069c214890d08021182040c4cd097e00b40198005027e03c407b82cd054101de019805505ee185a035c02d000a12fc17180f680630354018880280d309ec21e4059806604fc15d82a08063035409385931091007e02a84d7034e007c48684ae8037000c01b87f90ffa1dfc3b4801b01a1007e034801f006201ac13d85c7050201641f9802d08fe0fbc65c8003068a015409d83d5082e08ec200807701a2024a03bc09905fe00b402a80051a66126c53d406b80d200c427580fe80d3007c0584059803e02c4018801700ed00c6001801f005a00cc02a84eb027a001409d803b00b201ac32c808700620fbc0408019012202fc20b80b101de0de408384010a6a01a430a824f0ace023a040c01f09d602c429a801f07de01ac0438031000600ec0198055027604fc20b856704761004055824f11ea26cc4cd82970ff501ae02c807b000600ec00f8081012202f422187790f7a1e8c10c806b01be02c42e340df803e1f243e08003068a037c2d880b10f9d037e5cc834f170d02f600f84eb0a6a02c602a8cb90bfd020627580810ace14ca040c05900f6000c01d801f010215bc05886050b8d02c600c8003007603443de87eb10221e04102827308920f9c0584059800600ec02c8019003e0d14019813d027e25944b0897112be24c4056c50901370a5c20c409391ea1fe202cc003003e0d140168033000a04fc05e82fb06020a8401883d5025211fc07b4031805a001425e84cb01ed007e016803300aa000c27584c3003e016420b845108a6113429a803b00620bbc05e8dbd1eda0c0410e83e90b521854047c443022d00c600f805900060154261841708a600ec27584510a6a04fc00c80310ad625a428c8961027a0d444af40318032000c01d84eb0a6a00c202cc4c300aa0ae42618055082e13ac22880ff0852130c01982f90c4d007e09e801f023e098a00fc567003e0164261805509d6105c22884530a5e068a00fc4c300aa125402c84eb087a14d400f8567006302ac4b4401f89d6016421e8535003e23bc02a842b088612a43e0401f80b2007c03d84eb0986015420b843708a2114c049843d0a6a023c04d80df05ae00c42218778806310f42758535015a110c3d18119006219d206fc3750f01026e275853501a211cc3de408f80b20154261841708a2024c21e8453003e01ec27588ef01220064047832701a21ef41028811103e1ef4135876a811f1144275843d0a6a113401683f101d2023c085409380aa130c20b845308a2016427580de80b3130c01680550006001417f809900b2105c229844d093600ec69980ef0502032c08a405983de02643028305003e0794261802d00aa000c2758005012614d408f8417089a01640478f6d0926026c07483f080b304f409d82b30f7e1ef41c58058823f130c23a40d1827a181a049c60500ef13ac06885a280b304fc7f88033027a0a5c5af401f8ade1fbc02c807703de1df404987eb003e047c14080990fd2089c3f6401f8986015424a801e823f00cc001813b027e34dc17d830104420a843b387ed00360f82049c13d0276098c32c85c31ff2007e3f7800309d604f400283910a6a146400f898e810f026416e40778ade1fbc03d801703de126c3be87a5089201ac10387ea80d70b646da872080b301ac2618421076e015400188df02ea021c21083b700d6237c0ba84c300aa13ac20b845100b101ae1e8807700d6000c09d813f01261fb40f7803b006e34cc11082950de21f4a04cc033027e16f2049c0550006001404c8093006e114c2a940778986015420b842700aa130c20b844d08a61144035811f0fda024c03b411f80aa130c20b844d07e2114c22884eb11de00b409e813b01d6023c08f81a50426024c0b2421386ae1fba08fc4eb0276145408f85a90aae1fa2107c2ff2029059600c856b02c9081e0198e1a83df130c15e406b80d604720b2c0ab13510476019813f16c6029614b8b8880ef000c275813b006e259400c85a30a2a047c3f480cb0b52155a035c055084e0f3a016c35900d600cc09f82510006001408e802d105e159c16a80a4805b00b403b80550c4601ac08e8417011213b42b98571079617e41f8411d85aa00cc09f82510ade209c0b2882b096a00b431180770c4a406c407806b00f6015400180050f560b6408e86770dca0b2c211882282cb00cc09f82510ade209c2b4882f005a188c03b880f0b5a01ac03d8055000600142df883104da0b543d584b905b2038c4118efd0b9a1cea03bc077006604fc12881650ade159c3f68207105d0596016862500ee01ac019813f04a2000c09e800505aa0974052827b0ad21efc107882e80ef0b540168625202a0014019813f04a2000c3d5802d0b8220c470d882b0b5a01ac03d826704fa09ec80987bf00ee0b6c3f6856f0ad2209c41783db064901de25b811d00ee19d2016c0331dae00cc0168269024500b6019813f04a2001400187ab00d601543f680a501360f2c1e9856709ae) (ReplayFast.packedGroup 6 0x18bc4fb412d8b1a2f4a093c43107e60fbc47685270e521bdc0068370824714242818be08007000c6694121800628d208ec0030bdd04660018fd88217000c13a40e9800635fa073c0031ad1034e0018fbe8197000c66040c380063512058c0031a8d026600184ee80db071402fc3970a7a08341fa843b1ab6180411c8eca807b000c27884ef081e36b42fd8fd4807700ec0618b2f00be00f4564405f978a2f040368bc30b06017c0488bb880db2f0427b8a6f016100ee01d8b36807b01b4074403b82320264061803b007a2cbc08e80df0216032c2838703194e096407380d3091a139c66c870b0d561c0c3648be117e200ac11e88e1046e29cc14b8cbf1799042e12c810a823b2cbc08e81230056045a08ecb2f04b2042c4ad811b137a00347a4842d093215f2085c0cb0a0e04b42a0808a81d310340748d0880db046c2068d091bee0fbc2168482807b02640618119023a00ee597812702422cbc097803b06ce256a01dc12f026e141c2c584470c661a4427982ad024635cc1b2838f04b204ec0ba85350516179401d803d05f20bfc000800900da0a8c0b481e5036a2ccc0858b2882773b84567413792fe0d9c1568ad6825f141c00b817b02460ab42068349025a111c3218687004a3f7c0a4412d82f6141c5fb8259047a053a090c00309e6102c01a8e451cc214e44a3858b0241049e104835b055a048e2c58ad7128e1504090c50704b2022a085c54109ce33640858dec823f06046e2411981322edc5978541018604645d88259023a2ed41448421177e2b1a08ec40b1cd23bb41b781888233030c2798035158d026604c8b36822f00344de835d11de0d0a04cc11701322c9208bc10f018500ce0198e68821f000c1ee40c381862caa085c1c50c1616da083c3990289030e0618b368207152c03e40c3818601ae001854b00d503fe38084e7198e33644978b2e81ef0e6434c40eb87e203a639183ee81c308f407040e792f63dfc4bc40e1846e052c14781bf036d037e2a0853d17e90356137802481a72f9c7bf8bf2818700dc59780c317522f1c5dc8bc1072e071414b8eef19b62f0c7128ac881a3000c5d78bb314d60e5c6608e6b12e5032e2c1858917ed031628680c517c502f61cb81c51b9a02f42db40c5846e3b840a181b081872cbc05d85070183162c2738cd90e02331c05fc92f166502f62f68d5c817715042a28bd281730e645de40b180ae2ee2055c53d0a8a2f3a04ecbcf179a2f2c2c5854e81332cbc04880990b16151402f827717dd02662838bcf179a09642c5853d0919024e78a812e812300ac537408f97b6017c5e4408b82f63712043c18d091e3b942b2807c80c306740f18061063223a4045900a81030bfc68f407d8006368203bc00309f613bc01a818d026e3ab473c8609049901ae01584ee80d313e40c5818d0c120ac202ccfe11c91015624e8482806f00ac1d74033886210b4213840b06de105a018c2411d1900be0018dd0805b14041a584ce803f000c6bd401b8a7a00661cb8066800f000c0034005877a33ea001c003003201540028eb70de61354070802e800b015400f801901b6105c01680050062006c25f80f08037015400f801901b6006a018c055003e006406d8417005a040c01780e70982024a017c02d0066001409f806b097e352200fc01900aa007c22c841708b2030468c8099011d007e1f780550a560062001c019003e00b40198055000600140178453082e131c25d81fb050a03da017c02d005e006402a8005121a105c090847b01ed00be01780870b8e007c016803300063b5c753828503f500be00c801f005a00cc02a800308be105c09081fb050a00b402a801908be0dea00dc4cd082d00663028077005a015400184eb027a04ec00c801b005e0b9c043826304ba09ec13c85a71d6e048420b80590062113422a853500760acc01b4059886e13ac2d385ad006604f409d813f15ee2bb45918ae7052e20c43c187bf02f60842017c01b003201dc02a84eb00b2130420b80690b4e00bc00d80331dad01a602a801b00b2130420b802d01d2006403b813b049e100426f40598036016426383f2805f0224017405980aa105c06983f2803700b40198005027e006c07880f7057e020200dc01b10e601dc09d801909d61694127802f80622b0200dc01907de00bc00d85c7005a00cc0028ea7097e03bc80d82f71d21006e016813d000a021c077801b1d2100be03b801907de00b400184eb027a001409d802f010e098c32c80ef0186041c17482b7061609ec29a803b088600de09d824f003e000c1a387bb080e155a017c02d000a171c0178ea701dd00be2e3807700320fbc0168003003e0d1c01984eb027603ac08384bf056e406c17c82490b4e00bc08e85ea805f007c09e812d0435006e17482ff04b9006603b803300aa13ac09d80ab0032006c2d280cb005e09e417c80370b8e39d201bc4bb01c5006e00c82b7015500660168059015603a40808077003e000c2758005003600ec29a8037013a0064034807d194a1cbc06585a710e6043c2e3857480d300cc09e813b027e24e44928935128624dc49f81c302fa150c14b89a2806f007c0168003017216d40fd401b805a016405580e9020201dc00f800309d604ec00d8221017607ec01b88730b4a032c140802e806f00cc0b585c7097e048a00dc02d00b202ac07480910202))) (q (q (ReplayFast.packedGroup 6 0x161c55442218a8a2682096cb4b16da121409641a582ea069209dc5410c060e742ad40c5818a043c110813b08623bcc1f7846307ea08b209dc0c5021e088427a83af027603141cb830d0a7a0dcc08780611566098c1398b5f16ba3f0c5ad8603164e04f4308824f075a233446982290b6216cc6eb427389ea091c0cd840f051a3faa110cab316a20d6c156413b818a2d64087c0130b7104162c5858d18a501860068061000d0316285822104e6163c2168373021e00ac537805f018a2ad45588ab702762afa062c0c51e7604120a3c1c50d0a1a6c0a38dd307f509ce2858221021e00ac5598b5116b22cec5378b270ac62d3c0498b5a80b33ac402c421d89f611e209ec4d90439021e280813c80d3021c034426f80823fb2136c3ff0c8d09ae23f843284d3141c20a42678a86289a093c4f7024d097e27a8ece842b0854183425d8a8218ba128c4f90cfd069e10c81a6849f109c0e0408f8442023c1b98b570a42017a125cd071cbe0f3424f8fe48443023c110824980d62d3a120cb51045b3eec5ac4227844e017a110c37300be1ab479d80c50caa134c0828ab481b31c9c2378656811f0dcc02f808f16762d1479d80c50caa134c0828ab0811f023c06c4213816227ca082c21d082d023e0098545011e04140588033173627b45cb81e3852e070c168410596ea04ec5ca408f811e04145be813b1741041608282190ca9041679d865502120414754821c820b1634560823d025903665ab821301b20d141a3835f0ada1c6455940d9842610b4213841701b2078c11040d9885a109c20b846f1a4604241b98339044e0884559810508120364066824b058e0ec4255422788de394a110c4271566087608282a88427084c000821d06820d7c152821b8436105a10ec001079a086c2b6823b1565086e23783ed09461bea109c001084e10b4109421988de348a109c41708de37fc37d40bd8a8a02f20afc1c30eaa04d2084c04109a6042423786fa824b06041a98243024a057c28e421199ba3c0a0cfc02b006903660cf80d8841f0e0c1bb420d86f2023417542098a121c0c6578ca7046205a2103c1e5195d08162bd8de483ff00d455d41fb809a00ba0a8c101008212040a88d8d0b3a36120fccc9303f231a204ac09502a107e6679814e83eb296c5338dab14c507be11e8a6483bf216439441db8ada1ca20b2c16516c106de29e8abe836b108436a83ef198e245a0d6c3991e710246048800d034f3d240ef41a58692008a0c1c53d0305068e5bb81650c66063e29f870a83133aac3634177869e14720b8c18106d905ae1a6844a82cb2ddc0a78a5a82bf05dc011414f83d6097a0a1c58d17bd04fe09f822f04661aa209fc54504ed04f62a284e70d2e1c0437c8ceb0c7a06141a78e150046244c2878f6e824f102c72c41038b1609641c0403b869a00ea047c0130539017e02f808e815f02bc01140eb8b2e00ca02fc02b00bd037e59b8b3105122cd2062c1931cda063c1b181e309e215ac29940bb841607fc2968e0e811f023c595403b9aca00ec199408f80d600dc04780c5165e2c9405d8b2916720a5c06f8a53077a2ccc1cb81c51a35037e7078b3302ea113a05dc5d5165902ae31983aa811f2cdc595808f017602ac0818b2f01be03ac1fa8b31167216247868f0b17c502ae59780c5011e02ac07fc013024d02ae07f8b24811f023c59b409d80560262048c46d0dd1023e04880bb018a2cbc09f808f0156027402b8b3281833c540ee40ab815604f427f80c0827f2eac02b8bb2827b2f3409d8bee8207141427f8be081772cac0818037164a031459b8b2f0176037c59c8b2d0d121a5c3618cd9027a0e5c189869903ee07d473686ae827b14140fb81f51cda29d409e897c81772cbc05d81430b12053c0af85050d12111c34b86870c661aac0b2800b001e04fa0b2c6c30c8202ec6f0850d144e0794736817302de25f41298175069a3cbc11b8313004a122c11e826e82bf2f8c56785d11dde0e5c0e28be51c4a336a0a7cbcb179e1a241cb86c319b239ac34c89751f4e29b20a1cbd317ea2f9c2c580930a0a37345fb84631b5a2b5a09fc95b14a604f61de8ca28277004c7d7412d8a82004c14b812d04a608dc35186a519d632d40a48dd3144d04b62a0801302e222040ba81e5029233bc5134103965603140098037164a040c093c41d00263dd2081cb2f01ff004c5948faf1665023e2c5808e818b0064593403b8d960fd436c89088033031401d801901fe048a00cc127003200ec0968103165a2cbc06f8aaf081a34241f78421085e120c6fb831f06920cd436481370e0504be33e82ec825b182400c41278076006c081c61b007503fe2188ef307de12fc30d88fe81a318cc7c540c5803213cc02fc035155d00665958019165e00dc06f803b164a2ccc093806b0246312c096812f0755006601b803b0032017c081813680bf006c59780df16662cb428480fe803710c41f983ef11da1bdc0fc4019965e006c00c80c5025a03440e2805f026f16342c38bf6825f07143438633029608b47c540d18b1a2fd2062c0d10a12037c62580df0e0a32d43808ceb0e0e1a9c3818ca717ea2f3c0628a270452057c0a440d197ce2f8c5e581c51dde017c5f24019965e037c00c8b3280372cbc06f8bb717562ecc00d8baf0a1216345d78bb31c9e37343808705077a331c38a8cb501a2) (ReplayFast.packedGroup 6 0xfbc24b84010ada1ca41a4805d08620fbc1fa814500ce0c541cb86c3174203362c684e680bb00bc281805c80cb006402a802f01c201840328503019a13ec01a868d1be62ad2066c0e100561a346f98b6080cb006403284fb006a115c55e4065805e05740448b7480c303840a28431005e157c03383ef00ba00341cb83f50a063d844b5405d805e05740338089072e2e5202ac02f00320dcc03084f90d1a046c0598247081e36b402e842d00aa033202ec4f90166091c207805d018e0332030c22300c2019208dcab5158a09a45614065803200bc08e802b06e601945bd8b3702362b0a032c145005609640938065025d046e08b840d023604f41f7805d076504be12c87030702329c5b0811700f225841fe8b66824f2ce45958447022e01e4348895b07fa2cc2032c02b0a96013438187071b8a329c353817502d20794032411d823a00ba030c02f003201840158223028a1c0438287030e0e331c36c8ca70d4e049c4978b9e824f00bc00c825902ce3f740b4817503ca24bc5998b690a960134032c159204e06f2030c507061a05741b9826302a22e7c59b8ac3174e2e8c03083970c0604f43088127076201740324127919a08a4118816302c2231c46788c5042a226208ec50702a201e45bd40c782b223640ad4019806e006205ec5450a823182045c54118e1020e2a28541182d017621680b1023a0404006833f07d6020a00cc01900ba10c4059802f02ba0224558808b09ca138c1cf8abc81172af40db827680fb0dac06c40198032295402e8019018a0dcc784808b005e01f40be8703194e059c533407d80fa022e2c5858d155901f6062802f06e63c245348a6114ce298c03e82590a96022c52c8931017a049c0d140c5805e141c5334019805e00640628b4b028a04ba062c107028a09da00cc05d020e00645a2802f013a01f42a58b4b02062cf200cc019013b14e404e4019805e05741b980c7018a0062063c05d005e01f42a580c70a0e096408184e70e0a022c3618cd9196a25845b4892f024e0592063c4f1173e2db4561814f006a18cc1d58b7a818b054413b820f173205ec12c838112d207ec5b3405d818e00bc1b9805d018a1a340af8a6514c629545348eef14b1057e0a280e102be140c13b8b4d01362cf20afcb9b172a2e5c5a28eef16cd0176063802f02ba0dcc02e8a851e1229845338a6514c6295453485cb0c061bfa02ec0c7005e088c0a2815102ba0dcc38287030e1a329c015801902be059c02e811704ea0aca0afcb9916962e7c13f8ba680bb09640b3816903da01745a28b47167e37540c1800d12b9017613b817917362e545cb8b7511fa2404301805c82a3141c2818b9881c316342c38ba480bb3c3402e8e4f1b9a121c1fb81cb03920ee41df86b6818f00bc0ae8089005e038412c8b4b005e038412c84c9174e2e7c77780c681c3088c07083731e1229540178a670a0e1c040458ceb02a210846db8a651262172411e802b06c63d5a0a8cf1b1261038607081458a7a15045d040e1805e03845a5812f8206044e015868d16790386017822302ba0dcc0898507020600ac3818dc50116329c3998175003205a40f280e1084216ec2e4853506c60cf46a5896081c31c1c353870119d63c6c4b0854b12da03844b04113974e12145cf8f07018f01ac5b640c589fa10c477983ef003611bc1ff831b03b5028e2c68587155502262188f1b0a223bcc1f7849701460cec2b685dd01120ba42b3853681473bcc21883ef092e077a047c4d909aa109c29440799fca09b412540659e7a0eb2017c037005d00ce681840f1c5a091c2f385e2805f00ac03c85d5002603141b98107011e00bc019811706d6028c02f8aaf1a42103408d8d1900ca031a051c1170baa041c00980b1014605145618a45128a272c56084ff014e04bc558870105ca044c31e81a4828b004c1b581170289023e0158079002603140478b31157a05440c5836b028b103409e81c0820f162c2c68ba6805f1754009802f166e2cac27f8183166500be0158013005e02c40838b7d13ce38f40268b61052e17545bd84ff025b196c5bb41078316028c2ea80131c7a02c4026810714ce2e9c4f98b6d12de0e6414b82911d1606c435e81bf0c7e055c0ba836c820f13fc37e8701198e32b47b88312805f028c2ea8013005e2dec5be8b3f09fe02c44f380d50d5a2d8206ac29703863572051c5450a821ab45b7402f8baa004c0178ac3156213fc38084e70c7a33ac6638145072a0e644e58f43128a028c0c283530526035477f402f802602c42ea802f1b5a118c08384ff169627cc356815f16d9041e37e8ce4805f004c05885d5020e2e9c24289f3025a0e64026802f0961041e27f84e70e161ab45098cb509fe004c120810702de079407c81af169a070c4fa416f802605cc0b7825302ea10e2083c10713c909065a48b6b0a2e27c20a8c079002603140478b9b16622dd46c38541016201344f68b6707320a4414b89ed0a8206c40e38b9480f3090403c829f164d01e612080c500562acc5ae8b57164e3f0c01a81510e3e02545a889e307ea2d3c1cc80788483093c2188ef307de118c55983f50c1e090213cc00d0e320d1c1a283610ad9093e127802b022e2acc5938275881a04f476a81c183820fba127c24f020a2d745a88b5f09fe15043808cc716b2060c121863a849f03145ab422d8b16)) (q (ReplayFast.packedGroup 6 0x33646758e47161e182457d892f1619059e0008161006e01ac02f8ab916fe2e245b18167081e02cc2f480a99b5a118c054829716e23f1c4f44167806e000403581611fa6017c55c8b8916c60a5c5c28167047a27a4080816902f209ba0becb85047a05cc4f44179837e09920b9c6b5038633c205dc041017504ce20783228177040430480ba81af152c0fb8f311eea04cc06b81bc82df03c423e86fa82d30c142cd8d1e82cf2d8c0b2cb850a86078a0b1c0510aa211fc32883b50402129c0784161805604620afcd57075504be04a807100bd01e62a2812f0a2e0fd436f807907e1056607c8ac482a735ac061805e82a300041b28354829f1aec745413b8a2e0e64819412f8a2e06b208ece3319b2077208dc1c3147d03762a28d1681a30714068818e81030a8415d8080816b02d406e410f86960d344d5401f8016007a05bc34b016e3ff205dc40d017633a2085c599082d04162c3858d187103fe2c68c30813f0d3404f40eb809a35c2071c6cf0dbe1b1420f40df869a1b8a06cc47f07e20fcc226843509861a3a06acd6f194503361f58435098e03c2061c00f018502fe6188269185d02ee7b682831eb902a627b8034814311fc776408f8696023c291409f8896139a047c311132100460088146811308d4119890e805f070c0d8401199b240a2001c37300bd000600080110abe000a00cc43f1449004e1c28dd4800700040858002801b0d4c1cc8d508007000c05d800100220c9c262800d16da08145bd8545006e2e9c14b8b9f072e0a447c581c704262cda006c0190002082c1a48003098a02ec008858b0a0e00dc017800d17262e3414b8b2f0cb602c44f5400d800602ec00084c51d5e082c1a4858b0032141c1e88de5085a096401b802f11ce00440478089008e003400981e50142027c27480b10b01022610583490112141c2c584e70d8637745994089898a2caa017cb6501aa2d8200cc01916ba000400184c501760064008858b169e2d545a88545005e2d7c14b8b59072e0a440d881c701122c9a017c0bb16aa000400880a916b1004e01780b11b0e1c1465a801281770004008808f078e378c2168386800702ec05f80cd01b2000c00040d9800237942108203166e2cbc12c854501bd033601b80bf044600046f284270406006400880cd16ba2d5c5aa84ff01b22d640c18b50819b006459340bf80023794216820b017e086407140bf803200dc10188e7019a03ac083815109ce1b0c66c8b2f017e2caa066c0eb00020414101801116a22d745ab8b5516b213fc0c140bb800237942108203003200dc05d800104160d2410180eb019a2d940838b6102a203567b58b68819b30fc0828c41188a30f462184ff1ed502ee5a78b6516d62db45b38fd104b20a22045c08b18d102460418c0c811302c44f1407988c6401200cc0bb0001004e5c98b4d082627d2006c0010022069a000c2030026000400684fb003207fa006c00d000213d4346800d00f200640448b9080f3033403c801901210226000810f01110336000800d021e00645aa407980020034019c4f5075d003600c8327006601e406a857b01fe03145b98b8b1726157c1f78503001a0fd44b38eff0d86033207fc0790235035603c80190c362e4203ecfab162901e603c807d003203165c9853b171901f600c858b018a00cc12c85071b8a2aec00c80010a96340c12c8b8b171e0604144807d12cd031600c803300f202465c9826916c901f62108279165d01e60198001003236c40628b8f1716061c0488aba806700645aa85d500322e4400c803716aa16b401982230b5a03fc00c8b9317162e3c5b282970a860352019c5ad000200640198aba8027006452f400180f201f400c8b4300f201f403c8013006e000408dc0191721004e03c80130496109c2168227082d004e0098079003203ac5c5857702a501f6143844507e5004e101805f00322d5403c801300f9045e23f804f0745035627f820702dd01e600c820314be080c00c8b43003201e406a8037022e080c1938b7316aa00ac55d811b0af62e4413c80b30d1a259c2bb83ef011219b40fc411b840609a43468b6481ab01e408d858d0baa1ab4009801904062d945c88abb0a8602c44f580d509fe18345c5411b8406006401583af1725045e1018b928123080c0488966818b080c5b940798406017a030c23d0c060caa02ec54301a9006e6178bff02063032000c01b0862157c77983ef000211ec1ff821a80ab103c128402f9956099a00cc055005e186c00c8a5b00ba018200cc055003213ec01a8a44805f015400c802f02ba01e41d78db109ea13ec52d8a63150a08b41d58691023901e602a807901d6296c5318107018a37342318dad148901e602a83731e120064017822300f2046c08b850704460dcc784870b0d220c9c08e850b06e63c2411187050e1a296c5318a6914ca07d452c83971c9e180c2338297195e0b042ad411780aa299a03cc4fb00f2045c0ae8a8514ce2984498812784b2047a08dc22300aa0dcc784802f02361c2c3488127023b299c530811d07fa0034498412780aa046c00c802f064e142c1e283731e12088c382870d0e161a445338a5b14c629a453281f5136e0964727846702760b040b4411d94b6060c531411b80aa0312033c4fb006901960ac902102b5015601b80550862019407580b3156e01760a284311de6) (ReplayFast.packedGroup 6 0x224318407180e214240018b3a80e3000c038808703d603e4618854901320bc45db408780e205845ff407180e20ef404381eb012603e46108c37099e0e5c0488e4e812703e46108c37005a30d2048c1050692096c0d04087980e2fec601858d1c9d01c60008071184e021c01b8c28810f00041348bfc80e300dc0418b3b035601c40f5810301f230ea041c5090a0a301203fc001168101e60a280c480c700045b1405180a2150c29f8ba080a32dbc29d8b68809f013c2a08220809f26bc2a18998803f1304094400b87c60414318400380062954001803700d6013c02880a900c6002c00f805f169a2cf414b8b43077a2ac44ae834d01c618cc0d881bf04220e3c1cc8c7913c1007e001801f167d018e001803700d6013c054805f169a2cf414b80631e862d0c1de8b4313c2024c5a3406381620242027c549022e01e201cc6c50d9e02da00fc01f00c6013a00fc01f006e02a4001807f00a2020c0278003006e007c03f8051015200e40438501185630cc60783bd052e024c5058f4300bd024e1ce8d7c810f18c46168c0d052e176402f8f43141100e661a80391861020e271810507c603fa03fc01f00fe013a00fc0370152000c0d18105009e002c0be80e7003e018c0388bab176214045d98bb713ee0a5c2ec406d81ba01b4606404f8006020c027805f01762ac2041c083009e02a4001808701232d0c4ae89e1167a2d1c1de831c810f152c043802b1d91020e02f804f81520c9c2a4804f074e2f6477a83210785013e03c8549009e11fc34e87250ca20f2413583a50df604a417b811480f3000c59240719f0a305c29d8c1080db037429e8c1080a3020c0488543186100e62808630802300442a1853f1909004662d853b18c1000e008800300da05840498a5b00be3d0c0058a5914be030403c89c8802301b4008858d00720144038802b045e08d402f8f43075e0252038c039002216340978ba080a300e4008858d00da0144015822f046a007c038809598ea3b6c5214039807200442c6806d012a01fc015822f046a017c6e78f43075e31bc0af8a24812b00442c68051005608bc11a8dcf16de01c62a689fc8073000c5bb80110b1a161c001806d007208bc11a805f1b9e03ac630809518b900e6008858d000601b41178235003e373c01c8c6108222f2201cc07102c6050a008c0a9000601b4005816100fe004401c802b00be3d0c1d788e7171a0ef45b4813b13dd00e603f8011001600ac02f83af1e86239c06883bd072e393c08e8df901ae0d240c98533201600e2068c3af11ce3d0c5b289eb0016077436183a10a2e3e4418b871b031e0fd412b850503821012008cb7700fe002c02f8f4316e60ef44f3801116c10146028806c8127024c036405180a235c203fc00b010e017a001c00300fe18242c38a6480ff01b4031800301a2002c043811b1e860dcc0548f2700fe1404530411b800601b4031800b0152182406880871e86039c6b889c5153a2a845458501047a070c1128d4e80ff182403f870119d607bc0a540d194a6000e03680a901a2000c304802b075e0382001c37300c6002c00180871e8600ac1d788e70e82140406b814919b21d540a3811a82930ef41bf84631a122af206bc50116cd034603680a902c2017c7a1860901a2161c5c740d18016018c049802b075e239c5b28b8f047a03440a58e030d0633ac12986a70e0208dc2808297192903460e186f481433e0c29f854317e9024e00580871b02017a043c04d01ad01b605081490126060c05481a7006e05cc0d28931010e0344282850114ce29840368a6281a3037c2c68a68810f2a5c2c68297010e2a442788a4b1526103c06881ad0a0a2a520d3c609012505260498183015202840d386090a8a0ef401581b709c6141428081cb0ac602cc6d6840f0842118c79586d70daa1b6c36f86c919d61a9c3a78633066205240bc81ad193e26d40c38c888293151414b82670be6079430085ab047208dc79b814883972adc4a28187157d06de2a281b70a8a18c401581c9875e163456241b781660f7c6d64095812a158c57741a78c120ef401580990a72152c0d380b31b5a10842318d2d06fe141428086d70daa1b24663871506622d841a6899b133e0bd44ce41a795de25340c38af48143024c0c180a9039202840d3802b075e06dc28285011576103c0e0cb91035a2e2a0dbcb930b1a150c14b80d1135a037c63d40a1814213dc0ff41ad8bae16940e686128127024c0c18a65034a00ac1d78a691dde298a0d2c02b03b629620b9c54114d1024e05481c1077a060c0ef81cb00560ebc0f181a501262ddc11e81b717420d34071817304221a1c4f7838f1e25024e04981ac83c700ac01a81a580560ebc0d28abe83bf02a40e0802b075e01ac4b08fd1156a00d45b0818716d1076e026854b1d92035a0e5c0a9038200ac1d78ac1006a2de44b68ba50a82061c5ce41c1838200ac5c781c9075e2e4c7778b8c839307040358b648383069c0c141b792e23bbc4b541ad96fa3bbc5bb41a7809e15242cf41738a8605ca0d2ceef1589068e27b8118830f0ef41a68dfa830b14e406f418382c2017a0bec05101ad05e64d9834d190105a67cf8e1105a502a600080a91681059e7b68fe70eb902a60b3800102c2017c7a1803716fe2e242a080eb02d22d8c054817c82d3150457889d50d6a070c34d86930d86)))) (q (q (q (ReplayFast.packedGroup 6 0x1a039c3971cd61af435f86c90db219ec359837c809f15247644019801a00dc00c804f01da01e202ac0bd04e2315a027c019006e014200cc02b003100fe139805480331a34015819f02ba013c02a8037003218dc000870b0e061a44364870916ea2dc44b18b79003637540438b7a803305740278055001a00dc00c8053007e0384385870309ce01ec32186910e121b0c06e807301522cc44ad816b024a2cba039c15d009e015401b80e100f60374273800d003200fc0398961014205aa03dc03702ba013c00c8129022e11fc039805300021c2c38184e70c861a4438486c300f62dfc5c0812512c901ee2738cd9006e057402780190252045c23f846301be259c1be839712d501ce006801900a60574027805500f6000401b80b516ca1c2c38184e70c861c243618b6716c625840bb83530302090c057401982ba013c02a80370032037409b800100e61b8a00cc15d009e01540068001006e011c04d807d00322e2438582970c6627a47ce811080fb057402a803701c2024403e409b82ba013c02a8001006e02d44f284e70d862d9c5b1896106a6028404f8e9f16c9013e0cf804f006e09cc31b8b6116fa0a5c595809b033e04b44f3404f84e6013c10b80dd006e04dc054c18512b5028601b80b5030a2582027c037009e026e08a811708f6040409e86ef0645013e027821680fb139c66c86c301be01f2048c47f0611013e09e8273006e067c02780e10002139c3618cd900fa061406b8b6301d627a203ec967125203ac4b0404f800211fc06c86d109120fca01dc13100f90036015868d0002067c006803b0a122dc201dc00d006e067c008800d00b6067c01b800d0076057402a809b0c6e00045438c5918aa26541a78555013200442a48631012100ee0068037033e057401d804f04e2150c05d8bde813718dc1cd408b84b237141978d5c809f0034027805b833e296a027c19f001a00dc1398637073600ee0068023833e2d82010c40f0d9a3fbc6d680ff029a0b2474a400d801a000401b80210a121744091850909c2008c0008a71042e33fc2a48be30c660eac59740238a12038a010c00d000200dc0ae802300aa0082011c273001a000401b8021804600842a28137016e37cc4998e4d14e9008e0068001006e008409b80230076150c5f3403b800202da011c0370142008c273839b165e24cc0228039830a05aa011c4e707361b0c4dc893308d229d2010c037016a00340008bcb004200dc050402181be25d200cc5870b1a324200ac037022e118c6e68545006e045c23f846300020e6c08e870b19be06fc319816d032206c2006c00d016205740008014801b05740108055001a0004056400d82ba00dc05d80210002067c01c80190a8a008c06a80a3153624f400689c28047151401b80d501461c2c38184e70c861a4438486c31e663a7c4e381251249006600080231fa62a3c027812f003202a40454023816a000402d8023018100e600080370d3e00ec01c809b151e013c2a180e71929026e08786e28073287c0628c690c8600e2010c00102ba008400a80b0804309cc0ae80bb00020084284809b020a297400089e912ca07ac181811180022e0a082c50900c5026e000850918c6269c54c8a3303d6029c0888c8a8043000401b80211fa600ec02d80d514b9016e47980b51512287448d8c67132e0e640538ce5195a1c2c273846508ce0ee432586c31c3a016c74f82b503e6364201dcc63191a026c54c4021804200dc01d8a8f009e15141de80190732137201dc0370076030401b80d5014624944a1870b052e18cc7ce894081ab02241cd40c1816a24e4082892c80770d3401d83bd0146139c3618e9f0181008e1a6803b09ce0ef43618e9f137d008601b88e7006e1a7c01080370e160e6c31989c51546025454f402191e631b4545891d1332287c1a680a70e1603544c8864307820eec1fc83f700460084268817f0191031e12380c701fd02ee00080ba826b39ec0138f4a80fb013403e4131809a074c14c8e6e80fb07c40de807d037104be087834b0a8205e2094c30105fe09140ec8154823f0e5c09c86dd1bd9047608b8c7908c6370a08dc463022f04040208fff1b09045612281d902b504161de8cd682071b0c66c80ea802708cc00940a9830202a207fc40f0b5d03ae1cc89270269039e0c081310a35038e0008bca81bb000459640d780022dfa068c3971f110316634899902e22a2a060cf6b139102fe713819500620c2a05dc01501cd02de1cd8a70816b16342c38c76815b140c2848b808153029c0c4850e812b0a5c7ce4093852e196a043c25303020d3c71b80870a3d024638187090d9231a463189990302047c1a78e371da2147a043c4211d31020e0f8854b009a0f5c0de807d839e0a6c18540718a7e05a2004c009016901b668e807c8007054c001400b8016295202bc29903ad002e03f81610015006e1a7866e801701ac03880030036186c036800b17fe30340568c308017015c284800a80af301c2c68631180219a456c401b80da006c049806d0106015c04380911829015e5fc8c0500ae300a049c06d010602a4049809481533dec03680830c622ffa04ac0bf181901c603f803700e102462c5863080e301c4048806b181102460b08071000601ac5fc8c17181a14242c6809081273dec3184091877a393c608407180022d0401b8070810f) (ReplayFast.packedGroup 6 0x1a00fc04102ce04043ae82f70576007a00cc09d0031018604e806080230274008404b813a012a045c09d0c61022604e8186805f02740174087813a0822041c09d017101f604e820e80f702743694079813a1a6203ac09d200901ce04e8cd680db02746574065813a34b202dc09d1f41015604e8dc8809f02741bf4049813a1582022c09d0361010e04e81ae807f02740d9403d94220714238403b813a037a00fc0f5003e03ba01cc09d1aa100ce04e87028063366409e83b2805b13ec7448a15006a0932014c501013a023a012cac5033e2df200dc40f09e200f40d640198206139a00ac045020211fc0b7401382020484099400d93de338c4b54009802a00ec024803f0002004c02a8043001200a402a85091e1e00e2004c01500da003455c858d002a066c27c800d003600640ce8009004a0e5c02d83af14a1009627c80328037005427c800d075e2be200cc58d002a13e40068019075e163429e807312b10066285800d004a2c1a009c001001a2afc021801509f238140068055009e010c03c801315de006c5784013801a01540278043002a13e46f98013019600645264013801a01540218945002614f4006804f0e06329c018802d1c9a0ff457f4019802a14f427c8df30031004e00a84f9075e14f4006804f00aa010c0ae80650472004c006804f00fa01ec14b807480fb14f457f807312a501ee29e800d0256139c38186a70d2e1c244a28087046d01e62c680748027254457d8b0b072e004a016c53d001a013c5828b1116360e5c0168013149e032c4ab40758a7a005427c800d075e2c1c5898b1d00e600b44ac80cb14a1010e00080430051004e009814e8087005427c85090d1a010a036c4f91c09019627c815b00da019200cc01914b5016e0f583bd002a13e402d81a080db176c48f405b82ea149411f40558c12005201fc00d157d0056015801480670ebc58340158d1a0052018c04f161225445858b110a7a049a00ac1610029006e006806d15ea1c141cb8e4d0db2253434c80cb1491005600d8014804b00cc57f401b806201240158025003600346f98a44804b0ebc012401b80aa032c00d4025801a016a00dc02b075e000402a800d0036016c0128945007e2c845898e4d160d00fe2a2800d00b61c2c34880010e0e1d3c4a28053052e03e46ae85f103ce07a40df8ab902b63a3c01f824d05560b1415d82c701f621ec55f8e4d0c062c0a012c00d00b61514029815d1be61c1c353874f158a0a5c07c808b1aba17c40f381e9037e08740ad81571d1e08e44aa824d046e06a415582c506ca03940a8802504aa03ea012c4ad10da0f6433c887910e2177c2f2401b801a00042a2805b004a251455c84e70d2e0d3c250801b096a0cca012c00d1581006e3858691007e1c0437c834f0302147c32184a10b9e006c21286ed0192009202dc5870b1a2c8a02ac04300aa00040068033009d01560218105000214240068b0913aa174c58980f3161900c6284803080a313d40cb82cf0afe116c299404f8a061424585404d8dae1b2433d404b873a1c043828ce50e2a32d412e40438056010c2c6800d075e2b12024c00d1575010e01583af001a2ad40068ac51396024c55f403f84aa05fc770403b8a92340a01cc00d156d00c60008029801a2ae200ac00d1569004601c84e6801b00ac0088509001a00dc000819f002a00a401d8b2d022a032c084811708f600c201dc5090a0e2e1a018c417085208ea00ac68d001a00c40088509006e008400080ad033a3ba473c803b002a2cb201dc21f03c10056298853308b60da42fa810a802300dc010819f002a18dc015800d002a00447138031033e00ea008c19f002a0044006803f00b60484595403f833e00dc02a839b16c100460068031002a067c0088e270077020c5954011802a00ec0cf8037002100ee00680e9002a067c01d839b14b500ee0118015801a00dc0cf8015007e07540218d25033200a4274803b026a06ea014c1d5033234947138a810c9e00a46828075021a0eb201fc02b000200fc00a8e27001a00c40418b2c807f00ac0068015006e0124070803f0a72026201fc037007e0126713807a807f1c1438684e719b21b0c01f80bf197e00dc02481bf02ae3ba40ba868b03ca012c59989df1f222cc2025c04d0e21012602486fd0d3226dc5328a6905be298a024c9eb171a1014741403f9c4e360401880830aa2151c0df80370c260124382870d006e2ce459989df1e222cd200ac02b0029006653080d114c5005601b8051006e00fc03e800d0196013c00c803f022a0034065804f02c2012c1cd801514bd00fe0278161006e3f2401b80c701c200340278161007e04842738b2f0206277a01fc03f009f018c015804f02c200dc03e88e700f101f608a807b9b5a3a540244079806e02d4006804f019605845b2863114b1013e031802b001a013c0908b28809f00dc06381610ef6058401b80b509ce2d9466c8a5901ee2792025c39b14a5012620782470b5500662728018807f00dc385839b0c66298c4db809514d1006604480a2801b00040cf80190a122dc4006803f00560124003854b1d9100fe01580370032012c027811502ba00fc284800100c601e45c1850900022e242848297170a2cb408d811e80f314245bf404f8a1200040828b7f1706142400080a50a1200044f480ab1f39012e006804b009e)) (q (ReplayFast.packedGroup 5 0x2d52002cab300d6001c00284110ac62d5401e8b5b072632a2002c00716be0a5c01f869319d600145aa847f13c636b4013400596be0a5c01f869319d6048452b800508c636b45ad890500b9007600581211301005e00f800300d62d3c00f801700560ebc00e401f8a1201e40358b3d006e142400b80f9003d00760018b3b0006006c01f869319d62acc001805d120a2d6c3048dad002611fc00e8b54803f00045c4801f003600fc34a8ca700062d7c6f78509046601b200fc0011712006c59c803f0d2a19340048b5f158a25c400380c313ea29a40538085076e0ef420d8b9280370ca414b802b158a001c00d803516f9006e4fa897100022e241a6846b174100660e18042801b017c04080550c1200040068019016636b404680070842118c0058b410242007c4f0895d167e013403a4019801a2ac400484f915660ebc56280590c122adc0008ab90b1a00a455e400d8c1200040a0800d1572000c55980370a122b1455b858d1e1e2afa006c563000e36b423181410c120034009800313c612945af401380062d42006cdad08c602cc2108609000204fc00c800d16e22ddc01289e70a12012a006c001001a27a42528b88801b1424009808b00760edc0064019820e163400d8b9a801b142400c80871e1e26dc0f2800c80ab020402f860900d600040348ab50ac6001c02a8b63169e2dbc4f285090b1a020a034c00300d6023455a40598c120004034808f07e20fbc23d80590bc210d2047c18d09f2062c304800108020abc2d08d7880d3063427c8068810301ac0408b6480d301a40d684551d85020602f80010102023c048cb55168600dc5bf8abb17261424003802d13d5023e0018081811a2aea02fc08100bd023627c83af0041020627c83af00422aba02ac06b16c100ce01986c90e4a194423f83b7071e0cdc2ae805480f305ec03e404f809e24aa02ecab3000e278a009c013066d015e03c81b5019d013e003894a8093161402e404180122d52016c58d00b9009e4828b5a803f000c59d401596be2d6c5ac89e30c06071c04a8d010091004e667804e800f040402080b1000e104423f80151b0a03c409082e10102025c68840078082001c20184090002040420b847b0da203341f94007805a004c00f81011eda02cc0998dad121a1d7414184bb000210d4013800703a2015c312830a805b009c3ae81d50d9a091463c802d0bea0eb2013c75d1eda0a0c05881010082023463c802701e20ea41f7408d811a0404191408d8e3e1d74161811708de11ec7b680db082d009e080804105d6001c0468f5b1a320bec7d440138eba3db414180b10026059c69382bb0419001e02082eb004e) (ReplayFast.packedGroup 4 0x224599400b9b3210341b2806f054d00160158005006a2caa002c003000a161c0468b34800b00a406e4003830600040018ab9000601fc0158035000a000c003802b000227a45b8800b0dbe1b140758b7f08fe034c6d6816517110016001806b00c5000e0028113000a01ac00180231569000e001850900fa05ec002806b006e00044b08ab516de0484003858d13ca003423b807316c900362a48032800700140018248800b00ac001800516762acc02e800b0dbe1b1401a801301d604645aa400b8d0e18cc481822b005d001600281eb0a1200340058037148a29a4003802d136d003600685090006000402381210032001c0cf8017169225744f08b3f0b0e0d3400880390732024200bc03700fa05ec4b68971009224a2006c509002e006c00680cb156200dc4e5802d1589006e2848003001a006655882f300f9005e00281eb001a2912002c005003a006400b806b12c10066002850900d6006400d401d810e08d41198cb3007d006e55a803702b100660028037003200340708086801b36b423f800c80330484002850900d600646d680b308c611fc2108a5900ca2d9200cc121006e002c0cf800700d62dbc5b089e516d601845b44005802e000c035801d169e0014027894b00321a4c675890516b618246d685631316118c23f801b1f8e))) (q (q (ReplayFast.packedGroup 3 0x52005cb7700162e5200bc9e7001627b200ac39d05fa2d9c5cd80fd172d004e0358a5914ca00dc4db8a6301fa29a2008cd3d1d6204f473b800d1a42001c0c6806b002216642e2821f04be108c298401180d601442e2400f80120014001800f156e18240618ac1148a161c04585010a0a2af403b8ac2801f0024001802b157e07242a78abd1d6206344a28e0f01122912006c563004100260018009156600ac006803516a10036001800915660234002805d00a601ac5a78161008200ac1cc83af0029002e03d805b0a9e0ef4130400582c22cbc55780dd000600245938005166239dc2dc8eb1001e256c529800b1656) (ReplayFast.packedGroup 2 0x240618a5f000e27ac015806b16ca0ebc5c9829703fa259c006803116e500360358b65171a0e84038400b80120014001800f000e003406180670026002c2c38b790dfa015a005c00502c2002400780070006030c01580670022002c0b08009000a003c0038003018600ac033800d0026004400b806b075e)) (q (ReplayFast.packedGroup 1 0xe0008009000a2ae400389e900062dc40358b6302c22dfc01581030d36011414b83af1711000e00180090002019c55c400982c2002c00180051576) (ReplayFast.packedGroup 0 0x358001000a002455c8b63000e27a400181c70221))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25198 : (runProg 6 (evenMask 217) (s25198,get4 s25198 0) p25198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h89 h104 h105 h115 h118 h119 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s25198 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4438,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1195,(R Z6945 u13 13),Z1195,Z1195⟩,⟨(R u105 Z2165 105),Z7495,(R u105 Z2165 105),(R u105 Z2165 105)⟩,Z3158⟩,⟨⟨Z310,Z5170,Z310,Z310⟩,⟨(R u96 Z1450 96),Z7097,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2340 105),Z7758,(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3491⟩,⟨⟨Z702,(R (R Z6271 u11 11) u75 75),Z702,Z702⟩,⟨(R u96 Z1649 96),(R (R Z7252 u10 10) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u49 Z2578 49),Z3765⟩,⟨⟨Z999,Z6793,Z999,Z999⟩,⟨Z1899,(R (R Z7364 u11 11) u75 75),Z1899,Z1899⟩,(R (R (R Z2892 u104 104) u118 118) u128 128),Z4074⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4506,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),(R Z6977 u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,Z7530,Z2189,Z2189⟩,(R u127 (R u119 Z3252 119) 127)⟩,⟨⟨Z350,Z5433,Z350,Z350⟩,⟨(R Z1514 u89 89),Z7149,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2386 112),Z7852,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3540⟩,⟨⟨Z765,Z6577,Z765,Z765⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7286 u10 10) u118 118),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2665,Z3827⟩,⟨⟨Z1036,Z6828,Z1036,Z1036⟩,⟨Z1943,(R (R (R Z7391 u11 11) u75 75) u118 118),Z1943,Z1943⟩,Z2988,Z4182⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4614,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1347,(R Z7028 u118 118),Z1347,Z1347⟩,⟨(R u48 Z2253 48),Z7572,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3357⟩,⟨⟨Z498,Z5499,Z498,Z498⟩,⟨(R u96 Z1549 96),(R (R (R Z7185 u10 10) u11 11) u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2431 112),Z3637⟩,⟨⟨Z883,(R Z6743 u118 118),Z883,Z883⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7311 u11 11) u75 75),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u49 Z2698 49),Z3861⟩,⟨⟨Z1096,Z6891,Z1096,Z1096⟩,⟨Z1995,(R (R Z7418 u13 13) u118 118),Z1995,Z1995⟩,(R u127 Z3032 127),Z4274⟩⟩,⟨⟨⟨Z276,Z4803,Z276,Z276⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R Z7062 u11 11) u75 75),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2292,Z7651,Z2292,Z2292⟩,Z3434⟩,⟨⟨(R Z614 u75 75),Z6050,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1601 96),(R Z7207 u10 10),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u49 Z2495 49),Z3672⟩,⟨⟨Z945,(R (R Z6767 u11 11) u75 75),Z945,Z945⟩,⟨Z1853,(R (R Z7333 u11 11) u75 75),Z1853,Z1853⟩,(R Z2759 u50 50),Z3982⟩,⟨⟨(R Z1145 u118 118),(R (R Z6918 u11 11) u75 75),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u48 Z2044 48),(R Z7455 u13 13),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3092,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4454,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1212 32),Z6951,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u105 Z2169 105),Z7502,(R u105 Z2169 105),(R u105 Z2169 105)⟩,Z3184⟩,⟨⟨Z329,Z5209,Z329,Z329⟩,⟨(R u96 Z1457 96),Z7109,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2352 48),Z7768,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3498⟩,⟨⟨Z706,(R Z6314 u13 13),Z706,Z706⟩,⟨(R u96 Z1655 96),(R Z7257 u10 10),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u49 Z2591 49),Z3773⟩,⟨⟨Z1017,Z6800,Z1017,Z1017⟩,⟨(R Z1920 u97 97),(R (R Z7369 u11 11) u75 75),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u49 Z2904 49),Z4094⟩⟩,⟨⟨⟨Z173,Z4526,Z173,Z173⟩,⟨(R u25 (R u9 Z1257 9) 25),Z6993,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R u105 Z2218 105),Z7538,(R u105 Z2218 105),(R u105 Z2218 105)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z357,Z5437,Z357,Z357⟩,⟨(R Z1518 u89 89),Z7170,(R Z1518 u89 89),(R Z1518 u89 89)⟩,(R u112 Z2390 112),Z3560⟩,⟨⟨(R Z775 u75 75),(R (R Z6715 u11 11) u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1770,(R (R (R Z7295 u11 11) u13 13) u75 75),Z1770,Z1770⟩,Z2671,Z3842⟩,⟨⟨Z1040,Z6850,Z1040,Z1040⟩,⟨Z1959,(R Z7398 u13 13),Z1959,Z1959⟩,(R Z2996 u121 121),Z4206⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4662,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1354 u89 89),(R Z7041 u10 10),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2260 48),Z7591,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3378⟩,⟨⟨(R Z508 u73 73),Z5636,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1559 96),(R (R Z7189 u10 10) u13 13),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u127 (R u112 Z2435 112) 127),Z3644⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6750 u10 10),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1818,(R (R Z7317 u11 11) u75 75),Z1818,Z1818⟩,(R u119 (R u113 Z2719 113) 119),Z3866⟩,⟨⟨Z1108,(R Z6896 u118 118),Z1108,Z1108⟩,⟨(R u119 Z2017 119),(R Z7424 u13 13),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3052,Z4290⟩⟩,⟨⟨⟨Z287,Z4809,Z287,Z287⟩,⟨(R u32 Z1418 32),(R (R Z7067 u11 11) u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2318 u13 13) u41 41),Z7661,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,Z3452⟩,⟨⟨Z648,(R (R Z6174 u10 10) u13 13),Z648,Z648⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z7221 u10 10),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,(R u113 Z2507 113),Z3713⟩,⟨⟨(R (R Z962 u3 3) u17 17),(R (R Z6773 u11 11) u75 75),(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1864,(R (R (R Z7338 u11 11) u75 75) u118 118),Z1864,Z1864⟩,(R u127 (R u119 Z2822 119) 127),Z3998⟩,⟨⟨Z1159,(R (R Z6923 u11 11) u75 75),Z1159,Z1159⟩,⟨(R u48 Z2050 48),(R (R Z7463 u13 13) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3104 u128 128),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4474,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1221 32),Z6959,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2176,(R Z7507 u118 118),Z2176,Z2176⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z335,Z5314,Z335,Z335⟩,⟨(R u25 Z1471 25),Z7131,(R u25 Z1471 25),(R u25 Z1471 25)⟩,⟨(R u48 Z2362 48),Z7795,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3506⟩,⟨⟨Z720,Z6409,Z720,Z720⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7263 u10 10),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2638,Z3799⟩,⟨⟨Z1024,Z6815,Z1024,Z1024⟩,⟨Z1925,(R (R Z7375 u11 11) u75 75),Z1925,Z1925⟩,Z2958,Z4138⟩⟩,⟨⟨⟨Z186,Z4542,Z186,Z186⟩,⟨(R u25 (R u9 Z1266 9) 25),Z7000,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R u105 Z2229 105),Z7545,(R u105 Z2229 105),(R u105 Z2229 105)⟩,Z3326⟩,⟨⟨Z378,Z5454,Z378,Z378⟩,⟨(R u32 Z1530 32),(R (R (R Z7174 u10 10) u11 11) u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2403 48),Z3616⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6732 u11 11) u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R (R Z7301 u11 11) u13 13) u75 75),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R Z2676 u115 115),Z3849⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6871,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7405 u13 13),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3009,Z4226⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4710,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1358 u89 89),(R Z7052 u10 10),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u112 Z2274 112),Z7620,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3388⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z5800,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u32 Z1573 32),(R (R Z7194 u10 10) u13 13),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2471 48),Z3654⟩,⟨⟨Z924,(R Z6755 u10 10),Z924,Z924⟩,⟨Z1833,(R (R Z7322 u11 11) u75 75),Z1833,Z1833⟩,(R u113 Z2726 113),Z3871⟩,⟨⟨Z1124,(R Z6905 u10 10),Z1124,Z1124⟩,⟨(R u119 Z2022 119),(R Z7431 u13 13),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3075,Z4306⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5062,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1426 32),(R Z7073 u13 13),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2329,Z7677,Z2329,Z2329⟩,Z3458⟩,⟨⟨(R Z666 u73 73),(R (R Z6242 u11 11) u75 75),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1636 32),(R Z7229 u10 10),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2550 113),Z3756⟩,⟨⟨(R Z986 u115 115),(R (R Z6778 u11 11) u75 75),(R Z986 u115 115),(R Z986 u115 115)⟩,⟨(R Z1870 u104 104),(R (R Z7353 u11 11) u75 75),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u119 (R Z2836 u115 115) 119),Z4018⟩,⟨⟨(R u119 Z1178 119),(R (R Z6929 u11 11) u75 75),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z7476 u13 13),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,(R Z3127 u63 63),Z4390⟩⟩⟩,⟨⟨⟨⟨Z158,Z4490,Z158,Z158⟩,⟨(R u96 Z1236 96),(R Z6966 u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2180,Z7522,Z2180,Z2180⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨Z346,Z5388,Z346,Z346⟩,⟨Z1500,Z7137,Z1500,Z1500⟩,⟨(R u112 Z2376 112),(R Z7811 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3522⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z6426,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨Z1750,(R Z7271 u10 10),Z1750,Z1750⟩,Z2648,Z3816⟩,⟨⟨Z1029,Z6821,Z1029,Z1029⟩,⟨Z1931,(R (R Z7386 u11 11) u75 75),Z1931,Z1931⟩,(R Z2967 u50 50),Z4162⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4578,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1307,Z7006,Z1307,Z1307⟩,⟨(R u48 Z2243 48),Z7565,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3337⟩,⟨⟨(R Z401 u104 104),Z5469,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u32 Z1535 32),(R (R (R Z7179 u10 10) u11 11) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2410 48),Z3620⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6736,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,(R (R (R Z7306 u11 11) u13 13) u75 75),Z1796,Z1796⟩,Z2681,Z3857⟩,⟨⟨Z1091,(R Z6886 u13 13),Z1091,Z1091⟩,⟨Z1981,(R Z7411 u13 13),Z1981,Z1981⟩,(R Z3022 u63 63),Z4258⟩⟩,⟨⟨⟨Z267,Z4759,Z267,Z267⟩,⟨(R u25 Z1375 25),(R (R Z7056 u11 11) u75 75),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u112 Z2281 112),Z7646,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3397⟩,⟨⟨Z605,Z5990,Z605,Z605⟩,⟨(R u32 Z1578 32),(R Z7202 u10 10),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2477 112),Z3665⟩,⟨⟨(R Z933 u66 66),(R Z6763 u10 10),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1846,(R (R (R Z7327 u11 11) u75 75) u118 118),Z1846,Z1846⟩,Z2754,Z3878⟩,⟨⟨Z1138,(R (R Z6912 u10 10) u118 118),Z1138,Z1138⟩,⟨(R u48 Z2035 48),(R Z7447 u13 13),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3081,Z4330⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5145,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1440 96),Z7083,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2333 105),Z7735,(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3465⟩,⟨⟨Z671,(R (R Z6258 u11 11) u75 75),Z671,Z671⟩,⟨(R u96 Z1644 96),(R Z7237 u10 10),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2557 113),Z3761⟩,⟨⟨Z991,(R Z6784 u13 13),Z991,Z991⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7359 u11 11) u75 75),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R Z2864 u55 55),Z4058⟩,⟨⟨(R u119 Z1189 119),(R Z6934 u13 13),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2153,Z7489,Z2153,Z2153⟩,(R u127 Z3135 127),Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4442,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z1203 32),Z6947,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u105 Z2166 105),(R Z7496 u118 118),(R u105 Z2166 105),(R u105 Z2166 105)⟩,Z3163⟩,⟨⟨Z320,Z5176,Z320,Z320⟩,⟨(R u96 Z1451 96),Z7101,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2345,(R Z7760 u118 118),Z2345,Z2345⟩,Z3493⟩,⟨⟨Z703,(R (R (R Z6274 u11 11) u75 75) u118 118),Z703,Z703⟩,⟨(R u96 Z1650 96),(R Z7254 u10 10),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u49 Z2579 49),Z3767⟩,⟨⟨Z1001,Z6794,Z1001,Z1001⟩,⟨Z1905,(R (R (R Z7365 u11 11) u75 75) u118 118),Z1905,Z1905⟩,(R u49 Z2895 49),Z4078⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4514,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),Z6979,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2206,Z7533,Z2206,Z2206⟩,(R u127 (R u119 Z3254 119) 127)⟩,⟨⟨Z351,Z5434,Z351,Z351⟩,⟨(R Z1515 u89 89),Z7151,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2387 112),Z3553⟩,⟨⟨(R Z771 u75 75),Z6579,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7291 u10 10),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2666,Z3829⟩,⟨⟨Z1037,Z6839,Z1037,Z1037⟩,⟨Z1950,(R (R Z7395 u11 11) u75 75),Z1950,Z1950⟩,Z2989,Z4190⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4622,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,(R Z7030 u118 118),Z1348,Z1348⟩,⟨(R u48 Z2254 48),(R Z7573 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3359⟩,⟨⟨Z504,Z5503,Z504,Z504⟩,⟨(R u96 Z1556 96),(R (R (R Z7186 u10 10) u11 11) u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2432 112),Z3639⟩,⟨⟨Z894,Z6747,Z894,Z894⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7312 u11 11) u75 75),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R u49 Z2699 49),Z3862⟩,⟨⟨Z1101,Z6892,Z1101,Z1101⟩,⟨(R Z2002 u55 55),(R Z7420 u13 13),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3035,Z4278⟩⟩,⟨⟨⟨Z277,Z4804,Z277,Z277⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R (R Z7063 u11 11) u75 75) u118 118),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2295,Z7652,Z2295,Z2295⟩,Z3437⟩,⟨⟨(R Z616 u75 75),Z6078,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z7209 u10 10),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,(R u49 Z2496 49),Z3680⟩,⟨⟨Z954,(R (R Z6769 u11 11) u75 75),Z954,Z954⟩,⟨Z1854,(R (R Z7334 u11 11) u75 75),Z1854,Z1854⟩,(R u127 (R u119 Z2815 119) 127),Z3986⟩,⟨⟨(R Z1146 u118 118),(R (R Z6919 u11 11) u75 75),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u48 Z2045 48),(R (R Z7456 u13 13) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3099 u128 128),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4458,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1216 32),Z6953,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u105 Z2170 105),Z7503,(R u105 Z2170 105),(R u105 Z2170 105)⟩,Z3190⟩,⟨⟨Z330,Z5213,Z330,Z330⟩,⟨(R u96 Z1458 96),Z7110,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2359 48),(R Z7771 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3500⟩,⟨⟨Z714,(R Z6315 u13 13),Z714,Z714⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7259 u10 10),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2628,Z3774⟩,⟨⟨Z1018,Z6808,Z1018,Z1018⟩,⟨(R Z1922 u97 97),(R (R Z7371 u11 11) u75 75),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u49 (R u25 Z2908 25) 49),Z4126⟩⟩,⟨⟨⟨Z174,Z4530,Z174,Z174⟩,⟨(R u25 (R u9 Z1260 9) 25),Z6995,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨Z2223,Z7540,Z2223,Z2223⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z374,Z5438,Z374,Z374⟩,⟨Z1519,Z7171,Z1519,Z1519⟩,Z2399,Z3561⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6718,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1771,(R (R (R Z7297 u11 11) u13 13) u75 75),Z1771,Z1771⟩,Z2672,Z3845⟩,⟨⟨Z1042,Z6857,Z1042,Z1042⟩,⟨Z1968,(R Z7399 u13 13),Z1968,Z1968⟩,(R Z2997 u121 121),Z4210⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4666,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1355 u89 89),(R Z7043 u10 10),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2261 48),Z7594,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3380⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5677,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1560 96),(R (R Z7190 u10 10) u13 13),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2436 112),Z3645⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6751 u10 10),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1821,(R (R Z7318 u11 11) u75 75),Z1821,Z1821⟩,(R u119 (R u113 Z2720 113) 119),Z3868⟩,⟨⟨Z1113,(R (R (R Z6901 u10 10) u11 11) u75 75),Z1113,Z1113⟩,⟨(R u119 Z2019 119),(R Z7425 u13 13),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3054,Z4294⟩⟩,⟨⟨⟨Z288,Z4810,Z288,Z288⟩,⟨(R u32 Z1419 32),(R Z7068 u13 13),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2326 105),(R Z7662 u118 118),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3454⟩,⟨⟨Z654,(R (R Z6175 u10 10) u13 13),Z654,Z654⟩,⟨(R u96 Z1606 96),(R (R Z7222 u10 10) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2510 113),Z3716⟩,⟨⟨Z967,(R (R (R Z6774 u11 11) u75 75) u118 118),Z967,Z967⟩,⟨(R Z1866 u104 104),(R (R Z7340 u11 11) u75 75),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u119 Z2823 119),Z4002⟩,⟨⟨Z1160,(R (R Z6924 u11 11) u75 75),Z1160,Z1160⟩,⟨(R u105 Z2110 105),(R Z7465 u13 13),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3105,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4478,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1229 96),Z6961,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2177,Z7509,Z2177,Z2177⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z336,Z5318,Z336,Z336⟩,⟨(R u25 Z1477 25),(R Z7132 u118 118),(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨(R u48 Z2363 48),(R Z7803 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3517⟩,⟨⟨Z721,Z6410,Z721,Z721⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7264 u10 10),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2645,Z3800⟩,⟨⟨Z1025,Z6817,Z1025,Z1025⟩,⟨Z1927,(R (R Z7376 u11 11) u75 75),Z1927,Z1927⟩,Z2959,Z4146⟩⟩,⟨⟨⟨Z187,Z4546,Z187,Z187⟩,⟨(R u25 (R u9 Z1270 9) 25),Z7001,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨Z2232,(R Z7552 u118 118),Z2232,Z2232⟩,Z3328⟩,⟨⟨Z379,Z5464,Z379,Z379⟩,⟨(R u32 Z1532 32),(R (R (R Z7175 u10 10) u11 11) u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2405 48),Z3617⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6733 u13 13),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R (R (R Z7302 u11 11) u13 13) u75 75) u118 118),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,(R Z2677 u115 115),Z3852⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z6873,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z7406 u13 13) u118 118),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3019,Z4234⟩⟩,⟨⟨⟨Z247,Z4714,Z247,Z247⟩,⟨Z1360,(R (R (R Z7053 u11 11) u13 13) u75 75),Z1360,Z1360⟩,⟨(R u112 Z2275 112),Z7632,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3393⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5805,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1574 32),(R (R (R Z7197 u10 10) u13 13) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2472 112),Z3660⟩,⟨⟨Z927,(R Z6758 u10 10),Z927,Z927⟩,⟨Z1834,(R (R Z7323 u11 11) u75 75),Z1834,Z1834⟩,Z2748,Z3874⟩,⟨⟨Z1126,(R Z6907 u10 10),Z1126,Z1126⟩,⟨(R u119 Z2023 119),(R Z7433 u13 13),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3077,Z4314⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5064,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1430 32),(R Z7076 u13 13),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2330,(R Z7679 u118 118),Z2330,Z2330⟩,Z3460⟩,⟨⟨(R Z667 u73 73),(R (R Z6245 u11 11) u75 75),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1638 32),(R Z7230 u10 10),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u113 Z2551 113),Z3758⟩,⟨⟨(R Z988 u115 115),(R Z6779 u13 13),(R Z988 u115 115),(R Z988 u115 115)⟩,⟨Z1871,(R (R Z7354 u11 11) u75 75),Z1871,Z1871⟩,Z2840,Z4022⟩,⟨⟨(R u119 Z1181 119),(R (R Z6930 u11 11) u75 75),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R Z7478 u13 13),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,Z3130,Z4394⟩⟩⟩,⟨⟨⟨⟨Z159,Z4494,Z159,Z159⟩,⟨(R u96 Z1238 96),Z6972,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2181,Z7523,Z2181,Z2181⟩,(R u127 (R u119 Z3248 119) 127)⟩,⟨⟨Z347,Z5418,Z347,Z347⟩,⟨Z1506,Z7139,Z1506,Z1506⟩,⟨(R u112 Z2377 112),Z7816,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3524⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z6459,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1752,(R Z7281 u10 10),Z1752,Z1752⟩,(R Z2650 u50 50),Z3817⟩,⟨⟨Z1030,Z6823,Z1030,Z1030⟩,⟨Z1932,(R (R Z7387 u11 11) u75 75),Z1932,Z1932⟩,(R Z2968 u50 50),Z4170⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4602,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u25 Z1312 25),(R Z7011 u118 118),(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u48 Z2247 48),Z7566,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3339⟩,⟨⟨(R Z403 u104 104),Z5470,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u96 Z1546 96),(R (R (R Z7180 u10 10) u11 11) u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2428 112),Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6738,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1798,(R (R Z7307 u11 11) u75 75),Z1798,Z1798⟩,(R u49 Z2686 49),Z3858⟩,⟨⟨Z1093,Z6887,Z1093,Z1093⟩,⟨Z1984,(R Z7413 u13 13),Z1984,Z1984⟩,Z3023,Z4262⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4799,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1395,(R (R Z7058 u11 11) u75 75),Z1395,Z1395⟩,⟨(R u112 Z2285 112),(R Z7647 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3399⟩,⟨⟨Z606,(R Z6035 u10 10),Z606,Z606⟩,⟨(R u32 Z1580 32),(R Z7203 u10 10),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2480 112),Z3666⟩,⟨⟨(R Z934 u66 66),(R (R (R Z6764 u11 11) u13 13) u75 75),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1847,(R (R Z7329 u11 11) u75 75),Z1847,Z1847⟩,(R Z2755 u50 50),Z3879⟩,⟨⟨Z1142,(R Z6914 u10 10),Z1142,Z1142⟩,⟨(R u48 Z2038 48),(R (R Z7448 u13 13) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3082,Z4334⟩⟩,⟨⟨⟨Z300,Z5146,Z300,Z300⟩,⟨(R u96 Z1444 96),Z7085,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2334 105),(R Z7743 u118 118),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3467⟩,⟨⟨(R (R Z692 u10 10) u13 13),(R (R Z6262 u11 11) u75 75),(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1645 96),(R Z7248 u10 10),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2558 113),Z3762⟩,⟨⟨Z992,(R Z6787 u13 13),Z992,Z992⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7360 u11 11) u75 75),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z2865 u55 55),Z4062⟩,⟨⟨(R u119 Z1190 119),(R Z6936 u13 13),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R Z2159 u10 10) u41 41),Z7491,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3139,Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4446,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1206 32),Z6949,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u105 Z2167 105),Z7499,(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3181⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5185,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z7105,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2348,(R Z7762 u118 118),Z2348,Z2348⟩,Z3495⟩,⟨⟨Z704,(R (R Z6282 u11 11) u75 75),Z704,Z704⟩,⟨(R u96 Z1652 96),(R Z7255 u10 10),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u49 Z2589 49),Z3769⟩,⟨⟨Z1005,Z6796,Z1005,Z1005⟩,⟨(R Z1918 u97 97),(R (R Z7367 u11 11) u75 75),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u49 Z2898 49),Z4082⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4518,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z6981,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z7534 u118 118),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨Z352,Z5435,Z352,Z352⟩,⟨Z1516,Z7161,Z1516,Z1516⟩,(R u112 Z2388 112),Z3557⟩,⟨⟨(R Z773 u75 75),Z6713,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z7293 u11 11) u13 13) u75 75),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2667,Z3830⟩,⟨⟨Z1038,Z6842,Z1038,Z1038⟩,⟨Z1955,(R (R Z7396 u11 11) u75 75),Z1955,Z1955⟩,(R Z2993 u121 121),Z4198⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4638,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,(R (R (R Z7037 u10 10) u11 11) u75 75),Z1350,Z1350⟩,⟨(R u48 Z2255 48),Z7576,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3372⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5557,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1557 96),(R (R (R Z7187 u10 10) u11 11) u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u127 (R u112 Z2433 112) 127),Z3641⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R (R Z6748 u10 10) u11 11) u75 75),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7314 u11 11) u75 75),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u49 Z2700 49),Z3863⟩,⟨⟨Z1102,Z6893,Z1102,Z1102⟩,⟨(R u119 Z2015 119),(R Z7421 u13 13),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u127 Z3044 127),Z4282⟩⟩,⟨⟨⟨Z282,Z4807,Z282,Z282⟩,⟨(R (R Z1412 u75 75) u89 89),(R (R Z7065 u11 11) u75 75),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2303,(R Z7655 u118 118),Z2303,Z2303⟩,Z3439⟩,⟨⟨Z617,(R (R Z6106 u11 11) u75 75),Z617,Z617⟩,⟨(R u96 Z1603 96),(R (R Z7210 u10 10) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u49 Z2499 49),Z3684⟩,⟨⟨(R (R Z959 u3 3) u17 17),(R (R Z6770 u11 11) u75 75),(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1858,(R (R Z7335 u11 11) u75 75),Z1858,Z1858⟩,(R u119 Z2817 119),Z3990⟩,⟨⟨Z1148,(R (R Z6920 u11 11) u75 75),Z1148,Z1148⟩,⟨(R u48 Z2047 48),(R Z7458 u13 13),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3101 u128 128),Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4462,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1218 32),(R Z6954 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u105 Z2171 105),Z7504,(R u105 Z2171 105),(R u105 Z2171 105)⟩,Z3194⟩,⟨⟨Z331,Z5214,Z331,Z331⟩,⟨Z1463,(R Z7113 u118 118),Z1463,Z1463⟩,⟨(R u48 Z2360 48),Z7775,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3501⟩,⟨⟨Z715,Z6362,Z715,Z715⟩,⟨Z1712,(R (R Z7260 u10 10) u118 118),Z1712,Z1712⟩,Z2634,Z3793⟩,⟨⟨Z1019,Z6809,Z1019,Z1019⟩,⟨(R Z1923 u97 97),(R (R (R Z7372 u11 11) u75 75) u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u49 (R u25 Z2911 25) 49),Z4130⟩⟩,⟨⟨⟨Z184,Z4534,Z184,Z184⟩,⟨(R u25 Z1261 25),(R Z6996 u118 118),(R u25 Z1261 25),(R u25 Z1261 25)⟩,⟨(R u105 Z2226 105),(R Z7541 u118 118),(R u105 Z2226 105),(R u105 Z2226 105)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z375,Z5439,Z375,Z375⟩,⟨(R u32 Z1521 32),Z7172,(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2401,Z3613⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6719,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1773,(R (R (R Z7298 u11 11) u13 13) u75 75),Z1773,Z1773⟩,Z2673,Z3847⟩,⟨⟨Z1044,(R Z6858 u118 118),Z1044,Z1044⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7401 u13 13),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z2999,Z4218⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4694,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1356 u89 89),(R Z7044 u10 10),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2269 112),Z7599,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3384⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5678,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1561 96),(R (R Z7192 u10 10) u13 13),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u127 (R u112 Z2437 112) 127),Z3649⟩,⟨⟨Z920,(R Z6752 u10 10),Z920,Z920⟩,⟨Z1822,(R (R Z7319 u11 11) u75 75),Z1822,Z1822⟩,(R u113 Z2724 113),Z3869⟩,⟨⟨Z1114,(R (R Z6902 u10 10) u13 13),Z1114,Z1114⟩,⟨(R u119 Z2020 119),(R Z7428 u13 13),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3061,Z4298⟩⟩,⟨⟨⟨Z289,Z4910,Z289,Z289⟩,⟨(R u32 Z1420 32),(R Z7070 u13 13),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2327 105),Z7664,(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3455⟩,⟨⟨Z660,(R (R (R Z6234 u11 11) u13 13) u75 75),Z660,Z660⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z7224 u10 10),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,(R u113 Z2517 113),Z3724⟩,⟨⟨(R Z984 u115 115),(R (R Z6776 u11 11) u75 75),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R Z1867 u104 104),(R (R Z7341 u11 11) u75 75),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u127 (R u119 Z2828 119) 127),Z4010⟩,⟨⟨Z1165,(R (R Z6926 u11 11) u75 75),Z1165,Z1165⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z7467 u13 13),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,Z3115,Z4378⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z4482,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u96 Z1232 96),Z6962,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2178,Z7510,Z2178,Z2178⟩,(R Z3207 u128 128)⟩,⟨⟨Z343,Z5323,Z343,Z343⟩,⟨(R u25 Z1479 25),Z7135,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u48 Z2364 48),Z7807,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3519⟩,⟨⟨Z723,Z6413,Z723,Z723⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7267 u10 10) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2646,Z3810⟩,⟨⟨Z1027,Z6819,Z1027,Z1027⟩,⟨Z1929,(R (R (R Z7383 u11 11) u75 75) u118 118),Z1929,Z1929⟩,Z2962,Z4150⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4562,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u25 (R u9 Z1273 9) 25),Z7003,(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R Z2240 u75 75),Z7556,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3333⟩,⟨⟨Z380,Z5467,Z380,Z380⟩,⟨(R u32 Z1533 32),(R (R (R Z7176 u10 10) u11 11) u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2406 48),Z3618⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6734,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1789 u3 3) u33 33),(R (R (R Z7304 u11 11) u13 13) u75 75),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,(R Z2678 u115 115),Z3854⟩,⟨⟨Z1089,Z6883,Z1089,Z1089⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7408 u13 13),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R Z3020 u63 63),Z4242⟩⟩,⟨⟨⟨Z261,Z4722,Z261,Z261⟩,⟨(R u25 Z1362 25),(R (R Z7054 u11 11) u75 75),(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u112 Z2279 112),Z7643,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3394⟩,⟨⟨(R Z590 u11 11),Z5814,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1575 32),(R (R Z7199 u10 10) u13 13),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2473 112),Z3661⟩,⟨⟨(R Z930 u66 66),(R Z6761 u10 10),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1843,(R (R Z7324 u11 11) u75 75),Z1843,Z1843⟩,Z2749,Z3875⟩,⟨⟨Z1127,(R Z6908 u10 10),Z1127,Z1127⟩,⟨(R Z2025 u104 104),(R Z7444 u13 13),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3078,Z4318⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5089,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1431 32),(R (R Z7077 u13 13) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2331,(R Z7681 u118 118),Z2331,Z2331⟩,Z3463⟩,⟨⟨(R Z669 u73 73),(R (R Z6246 u11 11) u75 75),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1642 32),(R (R Z7233 u10 10) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2552 113),Z3759⟩,⟨⟨Z989,(R Z6781 u13 13),Z989,Z989⟩,⟨Z1873,(R (R Z7356 u11 11) u75 75),Z1873,Z1873⟩,(R Z2861 u55 55),Z4030⟩,⟨⟨Z1186,(R (R Z6931 u11 11) u75 75),Z1186,Z1186⟩,⟨Z2136,(R (R Z7482 u13 13) u118 118),Z2136,Z2136⟩,(R u127 Z3133 127),Z4402⟩⟩⟩,⟨⟨⟨⟨Z160,Z4498,Z160,Z160⟩,⟨(R u96 Z1241 96),Z6973,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2182,Z7525,Z2182,Z2182⟩,(R u127 Z3249 127)⟩,⟨⟨Z348,Z5423,Z348,Z348⟩,⟨Z1512,Z7146,Z1512,Z1512⟩,⟨(R u112 Z2378 112),(R Z7847 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3525⟩,⟨⟨(R Z749 u11 11),Z6463,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1755,(R Z7282 u10 10),Z1755,Z1755⟩,(R Z2651 u50 50),Z3823⟩,⟨⟨Z1031,(R Z6824 u118 118),Z1031,Z1031⟩,⟨Z1934,(R (R (R Z7389 u11 11) u75 75) u118 118),Z1934,Z1934⟩,(R Z2970 u50 50),Z4174⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4606,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u25 Z1316 25),Z7013,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u48 Z2248 48),Z7568,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3351⟩,⟨⟨(R Z404 u104 104),Z5483,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u96 Z1547 96),(R (R (R Z7182 u10 10) u11 11) u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2429 112),Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6739,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,(R (R Z7308 u11 11) u75 75),Z1800,Z1800⟩,(R u49 Z2687 49),Z3859⟩,⟨⟨Z1094,Z6888,Z1094,Z1094⟩,⟨Z1990,(R Z7414 u13 13),Z1990,Z1990⟩,(R Z3025 u63 63),Z4266⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4800,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R Z7059 u11 11) u75 75),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2286 112),Z7649,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3432⟩,⟨⟨(R Z612 u75 75),(R (R Z6038 u11 11) u75 75),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1599 96),(R Z7205 u10 10),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2483 112),Z3668⟩,⟨⟨Z936,(R (R Z6765 u11 11) u75 75),Z936,Z936⟩,⟨Z1848,(R (R Z7330 u11 11) u75 75),Z1848,Z1848⟩,(R Z2756 u50 50),Z3881⟩,⟨⟨(R Z1143 u118 118),(R Z6916 u10 10),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u48 Z2039 48),(R Z7450 u13 13),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3086,Z4338⟩⟩,⟨⟨⟨Z308,Z5158,Z308,Z308⟩,⟨(R u96 Z1445 96),Z7089,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2338 105),Z7745,(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3488⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R (R Z6269 u11 11) u75 75),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1646 96),(R Z7249 u10 10),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2574 u118 118),Z3763⟩,⟨⟨Z993,(R (R Z6788 u13 13) u118 118),Z993,Z993⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7361 u11 11) u75 75),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2866,Z4066⟩,⟨⟨(R u119 Z1192 119),(R Z6940 u13 13),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z2162 u10 10),Z7492,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u127 Z3147 127),Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z4450,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨(R u32 Z1210 32),Z6950,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u105 Z2168 105),Z7500,(R u105 Z2168 105),(R u105 Z2168 105)⟩,Z3182⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5208,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z7108,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2349 48),Z7767,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3496⟩,⟨⟨Z705,(R (R Z6290 u11 11) u75 75),Z705,Z705⟩,⟨(R u96 Z1653 96),(R Z7256 u10 10),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u49 Z2590 49),Z3771⟩,⟨⟨Z1016,Z6797,Z1016,Z1016⟩,⟨(R Z1919 u97 97),(R (R Z7368 u11 11) u75 75),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u49 (R u25 Z2902 25) 49),Z4090⟩⟩,⟨⟨⟨Z172,Z4522,Z172,Z172⟩,⟨(R u25 Z1255 25),Z6992,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u105 Z2217 105),Z7537,(R u105 Z2217 105),(R u105 Z2217 105)⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z354,Z5436,Z354,Z354⟩,⟨(R Z1517 u89 89),(R Z7166 u118 118),(R Z1517 u89 89),(R Z1517 u89 89)⟩,(R u112 Z2389 112),Z3559⟩,⟨⟨Z774,(R Z6714 u10 10),Z774,Z774⟩,⟨Z1765,(R (R (R Z7294 u11 11) u13 13) u75 75),Z1765,Z1765⟩,Z2670,Z3831⟩,⟨⟨Z1039,Z6848,Z1039,Z1039⟩,⟨Z1957,(R (R Z7397 u11 11) u75 75),Z1957,Z1957⟩,(R Z2994 u121 121),Z4202⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4658,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1353,(R Z7039 u10 10),Z1353,Z1353⟩,⟨(R u48 Z2259 48),Z7588,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3375⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5623,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1558 96),(R (R Z7188 u10 10) u13 13),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2434 112),Z3642⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6749 u10 10) u13 13),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R (R Z7315 u11 11) u75 75) u118 118),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u119 (R u113 Z2718 113) 119),Z3865⟩,⟨⟨Z1105,Z6895,Z1105,Z1105⟩,⟨Z2016,(R Z7422 u13 13),Z2016,Z2016⟩,(R (R Z3049 u115 115) u121 121),Z4286⟩⟩,⟨⟨⟨Z283,Z4808,Z283,Z283⟩,⟨Z1413,(R (R Z7066 u11 11) u75 75),Z1413,Z1413⟩,⟨Z2309,Z7659,Z2309,Z2309⟩,Z3451⟩,⟨⟨Z647,(R (R (R Z6170 u10 10) u11 11) u75 75),Z647,Z647⟩,⟨(R u96 Z1604 96),(R Z7212 u10 10),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3708⟩,⟨⟨(R (R Z960 u3 3) u17 17),(R (R Z6771 u11 11) u75 75),(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1860,(R (R Z7337 u11 11) u75 75),Z1860,Z1860⟩,(R u127 (R u119 Z2821 119) 127),Z3994⟩,⟨⟨Z1149,(R (R Z6922 u11 11) u75 75),Z1149,Z1149⟩,⟨(R u48 Z2048 48),(R Z7460 u13 13),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3103 u128 128),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4470,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1219 32),Z6958,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u105 Z2172 105),Z7506,(R u105 Z2172 105),(R u105 Z2172 105)⟩,Z3203⟩,⟨⟨Z334,Z5217,Z334,Z334⟩,⟨Z1466,Z7117,Z1466,Z1466⟩,⟨(R u48 Z2361 48),(R Z7790 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3505⟩,⟨⟨Z719,Z6378,Z719,Z719⟩,⟨Z1723,(R Z7262 u10 10),Z1723,Z1723⟩,Z2636,Z3794⟩,⟨⟨Z1022,Z6812,Z1022,Z1022⟩,⟨Z1924,(R (R Z7374 u11 11) u75 75),Z1924,Z1924⟩,Z2946,Z4134⟩⟩,⟨⟨⟨Z185,Z4538,Z185,Z185⟩,⟨(R u25 (R u9 Z1264 9) 25),Z6998,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R u105 Z2227 105),Z7544,(R u105 Z2227 105),(R u105 Z2227 105)⟩,Z3322⟩,⟨⟨Z377,Z5440,Z377,Z377⟩,⟨(R u32 Z1522 32),(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2402 48),Z3614⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6731 u10 10),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1786 u33 33),(R (R (R Z7299 u11 11) u13 13) u75 75),(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R Z2675 u115 115),Z3848⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6862,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1972 u104 104),(R Z7402 u13 13),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3008,Z4222⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4702,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1357 u89 89),(R Z7051 u10 10),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u112 Z2273 112),Z7602,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3385⟩,⟨⟨Z565,Z5723,Z565,Z565⟩,⟨Z1570,(R (R Z7193 u10 10) u13 13),Z1570,Z1570⟩,(R u48 Z2462 48),Z3651⟩,⟨⟨Z922,(R Z6754 u10 10),Z922,Z922⟩,⟨Z1828,(R (R Z7320 u11 11) u75 75),Z1828,Z1828⟩,(R u113 Z2725 113),Z3870⟩,⟨⟨Z1122,(R Z6903 u10 10),Z1122,Z1122⟩,⟨Z2021,(R (R Z7429 u13 13) u118 118),Z2021,Z2021⟩,Z3066,Z4302⟩⟩,⟨⟨⟨Z293,Z4953,Z293,Z293⟩,⟨(R u32 Z1425 32),(R Z7072 u13 13),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2328 105),Z7666,(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3456⟩,⟨⟨(R Z665 u73 73),(R (R Z6238 u11 11) u75 75),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z7228 u10 10),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),Z3733⟩,⟨⟨(R Z985 u115 115),(R (R Z6777 u11 11) u75 75),(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R Z1869 u104 104),(R (R Z7342 u11 11) u75 75),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u127 (R u119 Z2833 119) 127),Z4014⟩,⟨⟨(R Z1173 u55 55),(R (R (R Z6927 u11 11) u75 75) u118 118),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R Z7474 u13 13) u118 118),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,(R Z3126 u63 63),Z4382⟩⟩⟩,⟨⟨⟨⟨Z141,Z4486,Z141,Z141⟩,⟨(R u96 Z1235 96),Z6965,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2179,Z7511,Z2179,Z2179⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z344,Z5376,Z344,Z344⟩,⟨(R u25 Z1484 25),Z7136,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R u112 Z2375 112),(R Z7809 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3521⟩,⟨⟨Z724,Z6414,Z724,Z724⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7269 u10 10),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2647,Z3813⟩,⟨⟨Z1028,Z6820,Z1028,Z1028⟩,⟨Z1930,(R (R Z7385 u11 11) u75 75),Z1930,Z1930⟩,Z2965,Z4154⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4574,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u25 (R Z1276 u17 17) 25),(R Z7004 u118 118),(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨Z2242,(R Z7560 u118 118),Z2242,Z2242⟩,Z3335⟩,⟨⟨Z382,Z5468,Z382,Z382⟩,⟨(R u32 Z1534 32),(R (R (R Z7178 u10 10) u11 11) u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2408 48),Z3619⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6735,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1791 u3 3) u33 33),(R (R (R Z7305 u11 11) u13 13) u75 75),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,(R Z2679 u115 115),Z3855⟩,⟨⟨Z1090,(R (R Z6885 u11 11) u75 75),Z1090,Z1090⟩,⟨Z1977,(R Z7410 u13 13),Z1977,Z1977⟩,(R Z3021 u63 63),Z4254⟩⟩,⟨⟨⟨Z262,Z4742,Z262,Z262⟩,⟨(R u25 Z1371 25),(R (R Z7055 u11 11) u75 75),(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u112 Z2280 112),Z7644,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3395⟩,⟨⟨(R Z591 u10 10),(R (R Z5966 u11 11) u75 75),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1577 32),(R (R Z7201 u10 10) u13 13),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2476 112),Z3663⟩,⟨⟨(R Z932 u66 66),(R Z6762 u10 10),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1844,(R (R Z7326 u11 11) u75 75),Z1844,Z1844⟩,Z2750,Z3877⟩,⟨⟨Z1129,(R Z6909 u10 10),Z1129,Z1129⟩,⟨(R u48 Z2032 48),(R Z7445 u13 13),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3080,Z4326⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5100,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1432 32),Z7082,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2332 105),Z7686,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3464⟩,⟨⟨(R Z670 u73 73),(R (R Z6254 u11 11) u75 75),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1643 96),(R Z7235 u10 10),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2556 113),Z3760⟩,⟨⟨Z990,(R Z6783 u13 13),Z990,Z990⟩,⟨Z1874,(R (R (R Z7357 u11 11) u75 75) u118 118),Z1874,Z1874⟩,(R Z2862 u55 55),Z4054⟩,⟨⟨(R u119 Z1187 119),(R Z6932 u13 13),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2150,(R Z7487 u13 13),Z2150,Z2150⟩,(R u127 Z3134 127),Z4410⟩⟩⟩,⟨⟨⟨⟨Z161,Z4502,Z161,Z161⟩,⟨(R u96 Z1242 96),Z6974,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2188,(R Z7526 u118 118),Z2188,Z2188⟩,(R u127 (R u119 Z3251 119) 127)⟩,⟨⟨Z349,Z5432,Z349,Z349⟩,⟨(R Z1513 u89 89),(R Z7147 u118 118),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2385 112),(R Z7848 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3536⟩,⟨⟨Z764,Z6546,Z764,Z764⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7284 u10 10) u118 118),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R Z2652 u50 50),Z3826⟩,⟨⟨Z1035,Z6827,Z1035,Z1035⟩,⟨Z1941,(R (R (R Z7390 u11 11) u75 75) u118 118),Z1941,Z1941⟩,(R Z2971 u50 50),Z4178⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4610,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1325,(R Z7022 u118 118),Z1325,Z1325⟩,⟨(R u48 Z2249 48),Z7570,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3352⟩,⟨⟨(R Z405 u104 104),Z5492,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u96 Z1548 96),(R (R (R (R Z7183 u10 10) u11 11) u75 75) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u127 (R u112 Z2430 112) 127),Z3635⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6742,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1809,(R (R Z7310 u11 11) u75 75),Z1809,Z1809⟩,(R u49 Z2688 49),Z3860⟩,⟨⟨Z1095,Z6889,Z1095,Z1095⟩,⟨Z1992,(R Z7417 u13 13),Z1992,Z1992⟩,(R u127 Z3031 127),Z4270⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4802,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1408 u89 89),(R (R Z7060 u11 11) u75 75),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2287 112),Z7650,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3433⟩,⟨⟨(R Z613 u75 75),Z6046,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1600 96),(R Z7206 u10 10),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3670⟩,⟨⟨Z941,(R (R Z6766 u11 11) u75 75),Z941,Z941⟩,⟨Z1852,(R (R Z7331 u11 11) u75 75),Z1852,Z1852⟩,(R Z2757 u50 50),Z3974⟩,⟨⟨(R Z1144 u118 118),(R (R (R Z6917 u11 11) u13 13) u75 75),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u48 Z2041 48),(R Z7452 u13 13),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3087,Z4342⟩⟩,⟨⟨⟨Z309,Z5163,Z309,Z309⟩,⟨(R u96 Z1446 96),(R Z7090 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2339 105),Z7747,(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3489⟩,⟨⟨(R Z697 u10 10),(R (R Z6270 u11 11) u75 75),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1648 96),(R Z7251 u10 10),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u49 Z2577 49),Z3764⟩,⟨⟨Z997,(R Z6792 u13 13),Z997,Z997⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7362 u11 11) u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u119 Z2873 119),Z4070⟩,⟨⟨(R u119 Z1193 119),(R (R Z6941 u13 13) u118 118),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u105 Z2164 105),Z7493,(R u105 Z2164 105),(R u105 Z2164 105)⟩,(R Z3156 u121 121),Z4434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25198 ok25198)
