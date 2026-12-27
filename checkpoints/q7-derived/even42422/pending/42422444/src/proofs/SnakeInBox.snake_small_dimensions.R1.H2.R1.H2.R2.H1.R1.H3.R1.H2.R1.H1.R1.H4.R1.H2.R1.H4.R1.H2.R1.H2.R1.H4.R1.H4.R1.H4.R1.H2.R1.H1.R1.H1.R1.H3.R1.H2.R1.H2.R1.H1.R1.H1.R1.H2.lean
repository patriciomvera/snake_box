import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s25263 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9372026940224896368670) (lf 1138821) (lf 1138821)) (node (lf 31889461510195) (lf 1126007669787672644) (lf 31889461510195) (lf 31889461510195)) (node (lf 64327135158293) (lf 891802896105242644) (lf 64327135158293) (lf 64327135158293)) (lf 2056315)) (node (node (lf 936845490254913676) (lf 8043681238323460374586) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9224227824150619963546) (lf 137448886583316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 84670180376602) (lf 121510733373595) (lf 121510733373595)) (lf 3375377)) (node (node (lf 8043618171440365453450) (lf 1318962) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 135255500439656) (lf 1614019) (lf 1614019)) (node (lf 1827025) (lf 945849385739501610) (lf 1827025) (lf 1827025)) (lf 3383707)) (node (node (lf 1400875) (lf 141297579343898) (lf 1400875) (lf 1400875)) (node (lf 14027432077) (lf 84671925747738) (lf 14027432077) (lf 14027432077)) (node (lf 69276682272814) (lf 945866985710436426) (lf 69276682272814) (lf 69276682272814)) (lf 9150296715071022415900))) (node (node (node (lf 11476770955) (lf 9298239969427482083368) (lf 11476770955) (lf 11476770955)) (node (lf 103366442524836) (lf 1157552661676752978) (lf 103366442524836) (lf 103366442524836)) (node (lf 1761367) (lf 81371645493268) (lf 1761367) (lf 1761367)) (lf 9372081034555501134010)) (node (node (lf 99516339658901) (lf 9372026955618059157562) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058205) (lf 111061680865316) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956382669815962) (lf 909811794909413402) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506473)) (node (node (lf 121508719730837) (lf 88520216641548) (lf 121508719730837) (lf 121508719730837)) (node (lf 963883583378350274) (lf 1125977981564436492) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16242262210) (lf 909820591002435626) (lf 16242262210) (lf 16242262210)) (lf 5829873768000938803216)) (node (node (lf 24741897609229) (lf 1157532867380150308) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 108863060820010) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194345) (lf 1126010965705261130) (lf 16175194345) (lf 16175194345)) (lf 7527109337371195686940))) (node (node (node (lf 95118293049483) (lf 9150566940944269787182) (lf 95118293049483) (lf 95118293049483)) (node (lf 8120639529) (lf 9395650572) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 9224281845351552991252) (lf 5973385289) (lf 5973385289)) (lf 69827243663423)) (node (node (lf 5838921753) (lf 9371927886321861476428) (lf 5838921753) (lf 5838921753)) (node (lf 12819325087) (lf 137450362978346) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 7748398213060121411620) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 270367) (lf 141298653839402) (lf 270367) (lf 270367)) (node (lf 1044953874766045382) (lf 1107962482066341900) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131957033337000) (lf 111063962566706) (lf 131957033337000) (lf 131957033337000)) (lf 9298140877041540218896)) (node (node (lf 1433647) (lf 1157540564364312618) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 945863683417456708) (lf 16174948559) (lf 16174948559)) (lf 69827109511255) (lf 9298140883638609985564))) (node (node (node (lf 96217938927759) (lf 9150666023434607001652) (lf 96217938927759) (lf 96217938927759)) (node (lf 34638576050203) (lf 15570419816) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 9076536759274302636058) (lf 1794139) (lf 1794139)) (lf 9445881518900173848766)) (node (node (lf 50031738740763) (lf 9372063014101892137072) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 137452107808836) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 909835987386449956) (lf 14967038159) (lf 14967038159)) (lf 3441009)) (node (node (lf 98967590600869) (lf 765700457271476244) (lf 98967590600869) (lf 98967590600869)) (node (lf 8634058123378647646346) (lf 738671712278970388) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772262573) (lf 1071965576119566404) (lf 15772262573) (lf 15772262573)) (lf 9371864807339775852568)) (node (node (lf 3288702993) (lf 141302814277682) (lf 3288702993) (lf 3288702993)) (node (lf 120410819158163) (lf 1126010967047487562) (lf 120410819158163) (lf 120410819158163)) (lf 1144050661371822294) (lf 7527109338470707314718)))) (node (node (node (node (lf 1597579) (lf 7379535391378320605224) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 17248600180) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 9076536755975767752724) (lf 119311307530437) (lf 119311307530437)) (lf 69827243499579)) (node (node (lf 115459056894099) (lf 9371846811632964010042) (lf 115459056894099) (lf 115459056894099)) (node (lf 4094124061) (lf 107762474844186) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066907) (lf 7453367395972985421850) (lf 122610245066907) (lf 122610245066907)) (lf 3490065)) (node (node (lf 33537051025429) (lf 2105542) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 137454926381166) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 891820489767944234) (lf 1810641) (lf 1810641)) (lf 981891931620196380)) (node (node (lf 3892674603) (lf 945844442769276954) (lf 3892674603) (lf 3892674603)) (node (lf 8117504253868195217548) (lf 90169483345956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485263) (lf 115462009421906) (lf 140203773485263) (lf 140203773485263)) (lf 8043537106642709839900))) (node (node (node (lf 13624270987) (lf 9372080988917983051816) (lf 13624270987) (lf 13624270987)) (node (lf 846777897163456660) (lf 1126015366369067090) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 135804250415303) (lf 7453367392674450538516) (lf 135804250415303) (lf 135804250415303)) (lf 9372076526007534436538)) (node (node (lf 117110136348821) (lf 9371864833728054919240) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091037) (lf 11006804004) (lf 16980091037) (lf 16980091037)) (node (lf 6241869853) (lf 9076743924857162055706) (lf 6241869853) (lf 6241869853)) (lf 3506477)) (node (node (lf 8117414157133615890572) (lf 88520081686540) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1646665) (lf 693631311784656908) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 9224317886243199926314) (lf 62129453998121) (lf 62129453998121)) (lf 6346391609265000529936)) (node (node (lf 103915460059301) (lf 1157555957124677668) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297862) (lf 1071950179332898858) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9445818464106941382832) (lf 8043618171436002656284))) (node (node (node (lf 95118293082253) (lf 9298276001523035996206) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639129) (lf 9396191244) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 1107966880113393684) (lf 5973286937) (lf 5973286937)) (lf 115457138711704186097745982)) (node (node (lf 712759) (lf 9372026966613175435342) (lf 712759) (lf 712759)) (node (lf 17114325175) (lf 14093533234) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 9224137738959569895460) (lf 16980353181) (lf 16980353181)) (lf 3391829)) (node (node (lf 1319071) (lf 13288874126) (lf 1319071) (lf 1319071)) (node (lf 49483258363979) (lf 945864782794866700) (lf 49483258363979) (lf 49483258363979)) (node (lf 2056427) (lf 135253218738226) (lf 2056427) (lf 2056427)) (lf 5829873772398985314328)) (node (node (lf 12819226795) (lf 141298653626410) (lf 12819226795) (lf 12819226795)) (node (lf 14027432081) (lf 1126007668512604228) (lf 14027432081) (lf 14027432081)) (lf 65978684325942) (lf 6862945487022662680606))) (node (node (node (lf 783713206245908618) (lf 8043618185729653817398) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67623924949019) (lf 16778379386) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909840411) (lf 891806195042828314) (lf 52232909840411) (lf 52232909840411)) (lf 1056889)) (node (node (lf 102814874558611) (lf 88520082333708) (lf 102814874558611) (lf 102814874558611)) (node (lf 2105535) (lf 1622132) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 1107994370991112228) (lf 14966972575) (lf 14966972575)) (lf 3539313)) (node (node (lf 12282355881) (lf 1157536164841340948) (lf 12282355881) (lf 12282355881)) (node (lf 51132458688581) (lf 909808498119360532) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980222125) (lf 7748542345840383574084) (lf 16980222125) (lf 16980222125)) (lf 6346391615862070296604)) (node (node (lf 7583703057) (lf 141303753916466) (lf 7583703057) (lf 7583703057)) (node (lf 133605092909203) (lf 130851414114414) (lf 133605092909203) (lf 133605092909203)) (lf 1144050111280234678) (lf 8043618172535514284062)))) (node (node (node (node (lf 11074117765) (lf 9150422822457658785832) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412517) (lf 141304023007354) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 7748398204264028389396) (lf 117112149942421) (lf 117112149942421)) (lf 139105067229403)) (node (node (lf 46732801155093) (lf 9150512904345811009594) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009373) (lf 127553684439066) (lf 4094009373) (lf 4094009373)) (node (lf 120410684874907) (lf 9076680874462378754074) (lf 120410684874907) (lf 120410684874907)) (lf 3490073)) (node (node (lf 85837127663781805736280076) (lf 17248698450) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5637767237) (lf 765690011374141452) (lf 5637767237) (lf 5637767237)) (node (lf 2105561) (lf 945864784808132650) (lf 2105561) (lf 2105561)) (lf 981891933633462330)) (node (node (lf 129205167055019) (lf 88521021751322) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912858300615) (lf 945846091231412260) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080995317913600174) (lf 1126030762014883950) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 6862972507520915324956))) (node (node (node (lf 7453250302387237781643) (lf 9372026947921477763116) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16577405111) (lf 1157560360137310318) (lf 16577405111) (lf 16577405111)) (node (lf 999917878962176198) (lf 1044943975134068756) (lf 999917878962176198) (lf 999917878962176198)) (lf 14020102025499227422780)) (node (node (lf 7822230218758660702340) (lf 9298140907827865796680) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341791) (lf 107763548586026) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 9076870025646728658970) (lf 8389369933) (lf 8389369933)) (lf 3424565)) (node (node (lf 105014032031887) (lf 1157552656979132428) (lf 105014032031887) (lf 105014032031887)) (node (lf 119310502125765) (lf 765688905822715916) (lf 119310502125765) (lf 119310502125765)) (node (lf 61579698176040) (lf 9224443987032766529578) (lf 61579698176040) (lf 61579698176040)) (lf 7822194185559232315408)) (node (node (lf 12684992683) (lf 93469293297706) (lf 12684992683) (lf 12684992683)) (node (lf 1712209) (lf 107761669537842) (lf 1712209) (lf 1712209)) (lf 137455464243410) (lf 9371783744745506291740))) (node (node (node (lf 112711552966797) (lf 7896044232040197341236) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622837) (lf 10335928346) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 738675004639838234) (lf 16711885015) (lf 16711885015)) (lf 140204578824383)) (node (node (lf 118757994471572) (lf 9372026971011221946454) (lf 118757994471572) (lf 118757994471572)) (node (lf 9371806279240076607646) (lf 16509747250) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 945846087204618276) (lf 6376087583) (lf 6376087583)) (lf 3375457)) (node (node (lf 1351717) (lf 10805690484) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 1126008767890014220) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 1107996566926999602) (lf 16040943819) (lf 16040943819)) (lf 8043483061248158040088)) (node (node (lf 12819226767) (lf 107762944606258) (lf 12819226767) (lf 12819226767)) (node (lf 1728595) (lf 13288718452) (lf 1728595) (lf 1728595)) (lf 136905775538359) (lf 8043555122140730982430))) (node (node (node (lf 927837191354310794) (lf 9371846809433940754486) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 138001394393259) (lf 9932521492) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072694811) (lf 765696606833295386) (lf 67626072694811) (lf 67626072694811)) (lf 2105593)) (node (node (lf 102815008776339) (lf 1163297) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105533) (lf 127556905664586) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 9076707901557701165092) (lf 778321) (lf 778321)) (lf 3375485)) (node (node (lf 1384489) (lf 88520619098132) (lf 1384489) (lf 1384489)) (node (lf 14027432139) (lf 1125981280233537556) (lf 14027432139) (lf 14027432139)) (node (lf 138554170245292) (lf 9224281871739832057924) (lf 138554170245292) (lf 138554170245292)) (lf 6862900449926877265948)) (node (node (lf 16174686383) (lf 1157536168062566468) (lf 16174686383) (lf 16174686383)) (node (lf 8929188018558074372242) (lf 1126035156303298678) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 66528306077785) (lf 9371783745845017919518)))) (node (node (node (node (lf 13221798021) (lf 9371864816135868874792) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593222676) (lf 1157555959674814538) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 990910679573217428) (lf 882786895388885012) (lf 990910679573217428) (lf 990910679573217428)) (lf 140204578791643)) (node (node (lf 117108257235091) (lf 9298140900131284402234) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685107373) (lf 93469494558756) (lf 12685107373) (lf 12685107373)) (node (lf 8191345281055680184474) (lf 1044943975536721946) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440925)) (node (node (lf 103914386186381) (lf 2105460) (lf 103914386186381) (lf 103914386186381)) (node (lf 918844288368394372) (lf 909805199450259468) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9445732885817342951584) (lf 1107994371393765418) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 5756068777307456864272)) (node (node (lf 1053944578930204810) (lf 1125988427864424474) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 122609439695047) (lf 1107975677817045028) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856913489) (lf 8781596046065551425610) (lf 62129856913489) (lf 62129856913489)) (lf 6863008536317934354460))) (node (node (node (lf 42334217707533) (lf 9371756733043346669614) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655833) (lf 1157562559697469558) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553951430) (lf 1126008768426885140) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153060609606779068)) (node (node (lf 3691241497) (lf 9298276015816687157320) (lf 3691241497) (lf 3691241497)) (node (lf 8523341871) (lf 127554758180906) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 9224480007033692536858) (lf 14832853197) (lf 14832853197)) (lf 3440961)) (node (node (lf 999903581619609754) (lf 1125988426924900364) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 128107132035269) (lf 108861046800396) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 1071964470836232242) (lf 132506789159081) (lf 132506789159081)) (lf 7822257235954015617040)) (node (node (lf 103915460010125) (lf 108863060975658) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416017) (lf 9530409010) (lf 5436416017) (lf 5436416017)) (lf 68727329169461) (lf 8043708243428550230044))) (node (node (node (lf 7527046286980976582794) (lf 9150512901047276126260) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1531963) (lf 13154500676) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 7748371185964799000602) (lf 14564368537) (lf 14564368537)) (lf 9445881521099734106334)) (node (node (lf 1269787) (lf 9372026973210245202010) (lf 1269787) (lf 1269787)) (node (lf 499769) (lf 115461874925636) (lf 499769) (lf 499769)) (node (lf 8523603999) (lf 7748515306650433257508) (lf 8523603999) (lf 8523603999)) (lf 3514795)) (node (node (lf 99517413531813) (lf 137449759162490) (lf 99517413531813) (lf 99517413531813)) (node (lf 129207314800843) (lf 945832895347048460) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 130849669234738) (lf 15772246187) (lf 15772246187)) (lf 6862999526919656341528)) (node (node (lf 1450033) (lf 111061479538738) (lf 1450033) (lf 1450033)) (node (lf 6040502355) (lf 1044946173754671178) (lf 6040502355) (lf 6040502355)) (lf 140204310421719) (lf 8043591150937750011934))) (node (node (node (lf 10035389090458612408332) (lf 9371927874227233570870) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 138001260044443) (lf 115458653700116) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439179) (lf 108861986324506) (lf 121510733439179) (lf 121510733439179)) (lf 3482023)) (node (node (lf 6862900449933387776138) (lf 17248190484) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1450145) (lf 127557442535506) (lf 1450145) (lf 1450145)) (node (lf 1056849) (lf 9224443983734231646244) (lf 1056849) (lf 1056849)) (lf 3473789)) (node (node (lf 15637749925) (lf 1157562553120800788) (lf 15637749925) (lf 15637749925)) (node (lf 14832738507) (lf 882790198889971738) (lf 14832738507) (lf 14832738507)) (node (lf 62129856700463) (lf 9224317900536851087428) (lf 62129856700463) (lf 62129856700463)) (lf 7822131141761518780444)) (node (node (lf 11879653521) (lf 1157555959272161348) (lf 11879653521) (lf 11879653521)) (node (lf 48933972369477) (lf 891797398547021844) (lf 48933972369477) (lf 48933972369477)) (lf 136905775456441) (lf 8855419026968287068190))))) (node (node (node (node (node (lf 1204357) (lf 9372080983420424912926) (lf 1204357) (lf 1204357)) (node (lf 3624304691) (lf 1157562556342026308) (lf 3624304691) (lf 3624304691)) (node (lf 64327135043605) (lf 7748371182666264117268) (lf 64327135043605) (lf 64327135043605)) (lf 69827377979483)) (node (node (lf 10403094675) (lf 8855337977568157040698) (lf 10403094675) (lf 10403094675)) (node (lf 1126003273486385306) (lf 90170288537626) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 138003542139035) (lf 1107970178647736346) (lf 138003542139035) (lf 138003542139035)) (lf 3408145)) (node (node (lf 8043618172539877081226) (lf 13154656324) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630403) (lf 137454523727976) (lf 1630403) (lf 1630403)) (node (lf 2105567) (lf 93466273398826) (lf 2105567) (lf 2105567)) (lf 3473791)) (node (node (lf 32438747504683) (lf 882794047985975322) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738501) (lf 1107970180258906138) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735759) (lf 111063962910794) (lf 140203907735759) (lf 140203907735759)) (lf 9297870667660967264284))) (node (node (node (lf 13624254603) (lf 9372026945722454507560) (lf 13624254603) (lf 13624254603)) (node (lf 103366442524820) (lf 1157555960211685458) (lf 103366442524820) (lf 103366442524820)) (node (lf 7986667603) (lf 1107966880112853012) (lf 7986667603) (lf 7986667603)) (lf 9372081034555501002938)) (node (node (lf 117108257235077) (lf 9298276008120105762874) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980091061) (lf 115459727441956) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 9076707896060143026202) (lf 6241869909) (lf 6241869909)) (lf 3522857)) (node (node (lf 8117288054694580748428) (lf 725160913262510092) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 113263121064130) (lf 891794099475218444) (lf 113263121064130) (lf 113263121064130)) (node (lf 1908841) (lf 9076707904856236048426) (lf 1908841) (lf 1908841)) (lf 6862891436130552741904)) (node (node (lf 11068316686594672508940) (lf 1157536165915082788) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 131406606491847) (lf 909820592747266090) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175194321) (lf 1126030756914561134) (lf 16175194321) (lf 16175194321)) (lf 7600896313666168111132))) (node (node (node (lf 112710479093899) (lf 9298140893534214635566) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639513) (lf 107761535320076) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 945837293393559572) (lf 8120901717) (lf 8120901717)) (lf 69826975227999)) (node (node (lf 450591) (lf 9372026965513663807564) (lf 450591) (lf 450591)) (node (lf 17114325179) (lf 13153894450) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 8781415881189735350308) (lf 14832803997) (lf 14832803997)) (lf 3408201)) (node (node (lf 270365) (lf 10805690418) (lf 270365) (lf 270365)) (node (lf 1044953874766045380) (lf 1125976880844259340) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136355079848104) (lf 115462009143346) (lf 136355079848104) (lf 136355079848104)) (lf 9371927853336512643088)) (node (node (lf 11879702699) (lf 1157552658992398378) (lf 11879702699) (lf 11879702699)) (node (lf 14027448465) (lf 1044942875219787844) (lf 14027448465) (lf 14027448465)) (lf 69827109511223) (lf 9371927859933582409756))) (node (node (node (lf 113811198713999) (lf 9372026952319524274228) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624193450011) (lf 15973073006) (lf 67624193450011) (lf 67624193450011)) (node (lf 51133398278219) (lf 9224110711864247484442) (lf 51133398278219) (lf 51133398278219)) (lf 2105473)) (node (node (lf 49480036745243) (lf 9372081028500401651824) (lf 49480036745243) (lf 49480036745243)) (node (lf 1564857) (lf 13557612618) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 945864784405479460) (lf 17114587351) (lf 17114587351)) (lf 3457393)) (node (node (lf 94569275629700) (lf 1157518572655034388) (lf 94569275629700) (lf 94569275629700)) (node (lf 8634058124478159274122) (lf 81373390323732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517069) (lf 108864805437508) (lf 16980517069) (lf 16980517069)) (lf 9372026936926361485336)) (node (node (lf 7583703085) (lf 141303216980018) (lf 7583703085) (lf 7583703085)) (node (lf 133604958691475) (lf 1044950571801182290) (lf 133604958691475) (lf 133604958691475)) (lf 1144050661371822262) (lf 7600896314765679738910)))) (node (node (node (node (lf 1597587) (lf 7600896320263237877800) (lf 1597587) (lf 1597587)) (node (lf 31339638579237) (lf 135253219090550) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530389) (lf 765693303869227028) (lf 119311307530389) (lf 119311307530389)) (lf 69277555056698)) (node (node (lf 1220629) (lf 7822338323837052616762) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 13288816666) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356811) (lf 7748515301152875118618) (lf 138003676356811) (lf 138003676356811)) (lf 3522833)) (node (node (lf 33537051025421) (lf 13557309514) (lf 33537051025421) (lf 33537051025421)) (node (lf 46184589230149) (lf 16509747316) (lf 46184589230149) (lf 46184589230149)) (node (lf 2105565) (lf 7453367404769078444074) (lf 2105565) (lf 2105565)) (lf 878304192522305566)) (node (node (lf 3892690987) (lf 1157540563290570778) (lf 3892690987) (lf 3892690987)) (node (lf 1695823) (lf 882795696448110628) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 1108000970342580306) (lf 140203773255855) (lf 140203773255855)) (lf 6862963500321660567580))) (node (node (node (lf 11476885643) (lf 9371765739143089799212) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 141302814376040) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 7748515297854340235284) (lf 122609976631495) (lf 122609976631495)) (lf 2072701)) (node (node (lf 6641530511650192507012) (lf 9298086864632337252424) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564735) (lf 135250937036836) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1044919783730774042) (lf 6241820749) (lf 6241820749)) (lf 3522861)) (node (node (lf 1302559) (lf 882794047046451212) (lf 1302559) (lf 1302559)) (node (lf 12101532535098593321028) (lf 7748326142271943819276) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66527500509225) (lf 8781695107665167712298) (lf 66527500509225) (lf 66527500509225)) (lf 6862900443329807499280)) (node (node (lf 95119232770189) (lf 141298250973220) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191291231262545068174) (lf 93468018769962) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846348531) (lf 8855274910680699322396))) (node (node (node (lf 112711552868493) (lf 9372062977818008420398) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622839) (lf 135249326424076) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 1125981278891311124) (lf 8120901657) (lf 8120901657)) (lf 115457138711701987074490430)) (node (node (lf 47282624118808) (lf 9372026969911710318676) (lf 47282624118808) (lf 47282624118808)) (node (lf 12819226783) (lf 15570108466) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 882795691481907236) (lf 6376087639) (lf 6376087639)) (lf 3424597)) (node (node (lf 1319069) (lf 17248600206) (lf 1319069) (lf 1319069)) (node (lf 5235114059) (lf 1044943974597197836) (lf 5235114059) (lf 5235114059)) (node (lf 1925323) (lf 137452242026546) (lf 1925323) (lf 1925323)) (lf 6346382606463792283672)) (node (node (lf 11745452175) (lf 1157560355573907498) (lf 11745452175) (lf 11745452175)) (node (lf 16174948553) (lf 111063963123786) (lf 16174948553) (lf 16174948553)) (lf 69277219209270) (lf 8043537107742221467678))) (node (node (node (lf 927828394321764490) (lf 8855274924974350483510) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 67623924883483) (lf 84672327663636) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626341195803) (lf 7748398207562563272730) (lf 67626341195803) (lf 67626341195803)) (lf 1056881)) (node (node (lf 120407060603027) (lf 17247928353) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548473) (lf 16510402678) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 1126008769500626980) (lf 17114587295) (lf 17114587295)) (lf 3408249)) (node (node (lf 1425576) (lf 945844442366623764) (lf 1425576) (lf 1425576)) (node (lf 42336231399437) (lf 945837295138390036) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554573144268) (lf 8781560013969997512772) (lf 138554573144268) (lf 138554573144268)) (lf 6420178592157042720796)) (node (node (lf 11879702701) (lf 137449758998578) (lf 11879702701) (lf 11879702701)) (node (lf 133605361344659) (lf 1108016359747272814) (lf 133605361344659) (lf 133605361344659)) (lf 66528440393833) (lf 8855274911780210950174)))) (node (node (node (node (lf 13221601413) (lf 9297996775047603634216) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 1157540566511796298) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307415701) (lf 8560054943508725055508) (lf 119311307415701) (lf 119311307415701)) (lf 139105067229371)) (node (node (lf 46732801187861) (lf 8043735281518988918842) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 10335715354) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855771) (lf 9224254827052323602458) (lf 138003407855771) (lf 138003407855771)) (lf 3522841)) (node (node (lf 85837127663781805736230924) (lf 17248878696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747322053) (lf 78074721222668) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 1044943976610463786) (lf 1777825) (lf 1777825)) (lf 1144026468625399884)) (node (node (lf 837765199746654346) (lf 141297579884570) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912858300559) (lf 1044925283033743396) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788145326) (lf 135253218738292) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 8043564128240474112028))) (node (node (node (lf 1155085) (lf 7822230230848925761582) (lf 1155085) (lf 1155085)) (node (lf 16577454263) (lf 1157562559160598638) (lf 16577454263) (lf 16577454263)) (node (lf 1108007568621101266) (lf 1071965572898340884) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 14020102025498824769596)) (node (node (lf 7822230220957683957892) (lf 9371927884122838220872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341883) (lf 13288947754) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 9224443978236673507354) (lf 6241755165) (lf 6241755165)) (lf 3506485)) (node (node (lf 122606218076303) (lf 88520082227212) (lf 122606218076303) (lf 122606218076303)) (node (lf 128106595147973) (lf 891806194103304204) (lf 128106595147973) (lf 128106595147973)) (node (lf 65977744687144) (lf 1125993373519216682) (lf 65977744687144) (lf 65977744687144)) (lf 6863008529720864587792)) (node (node (lf 11611234445) (lf 141298653085738) (lf 11611234445) (lf 11611234445)) (node (lf 5436465169) (lf 111060204470322) (lf 5436465169) (lf 5436465169)) (lf 68727597867093) (lf 7822338307344378200092))) (node (node (node (lf 6346382602072256233604) (lf 8043618184630142189620) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416524441) (lf 11007016996) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 7231862351899992031258) (lf 14564384921) (lf 14564384921)) (lf 140204578693311)) (node (node (lf 972878685320454292) (lf 9372081014206750490710) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 516157) (lf 16778215474) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 1071946878650040356) (lf 8523604055) (lf 8523604055)) (lf 3408225)) (node (node (lf 2953117733) (lf 17248141428) (lf 2953117733) (lf 2953117733)) (node (lf 129206509478091) (lf 7748542315054057996300) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943787) (lf 1126010965704917042) (lf 16040943787) (lf 16040943787)) (lf 6862900447727854010392)) (node (node (lf 16040583343) (lf 141300398063666) (lf 16040583343) (lf 16040583343)) (node (lf 50033618231379) (lf 135253218934902) (lf 50033618231379) (lf 50033618231379)) (lf 140204444672215) (lf 6862972508620426952734))) (node (node (node (lf 1225005489071464460) (lf 9371864823832450269238) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 138001394393243) (lf 107762072190996) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072629275) (lf 9076563780872066908186) (lf 67626072629275) (lf 67626072629275)) (lf 2105585)) (node (node (lf 120407194820755) (lf 1319054) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515697) (lf 13556940874) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 9224281854147646013476) (lf 761945) (lf 761945)) (lf 3391869)) (node (node (lf 1333122668064800809) (lf 141297177231380) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 121509793849541) (lf 738675010813853722) (lf 121509793849541) (lf 121509793849541)) (node (lf 138554572898476) (lf 8560235113882099269700) (lf 138554572898476) (lf 138554572898476)) (lf 7379409283991684235292)) (node (node (lf 11879686313) (lf 945863684692525124) (lf 11879686313) (lf 11879686313)) (node (lf 8929206032956583854226) (lf 6272586620770541846548) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 66528306077753) (lf 8043681222930297585694)))) (node (node (node (node (lf 882795696851353733) (lf 9298086847040151207976) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 101716973625493) (lf 141300801110090) (lf 101716973625493) (lf 101716973625493)) (node (lf 972894631594852500) (lf 108861583671316) (lf 972894631594852500) (lf 972894631594852500)) (lf 138005018534075)) (node (node (lf 99516339626131) (lf 9371927876426256826426) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685107357) (lf 11006263332) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675162) (lf 108861986865178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473693)) (node (node (lf 121506572230797) (lf 16510099574) (lf 121506572230797) (lf 121506572230797)) (node (lf 954873085387358340) (lf 945833996469288972) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990891) (lf 1126008769903280170) (lf 1990891) (lf 1990891)) (lf 6346364587667236257808)) (node (node (lf 1053944579064422538) (lf 1125984577896005658) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405532717255) (lf 1125990076326559780) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856913457) (lf 9224317903835385970762) (lf 62129856913457) (lf 62129856913457)) (lf 8043600157037493141532))) (node (node (node (lf 42334217805837) (lf 9150539919346505515054) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 81373255860236) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 7748542319452104507412) (lf 5973401685) (lf 5973401685)) (lf 2089087)) (node (node (lf 5838725145) (lf 9372062992111659581512) (lf 5838725145) (lf 5838725145)) (node (lf 8523341855) (lf 130853293113386) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 765702099962249252) (lf 16980353243) (lf 16980353243)) (lf 3473729)) (node (node (lf 8191210140627843104910) (lf 88521021964314) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107668906181) (lf 909804095509250060) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835670185) (lf 107759924707378) (lf 136904835670185) (lf 136904835670185)) (lf 8043618164838932889616)) (node (node (lf 12684992677) (lf 141300533116970) (lf 12684992677) (lf 12684992677)) (node (lf 7583965201) (lf 135249460641842) (lf 7583965201) (lf 7583965201)) (lf 65978550091828) (lf 8043744272225569259548))) (node (node (node (lf 7527046286980775231620) (lf 9150566944242804670516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33539064487979) (lf 1622158) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885001) (lf 8560027925209495666714) (lf 16711885001) (lf 16711885001)) (lf 9445881521099734106302)) (node (node (lf 32437673631771) (lf 9298276025712291807322) (lf 32437673631771) (lf 32437673631771)) (node (lf 499761) (lf 127556503011396) (lf 499761) (lf 499761)) (node (lf 14967070935) (lf 8781532974780047196196) (lf 14967070935) (lf 14967070935)) (lf 3539297)) (node (node (lf 95119098552453) (lf 141304022548602) (lf 95119098552453) (lf 95119098552453)) (node (lf 8634058124478226456770) (lf 9076870017950147264524) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175161549) (lf 909835989533933636) (lf 16175161549) (lf 16175161549)) (lf 9371765728147973521432)) (node (node (lf 3288719405) (lf 141300800766002) (lf 3288719405) (lf 3288719405)) (node (lf 120410953392339) (lf 1071967771518943306) (lf 120410953392339) (lf 120410953392339)) (lf 140204310421687) (lf 6863008537417445982238))) (node (node (node (lf 97316511015053) (lf 9372026953419035902006) (lf 97316511015053) (lf 97316511015053)) (node (lf 855787295844155546) (lf 127553281785876) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 138003542139091) (lf 909811792090644506) (lf 138003542139091) (lf 138003542139091)) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 10805788698) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2105521) (lf 14093811794) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 882798990016790570) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506557)) (node (node (lf 15637815465) (lf 765700457674129434) (lf 15637815465) (lf 15637815465)) (node (lf 13758980237) (lf 108861987078170) (lf 13758980237) (lf 13758980237)) (node (lf 69826438094895) (lf 9076870048736472842308) (lf 69826438094895) (lf 69826438094895)) (lf 7895918118056491204636)) (node (node (lf 16174686377) (lf 107762944999492) (lf 16174686377) (lf 16174686377)) (node (lf 51132995625029) (lf 693635714260353044) (lf 51132995625029) (lf 51132995625029)) (lf 1153058410315055288) (lf 9150566932148176764958))))) (node (node (node (node (node (lf 1597573) (lf 9150395800859894513704) (lf 1597573) (lf 1597573)) (node (lf 3892740147) (lf 115462009790546) (lf 3892740147) (lf 3892740147)) (node (lf 102762974726248130400632852) (lf 8781388850795878055956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69827377979451)) (node (node (lf 14161191059) (lf 9150485882748046737466) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998013082) (lf 93468823470106) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245066955) (lf 1125984577425653786) (lf 122610245066955) (lf 122610245066955)) (lf 3440913)) (node (node (lf 1286173) (lf 17248583748) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 15972860014) (lf 1663171) (lf 1663171)) (node (lf 1826977) (lf 1107978974740758570) (lf 1826977) (lf 1826977)) (lf 3539327)) (node (node (lf 31888924573739) (lf 108862456938522) (lf 31888924573739) (lf 31888924573739)) (node (lf 13758931085) (lf 1125984578768420890) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735727) (lf 1107996572296069194) (lf 140203907735727) (lf 140203907735727)) (lf 9371657643955939688476))) (node (node (node (lf 10403045515) (lf 9298275998224501112872) (lf 10403045515) (lf 10403045515)) (node (lf 101167217803412) (lf 115459526393938) (lf 101167217803412) (lf 101167217803412)) (node (lf 119311441748167) (lf 1125981278890770452) (lf 119311441748167) (lf 119311441748167)) (lf 9372081034554964132026)) (node (node (lf 117110136316053) (lf 9372062984415078187066) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992669) (lf 127554355527716) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 9224281848650087874586) (lf 6241869901) (lf 6241869901)) (lf 3391789)) (node (node (lf 8117414157133615939732) (lf 725164211797442572) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 117661167575234) (lf 7748299120674179547148) (lf 117661167575234) (lf 117661167575234)) (node (lf 66528037642313) (lf 9224281857446180896810) (lf 66528037642313) (lf 66528037642313)) (lf 7822122127965194256400)) (node (node (lf 11068316686594672459788) (lf 1157540563961659428) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609439662223) (lf 945849389766295594) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194289) (lf 9224480053213180903534) (lf 16175194289) (lf 16175194289)) (lf 7822257242551085383708))) (node (node (node (lf 112711552835723) (lf 9371927869829187059758) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416639157) (lf 13288701964) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 1044916485195890708) (lf 5973385241) (lf 5973385241)) (lf 69826975227967)) (node (node (lf 712735) (lf 9372062994310682837068) (lf 712735) (lf 712735)) (node (lf 12819292335) (lf 1622066) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 765702104391434276) (lf 16980353229) (lf 16980353229)) (lf 3424585)) (node (node (lf 270361) (lf 107762945212484) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 891820487754678284) (lf 1663051) (lf 1663051)) (node (lf 1117024664621220008) (lf 130855172161586) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 9372026932528314974224)) (node (node (lf 11879702671) (lf 1157555957527330858) (lf 11879702671) (lf 11879702671)) (node (lf 14027432137) (lf 107761669931076) (lf 14027432137) (lf 14027432137)) (lf 69277286588502) (lf 9372026939125384740892))) (node (node (node (lf 113811198697611) (lf 9372062981116543303732) (lf 113811198697611) (lf 113811198697611)) (node (lf 32439015923739) (lf 1163380) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626206978123) (lf 765696602404110362) (lf 67626206978123) (lf 67626206978123)) (lf 1056895)) (node (node (lf 49481915793435) (lf 9372081032898448162936) (lf 49481915793435) (lf 49481915793435)) (node (lf 1564849) (lf 14094483538) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 1071965573972082724) (lf 14967038111) (lf 14967038111)) (lf 3482023)) (node (node (lf 98967322140804) (lf 88520618557460) (lf 98967322140804) (lf 98967322140804)) (node (lf 1679437) (lf 882786900355088404) (lf 1679437) (lf 1679437)) (node (lf 16980517037) (lf 1107994373138595908) (lf 16980517037) (lf 16980517037)) (lf 9372080980121890029592)) (node (node (lf 3288670225) (lf 10805477426) (lf 3288670225) (lf 3288670225)) (node (lf 133605361377491) (lf 115458251325522) (lf 133605361377491) (lf 133605361377491)) (lf 1117028513516011702) (lf 7822257243650597011486)))) (node (node (node (node (lf 106662426919044) (lf 8043618178033072422952) (lf 106662426919044) (lf 106662426919044)) (node (lf 33538661834789) (lf 141303754571894) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330785989) (lf 891806194640175124) (lf 121510330785989) (lf 121510330785989)) (lf 69277487677498)) (node (node (lf 29139004497941) (lf 8043699252721969889338) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 111061009776666) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356763) (lf 8560172040397571784730) (lf 138003676356763) (lf 138003676356763)) (lf 3408153)) (node (node (lf 51129237069837) (lf 17248632906) (lf 51129237069837) (lf 51129237069837)) (node (lf 5100863557) (lf 137455463252086) (lf 5100863557) (lf 5100863557)) (node (lf 1810593) (lf 9224254835848416624682) (lf 1810593) (lf 1810593)) (lf 981891931754414110)) (node (node (lf 102816082665643) (lf 1157552657918656538) (lf 102816082665643) (lf 102816082665643)) (node (lf 61029271330891) (lf 108862658166820) (lf 61029271330891) (lf 61029271330891)) (node (lf 1144046262788374734) (lf 1126015368852095058) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 7822194192156302082076))) (node (node (node (lf 13624369291) (lf 7527109346167288709164) (lf 13624369291) (lf 13624369291)) (node (lf 7986405427) (lf 1157562558757945448) (lf 7986405427) (lf 7986405427)) (node (lf 135804116164807) (lf 909835986312708116) (lf 135804116164807) (lf 135804116164807)) (lf 68727732084829)) (node (node (lf 7822122132367603810436) (lf 9150539933640156676168) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228341815) (lf 137449960325156) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 9224416956638909235226) (lf 8389369941) (lf 8389369941)) (lf 3375413)) (node (node (lf 4228112411) (lf 945844441829752844) (lf 4228112411) (lf 4228112411)) (node (lf 12101532535098593321028) (lf 693631316213841932) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 65978214719560) (lf 1071950177588068394) (lf 65978214719560) (lf 65978214719560)) (lf 7526983229984559317008)) (node (node (lf 11611234469) (lf 1125990077601628196) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092566125297806) (lf 1107978976351928362) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577880275) (lf 9150422815860589019164))) (node (node (node (lf 95118293049477) (lf 9371765743541136310324) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416622761) (lf 137448349712396) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 9224480003735157653524) (lf 14564384981) (lf 14564384981)) (lf 140204578889967)) (node (node (lf 10330573028833030774804) (lf 9372081013107238862932) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 17114325167) (lf 15972810802) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 108862657413156) (lf 6376087631) (lf 6376087631)) (lf 3539285)) (node (node (lf 1319065) (lf 111061480095818) (lf 1319065) (lf 1319065)) (node (lf 6040420427) (lf 108861047341068) (lf 6040420427) (lf 6040420427)) (node (lf 1925291) (lf 945866977925742642) (lf 1925291) (lf 1925291)) (lf 6862891440528599253016)) (node (node (lf 16040452267) (lf 1125993376136511530) (lf 16040452267) (lf 16040452267)) (node (lf 14027399313) (lf 115462009634898) (lf 14027399313) (lf 14027399313)) (lf 140204444672243) (lf 6862963501421172195358))) (node (node (node (lf 927837190414786698) (lf 9297996782744185028662) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 94905178124558541550665754) (lf 90169885884436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694859) (lf 8560054946807259938842) (lf 67626072694859) (lf 67626072694859)) (lf 2105599)) (node (node (lf 102814874558603) (lf 10805673996) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548465) (lf 16778838138) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 7748542328248197529636) (lf 778333) (lf 778333)) (lf 3424633)) (node (node (lf 1491112) (lf 1157540562887917588) (lf 1491112) (lf 1491112)) (node (lf 44535388872717) (lf 81373390864404) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554573144236) (lf 909834884653596740) (lf 138554573144236) (lf 138554573144236)) (lf 6641539521041959993372)) (node (node (lf 11879702697) (lf 141304022384690) (lf 11879702697) (lf 11879702697)) (node (lf 8929206034056162730178) (lf 135249460641908) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 66528440393817) (lf 9150422816960100646942)))) (node (node (node (node (lf 11074183301) (lf 9371783751342576058408) (lf 11074183301) (lf 11074183301)) (node (lf 64324987297813) (lf 1044946175029739594) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 8781415872393642328084) (lf 121510330671253) (lf 121510330671253)) (lf 139105067032763)) (node (node (lf 46182978224149) (lf 8855419042361449857082) (lf 46182978224149) (lf 46182978224149)) (node (lf 8389107741) (lf 135250265948186) (lf 8389107741) (lf 8389107741)) (node (lf 138003407790235) (lf 909835986715361306) (lf 138003407790235) (lf 138003407790235)) (lf 3375389)) (node (node (lf 86322065875085) (lf 15973228654) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342661) (lf 882783601685987340) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105553) (lf 1071965574374735914) (lf 2105553) (lf 2105553)) (lf 1144046259834699888)) (node (node (lf 1053944579064430763) (lf 1157560354500165658) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 131405666967751) (lf 1071946880798015524) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712696787118) (lf 137452242026612) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 6862999529118679597084))) (node (node (node (lf 24740957921293) (lf 9150395804158429397038) (lf 24740957921293) (lf 24740957921293)) (node (lf 135252682408119) (lf 141303753916532) (lf 135252682408119) (lf 135252682408119)) (node (lf 1108004270019068102) (lf 108861584211988) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16980599005)) (node (node (lf 7822230220957885309060) (lf 9298239987019668127816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228309023) (lf 111062083518506) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1107970178648277018) (lf 8389369885) (lf 8389369885)) (lf 3506491)) (node (node (lf 122608365592731) (lf 141296640360460) (lf 122608365592731) (lf 122608365592731)) (node (lf 128107132035271) (lf 765688910251900940) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 108864805044274) (lf 136905372803273) (lf 136905372803273)) (lf 9371765723749927010320)) (node (node (lf 97318390243469) (lf 882798996258062378) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448785) (lf 115458251046962) (lf 5436448785) (lf 5436448785)) (lf 68727597867061) (lf 8043699236229295472668))) (node (node (node (lf 7526974222789667537028) (lf 9150485879449511854132) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711622825) (lf 11409670186) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 891802896507895834) (lf 14564368585) (lf 14564368585)) (lf 140204310388927)) (node (node (lf 118759605141657) (lf 9150666044325327929434) (lf 118759605141657) (lf 118759605141657)) (node (lf 516153) (lf 13289160772) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 891820489365291044) (lf 6376054815) (lf 6376054815)) (lf 3473761)) (node (node (lf 3489988645) (lf 135249460641825) (lf 3489988645) (lf 3489988645)) (node (lf 113813212455051) (lf 909804098328018956) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250187) (lf 115456506216498) (lf 16846250187) (lf 16846250187)) (lf 8043492068447412797464)) (node (node (lf 16040452239) (lf 13288874034) (lf 16040452239) (lf 16040452239)) (node (lf 5772050515) (lf 137452242190458) (lf 5772050515) (lf 5772050515)) (lf 140204444672183) (lf 8043564129339985739806))) (node (node (node (lf 10035389090458612408332) (lf 9371900852629469298742) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 138001528610987) (lf 13288767508) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608357357961242) (lf 9224137733462011756570) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3416479)) (node (node (lf 120409073868947) (lf 2105486) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515681) (lf 135253487173706) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 945846089486581796) (lf 761937) (lf 761937)) (lf 3416479)) (node (node (lf 11879653541) (lf 1157560354097512468) (lf 11879653541) (lf 11879653541)) (node (lf 13758980293) (lf 765696608578125850) (lf 13758980293) (lf 13758980293)) (node (lf 1957999) (lf 945863681672626244) (lf 1957999) (lf 1957999)) (lf 7526983236581629083676)) (node (node (lf 11879686289) (lf 1157540566109143108) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056095482002) (lf 693635709831168020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 113643749955258445950812216) (lf 8043699237328807100446)))) (node (node (node (node (lf 9597722763) (lf 9298140890235679752232) (lf 9597722763) (lf 9597722763)) (node (lf 103915996881045) (lf 1157560357721391178) (lf 103915996881045) (lf 103915996881045)) (node (lf 990909030104334484) (lf 909808493555761172) (lf 990909030104334484) (lf 990909030104334484)) (lf 138004481663163)) (node (node (lf 117108525670547) (lf 9150666026733141884986) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980091067) (lf 107763145932836) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029609626) (lf 1107994370320023578) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490077)) (node (node (lf 121508719730843) (lf 16778535034) (lf 121508719730843) (lf 121508719730843)) (node (lf 954875284410613892) (lf 78074721763340) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925315) (lf 7748542331546732412970) (lf 1925315) (lf 1925315)) (lf 7526956208386795044880)) (node (node (lf 1417261) (lf 1157562553523453978) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 93468018229290) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323012656) (lf 9076843030437243453514) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 9371765730346996776988))) (node (node (node (lf 41784394874893) (lf 9298113871936450363438) (lf 41784394874893) (lf 41784394874893)) (node (lf 8120639541) (lf 90169349013516) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 909808496374530068) (lf 8120901719) (lf 8120901719)) (lf 69827243729007)) (node (node (lf 450585) (lf 9372081006510169096264) (lf 450585) (lf 450585)) (node (lf 12819325111) (lf 11409457194) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 891806195713916964) (lf 14832853149) (lf 14832853149)) (lf 3506497)) (node (node (lf 999903581619609742) (lf 141297580097562) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8560262142083443769540) (lf 945832893065084940) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355549880520) (lf 1107993268392067122) (lf 136355549880520) (lf 136355549880520)) (lf 7822338300747308433424)) (node (node (lf 11611185293) (lf 1157536166317735978) (lf 11611185293) (lf 11611185293)) (node (lf 14027448525) (lf 137448483930162) (lf 14027448525) (lf 14027448525)) (lf 68177573347380) (lf 8855419025868775440412))) (node (node (node (lf 7527046286980976582788) (lf 9298140896832749518900) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 33539064487963) (lf 13557153866) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564270233) (lf 8781388854094412939290) (lf 14564270233) (lf 14564270233)) (lf 9445881521099733975230)) (node (node (lf 50029859676187) (lf 9372063002007264231514) (lf 50029859676187) (lf 50029859676187)) (node (lf 466993) (lf 13154287684) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 882795694703280164) (lf 14967070927) (lf 14967070927)) (lf 3375473)) (node (node (lf 99517145063557) (lf 725164212334313492) (lf 99517145063557) (lf 99517145063557)) (node (lf 8043708269824413548682) (lf 1125976880844800012) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175161517) (lf 945864786552963140) (lf 16175161517) (lf 16175161517)) (lf 7527109335172172431384)) (node (node (lf 3288719377) (lf 115459526115378) (lf 3288719377) (lf 3288719377)) (node (lf 133605092925651) (lf 111060204814410) (lf 133605092925651) (lf 133605092925651)) (lf 135805995245751) (lf 8043600158137004769310))) (node (node (node (lf 114908697059469) (lf 9372062982216054931510) (lf 114908697059469) (lf 114908697059469)) (node (lf 1126004373065261226) (lf 9933062164) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 121510733439131) (lf 945840589646479386) (lf 121510733439131) (lf 121510733439131)) (lf 3547567)) (node (node (lf 8043618172539944263826) (lf 11007172644) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 2105505) (lf 135254024044626) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 108863060066346) (lf 1827037) (lf 1827037)) (lf 3539325)) (node (node (lf 15637881001) (lf 1157518573057687578) (lf 15637881001) (lf 15637881001)) (node (lf 14027432133) (lf 945840593673273370) (lf 14027432133) (lf 14027432133)) (node (lf 69276749652014) (lf 9224444001326417690692) (lf 69276749652014) (lf 69276749652014)) (lf 8043492070646436053020)) (node (node (lf 16174686353) (lf 141300398456900) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158341) (lf 6272631656766815633428) (lf 64327135158341) (lf 64327135158341)) (lf 9445854497302006923448) (lf 9298140884738121613342))))) (node (node (node (node (node (lf 1204363) (lf 9371765736944066543656) (lf 1204363) (lf 1204363)) (node (lf 3892756531) (lf 141302815047784) (lf 3892756531) (lf 3892756531)) (node (lf 102762974726248130400518164) (lf 738671710534139924) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 68727731871803)) (node (node (lf 14161240211) (lf 9298059835337991585850) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 10335174682) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356819) (lf 891820488694202394) (lf 138003676356819) (lf 138003676356819)) (lf 3457297)) (node (node (lf 15944730714125) (lf 1622177) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 135255903092846) (lf 1728707) (lf 1728707)) (node (lf 1810649) (lf 1125993373518676010) (lf 1810649) (lf 1810649)) (lf 878288799225069596)) (node (node (lf 3087368235) (lf 1157536165243994138) (lf 3087368235) (lf 3087368235)) (node (lf 14832738445) (lf 765702106136264740) (lf 14832738445) (lf 14832738445)) (node (lf 132507191861423) (lf 1126010970805583946) (lf 132507191861423) (lf 132507191861423)) (lf 6862945485923151052828))) (node (node (node (lf 11476787339) (lf 9372062974519473537064) (lf 11476787339) (lf 11476787339)) (node (lf 103366241058964) (lf 141301337981010) (lf 103366241058964) (lf 103366241058964)) (node (lf 135804250415315) (lf 891820488291549204) (lf 135804250415315) (lf 135804250415315)) (lf 9298289549712696230074)) (node (node (lf 117108525670533) (lf 9372080998813587701818) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091053) (lf 130852890460196) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 945840591928442906) (lf 8389369947) (lf 8389369947)) (lf 3457325)) (node (node (lf 8117414157133615939724) (lf 765700456734605324) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117661570228418) (lf 6272586616372495335436) (lf 117661570228418) (lf 117661570228418)) (node (lf 66528037642281) (lf 945849388021465130) (lf 66528037642281) (lf 66528037642281)) (lf 8043483056850111528976)) (node (node (lf 97318390292645) (lf 1157552658589745188) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405532684431) (lf 1044928581568626730) (lf 131405532684431) (lf 131405532684431)) (lf 16175145137) (lf 7896044218846057807900))) (node (node (node (lf 112709673787525) (lf 9372026949020989390894) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639145) (lf 115458116829196) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 1071938082960162836) (lf 8120901705) (lf 8120901705)) (lf 115457138711704186634616894)) (node (node (lf 5838921759) (lf 9372081008709192351820) (lf 5838921759) (lf 5838921759)) (node (lf 12819292319) (lf 13556596786) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 9076563786369625047076) (lf 14832738461) (lf 14832738461)) (lf 3359055)) (node (node (lf 270353) (lf 141300398669892) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 909835985775837196) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958123) (lf 13288505394) (lf 1958123) (lf 1958123)) (lf 9372080975723843518480)) (node (node (lf 16040468655) (lf 93469293838378) (lf 16040468655) (lf 16040468655)) (node (lf 16174948557) (lf 1107993270003089476) (lf 16174948557) (lf 16174948557)) (lf 69277286588470) (lf 9372080982320913285148))) (node (node (node (lf 113811198828687) (lf 9372080995515052818484) (lf 113811198828687) (lf 113811198828687)) (node (lf 67623924949035) (lf 16509943926) (lf 67623924949035) (lf 67623924949035)) (node (lf 52232909905995) (lf 7231889373497756303386) (lf 52232909905995) (lf 52232909905995)) (lf 1056893)) (node (node (lf 49481915809819) (lf 1319041) (lf 49481915809819) (lf 49481915809819)) (node (lf 1564833) (lf 15570878568) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 108862657953828) (lf 17114587343) (lf 17114587343)) (lf 3506545)) (node (node (lf 98967590576260) (lf 882794047583322132) (lf 98967590576260) (lf 98967590576260)) (node (lf 44535388921925) (lf 108861584424980) (lf 44535388921925) (lf 44535388921925)) (node (lf 16174915757) (lf 1126008771648110660) (lf 16174915757) (lf 16174915757)) (lf 6198817663272125448220)) (node (node (lf 7583703081) (lf 17247928370) (lf 7583703081) (lf 7583703081)) (node (lf 120410953375891) (lf 1108000966584483922) (lf 120410953375891) (lf 120410953375891)) (lf 1144050661371592886) (lf 7896044219945569435678)))) (node (node (node (node (lf 10000375941) (lf 8855274917277769089064) (lf 10000375941) (lf 10000375941)) (node (lf 29140480991253) (lf 137452242346106) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785941) (lf 7453250299084138692628) (lf 121510330785941) (lf 121510330785941)) (lf 140204713140467)) (node (node (lf 46731190542357) (lf 9371864826031473524794) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107765) (lf 115459056353306) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855819) (lf 882790197145141274) (lf 138003407855819) (lf 138003407855819)) (lf 3424537)) (node (node (lf 85837127663781805736280084) (lf 14094180434) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5637734469) (lf 738668413609869324) (lf 5637734469) (lf 5637734469)) (node (lf 1777873) (lf 909835987789103146) (lf 1777873) (lf 1777873)) (lf 1144021519950659638)) (node (node (lf 96218878664843) (lf 1157555956453589018) (lf 96218878664843) (lf 96218878664843)) (node (lf 1504262754990161999) (lf 909817294212382756) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 1144046262788374702) (lf 127556637327464) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 9297933718055750565916))) (node (node (node (lf 13624500363) (lf 8043618180232095678508) (lf 13624500363) (lf 13624500363)) (node (lf 7986470967) (lf 141303217029230) (lf 7986470967) (lf 7986470967)) (node (lf 135804653068487) (lf 945864783331737620) (lf 135804653068487) (lf 135804653068487)) (lf 114852675792889672658288700)) (node (node (lf 7822230220957885309074) (lf 9150566955237920948296) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228341807) (lf 11408916522) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 1071941381495046170) (lf 6241820701) (lf 6241820701)) (lf 3391797)) (node (node (lf 6375596059) (lf 1157540562351046668) (lf 6375596059) (lf 6375596059)) (node (lf 114912455614661) (lf 9224065668171392303116) (lf 114912455614661) (lf 114912455614661)) (node (lf 65978214719528) (lf 9076870034442821681194) (lf 65978214719528) (lf 65978214719528)) (lf 8043492064049366286352)) (node (node (lf 103915460059277) (lf 1157562554194542628) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125265038) (lf 1125993374861443114) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846315731) (lf 9297996768450533867548))) (node (node (node (lf 112711552835717) (lf 7822257255745224917044) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622745) (lf 9933275156) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 6272631660065350516762) (lf 14564384969) (lf 14564384969)) (lf 140204578889919)) (node (node (lf 101165808427156) (lf 9298140915524447191126) (lf 101165808427156) (lf 101165808427156)) (node (lf 17114325151) (lf 950322) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 909817289648783396) (lf 8523604059) (lf 8523604059)) (lf 3359067)) (node (node (lf 1319057) (lf 115459526606930) (lf 1319057) (lf 1319057)) (node (lf 6040436811) (lf 1107994369380499468) (lf 6040436811) (lf 6040436811)) (node (lf 16846282987) (lf 111058459639858) (lf 16846282987) (lf 16846282987)) (lf 7526974227183351070744)) (node (node (lf 131403384971407) (lf 1157562554597195818) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948497) (lf 127556637540456) (lf 16174948497) (lf 16174948497)) (lf 136905775538391) (lf 7527046288075924013086))) (node (node (node (lf 927837191354318991) (lf 9371783759039157452854) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 103916399583387) (lf 93468420816916) (lf 103916399583387) (lf 103916399583387)) (node (lf 50033349713947) (lf 8781415875692177211418) (lf 50033349713947) (lf 50033349713947)) (lf 2105597)) (node (node (lf 120407060603019) (lf 17248124940) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548449) (lf 115462277578826) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 8781559996377811468324) (lf 778329) (lf 778329)) (lf 3449251)) (node (node (lf 1491118) (lf 1157552657516003348) (lf 1491118) (lf 1491118)) (node (lf 114912724082885) (lf 1107966881724022804) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957100478636) (lf 9076707919149887209540) (lf 131957100478636) (lf 131957100478636)) (lf 6715326497336932417564)) (node (node (lf 11879702673) (lf 108864805806148) (lf 11879702673) (lf 11879702673)) (node (lf 8043744303020015894674) (lf 137448483930228) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 66528440295481) (lf 9297996769550045495326)))) (node (node (node (node (lf 13221666949) (lf 9371846801737359360040) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337364) (lf 1157552661139882058) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990910679573217476) (lf 765693308298412052) (lf 990910679573217476) (lf 990910679573217476)) (lf 140204578857179)) (node (node (lf 46182978256917) (lf 9150566947541339553850) (lf 46182978256917) (lf 46182978256917)) (node (lf 12685107381) (lf 137449289236506) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 945864783734390810) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391773)) (node (node (lf 121506572230805) (lf 1319028) (lf 121506572230805) (lf 121506572230805)) (node (lf 954875284611965122) (lf 108861181755404) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1712289) (lf 108863060607018) (lf 1712289) (lf 1712289)) (lf 1144052856904466556)) (node (node (lf 1053937981860438154) (lf 1125984577425514522) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912858267791) (lf 90169483886628) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 1126035160061395062) (lf 1974385) (lf 1974385)) (lf 8043591149838238384156))) (node (node (node (lf 42333143965709) (lf 9297969756748374245422) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515577) (lf 141304022384756) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101254) (lf 1107994369917370388) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 16980598973)) (node (node (lf 253977) (lf 9372026963314640552008) (lf 253977) (lf 253977)) (node (lf 4228243487) (lf 115460130095146) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 1125984577426194458) (lf 14832853205) (lf 14832853205)) (lf 3408193)) (node (node (lf 999887088878043278) (lf 1157560353560641548) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 128107668906183) (lf 9224137725765430362124) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 945863679390810162) (lf 136905372803241) (lf 136905372803241)) (lf 7527109330774125920272)) (node (node (lf 11879686309) (lf 1157532867782803498) (lf 11879686309) (lf 11879686309)) (node (lf 7583965257) (lf 130851414065202) (lf 7583965257) (lf 7583965257)) (lf 66528305913909) (lf 9371864809538799108124))) (node (node (node (lf 7527046280383705464964) (lf 9371864822732938641460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622809) (lf 1163314) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 7453223280784909303834) (lf 16711885013) (lf 16711885013)) (lf 140204310257855)) (node (node (lf 972878685320454292) (lf 9298239996915272777818) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 516145) (lf 111063828348996) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 7453367401470543560740) (lf 6375989279) (lf 6375989279)) (lf 3490145)) (node (node (lf 3490021413) (lf 141303754113142) (lf 3490021413) (lf 3490021413)) (node (lf 120410282221707) (lf 9224281840953506480140) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250155) (lf 1126015363751493682) (lf 16846250155) (lf 16846250155)) (lf 7527046284777389129752)) (node (node (lf 8781505959783715651726) (lf 17248600114) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6040485971) (lf 945866981952340042) (lf 6040485971) (lf 6040485971)) (lf 136905775308983) (lf 6862999530218191224862))) (node (node (node (lf 1225023082331373585) (lf 9298140897932261146678) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 138001528610971) (lf 111060607123476) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357895706) (lf 882790193923768346) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3449251)) (node (node (lf 120409073868939) (lf 10805739540) (lf 120409073868939) (lf 120409073868939)) (node (lf 2105529) (lf 137452510462026) (lf 2105529) (lf 2105529)) (node (lf 1056857) (lf 9224317882944665042980) (lf 1056857) (lf 1056857)) (lf 3441021)) (node (node (lf 12416524453) (lf 1125988427461771284) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 84671925207066) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 9076743947946906239044) (lf 69826572574799) (lf 69826572574799)) (lf 7600770212876601507868)) (node (node (lf 16174686381) (lf 1157552660737228868) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 7231817312605183361044) (lf 1744981) (lf 1744981)) (lf 113643749955257345633878072) (lf 8043744273325080887326)))) (node (node (node (node (lf 10403029131) (lf 9371927866530652176424) (lf 10403029131) (lf 10403029131)) (node (lf 846777897163456660) (lf 1157562556744679498) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 990910679573102740) (lf 945837291111596052) (lf 990910679573102740) (lf 990910679573102740)) (lf 9372081034555501134042)) (node (node (lf 117110136283283) (lf 9298239979323086733370) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058221) (lf 13288898596) (lf 12685058221) (lf 12685058221)) (node (lf 9224362949183415074970) (lf 1126008768829538330) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522845)) (node (node (lf 103914386137229) (lf 17249026170) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393167559) (lf 1107963583054921740) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990851) (lf 8560199070791429079082) (lf 1990851) (lf 1990851)) (lf 9371630615761105649680)) (node (node (lf 33538124898341) (lf 1157518573728776228) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609439694991) (lf 882798994982993962) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577380161131920359472) (lf 9076870052035007725642) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 7379535384781250838556))) (node (node (node (lf 112709673787531) (lf 9298122879135705120814) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825541145) (lf 93467883945996) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 9076707892761608142868) (lf 5973401625) (lf 5973401625)) (lf 69827243663455)) (node (node (lf 712729) (lf 9371900864724097204300) (lf 712729) (lf 712729)) (node (lf 12819325103) (lf 135251339690026) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 7453250307880231714852) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 1318945) (lf 93469294051370) (lf 1318945) (lf 1318945)) (node (lf 972891882211819716) (lf 76973598982156) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136355549880488) (lf 1126007667169984562) (lf 136355549880488) (lf 136355549880488)) (lf 9371864802941729341456)) (node (node (lf 6936768500368374268044) (lf 945849391041364010) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448521) (lf 108864805650500) (lf 14027448521) (lf 14027448521)) (lf 2023543) (lf 9150566931048665137180))) (node (node (node (lf 113809185431691) (lf 9371927873127721943092) (lf 113809185431691) (lf 113809185431691)) (node (lf 67624059232283) (lf 14094024786) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 738675009069023258) (lf 16711884953) (lf 16711884953)) (lf 9445881521099197104318)) (node (node (lf 50031738724379) (lf 9298276037806919712880) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 135253084520516) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 9224254832549881741348) (lf 14967070879) (lf 14967070879)) (lf 3408241)) (node (node (lf 99517413499013) (lf 738678859507204116) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634004080183119200394) (lf 693635716005183508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980467885) (lf 1044943978355294276) (lf 16980467885) (lf 16980467885)) (lf 8043618169236979400728)) (node (node (lf 7583703087) (lf 141301337702450) (lf 7583703087) (lf 7583703087)) (node (lf 118211795902611) (lf 1107996568537972810) (lf 118211795902611) (lf 118211795902611)) (lf 140204310192311) (lf 7379535385880762466334))) (node (node (node (lf 936845490254913678) (lf 9372080996614564446262) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1126004373065261210) (lf 135249863294996) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139083) (lf 1071941381091901466) (lf 138003542139083) (lf 138003542139083)) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 11409825834) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9445588753034933305504) (lf 137453047332946) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 909820588183666730) (lf 1827033) (lf 1827033)) (lf 3359103)) (node (node (lf 1044936280432255140) (lf 88521021210650) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 114912724033677) (lf 1071941383239876634) (lf 114912724033677) (lf 114912724033677)) (node (lf 61580100878382) (lf 1126007667170377796) (lf 61580100878382) (lf 61580100878382)) (lf 8855148809891132719132)) (node (node (lf 32439284441139) (lf 1157560357318737988) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 7231862348601457147924) (lf 46734814781461) (lf 46734814781461)) (lf 1153058409375531192) (lf 9371927861033094037534))))))
set_option maxRecDepth 524288 in
private def p25263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2412188728e1f19b4338887d0cde21fc288850b0b66106443a46c9852a12d42fb86330d271bac120c6f50de5079e339866f01d215ac2b680930cda19c443e887b10fe198c28582fd05e21a4c403824103ce1b24045870f11d617dc37586ed0cea19dc37986e10b3e13d41dd86330e6a0a54025882a91d71b24045866d0ce221f428882fd05ee112c439c0d30eb51c3e364808b0cde19b4338887d10fe0bdc17885b504462132364c66d0ce221f4349880704820f44337809310fe198c364870e90df145417e82fb00960202364c5b3088612b42fb84050d921baa387c6930ce619bc074856b06ca024c33688750e1e25bc208831113ed1c3e33886730a7d1a4e339866f01d215b4336867110fa21fc38782f705e20ba429085af1bda21342da88eb13ce38c2258c67d0d25024e336867310f619c443e852510e2149c40380e90cde21fc331850b05fa0bdc178856d0ad637b442685b5051e12c41848385062621d422184ad0c661bdc33b86cb080e022c049882b82521e72258c66d0ce221f4339887b0a4a21c428a85230a220d0a074c4b101d226aa358c9750bd625ba074c0e909621a9e17882f7044503a6258866d0ce221f4337887f0a160bf4178884d0b6a1a9c4b98935025203a43ce8db9020e264a258c66d0ce221f4337887f0cc6022c4158151002a21bc42681670b6a0a3c11e8561043221cc35884b10cee1bdc319486f90561a9c2a4854b0a9a19b4338887d0ce621ec337887f0a2a0bc4174827d10de279c2d988751c6e383c2b98159100e14fc2938e2e9c6f19b417482f104fa21bc338887d0ce621ec438853d0a4a38be4f089c304ce28b2415c08b0a921534336867110fa19bc43f866305e20ba4415884d0b6a0a3c11e8a37139238bc2b08873096218cc37b86770d62085c1338e3184fa21ba717c66d0ce221f4337887f1c5e20ac42685b50a9a19cc43d85731c6e0d941c28a2b0a4a38ea717c54d1c7238ba415c2f705e20882353ce31001e022c2a4854d006619b4338887d0ce621ec337887f05e20ba40a881bd1056059c0f18293034a1a9c13e867910de1a6c4f385b310ea0294054875b0f3a051425a811293cf28dc4e4826713cd38c6019866d0ce221f4339887b0cde21fc33185110a1626ac0a881bd105615cc0f18293034a0e14353841f0cf221d437c85b3095a18ca4d5c66d0ce221f4337887f05ee0bc4114884d0b6a26ac71889729c6f38dc338866f0ce615cc1b283850a7a0ca471c8e3b861a27f271cc66d0ce221f4337887f05ee0bc42da8221109938de336867110fa19bc43f86730a2a142c17d82f1037e15b42b9854b0a7a0e2418988750b6638ba71ac6730cde145428580190ada15cc2a5838881d319b4178850b05fa04a43ce893512e6041c07489929c67142c17e82f10252020c0934db98cda144417e82f705e2020c11180d312e62134046875a91d705bc0e5895281d319b4387850b05fa0bdc17880e912e604a43ce88eb001a36e44d58229109a38c610789e69b7319b428882fd05ee36e443a80d7011e1d6a717c9c9126a19b417d82f11c5e26aa475c02512a503a606c866d0cde21fc4758663011603a43ce84b5052a03be087869d0cf61bec31940e9822a38c4337866d10fe1c3c17d82e9001a03a4015802501de21bc43c816f0c0e075c51b854f0c4938c649a866d05f60bc400a8953135605bc0e589c91c5f06fc0d0882a9c5b021c0064e2b804a040a714c36b0699389e28a851100260d0a712c0871c4700940064e21842a055a70fc19d030d3876339866f0a9a15aa70dc66d09ce146270cc5370bfd1e3e70c828b050e1e3a70cc78b05261eba70bc303064d37fe6ff811281db0ba4281813a81d303b4074800c9c2b007c02b40eb8542052c04d80eb0249384e00f800c81ff115420c40fd81fe001c07e4e0786020efc26e8e0d1c0e14641a88455063938462d582349c1f0c4c25f83889c1b12dc25c831c8d6f1adc16f4e07877e381c28c4e0b86020c6a704c15902fd381e19883aa9c0b0c0c0064e03803e014a700c67d0db537fe27d86970dea1b4a352c6f50d4937f60a584c700a2049a364c6f50d911b5e33d86d709f51bfe38086fe99ef33dc2378cf29bf709a467d4df98a7617fa6fbc5490add37d60f9829f02b206fa4d6c9ad135e0bfa6f9c14d1bbe144417f4df18b5614826f7c5570a4137b60ac829f0441033e0a680ce9bd715242904de983a619442ca4de7936626c417f4de58ca2163a6f1c21b02ee05926f0c4591bbd258e4b0896305fd11760a6845d01a9377e0a680d490230a544084ddd860a15641b14ddb8a9e1482190c3030641192e332864a9023199c25a82df02261adc407c6f50d2d1b9616f86e30dca1aea363c7010d8d2026339867110222024292880e915b19c4288850b083e100c4564dd987160d3a6ebc01500193756339866d0b19374e10881569ba306342b64dbd8ce619bc6de4dcf860a004c1bb831c9b9b0ff41eb4dcb802e00326e1c6730cde370a6e4c10701c9371e21083d89b8b16d41024dc3835a15b26e0c3330a7936fe13282069b7b0dd42b54dbb812225ca6dcc5110a16005400c841e812f041c04b4db7842208126dac213040936ce1b2834c9b63004c6d64daf8ce219b421685e09b5b00740064dab8ce619b40e6858e9b5319cc338852b0a5221826d3c31f0679) (q (ReplayFast.packedGroup 6 0x19cc336851105fa0bdc045808f0083035c3b1403f8cde19b433988e30ce2238401f88630b6a087c076880100861d8c121844b00661c5433182f705d202e402882350b7e17d437586750d2e02743e28041003e04546dd800c813b051425a808d1185010633686710ce6238402187630486112c331866f11c600fc43185b501da200405c805105ee0ba411a85bf0bea1bac33a86f30d5e0a3c10f87150a160bf417881250116085c020800d013a264c46584ad0c5e18041348df4808319bc33980408d0726342f5899485271ac44b9403f807e087c17b82f10442076e0de816282bf05140af403f8cda19cc17b8ded10620bc4110873f0d4e03b440080430ec619bc471867111c21ae401f88cb0b66076c6dc403f8cde19b433988e310620a4c045821f00861d8c0a280330e2a027c054800d0f8a206401f84b502260c4c3a28697116e078437a86828d7319b4339866f11c61c5433888e10a2a144428582f705d20d0c35c85b31212232c19284171b5610b411a41db8cde19b433988e3052603b4400867111c2010c3b182430896051433182f705d2076a35cc66f0cda19cc4718831052603b4400867111c2010c3b182430896051433182f705d236ac0edc169108e0adc0ed82df0d7219dc37685f51c4f16fc11a4dab8cda19cc0768801008636e43b1468b8dde1a3a10fc66d0ce6010c3b18011001e004c337866d0ce6238c33888e10a22142c17b82f11b5503b617b82e9043e08d4076866d0ce6010c3b187150a060bf417481390e261a2c2d68daf121136ee043868a8e27003c041800c843f03b4336867300861d8c38a8671043e178c2d6868b001e00340418e268d1719bc336867311c619c447085110a160bdc178822308321a2a10fc05101da19b4338867311c219bc471871505ee0bc46dd800d0022003c10f871310c503b617e801d01d936ee336867300861d8c28885031c4e021c2198dba9c4f140c17e82e9027137d613f88a09b7703044684db9817201426d5c41f04521a2e465868b10c501e60a280cd00f21a3c37786849427232c0548862935719bc336867311c619c447085b30b6a232c052886280870bec17b82f105d237ca020c043008215ca341c3b902861a0c03c46918db21a424bac029001925be2a3858c91d7020c71148c58e7e06fa461c29502251c3e2da870e9183215c0b748238cf6051434880cc902f19cc33688170a4a208a40bc6730cda205c45b468789f601d436a86798cf21a1a218c5110a06021421848bf8a8e163a454c301002e0c720afc0cd02be044a447c269040d21f621083d490f70eb470b40ed803e03b243cc46d07b121d623883d890e702043a248238a56208a40bc527102d21c6337866d0ce2239433988e30a2a14441a188bd0a4a244a2a2c6730ce2151433688e1104622dc295891290af0bdc17482348d1716d46dd467d8cfa1a2a426c22b0405206628a82fd05f6017402d801d00fd1ede2a98daa8ec3145417e82fb01011cfe339867102f214fa024c6710cda231433988c30cde0bc4174857300921cfc2b58e1d0a9237d429f881904fa149c717888e8e7f19bc3368671118a231c42b87138b6a2462371c0870831057e34b86f50d190126338866d118a19bc46380490b6a057c42b40498cde19cc2b981bd0ce219b446288c305f60bdc024817f1032149c51540498cde19cc2b981b3006619b446186630a4615ac2a4854b0dc61edc024873f028e07a41dd859f0dce19ec34480748dc719b433788c70cc6142c28182f105d2050c25a82950c661bec33d869d02220364140849d111e037c46046c98cf21b8a0afc66d0cde231c33888c50b6622fc17b86730ae606f4178822901521edc14a84b50cc6050c045803302261a7433d86fb0c62027c0d9815f0e2615ac2a58e130c0219b433788c70a16140c17882e90502127444786071181057e33786730ae619b417b82f102be003c3b086c910ae004411447618ce219b446286731186148c2928e2711511b26338866d118a08f433788c70b6a198c28882fd05ee057c026800f0f6e035c364844b0ec1057e338866d118a19bc46386731186198c288850b05fa0bdc178884d02be056c00a88571032035c09485b5047a149c3b087b708961b22426c2fb05e238740df482b8ce219b42f1479d837a15b23adc01100191cd6010800c8d870c24351c08b083d111e33e86a2876f19cc338853c85bb056411441e7810a03a6007800c8143008c0064093805a0032028c0e90cda19c443e86730cde1444285856b03ce0144221844710ea21c4189841680a3079c339866f01d215ac049866d0ce221f443f86630a22142c2818051011602842d985b510ea213420b80a501520c241ba83130eb61e744388145096a0a5416e86750d2e1bcc087863101b2126443c8471065711cc50942dd8cda19cc43d83b70d860caa050c0510116024c336867110fa19cc43d866f10fe198c28a82fd05f602843ce8143096a0a54364863305ba1bcc37d86750cf61b7c34e859f02260eec01980810e69028602886730cde03a42b5856d012619b4338887d10f6198c05085f70dda19dc370886f0e6a201e0f483bb0b3d1c3e14786328143090c11e875b01422132028c1e70ce619bc074856b0ada19b428582fd05e21c3c403879d00a204a2403c0930cda19c443e866f10fe198c28882fd05ee) (ReplayFast.packedGroup 6 0x94013802904f6229c0828217842e0a02149c66f0cda1c5c17e85110a160bdc17880070dea151404380d30526088c20c86a70ec91bd600382f70cde19b417e85110a060ba409c87150cde19b440188f501721bd443f831f02d201c2400c9e111ea19bc33682f105d2009401388008f8b270c13d87c4900309ec4c689c30f8b099445347c38cde19b433888e5007e0bec17b817f1052149c3b147b18ce619c46e047858a92127239ac00f0e691a66337866d05fa144428582f705e208a406b8699083e219c3b28973012223323b1ca2b134e19bc33682f705e208844f0821110cd1d160df83890ae51c5606a87648deb19bc33680bb11a51bce48289190cde19b4288850b1222105c1fe88cc8dd715346e146e58446059a370c8cd0da716dc1118866852725cc337866d0ce22394288850b05ee0bc4149822310ce16dc46684190d9716b46d746b986ee008c02a46b185fa140c174813c8d5f19bc336871705fa144428582f705e2022c06b81250eca007c006808701fe088c353c8cd0122219a34ec08f095e057a34bc66f0cda1444285830908061a5a34cc66f0cda19c447285110a160bdc1788229083e219c2db88cc8d2f107c46646958dce1a3636c86888cff07a41dd80748cf71b8440346778ce219b42f045f58cde19b417b82e9046a17d233ac01f1c5918ce1fb83108beb17d443f462f8cde19b4288850305ee0ba4219823511a6031c0284625839601c230ec01f0e2517d6337866d0182234a2a2c0831bad12b636c869c809301243e187b101c21e12024c0490fe2037444d44078ce619bc2b5436d8a9a0b761818520820b041416e826904d626ca16ec9cf04ca27b2140c66f0cda010210bc66f0cda142c281849d093215242d78620820b25f44ce8267130103b6339866f0ad9028e372859e813f00fc338866d114a149c40a404981be036c3ff404384d60622020c5490c4900fe48c82f1007e142c17e866d0ce601043e281290cde238c33888e10b6616d45094041807e19b4339851505fa0bec04087450082012401b88ee808319b4338867311c20bec17482f105ee37cc3b182430896145417e803f01021d14020866f11c60a5425a89190b6616d446588630086383c2a288ef014600d404582dd1061026611a816c8087010401f86730cda1454288850b0a060bf417b82e901b204e440080db01ba228446c849d0932187404f876301a626ac208893513fa286c1c4836b00910106339866d01da010c02088d909220f5c48840418ce619b40208503099a232417482fd09a20a0440040418cde19b433988e300822284303821680831184020809881df06fc2b64099808600b406c81050a060bf417882e904fa377404c80ef010603ec140c13d073a2422077c6730cda144417e82f701a603bc3b140998ce619b428882fd05ee0bc404580d30ec6023404c4217808603641a2866f0cda19cc4718295096a050c33888e10cc60bdc17884770d9e19fc34a86f1021e18bc04585b50133088c431404188c2010c06c83450cde19b433988e3052a12d40a185110a060bf417b82e90c02155423b861f0d9e16ac2d7867f046a10cc34a805111a2043c060808b0081010e339866f0cda140c17e82f705d204e4400804311b2037404c87630172014410b899d0aaa384430f42178cde19b433988e305e20ba430086071be903be33686710ce62384121844b0cde238c14a84b50147050c08786970cea1a3204cc66d0ce60ba428182fd0272200406e866f11c60a5425a81430cc6144417b80a2808719bc336867311c60a5425a81430cc6144417e82f7008602643b180a381a6022c4d580ee8133010c336867305d2140c17e8139100219bc471867111c2144428580bb0172234402880990146232c1ed849b086615542ee86208147090c2258295096a050c33182f705d216cc047810f0d2e101c11a40998cda19cc174850305fa04e440080bb0ce22384225804308c219bc4718295096a050c256809f119616cc047810f0d3219dc1ec86cb0809010e336867305d2140c17e813910021c54178812f01b6228404c80a31196010c3b1808f06da1804140802f042e0032051c66d0ce60ba428182fd0272200406d88a1095a144417b809f0ec6034c336867305d2140c17e81391002036c45084ad013e1d8c4d580a30bea00a44a945f5813219b433987150019027e336867305d2140c17e813910021c5428880bb0172234402883db0866177429040998cda19cc174850305fa04e440080db114204bc33788e3052a12d433888e10cc61444178827f0c02123c044808b06da232c04f809910c61d8c2da823d089602ec31788d10de610cc203c6750b7e1bac2fa436d8cde19b433988e3052a12d40a1803f0ce22384331851505fa0bec2d984430c5e1bcc37b86fb0cea19dc33d86d30d961a7427d840711860db4024835111920ecc43942178cda19cc31988cb01db03b433686710ce62384221814305f60bdc17882e9011637cc10b87630cea090c346c68d019918ce336867305d2140c17e81391002144428586330146005c3b180bb11a20f6c20b46338cda19cc174850305fa04e440085110a160bdc0698763017623441ed841881db03b447c44ad85e20ba42ac855505010a3e017800c843f009c00642178cda19cc379866f11c60a5425a867111c2198c2d9863281db))) (q (ReplayFast.packedGroup 6 0x230a49ac46f1bb20c8a498c17102d524660ea816a920b083c10148f988020f5247ac22b11df05bc472c1c1030d238e115818b038205ba470c3ff07a9237e108820291b3054c0c38171038205aa469c01f00260c0400648d184ca233610281890412232e0ce816691930ff41ea48c786520c8a462c0190639230e1c58e16917b0e2c1a548b78032059a45ac01f0106045408048ad88de0f62408c59d0e1f1b243684701828637fa347c3b90d1d1a7604588ac888b111434e46ef8286204234bc4450d2d077e33581de8c47199c31146db8cd21c3a36ac6711c311b063388df88bef19a42fb411182860442087c143021d044e0a181128c8f199432346498cca1922039c14700e501d60a380748b3f19ac2cf40cd828a0332318c6670c611676335859c8d571b04355469f8d821a7a362c6ef0d891b3e38086ce89f71b6c27d46d18daa13ea35ec6d109f50b7e35e82de8d771aec16f4689860236c203bc14700ed013602686888cc719bc33146b980261ae218dc0190635035e18280d68cff051c33f48078cd6201a457c0111c6922ae1808e0c914f09346f648a1802a378a040c14f010101fe0a7807e824b052c092431986020c62091c14b0245049e0a5812686bf0c141af413d829204f209cc149027116a633985a8863b0c0418e43f1860e0fc21f7c30707dd0fb618383ec862f0c0418b432586060c92191c30306450fce18383f287eb0c1c1fa435b860a0d6a1b1c30506c503460a680d081a70534069435d860a0d721b0c30506c122762a58dbc8bff19c42ff46618cda19822fec6710bf917ee33885fa826f052409b413b829204ea32fc66d0cbd1976336865c8cb719b432d46598cda196231cc66f0c71207e010881e81d712f40754891854a37f2441c02f1bb921fe41489ba8d7f0b7c27d8e010d7d21ce16f86c10d7d21c60418102864f0c0c1d3832690db155c433c5af0a41218e38985e2908f09640ce8198905320a44a5483188da0d3a414c54d103608ac4eb87650de918960138624904f16b418385208deb009c37a482188c20d3a40fc54d0366066240dc1cb02dd20262948808903309e4149c66f0cda0a4a40bc6710cde22e430188ae902b17ac2e4480b946208b44f147c78e2a1bb42bb87c68ec719c43b188088f8f1c54338866f0f8e1814405852711210cae40a832b13152056238846d130d00fe338866d007e2374293881e8db3142c281849d010e125a028c6d90da619bc02886d90c0a21da401c63d00912006339866f007e235c30288948f8f206c29488aa8f8b18f430647c388e60d3a3b2c259040d1d8e29388848e8f06840c447178382062a38ac6ed0ce619c437086051012227429588828dc319cc338866f0dc11bb6338866d007e205c376852911751c4e11582068de7180c1a746ed8ce219b440b88268dc718f42c046e191be208429588b48db319bc02888690c0621b2369c6090c0e0352357ce1f0ad915e62bd8579007d1a9e4c7847314651a66239834c8d2f050c047823f01991a3e0f0803500f11a2605382a5025119ee2be85270b8d19de1e284b90a31077e0ef859c8cc7130431c462f8cde09442fd4129829604a2311c2950c6102d62d58dea815f02d400180ae8beb113c27083bf0a3110c62a3859487c700540b243df828e00dc259811285fb050c1488035022503be10882151835035e011835c81ab19b4337851505f60bf407780810e8e051c06b867111ca198c28882f701aa1d94121844b10e2148c1ef86ef0dda1a3c2fb8905019a022c34b43df8cda19bc28a82fb05fa03bc040874701ae21c4291803f0cc619ea077c8f501de009c06b866f0cda1c5c1ef83e3001a021437940ef81de0f8c1ef88f5003a19bc336871705fa142c28182f105d21c4c006808504f604e44538803020a18bc2d586210c46155424c43e385ee0bc4336866f0a22035c285841f119a19c447286d312310f7e06b8011001e1a62149c5ab0c4103be06b866f0cda19c4472803f0ce6145428880ef118e0a4c1a1856b117a152c2928a1713ee0dac49842938cde03bc17d867305e223142b940ef8a2a0bec06b88f50cde19b438b86730a22142c17883890a9624241ce832306861cfc07740d791ea19bc336803f0cc60bf428a850b05f60bc4149852301ae0f7c00e8025024e1f1c0a180810e8e07a41dd88070dce1b64344807681af19bc33682fd0a22142c17b82f10026006400b81290452035c3e388670eca023447c43df8cde19b438b800d05261ec4337866d0ce619c417e850305e20ba41ef8085010610c409c88030c5e19dc2f3853f0a3616ac0b4827f114e066c08243df87c619bc336867111ca0bf428882f705e225cc06b876507be1b821f1c66f0cda0bf4288850b05ee0bc404586a701ae1d941ef88cd011e1f1c357812887bf1444285841907c60f7c33b85f48d4f0edc149c293140e0a4c337866d0ce2239401f85150a2214941a088bc852700fc337866d0ce2239414988bd0a4a1c5c288850b0ec6200400c831b001a1a9c2a286e28d4f00fc337866d0ce2239445e852511ea1c5c17b82f105d21a9c38a827f0aae072c2908e1102dd1c56353898d1002278447a866f0cda229c1348a2d0aae1bd60e5819a8d4f26344f0866f0cda0bc417487c4852723d4337866d0ce2239438b803f05e20ba43e180191226149c4148293001a) (q (ReplayFast.packedGroup 6 0x212606a854b107a0c1417d82e90dd614840eb8029073a385c1f283629083152c41e866f0ce615ac1b285790dba288a41ec6730cda0e6c2c64579913a15e44fe80d505f60ba44208a0907360e740eb802f145e0e2c2a581c10ce619bc28186e3146a1b2c513883d06520c9421083d507b204f4437846108e215b44c9818d10e120f62a586730cde20f42b548418a96375444e89fd01aa0bec174884103ae3a2c4148365106521160ce81529083152c44e89fd00520d7c1b28a09106720cc191483f91ca273a41dc54b060a14822bcca370a9619cc336883b139215e4517858d0742254a41ec89d105627f241dc54b10520a04203835106460ca441d428181aa19cc3378dd1050120ee06a81cb113a27f4745882b86ca0c322bcc57501aa0bec174818103ae2824014854b073a0d8c70b8461091e10841ec8a2681ab03542a5882a81ab035448483030af220e62a68520906f15340d98021032d20d650b898d126a2882415c0d505ba242207ac0f51c251d861b5834a8e871d0c339866f069a1a5634a81868e871b4c0c54695833a3a72325c8070d2a19fa2bcc16f0c96242418180d50a4215242bc891e8b6f0d941fb88c48af3261c2bc89cb1d2627a22bcc90901aa19c433686cb0bc210842bc89bd10f227022bcc0d5105608ac2bc8e9313b515e606a8909105619b433885e1084208ac36588791d26277a1e9ce450a65077e339866f06960d3c1b286d31cae15ca06ac6730cde146c2b5836503be03542bc83d306ea0d2c48643d383be03542bc88450ce619bc28d856b06ca0f4c1a589f087a7242442286730cde146c2b585150a22142c281837b0ec2251a06ac3d30cde19cc28d80d512121ec40b5856d033a0bec17b817f0dd63a321e9c0d5121205ac0b786730cde146c2b6856b0ce223042ee88a7064a0c4c1e98849106e16dc41e43d387a61d0c41d43d38b6620d206ac90902de08ac0b5884503be19cc337851b0ada15ac33885110a1603544fe83d313fe18f441c8a03109216bc20b88a7107620d62dc883487a727f433785110a161b2c2d585dd13ea105c50189d31c2e21dc1a888410c0620fc1e9883c907327f42f589f70e7e274c46f89a081ab05ac42286730cde146c2b686710cda212c06a88a7107227f243dc02b04f2066a43bc9f50a16140c4f8849708da2102437c86f144e0ffc4b9486f87fa100c4b648398b6a20e2422c66f0ce6146c2b58365121205bc4018843864a20ce194830c9007177442b476180520e743b0806c8e8716d4419413b85d2140c09d866d12b6255c401893c8e83273c31e89ca8e0710cc43d41df917e242433786730a3615ac0ef8a19113a27e41b2816f0c9628c43658a23145e1b761fe83108c970bdc1748e2683bf261c1a28909117e19cc338850b0a0623042df86cb0b56288c519849713c628bc23688410e821d0c15c81df1b8a0f6446a84d307761c0c32541df857216fc339866f10ee235c2ee83bb119e077c26986dd0dfe192a3a1c6710cda035446e85b504051d0645f890911821b2c51185ab146611b428583450a06125c339866f0a3615b42b5866d0e8221bc3a14741921219bc339851b0ad615b41a288c1117e1b2c51185ab146611b43a089e30c0a081a3a0c50b0d96140c2d584970cde21bc3a048418ce219bc33688451082210c6e2c6051b893a8e01281389d43145428883409d3f068446c4e9d86ca15ca381c1df0d921c0a74dc2f105d209f274cc6730cde152435747458ce619bc28a850b05f60bc43a24e97830e21fa74ac1a102a53a4e13382069d230d942b548bf8ce619b445f4e8f85f60bdc0bf4e8d830e2722745c6730cde15cc17d82e90a9637541af818f03ad3a262a5835e9d0f162c3304e85849617f2091c123024e0a840584e8380320c62740c17d02d939fe0eb81ed02d9251e4a289470a3139f62d78493010e0fca73dc07100d639e60f7808080bb07040c1805c9cef05e4729816d02ca091473ac2c5046939ce19483249ce3090435b4e6f88460f52736c22b02d939ae0bc816c9cd305e4733c71302d9399624980871c1d19d618386749c4b0c1c7124e63853e07ac17f492f8646113c219492d925e24b417f4de58a9e074c6f24e618bd614ca72fc1651cbb08241014e5b88b2034a72cc5970a61395e0ce81889cab0f041914e5382f205aa4bec46f12f9394622784e50865393e1fb8e4d88c20f5a725c0111b59392621188f89c8f0f54722c32908420c9202ec71302dd016602e800100b1390e1ca8df49c830b140eb4e3f845a241271ec24b0bf538ee1ca8e39866a0c8a71bc22b0b8d18ce230863307e538d611682069c6308b46df498b8652262a243ce1107e511ee23d84870a3138be27184369c5b004c18c4e1987e23846001831c9c1f16bc1fa4e0d80f6014a700c17b02d537fe07d814b023614626fec22d11bd37e612186be9beb0cbc1914df386660c8a31dc63b008137b619983249bc711442fd4ddd860214826ecc1170035370e00c8dbd88de36ee1a683d71b730d941fb831c9b630d0c28084329b5f08ac6d5c17102d928b62f585ba945717ac10985ba9427091c11a49d784e6275a4f0c2130405275e13b82fe937708740b349ab8c1e14824d3c4c9055204a20e3c1c7133b05d40b5498f841208124c5c8bd0645261e115816e930305c40a9497d915a252e1a788c38842) (ReplayFast.packedGroup 6 0x26dc477819d0ada152414946838ce219cc29f80ed0e7e05c43378573033a0d240a9899e85271d0c50140ed827619cc33785150a1615342b6856b03660e2204fc0ed0526153409d809f030a0a0429185b9007e247a2dcc6eb1d1d0a4e339866f01da15346e880d4830b20a4365850b0a06125c40c849881db027c09d86830b721abc07689bd052604ec50f826701aa0704339866f0ada06740c240ed813e1a0c2dc86b101da1c4c35782930ce619c4337866d0bc6179c2d684210ada0674381803f114e1b4c43c8a268da71b4c3a189c08da719c4337846d0ec6225c2da889881db1ac404f86830b721abc14986730cde279c076856d033a1c0c369805103fe1d8c453803e8ec719c4337866d10b621746e2885e8e0720fc06a40ed81aa08ac0b485b9013e1a0c3578293020a1ac417d82f1007e1c0c4d7890512f222d40df80ec8e070f941ee80191cbd1ac604f86830b721abc149813b0a16140c41384968d5f19c433682f105d2096413e85ab10c516e617882e90d5e09f417d82f705e20ba42dc8de68d5f1a0c04f813b05f60bdc17882e9052627b44ed87431bcd1a0e04f852302760354338866d0a2a142c28182f105d2146c2a385490bc608ac0b4827d080e00fc24b86cb07523a843e389e30f8e1c544e282670ec5101e06a81c105f60bdc17882e9139e27b451b818704060674104821102c226b204fc407013e1a0c06a83d1039620a409d85150a22140c38146838f6e027e341809f0b72272c2a486730cde19b42b5836513660d3423080410d4f096471a469587fa0c3a296c0d5038219cc33786950695027e203809f147228dc2f5853302e205b411584231029101e04f8407146e027c2038a390d0603540e086730cde17ac35389cf030e14cc296819d02e215cc1b2834b07161abc519816d0aee38da357c6730cda25ba353c09f080e1bac4d78a390bd60bdc17889ed04420844338867310c219b4432813b01aa145428187b7039628cc1d6857710b1101e20389108d3b11841a644078d0616bc336866f0a92187c2308db3080d1a0e09d8a1d1436276c34189bd0dd637f44d146838276027c50f85b98cde1524339856d0af306741a4c8e501a9077e7368202813f027c0ef82590e2e035218ac5470a41077e09d80d5038219cc337883d0e8628742f581df0c7a28642a386ae83bf04ec338866d114a099c3a189da81ef04ec0ef80f70b71077e09d86710cde1b4c30188a301ef170c3a18a1c807f1a0c01f409f81ee148c06a85150a22077c414854d069203b40c78e0506860c5470e403f813e1b4c01f434983be153406a86730cde374409d86010db2077c29180d5103e38cc2bc80fd06160d2434181690f6e01445188a190b861a9c2dc46838ce619c433786830da6180c44f88a30a4e204a341c66f100216e4293881d0c0a20322dcc6710cde236c3028896869304ec31e8a1d132a11cc4008577069d0c2e1a4830a8af3072c35843498cda03f402486831325077e4e581df13910c2e338866d11ba1b4c45241df8ce619b40ef863d138a151c2c6838b027626f4339866f1d220d2a0efc5eb0b8e36bc29940f78c0219c4336884b03be151c2a680f70e8627144e587410bd622ea0efc349109604ec06a86730ce219bc33681df061627c450e89bd0bd622e445d8605110a063441585728617077c1a4884b0ce219b418589b713fe17ac45d863d0f6e27e2185c1df0692212c2bc83030c0204ec338866f0cda142c28182fb05ee0bc4174830b13960f742f588b911761a74302881712c6221424e800f01e90c2e42580d50ce619c4337866d05ee0bc4375879d0bd622e445d8605110a06342b9822106ca21542dc830a8f3b19cc337830d06ca0dac2b981b3126d077e2bc818106460e2c0ef80f687cb19cc337879c87bb04ec339866f0a2a142c1c4856a81ef15e41a4884b0606180409d86710cde19b4285850313e228742f588b911761a74302881712d2221424e80f70c3a15143a243498af20c0c30086730cde0f9419283490a8e0f742b643498276212c2bc83e5064a0c8c1c583490ce219b40ef8a1d143217ac31e88ba87bb0f6c1c282fb05e215840df852106360f742d843db8ce619bc17d82f10ae63a0c18c8013037d0d2630086710cde19b42858503137a272c2f588b91176205c3018349092e0f6c1b2831687cb0354339866f0a9a210c181860102760354339866f0a16140c2a685210ada0634424849707ca0c92425c13b14361d0c4e4884b1b663872425c54d01aa19cc33788439ba21b4c337866d10852126337866d110222cc30288b09087222430188868af320a42bc89c9107b04ec50d874381aa07043a14579941a20a430086710cde19b417882e90bd622e445d860504fa221209dc13b0a9603540e086730cde15b40ce8e96827722742a580d5038219cc337813b0af21bac2b68e1f136d15e609d8579113a26842a586730cde15b40ce8dd313a504ee06a854b107a227428a851105f60ba409d86eb03ae0e7439f884186860c8a09dc579027619cc337854b0ada06742b5836506220ff44d28dd313bd04ee42086730cde152c2b6856b06f60d9406a830505f60bc442481bf005e0634290884b073a0d4442185af0d96140c17483e9027a040c448813a9097385c1f28882908319cc337854b0ada06742bc883d108221244d48dd313c5)))) (q (q (ReplayFast.packedGroup 6 0x934122816c926f146c14f82a30ae112f600881bd02cd04a607c84bd025110e61228164886b10e427f843489d713ac09e493588e20f5a48fc455089a0c92489c5e90bc610a42ff491189fa14241d6490d837606dc14241b5836a06e41424909872e0e9418d82ff06620c9246ec2a30cc517d6014839d06bd0c6e181831f0bea3a0c25f831a8b27385c2c885930a9e1d0246dc8651caa16a246bc3231c2e113c1a148d583e21f344328322919f15441d0835e918f0f3403f48c182da0b14122803e917f0d0c192415d82ba05aa442c24902d906360c781c3031a22120d3c199033606a40d388bd83920a120c7c1790002058c0c78e52917705e4125816c910b05e40cb81991cd605840e48245110922e60d6856e916706b40b148b188b6115c18d48af8ab20b1415e813a914f0a740cc48a589ce228e164865c8beb17d4270831b089a0bfa44fc019063a0d84741845509ba12dc1df82fe913b156442e888311230c8c70b884189b62102444c3c90101221e0d68570910b0a5c142487f88da0f5a43dc199032e058c0b3886f052e0afc0f6828490ef131c0944871898604a2437c167049a058a432c3cb0b51218e0ea816e90c312fc17f485f82c60a7c0b247c78a9a06a417681990002059c0b182a302f21f1a42ec02f06bd216e1de83ac90b3178c2f484510bfd215e273865e90ab139c743484b804e072c2a98825904a1bd2424c19b0532065a421c1cd032d21062278670907f0e242b7483d9d0a1744290483589720e22409c16b1026066a414c37306620bfa413c02f0ab204ec412c16b1027065c15e8247102520860cd8813032d2076163881989ca04f2160c2c10279205e27484eb0b2906162ac8184902707cc14c82848c1b11cc306480f88060c3a405c1790a8520260a78149100b072c034480384fa03e2400c0190546158c331831c8fe315b42b782a30fa3131431c47cd8782161c0f885a88f8f15c43dbc56d0f6b0f1c2d447b1839a05ba3d7c4e5026d1e7622684e105fd1d8e24783608e8b38f42e88dea8d83175c71e46a584aa1b02088c4b50482203c3528631022209ac0d1474189c61d023a1c06f00da13941638ea28e830b242ef865c8e7f0dd474441fd83fa0202069c45f01a51c5600780aa8e070cec2a146f3870a38b2376c5a10b211bae25c84bf07e51b8602d805503ea01fa36cc40f0da702cc056824f1bbd1b2e2a383870d6316842b7468382fa08c40b6403f807e398a33bc03f1bfd11ee01f847a8ce700fc4eb4671807e19da2fac03f0be9146601f8e0685ff00fc28c4285807e0bfa141c26704d62fd2113c28305c20a12112c22705d60892337c2a104450ede1db87fc8cdb03743d745c58ab214822dcc267040915e62308dc68a5b10041eb45298b5637ba28ac7b50fea036c4464511810e124c07d450b8ed21f4406f87cc8a071f3c05b8756880f155c13c819887cb00640b143dd869e0e2c6e38e1687b7155c43d43b79132036c3e043498042015a195c5b502a90c2e23783d685f7007c08a805a85ef003c08a808301650bc6014807085d3108c1ec4281805a12441b042218fce1f6c0608752842f180c3f84185805e066209dc02f03350416011837706bd03d6115881a81db08b42e440d58b7e191a04fc0170631014631e85c4807f19cc33780d50276027c19480ed007e285c028854d020a287c2b6818d0b721bb407a87150c0a2022082c13b007e01442a68281030a28744ed86eb134603b450b809f0ce20bdc1788a1b044217ac10885b91b522012028c13b007e19cc3378105143e1524028856c820b04ec01f89bd01aa07044ed80f784ce062a028c19d027600fc1a489bc807f0edc0288683007e0e9c07b8940807f00fc04f832900a20f6c1b283b7117a1a0a07bc3b70d060e2c2964051876e1a0c70e8365117900fe28a83b70d0604ec28183ad01aa072c06a83b7013e0ca419286830a2a04ec28183ad00ca0c0c07682fb05ee00fc006805102fe05b4401891301ee0edc341838b0cde19b448f85491042187a028c0ed115e056c02880f70af2270a07bc3b70d060e2c04f83290dda1bcc07ac3290ce219bc37085290a4a2092028c0510a920edc341838b01ed00fe07a80510a36152401f405187ca0f7201fc3b701aa00fc0b48e9b02761b64001809f06520c9434185150a060eb41c586710cda144428582f10bc610cc0428e25024a014407bc52d139d014606a86830a2a04ec28183ad00ce03b4028830b101603dc3a0403f9d3604ec36c80f5000603541db809f06521a0c28a8503075a019c076816302da06f442b8e330d9603f4082803f106903d609d80ed05f60bdc0bf80f50a921b6474d8217020b05b4115840681eb0edc04f8329064a0bdc07682fb02fe05b4401813b0e8a000c181866f0cda0414174861f01ea1882174c3b705ee03b417d817f0d060e2c09d86d91d3614b43584217807e244a082c3b710ae1b2c044822b076e1a0c1c5813b05e20ba4042827b042e04141a78207065627b2358c9c3007e273a341c8c7013d0ede06a81c110fe1a0c74c8a1081db027c19483b6813f027c07687b112111abe10a81548d071d0c43f429388da0d3204fc09f122503b628a851105261a0c076838b108103b604f829301da270c09d852d142d1a0e04f8a0705271a0c1b286710ce614fc06a80ed02d204ec337830d13e2) (q (ReplayFast.packedGroup 6 0x1cbc1dd859f0a4e044a10bc3bb006a068c35481a58d1a01d2089c1690f9504460a4870d029e1cbc282814b05ce158c2c285650fea016432f8661006e14a4493410d829e052450e807901b61cbc0a5866b0cce1ef43fe85630aca1fd402c803711d104260a78149143a01e406d872f0a0a052c17381e103ba07a428587d50f7a15742b281090b0a197c330810b8b56189a084c14f0292287403c80db0e5e07a43de814b03c2142c2b387f5006e15941db8041042e24e440f89cd04ca27aa047c149143a01e406d82890eaa04fc0a582ef0a1a023c277843f089611243fb87db0fe6174c4f8804910e627b430086391389023e0a48a1d00f2036c3aa814b011e08e4121823b0fba1f6c3ec85d5009204241db89c90082271431186fb0de21bfc08584d30fee175c4ef410b829e052450e807901b61cbc09f86d70776191c3de85bf0bf9042628982ef0a1a18bc4d48638811f04fc03c82890d6e042443986fd0d761b2433c814f0292287406d872f0a0a052c173808f00ea13b401a80370a1614542b48567076e1ef43188a030c02085c2ba865e8213053c0a48a1d00f2036c397828902960ed41dd85150f7a158c2b383b70a1600d4088408f8d761afc33c810d00e9023632f80b50cc101e648b814d0ebe1c4428982ef0a1a042444c863900f208e412187990e8a1f6a03cc2ef0a1a042444c86390a9205343af87110a2601e4045808f1126219c20c4079829e1cec046882f03c201e40a6875f143a04fc08584f709e6112c17e87db095a0ad416f410b85de143408488990c7215240a7873b011a20bc0a6875f0e222874289814902961a3c440810b096612bc28a88930626219c20b410b829e1cec0a6875f011a20bc01a807902bd04260a7873b011a20bc01a81e1029a1d7c0a487e9143a04243ed82430216022c09686ee821704243ed85b3112616d4429814d0ebe090c085814f0e760234417803503c201e450e851305ea0bbc2868229083e054418981a511021a443544109829e1cec046882f03c2042444a866700f205343af8a1d0a260bd409f85ff056a1b5429a880d110208fc34882de8217053c39d808d105e00d404ec14b00b223b2046c079029e1cec0a6875f02921fa450e851305ea0bbc04683b70cce12d404e81e503d2203444a86d50ace1f6c44685b508960ed401b885302b208a4045812f0e01027604683b7029e1cec08488950ace22341da8037013a19e403a409d829e1cec04683b7021222542b3888d006e01e40a6875f05ea0bbc34d83df013a022c1118852821312d43338079029e1cec0a6875f02921fa450e851305ea04fc0a589db07761f6c2ff82b50a46201c37386e90d921a344398897047220343cc86a50baa2204024844909b21b42046c079029e1cec0a6875f0aca15a444a888d006e12cc084869b0226022c085808d10a5042e17a82ef044504260a7873b0cf219fa03cca1d05b20b6c148810b051a042414a882f10a622642b28895029e1cec1dd814d0ebe144c03a80790d1a112c37387db0b3e148c12840a383d20eec051470f87761c3c40347bd8292052c3de80db0ff117f60a4814b143a1414173865d0092144c17a85fd0b4221a244bc23f00ea042c4394869923a246c31e89148fb728743ed8896876f28740a4814b076d1fee0d681948f2f036c3cb47db8292052c3fd4799943a05240a588690fb603743cc4a1d8292052c07e88fa943706840ab4a1985ce0bd411a4a178a9226aa42ac627008216ac42a4a118a8e16842c74a0d8b5a10b41fa4a0987422652503c2670e2d280e0f4859c902307a41dd881093ff112c6fc49fd8c7a172a4fcc267031127de2a5802306f60d823ffc0350f41181e0e6816a842f085c30386050ffd085e10b87e893af12c433e89d693eb052418f839b0fbe149450a49db825e0a5425a83bb03d2112c121812d0d7d0ad60a487e902960aec15a80490baa21a2348c6910d1a11244ed49f18a26052411f86a50f9527b628982f50e0a27a632385bf0bf5174e28982f50ba617ea4f3c14902960ab415987dd13c7175402449df8a2638f22eac5130baa38f24edc3b913af0334083807493a705240a580e101be181c3c149cf829e052439581e90fd5272e0a4814b0fda03743d6466d8292052c33647c1829e052439583bb07661fac2c187e28f7f05240a5814d0e9a03743a9425f829e04fc0a5814d0f521f043df87270ea21ef412f82630cce090c0f483bb10e61ba42ce47fb8f7e036c3fd49c981b612d43fe47558292052c0a6875501b61d424e2c1490296182430283b68fdf05240a586030cdb19b43f7410586ee004c08283610bea146418c49c3923e0bfa4e0c9c1180e0ffc66e49c187fa10045ff48bf935a22fa052c24f014a396a4dec1cb02d526de272813890bb156442e425184a217fa0fac1f5010126ce22c8416935f0dd41b049ad864a0efc70b49698a8e0e6c017885d12d216420f5c2a703d606fa4d4c5ab0a9218a24d2c361077a0d8a4d1c3c10b5120060de84bd070a15bc400857093430ddc1ae4847841e1e760ab884704091bae1de85af0dd616bc707879d07e5267e2168e16932b15441b149938e7e13741b0498d866615024bcc1790a8125ce001805492db070437149698ace065a470c42311c1256e1ff83d692af053c0a48953873a01aa4a3c00f00a925061078204927b) (ReplayFast.packedGroup 6 0x14e43c5811103c2012415d812f021101e650e807301ba057c0a7814b0e46134404787bf0486112c3348505029204fc1738113076a0ecc3d087a30ac619b409686010c0601e2096c0dd0296053c391813f09a2057c08981e5025a04220afc14b094e129433685630f41044e0f2810d89f619f403b4109829e052c391813f09ea0ed43d085670ac61e3c33688730dfa18c2046c08f143a01cc3df82430896144c0a78149029614343958771095202340248173025e0ed41dd87e10fd6159c2b1850b00820a4401a8939088a057c1c286a30fc902360a4808d0f92053c395808f00e6287428282e702120ed41dd87c10fc21fac330865f0ab6158c08541098f7e05240a7872b03ca052c3b884a90e16090c2258669027e0bbc28689d70dfa13ec235810881b7149c403408d82921c2c0a7872b143a052c28b82f901b6273c0f081dd0a161f4c2b387e1076a05cc04685850b51036e039814902961dc4254814f0e56023c50e87bf0486112c334813f01b60124267810d0fbe044c0978173076a0eec1d987e10fd61f8c2b385630f9a142c33687d3052218c415c8e7082e7287403981490296012409784cf0ee212a404787bf089619a4289850505ea04fc177850d05ce053436b86fb0c4619b431c8549135218a42d7823508660882097c2ef0a1a180431c87ee822705240a7872b027e148c29c8112821b0ee44eb84fa81b701cc0a4814b0ee212a4385814f0e56023c50e87bf089619a409f80db021a148c04681138e1e1faa046c50505ce1684046410d82921c2c0a7872b027e145c17c810d0fd616a408885750f821f8c35e86c7071d0436282813f05ce20442ba808c81b705243858a1d00e61efc047850505ce13c423484cd09961f8c3f3810d02221fac08986610cbe17642ef85490c4e036c0b741138292052c3b8814f0e56090c28985170aea27d450186e70d220d043ef41118a2e0be42c185a8821b052426587e709e21c2c28282e70a4604342cf87eb0b42198432f85d91bd504360a4846b02961dc4254870b05de143436f82410213188c33680b9942e18e2047c073143a144c17a814f029204fc0a5814d011e037425480df0e561d4c3f681090d4a17fc36a87df0a4602e43f589cf089219ac40386e70d221b5c11c84cf13c61e62084c073143a023c06e814901be1f2450e8073011e037c0a6814901ba053c39581e50fda1c2c28982f5029617ec2ff80b9021201d401a80370a161f842b085210ba2173c11041098292053c39582f50a2617fc05c8523029a1d4c0f2823f0a1a1a14346868b0d8a1b9c34b859f0fca1fac29a87df08920cb436180cc81730eec1dc87eb0a6a1f7a047c073143a144c17a814f029602e42ff808f02121efc391810d07760ee43d585350f3d04360a7814b0e461e1c0f28077029e052c391878703ca08fc0a4877109a20bd428985ff0a4604fc28686850d1a19f434586c50dce167c3d585350f3e239c224832d09f6033418484a30116107c3d2410985ea144c03985ff0a4628740a781490296053407087210e921d9c11f81e5021a1dfc29a877302121a840b941098296053c0a4872107720422086c149029a052c50e807301c21d240a7872103ca08fc40386e9088e05ca047ca1d00e602e417a85130bfe148c0478111029e052c391810d0f55044617a851300e617fc2918a1d029e05240a580e10e421dfc086c1e90776201c37381098d1a01da05cc1490296272c0708780811f144c17a814b011e1b543d6408f80e6287428982f50292052c07086d50f0101ce039808f0296053c39381e50f1207743c981490efa05343a880b902d21e6a06dc50505ce162c06aca170cbd023e04782ef0a1a0354300863881ab03540a5807302921df40a6875105ea0b9c05c82350f3503560a5814f00e61c9c06d80770d021bfc3d481490efa0ac40a68751143a16fc05c80bb025e1e6c3dd86470bbe0122047c0db029601cc3d48a1d02921df4158814f0e4e0424276808f021a012403b868102221bfc06a4111829601cc3d483b70516199c0a4877d056205343a8851305ea04fc34682df048617ec3ed410d829601cc1db81490f520a2c33380db0efa0ac40a68751029e1c9c09f80b90f3617543ed82430d7619e403b408f876e05240a58073029e1ea450e850505ce180413586050c5a023c024865f12a2271c0e7806e8213052c03987a9076e0a2c33380db02921df4158814d0ea2287409f81090c0a012404787b909ae02e44ff879b0baa1f6a047c6010a0a0b9c0a4814b143a0edc03987a90c0a012432e865f0aea1c24047858904be17342904109829601cc3d4828b0cce05243be82b1029a1d4450e851305ea04fc31886f10dfa1bfc439823904861e6c3ed85d5009213644f440db829601cc3d481490efa0ac40a68751029e1c9c3848a1d0a2604fc27c84f5076a0eec1d985150f7a1ee42b3855b0ac60edc3c7808f0c621bf4439823f0472090c3c4879b0fb614dc41e408f943a14140a4814b05ce180430280798092160c32f4073943a053c0a480790eaa036c3978109021a023c16a826313ce1f6c2258111076e272431186f70df21a2c33c80cd020e01ca088ca1d00f2036c084810d011e279c3ed814902960acc02482af0faa0ab43ee8261029e1cbc14481110f7a0eec10b850b0ad21fd401b8113034a1b9a089c14f0292))) (q (ReplayFast.packedGroup 6 0x12b60a5814f00a50a7e150829f095a0bb4150829f00fe014a26bc44d083d05ee0bd828489a70a7c14b818489a3021411240eb81d6016a266c2650192081a265cbd107fa2f3225ac71311dd12ce5da83fd1771026617282f302f60262258c2cd0bc512b602d83c900a512a615e8284894f05bc509816a85170a241454249849205b41298dde849309246ef4439857a10e2252c2e105da0bac11a817f02d9037e2f580ec81bb0374252876d01be1f62252c0e10f2d03763ca885301ba1f5a250c05b00a60e0403f449f838224c40aa446b875a235a234c5091222235a225c213089308b41014447970e2dcc222c265087f238c1034439857e05ba060c0c1012910762c8858d03a6197220dc4c30dc1101e27e84ff083d0f7e284850f083d0f3e0b88154877321443eb80bb0eb1015e02a82a500ad04f6165813c876f0e542d18592876b08445f442fd85fa2db41078bb88767109419b8324871f0b3432f433d81f21272196c19d04b2061217ec211042a2d8a17dc21105b10b6e0aa830f0a5616ea16cc15503bf05c40ef42d79b56055216ac42506490b4e25b84bf06c10aee1cd8e16856b21f415a42b991220d8a15bc48f03461bac1b142b59ce60c3a159c41d0a0e106a158c22b04010abe24d8048855b084414ac26904090a461cd828d8646385c1af884106c50a2e5b5840317c902ce0558de101650a261fe83ff16d9098e1eb8261862211841b28360828b05144ff425f857a08d20c8c01f0ced04160118104831b06440c64243865e20a2120c81302dd08fe44f835e811b0ef4046423b848e10e211cc375132508a62a78df0844307240b54217904e05ba0fec1c31339026e04d866e83d315343fd41e58a9626ba0f0c02912a5077600782fa83b7008c4d041cf8a8e1bb20d2c84b10c5068e2aa876282e7009c404415f804e201205cc559017104fe16389b6827700a44ab412f859e13aa096c45b0d49044e18088b082231144360410d879e07f2085c02b080d034e12b80d28213156409d404d8986013206dc3050b8903560b6816f02ee05d445e40cd82c600040cc40b9805e0d82051c5a10a7d023e5d581cd17d102361df831880f3128427e849e80ef12ec31c4075853a184c31c40738022076a024c5050292052c1738a1d00e601d406f80e100f20124046807709da13c42668777011e1e0c14586310df21b24051865f0cc2152408540a38296053c0a487210aea160c501877e811f05240a58a1d00f20124039807501c2037c3838a1705de143431c408d85de1434300863913a501de0a4814b143a01e4024808f00e601d406f814d01c21d24225814f0e4219a4282813f05ce023416982af0ed602e403b87830c621bec36b83b507760ecc3ba877f0eee156c2c288550cbd01de0478669143a01cc03a80df01c205240a6814b0e92112c04682d300f20124156876f055e1dac05c80cd0d56098416b814f0e4204fc03b86d10d9203543ba80db0a161594051877e81b700e40d140d58292052c2b180d50efd02e60a4814b0e0e0bbc28684a701721e0a06ac14b029e052439080a381b605a43b3408d8292052c50e80790092023c039807501be053407087490896053c39087070cd21414173808d0dd2028c285828703c2033427a84a7094a1e0c3ba85630efe16742ba80d4819b1bf40a4813f029613ec31880770f05028e0a5814f02921c8409f80a309f60ed41dd87750ace1dfa051c14902960332046c08f143a01cc03a80df029205340a580e10e92090c0a787210cd204fc051850b011a033625384a50f0615a43ba408d943a052c0a4807300ea038409f808f0cd2037c0a78721029a1d2412180a30a1601e4024844b0e0e1414173808d0f06157c2b2877f102215d44d5865e81470a1c0f08872811b023c50e807300ea037c0a4814d029603843a482430896053c3908669027e0a2c31888730df607a40f086d70efe142c1da85670ee901e60478a1d00e601d406f8149029a052c07087490486112c0a787210cd204fc30484cf056601e43c184a7051618c437d86fd0dae21cc1da83bb03c21dd43bf85670a1501e603a82b300e6133c304808f143a037c0a4814d029603843a48243029e1c843348513027e145c03c84a509461dd43bc85630ad21dfc28581e9050e028c43985230a4a1c143b986490c8e0c4c2bb85c1067a1ddc18f877a80f32874039807501be038403b82b3099e18240478149029a052c3a4844b0cd20bd409f82e70d7a1bfc32385bf0b8608d43b740778296053c0a48721076a0eec3ba85630efd01d650e807300f2023406e814b094a1e8425187a500ea1eac04787bf029e052c39183bb03d2090c22585130a1a01dc342868d0d161b9c06688070116149420f83130f3d01e60a7814b00e6287404680dd0e4601d43d583bb03d2134404787bf089619a409f810c80eb053c0a58073143a023406e872309a2023c3df8243089619a42828149027e0b9c0af80790f0e042427d86d70cfa12c437d81130f16078403a87a10ac60444336878f0c02180c35f8049056e197c2c287908227057c0a587bf0486112c17a82ef0aca19b436d879502b208a404580cc80eb053c0a5872303c200e403a411182be052c2b385630f1e18c4336410980e6287404680dd029601e43c3814f0e46023c3df82430cd205241da83b307721e843d1879f0ace) (q (ReplayFast.packedGroup 6 0xbec26785d505f6164402e86030e5e1c8a02ec2fb0b221c3439186df05d223640ce805d09da0d941a3856f0baf165c2bf45918a9615242c886a10e15164636a87830e1d133e05f82fb0e12175c23bc2fb16d90b6e2d086a884bb1b3473783090e0902fe05f80ed85120c2437280ed0f01086637f88a1050903b62828513086622fa070c3991c2d02fe2c580be8197155430140bf85b6054414486ed017e38c4065854b0c061b945d340cb884608b473785df1c6a03b410183f904ba17bc1ec821901c21acc41180ca817f1bb414484770dca164473785df017d11de376842305b60d140a8828908ee1b9446486ee88ef108c1168e6f0bbe38d41018e9301da0fec12d85ef07b2172c10c84cf08ee1ab2376c2db05121bb42a586030e022eb2376c3090dca1bb41ce87068e5711bc17446ef9956020c62242db8b160a2416d86e50dde2bc4372897d15211bbe0418a7a85b70a2437286ef0e5607f446d83090006001c2a68781035a0b6a377c2890dde1e7455a8af50bbe111436f479d92fa2a543c7c5df15251bbe0418a7d0bbe29fa372c0031ced19c624c804888d705e40b142db8a1a145c256883e85131e3c2358289011602242a582db0b7e243c33842db85121e3c372846b0a96180c5c88be305b62f92372c289011611ac3c7800b0dde152c362860315fe2adc133820504262f92235c78f0dca11ac14481df198215343528b908dcb1de43bb878f15fd1b1600186e488d71e3c14480030eee1e743d0846b0d8a05e4459446b86122adc2a687810d4a145c282846a8f431de457f479d800e2bfc3ce8ab70f3f151c0d688428f3b099c6da8afa8f3311b44ad46e58f0206b417782f50dc91e3e2c582888d8f1b1c4c4428985121e3c3c947818a9a1e023c9ca5f156e1534352478f888a1aac144c2890f1e1e4c301879914aa1e6c108832c8f3723cc3c08a528f33180c53242898f260a243c787990abe2ad43528a5c8f332af43cbc6a514c91e4e22282888f1f152c14485490a9a25f42228d250f1711c413486e1840e030c07342898f161b843c7860305121742338c0070f220c8c70b836306be10bc338476d84221db23c8c39107320bfc1bc836189020d82370c78b001614842d58a810dc2180c527478b8f16152c3c7c7770dc2020c54b478b8eee2a042a586e18f061b823c4c3fd05691e1e13389408f0711b44a588788f03000c00381ad10f50abe173850d05de09fc157477f87fa24d23bec7f102cd1dee1338db48ef3099c21f4777801602d23b9c3ff0ba11dbe42281928edb001c3ce432d82ae0cb4102476b937a05c42934767800e0ae45ce476384d61f123acc47104d61d5643a80c501cd1d4e610808319011d465b1808316ed15e62bc835c8e93310c0418ca68d231a44042808717e51d161ce8e168e5f0a24737472b800e1be450c87b08e4f0e2c4b647239892020c65a470f989a020c65c470d995e020c623470b9896020c65b45c58b8a1782144c3fd0bae0a22384c3a71232142c354853906451bae3758c828e0f2dbc0418b8289a7108c2e0412189a6048416980ae8e0b0ff44e0808318bd1c0600188d08dff06a44dd46fd8a1214041e286fc8ddb001c1918e1711ae10841e286ec8dfb126c1ae46fb84fe012237cc1cd0aa6090237bcb7301062d82378c08318c51bbe2aa8df08ddb0f64230835c8dd7020c61146e9984a020c64246e7994a020c62046e1951a020c53b46df9942020c61e46d59946020c61f46d187fa39ba366cc6101063022364c55703351b1e041896a8acb159462c46c5937e1aea361c26f035e064a1f4c3e90a411b060b2885f04451aee729817902ca23040b146b7878a235a01fc93d007d170e2f285e10b86385a355ca8f010629e2161c2c30cc11aa61d381d50b26218a352c0070d4705cc27c42918aa20a42350c22d1d251a7e132826919911a6e2aa88668d2f09a43e246919822020c635468f8426339a346c42d06491a2e192812d0bc91a162228c548d03084c426467d842a19f233fc67916790b6e201821505b519f620180968cf30dac276467784ca2502337c1cd12d119b634f86cc874b0e941cb82fe8c9310bc1d28e168c8f12544fb40bf98e2020c29a4095841e025405f83d48c6310bc317c3a31c2d18b624a83608c470994103860981920f52302c2fb17b902f61098095017a080a25ac1a10969180e00382b88c0331e40418c1a8a170c9c1d381d510c6246428587428bfb30340418c688beb30040418c548bbf17ac21180ec857304ec15c45d781062e022eacc17010631c22e9c39d027622722c5c3ff1c8e162a2e8c00704c517361348d1a8b8b17942e1c2c910ad170611689fc8b7f0cdc2ddc42906490ae62fa839d057116ce12585fe8b3f31ec0418c1c8a5f19ac334852e8b3b0e2c03845919826020c636458b87fe0c3a2bbc3fd04220b6a2b2c0870106300a2afc3fd0615157627481388a6b0ffc29a41df841e077c293455b8422083c60b45378802025a23bc6cf08ed0986130895a8a6b0ff460b452b892a0d8a293c20f02a914966868c9304ca34fa28ac16f048e05aa285c1f909ed0626132818889f708c40b744f98396209440d44f782d605bc123817e89eb0ffc18843a989fa14241d444f388060c42278c3fd07fe30d2277c2cb027113b64c5830c89d7045405644d986c60d7c26d84b90935) (ReplayFast.packedGroup 6 0x9a413285770e563462259c4cd017a12cc6c28bcb0c4638c468746238aae1a9a266c4cd0c4618fe13182651565188e26680bd088a343a266c0bd099a098c12c82690aef15dc2ab86f508de0d3440f836b162d15de06c854d0dd513360c08bcb004e1b14316426388de039c06283d8817b02f413184cd0d521bb426686a9175a2fb41fe8622899b13342e986ee899b174c5334263817a063c131863f0d9219041eac5df15d5098e5e98bcf0bbe2f4205ec0bd04c5030e0618206817b02f418483d101b2063c1ea8a550c460a2e1fe8a64817b133418483d101b2063c1ea8305012a00bc00683d10aee0a2c52780bd14c915de00a8a52899b0bec18483d101b2063c53283d5857200a41ce87450aaa0c8c21486fd0685098e52d80950c5615dc35582630aaa0f541ff8a75002a2a7a131c029099a098a320c18f15cd0f5649a864107a915de0c786ab0dd215dc57446e99a2609946db8d8e8d5700bc2ac8a5b0c5b072c0b984fb0d5512ce25982e91b0905ee4de81730d9a05f40bd432d84b2064a0c7c18f065a1ba437686a908461c1417d88f91c6a099447f8a990c5a29ba382c97d15e51bb67188a54831f1ba4120832d0846299437682fb031e294a377c423005e1bb6181809514ca0bec47c8a531bae293a196c6e9065a1bbc37646ff97321bde17d8bec8ddf0cb437486a914cd09060e58173004e153412046ed92fa2bd2374c6e90dda38c455946ed8dd2108c43a8e3515da09642ab86f514b51bae3018bd48dd30cb4575455f8b561b7a196c32d12fa157a36acddf0a0e049a2afc32d0abe2ba2196c32d0b561b5436fc3031bd51b5619686a515c51ab600286ba8d5726f40e586cd10411a962aa83051be10cb619683fd0d4a36846ca8bef0d53152c15c46a5865a0ff457983fd10ea1084266874514c918ae1828974899b0ff4574432d865a24d41ea8af7099a036401785590c06211c5cd895904821a0c3154667873a0c8a196c3d5065a24d457b432d926a0cb4266c4210c82385c1ce84cd175d19062668d1a865b156406c8603005e0c1404a8b711bae1904196821117dd180e01386028c5b005435d462b831a069a15cc02905711746151822281d7000c00380ea834b05cc0d2452b86c6185c2c642ad8c560ab2265c3fd04c50ab60ce85708513155431640c18aaa14aa04ac2890cce025430083ff055a1ab204ac2ad09960ffc2e882890006025406083d50412108c1888d8519d20dac0b381bd169d025604a84cb8512199c15686ab0bea1a9426542ad8eee0ab2352c2890cce1a942ef86a88d6706b408545d1855a15543b982ad0aaa199c14485d107fa132a355c66705121a946fe84ca8ccf0ab42a4866705121aac1fe8d468d57002c1568df11cde0a2418585d11b09199e33386ab05121acc1fe86c99b2608b46df8d168d6739bc14486ab0cce188c68c46ab8d561acc156828907a203640448003000e1b5471a82590d921bd40e181c9129208645c646d5941633a445081fd034e09d410c46a78d4e1bd2359c2ad001614a2355c2ad001614a4144876d1b2638d412c86f517a1199e156800b1be10ab6156828915d902561ff809481830f540608202855b1aac33382ad07fe0a242a5887f1a811aae15686670d660ffc35546cd846607440b746c58a9a152c68746b3851215342a587991a1d199e333828915891ab67378d488ccf0ab41ff86670d571aac1ea4667855a077c04582890cce1b14559466787fe0a243b983d708da3382332c6650cce182a354c6e50d510ab614482ad1516020c53a46ab81923a4a354cc99010630c2352cc9d010630da265cc9b010630d2156c4cb055a0a242228d4a8c83180c5cd44cb855a0a2468d82ad051203640038bd50a9a180a156c289055a132c3ac8cfc855b132c156877f0512000c67388d11a2d0ab626582ad0512111468b44cb8efe0a246a384cb1269180e0e588490c05132e134828907a203d4265463f903626f44578a1281eb03d410346038dea206c2f7c2bd04fd15960b889bc896711c42378d86868f11c46c3428987a20a2402e8346836315340d8826f03310d1e2a686a514ad0a2602e8289068e33fc2a58766851301741a385650512152c301805d0a9612cc2e842898512108c6a887770eb2354a075c9f706f606f407584bc8acb0d1c02e85648bab07e403f459f89c619622c8c54b0f2115962c5859f0a96180c3a8434780ba25f42c587830dd21ddc37586d10ea50a261ea83fd1a9d09761d3832710c60754191844f076e0d0a076c3cd068502fe2d0854080bb02fc02e828915fa112c57d40bf81da017405f854d0d4a0974116820304222f9212ec6a500ba0a245f340ed80ba02fc2a686a501da2e4205fc05d017e097422282fb1a4d097605f805d05f61d2205fc0bf00ba09746608e310ac9097602e86ab00ba000c4688792817f01741448afc80bb162c02e80bf05f615343cb40cb8b32166c320863f0d7d02fe05f828901960d1c12e84cf884621d212ec54d04b90d1e05f83470a9a1a945cd43478aae1a943cd425d8d4a2e62065c54d0d4a1bda02ec58b00ba097414482fb088a133c211887501962ebc4be83471a49032e5d5872b01963482267c97d1a46152c3018bac868f152c301425d80ba02fc144825d198e1b44662425d817e0a244be82651c6a33c42a586031731017605f828904ba))))) (q (q (q (ReplayFast.packedGroup 6 0x10a157c14f0296248402c819d123a23fc02188fa81f3144c28686c7083e0bbc17a822307c20abc3b982e704fa01242828149029603e425687a10e1a1cdc491893312561ce649c87bf124d1b1e1f082af0ee60bbc173827d009214140a4814b0a1a1b1c07c84ad0f421c3439b89208d8f0f843b686c70e7224e449382670f591ce60a7814b0046251a363c6c707c106260d081888d8f1db417782e704fa1ea43d388fb07ce256409d8a0e87cf0124230814d0086039407380b700761d721f0c2af05de0b9c13e89d107c21eac3b643e180921184256879d13b238a449442af85de0b9c13e804905ea000c19e82af010a021c1f383e104461b1c3b889e513d626c4494897f12ca100c135873911151dc60a4814d0ee21e9c3c683b912e225744bb82110086232c4af47718ee2249a3c6c04908c205240a687a70772084c4c88dc912651b1e17782f5055e021411182e704fa01241f38087029205344e889fb136a259c3d3821307710abe17782e704fa144c17a850d055e105c3c680d90106088c36389fb136a28044f9896704ce10043dd46c7812a289451489bf0d8e1efe13387bd88061eee109884e8f1b1e344e84737832224fc4ac814f0296099c4a2894d06d620b43ff87368f7301640ce81888f5b062c0e0814f0292248401480688f57250c09d89d48f5324fc09d89b88f4f099413389988e73053c0a58739006e1e923b8c2f50292052c17782f905ce05344e6896312f609a4083874d0ee202ec3d347a38342061a022c14f02960112256c149029600b43d180fa808b015402284ac8f1b02544ee47318f1a00dc39847a3892212543b9479d88c2053c0a4814b05de0b9c00f80f904fa12540c889d91b660162338c2ef05ce123c024827b0f3a19c23d0c0250ce11e7617782e7005a00bc13d479386ea0c62295c2af0a521a942954773855e05240a582ef05ce1dcc13e802d01f10abe28282ae8323064448347918b5a0c523bfc0b50ed906460c887930f3a0c0c18a41918f261e842168e170f3a06442828517075a1e4472980650dbe1dfa3c8c7930f4210b470b879d0606144c45f87911bd61db23d0c79306061e746f587728f3b16b42d587728f23064400c85050a2e3894338879107591e6e2d78797860e37aa3c9c2f505ce08d40ce816f0382061c47f479180120c523bfc76d0ce21dce28282ef0a1a0b9c13e8497009114ae28282ef0a1a0b9c29546718292052c17782e7010e1444401419185de0be40df867103220cf60a7814b000e25ca0c8c67105f20bbc0df814f02960cf402a8009003e1db42a485210eda141428685af0932064219ec00505f20bbc0df8001067a05240a582e71bd6200c3b6c5050a1a12740274671808a0be417781bf070a240a30dc5050292052c28680fb01f209e424b452b84f619c2022c04507d7053c0a4815f11e50116184814902960bbc28b850d05ce01141c483eb06a20d54024852b01f609ea295c0950a56021c487452b80920bbc173827a87d7053c0a483eb000e01ac47943eb87d6000417c82ef008a06fc0ad85670ac2143428b83090712053c0a4806b060a141417c82e70a4205b40b581d70b1a14ac2ed865c87d7143428b8309008a0e2418282ef05ce003404983570ecd013e02482ef05ce09f2022c1b30ac2013c02283eb120d0cf6282814902960bbc28682e70322186c2d7827d0679186e28281490296143424c84970c3603e20c8c5130a0a0524177851705ce01240c8827a87d70c0c16e800d012a0fac02e89dc87d70bbc173808707d61d9e13d804884a3104c20a82fe8227044c096833304a21bd23acc4e108651d4e3a4816f05960a123a8c45b1c791d260b681ed02dd1cbe2278da68e5707e4040472384d6099c628470f889a130417f470d803e008c24e470b854618e2349c3bd0bef0e24262856c868f17dc64a83471b0117de2fb8d8d08e6325a2fbc46f08da327a049c305012512a634985f683370b1415e819a854b0a940c94127848a12a2058c1c5133902ae05580b10986049a383c7070e1611bc2388d708e1735e42398d688e0f324c645846d19111c163828c6318b211b462b470599ee11cc2388cec8dfb270c1d746f5803205920d3c02f0ab2069a377c54d110d1bb625c835109391bae0178559032d1ba6630863d18b910d649784348abb01a42ae806c833715340cd41f1858a07c414246c98ade15ac331c2a70cc51b0e25b844d09b60bfa355ce0b063a21041f946a787060c7229ece0b063211344304335866a395429e46a381f2137c080469b86ee0c6234ac39d018119061df86fc8b2300b42c8462d860a1a6a15bc555056d188e013862c8c07007c36144b3860e21b211cc54b04710a260168288818300b406041b1805606c2147c11501f1098e182828e831f009c006851d0d4503161818dac817b02f4131897d018a12cc0c784451a46177c690418f818a12cc0c78d1f1c623672062c55f018913e617d8d20818b12cc06284cd888a2e8a062c0d90c921b3409c84b301b2089c1e88079018a111469240c588e209a443a80c50fd112ce25984cd0aae133c0c784f917be177c5ee44cf82e6133a27cca1517b2133e01384f8899b03642668bdf099e2f82259c4b30aae15de1818df0896703642598be1099b153430144b384d221d4210832506521a5407a8bdc84c71334259826304b2) (q (ReplayFast.packedGroup 6 0x13a4033813c8e6f16bc01b472d89220fba1cac3a307291ca625f80f88b2305b40b2859102d51c8652f8a57017a2942092c0590ae23854092471d803a383238dc5af060e376a38cc23505c2088a0edce171bea076a387c0030e1b10b41f8c3f507e21bf670b89ad09ba12dc48f80f8824f0a5c09346fb89ba0ef407c46f988b617ea1d2c4e107491a36199868c8deb0bd4290408d811a37d2363cded1be60ccc27086c68c5f040c07d829b10ed164e1d3862f021a164a36dc54d035a22cc0cc819702ce21bc0f686708d8f005c18c8e0b077a09420fac323064a0ef40fa461788fe185c07c83cb0b191b0e03483c300e11aee0178284858303ec1608100809b00ac73e8493021609e402681008247338c1088d8880fb01f402a40ad824602b20f7c1ef118d17be14b85ee88a3143c2288325075d197617082ed03ad121e166865c88232c9c2088b2e886f103418b86bb0a0e13f418f84870b5a10da0f5c56b03d615ba35dce1107dd1ae61ae8001063909566e0898d04aa378c6f6448f891e09ea356c29d01851aae0fd853910c9117e6b382671a11095e12b845f1bbd19ce25f83c501f1012e1e4804a8ce30a5c15f80c28c5f0e9c3a183268c3700640b5816d0dea16460b1803f858a00fa29ec02b05cd14ae2d0896e8a3338ec1d980f9085618ba09dc73f03ca04ec3c945178ab203041ed849504f221520edcdcf0636076a1e1c3c30e55144e22d83bf01f114462178e168a1b2a9c566821116091416132826719710e561ca80f88a070e1418e44c988c20402254c9c119b233d42018c02847b08f436d85b5095112ee6128211189512762088b4304ca2cba208c26b04ce2ca2179c2ed05e6088a067c24f019d00de0428017082200da24cce17135a137407c448f8012376a154c5570aa6197a092c4c90552049223dc3eb15362aa41098a6c87d70fac567821514e10fae108820f14f90ce61de833906310f9e175824d01550f862aa82b8806f0fc401b86aa807f00dc01f43a5806e14f2128c03704a10cf601b870e83e300dc0f841a7806e069a18dc0370d85049e01b812685ff00dc37e42f9806e1d4a17ac0370d59086601b821885df00dc35d42e7806e1be215bc0370b210abe01b8780851b00dc1464291806e0e92142c037056d09ee01b829081ab00dc06a4105806e0412121c037121106d601b81b4847f00dc4864217806e21020fac0370635063601b818c832300dc1214173806e22720a7c037042d053601b823e829700dc23d4149806e19ca09dc0370a31041e01b8e1a81f300dc17f40c3806e0a12029c03707320e6c17f84c100a502de01b8375063a0c5c000833306620cbc11c829103ca0bfc25d80538ad615c40fb8864809f00a4504404b809607d2022c01902c63a0c2b38540808700940998e7a806f00dc0a5814f00861ae4022801f0026014c1f5819080870114027804306ca00dc0a7814911e601ac1c583750696242a027c02511e5010e1f58901008a05240a5804301fa0964027819111da030c1f3404f808a0a24027804388c2241c02188f3008a00940a7814900d60e2c1a7890a813b0dd439f8001063101160228906809315246ee404585de0b9c022804907d609ea022c037060214142868045008612744338498808b0b9c02282f5046a146c04e813b01b6154473f816e813b1414286878481230dd42a5856a808b00dc180850505de1434173852b0b5a024406d85290089024601b83010a5616b4290854b006e0c043bf4045893a1bea01bc037120e010e09d88f2806f240c48b803706ca13cc47b850d0a2e00dc1c48903001e011400e88f2806f010c4a28043020e010c0a7814b029a25140b9819100b2024449580b70a26027401b803b0e3502760a7814b029a144c3a580390e310246021814f029601641f3892a8087010c0488289013a24ec09d8984813b0abc021809101f200a4338809d129d03e60218091034603e44a7813b140903e604880bd01f202f44ea42af8086024414480b902e6123c4a7893b013b02f44a14091829e052c1f08503013a249402c809103210276281804305ea05240a582ef05f20b9c04e802b0c36144419e82ae813b140c0c8814f0139186e0a4814b0056144430d45038a060dac485450391e605cc0c88513016e0f9e28183e68a27052c0a6874f029e05343ab80350e39140e0a781490296140c3ba80350e59140e0a78149029600ec01c872087c3242c0a788f302e603640a482ef05ce0f84035838b069e11843b343e1808623cc0b981910a2e0be400083e108d6241c12e85a91bed0f860a7814b11e605cc0c8805911da23fc47e836b03420f82256c029119d0f9e0a7814902961f3c3b480370e510f860a4814d0a050abe04a892c820f04ec4f740f98276250a021c3eb008502460b9893a8087144c17a814b05de143417c82e704fa0f843638223083e03e402182af012227344bd8963138e09a42564091829605343d383e7132225c408387a50e9a02443ca43e78f4e0f9c3de895c87cf052c1f38977095b041c20187a4855f052c4fd89b51306259c10987a7020e1e52021c0f907c2053c0a58043125626d43dc8982808703e43b685130a1a1b1c20f82ef05ea088c1f082e704fa12b4157813b00861ce44994043829e052c02c819d130a26e4021891c895b053c0a5895d124625dc4b08059033a) (ReplayFast.packedGroup 6 0x3c06245e3817e1d4405145db82e205ac0b681c1045619ea2ecc2eb0165149629283228b9b18642f0449f893e1b8a2dec5ad0e1916ce1de87288b1b0a5c13e452b8c7215aa292c42505211396273865889b7138407c44d9842231c224dc26916e912162f18322850709ac14182151901113e273844e88ab1784206c5b30bd10f2e6fb879c8793152c2b8409d87820f2c04e439b8026016a03bc54b0122079403b856e820f0efc08343938a961b221adc3930fa50a9e74188c50ece11541a04077854e01da070c35b01c10d764d1809c850300b4248828106b90d6e2048331062d0386070875906b612141cc839a81c30c7c28d8e1908121034192832f01c203e2189c5ad077a28341f683130749011e0fc83c9008e020223fc47f19fa1734634447f893611fc1358d4a893731e41338c9e880f101c1f744878b5a19bc2e2447f84d2099468d431f88fe10ac212836f07220c7c3a7831688ff37d4215842506de1d3c24286b886b71d64242835a81af035c23cc01301410a061ce8280883b14242878419065e0c5c1de8df487b310bc272437384b218ea10bc31d042e382a1b7c37306dd02e642e847f01710f162a580b706ea1d6418d81e506b6000418f8792873710dc07c43578b5e012215dc5ad006d09ee4d685d9064908e620e83c5073616f41ec8239132a00b415d842104f60e6c2a8837506b508e611c82ba84f72de443a8bc8847309ec20e83d1078a136c24d85090a0e0e6c1918239078a10741e884db093612dc2a8839b09b20d5c243831c889f176c451427b805a09ea1ecc41d057610841ec839b0aa211841ad8365073620ca20ec39b083a0c8c2a8835b06520d941868478883b0f1413d802d08f2107415d84db09361424184839b0646113c11cc2390685121624287bc88f316f420e847906ea2f0223cc41d078a0e6c2a885bd06b60aec26d8773096e02dc5e0441d878a0e6c2a883230576113c216842b06f20d6c23c841d01f10de61bc837101f110761e5841c891f1494247826b04ce31da247cdfb18cd0f1611c839b06460aec2278551091e14ac1ad83c506ea0d0a295c39b06460aec22785510916185a243c00104f508e61cd8551039e14ac2d082390b1a121c247860f0ad60dc41bc83230bb30cdc07c458d873614ac18282bb0bb20c5211cc5510b1a0aea088c17502ee030a01dc02906ea08e40f2831d1156106201cc11104961be41924035806a1c9401c87b2806b00d401d873c86ef13c41bb8d8885a70b4c22a80f88fab1e2459f47cb84560f4a3a0c22b05ad1ab63a088a51c2d050e01680870509050601684950205038e0a0814301c50afe15f86ac8d630934338469b804a01c21e6c3cd0101106e17287ca8807151c3584377880630ba147c01f051d028618280a083b717ac2e341058c6e15b206bc003000e0ddc6e7869b020a035c48f832f073a0e6420d80f8820b04141ac81da8fa70e7c07c47cf8b76000c00383230a22064407c88ab06b90b5619882d48f9707e42ae45bb866216ea3d7c7af026e13a470b47c984a622123e0c7c11aae11cc6a647c188de11c46a947bf82de145427b82e5046913be07684ee81ab072406140cf8e7e0352052c019014a033c10d845d1c151ef623c80f887a717ac1e988148cc3197c2d58660893b0b1c09c4411893a10445988269166d1eb658d81a117210a06043828088a3116c2284719848a1c62021c50100851e763d688b68433005410c472f849a1e72207c083081d1c56041871480470c1401143f5801e0fd205bc54b016d1c3e2a688b88df70efc397469b80261a6a339c5ad0e1d179625c86fa8bc71154339421983fa0862271c5e509c6178a3ddc6f3070a06f403984bd0d5637dc3d645d5879a17523dcc8d502d51eb61f28019063a3a0c46e85730ae2151c35547ab8602372a3d3c00306711d0e001800700e201ac3a187a71cf11d0e00387431cf51bb600382e686a312e426e8351092e021c37647a989c2138c2ca458d89c2138c2c644e5885203e2097c4e5086a04bc2f1468f8ed210042018d3681df1a3c6a380ef19991e9e1e483188d1f1a3c3d2c20f042230d2347c68f18011e8624680f88587138c161479d83e638223cac5070a1e0e220fbc1f70b511e4626382c088ff137423f839101f11e363a9848901f1103e23e840f07dd1cfe1198231018508e61ba879308aa0c7204fc3750e7e08e404f43a580060e94192466f885a0e6428983248b7b00a413d42ad8b7a0ab4710409f9152027c1df825081d7174c017854b0eb2079411c873f016e19bc25b82fe8047008c00880eb001909d613a80c28f0b0c0c02e800c87eb04547014281892200b4140835d0a360e641c883f307ea0b0422684c301f11e061e2833f88b60cfa3bfc19106390ce6199833889df01ac277806c8eeb0c1c3c8404d860e00ac026800c85970b2c40c477386b60d7c016849a8c4309cc31046a380160024351477195b6025457c476d82c6058400a82f28ed3307c61083fd18311d9e00c82ee86430e5c197832086df0dbc07c44df8002137426f80708ebb0d6c18d8e168eb30e446fa474b852e10e43a4874a8e2b045438a475780520a123a9c3f507e61d3e215840d01f116f620082150b791d361b9836f073206442dd80f88e9724f40614743877e0f340354339864a0c8c19c83a48e730c943ac8322827b))) (q (ReplayFast.packedGroup 6 0x266735817902d60b1404c8235048a092c0b080a3035a075a09bc79b026d106e11c8486828b19a40a244098612110203bc37500ed07b60f6841a87cf094c1f34407810613aa1f4c4090e9d0d76432835c879313fc22843c186ea0f221dfc30707d10a3e041828e874707b43584053877e014a097c81d025d0956043847c833f13fc45f413789b20d141d9819f0d1a09546f683330d8e37cc71d839507461d3c21b8137080e0c5c03f8227170e131c2f2822505fa03720cfc345078201fc52a8407033e16b4534847314ae09a453187c514cd101e37681cd0f6216f43568a108783295401580870b7a0ecc25d8335060e021c00683c10856122470b84e907de101c05380fa87830f0407c84a30035142e239876289fb1aac3dc447d8f1a11f43a944d994ae1de453443c1860e187404380f908fa136400083c0897717ec71e8e80807b036418383d105b2084410784bb1afe00f430e8b5c8977083c25d443788fa021c19c843700021e4226cc087022e1b621e0c00d1bb20b0212acded1be610ac1d683c104a9128e00f808709fa046c23e82c08917153c19385950f52193421a4397872e37d2026c087009911d64be807e88cb30bc02e8c2a88831da434783ff1aa91016012848d026603ea161c61f0586189a1edc00f0ce9043e17b8e4f116900f60d0836b1c52055c01e8311061a128c108820d021e11043368404825304a40814215842a14da13cc3ff07fa30f20d1c00706ea068a085c495051209e41ed810b0ad2145c166804082ab0a24060839903220ef41d240b982aa02e221ecb8d04722e5205cc36f01710cae2aa89f706f6207c0d986150ae1027e1948e60807700a404f803a84db10046b141db964a3a5460841558732122c441407f84da01fc0c18a5080ff0cac21e807f04da076c09f8b7b137a05c40aa8c54827f37b436383391be61074000801307b20b9c09f8910887b0cac03f81db04da1a3415d8c5516f626f440d81710456149c46f8bfa865701fc1b48a8d065631e46f9838b190a20c463e432b80fe076c3468c7883b711940ed8c5509b23272123c9bd1036009c123847483b70cac232836904da076c285843d1525142e6fe8a9283b7318c6308c5b18be08b41e981db02e2181c37444d99bfa326a23ac19b04691196195826d16ee060e4de81cb004e060a195c07f04da0cac5bd824104d904fe4de881b072e1cac09f815e8657090412a8ded067237cc1e0800109c20b9c1d6426d84da0da45438779152d09b6546807f04da2a0c1b48c6918ea3194195846d03be2fcc00b8dba865731ac19585bc86d309b4024807e84db0da4136443d84220b64630436995062a4c6fe8a86847b1004516407f80fe2a22074c01d01d101fe03f8a83047a0da417d8a9286d31e246404367838a38020aac1550422326a189c7c504b21dba141c54d0c4501fe03f828318b10b5e1ec85c280ff01fc16b85ad033d0b5e16b831315062a1c1958085152e1e1c535432b83be1a42189c07f0b7a2a2a16bc72500ff01fc5474283994e0bec63e407f80fe09b66308c8305b2084465a407f8f360a0c03f8c771bfa323a03fc79b050601fc16b854d099e09b463c42d798f2079e23f8e3480ff1e6c03f828303ce0904136cdfd1701079e1208b76833f0c1c41c407f951a01fc3cd8283152e067c28584d90d422dda0cfc26d033e31fc11683ce833f079c749819e84db09b4637428398c60a0c627824116e50ac60b887ca850731443918e34847b326c17d8c788307106c27b407f80fe325c03f867b150632740c18c79193608440aa856516f5060e5468c9f060e31a40c1823d04560a0c1b4831485073a4c63f423d98d205bc0e0847f0315060e291863d050607040b7816b045605c44fe85c702aa054c21e81830f8a182c232823c850703dc63c407f951e01fc54a41ff84ce0ac416b407f8cf601fc0ff824116f107fe63b848f1c6901fe54183030cf601fc120883903fe0c4c5bf41ff8a9a09045bb828303fe185c4fe81710842054c192819d065214e4415856e850709041168b7680ff2a0c181867b0a462a341138283150a0d9c1958099079e0c5471d870900fe2a5c13383690b42148c477886b0e66068432543cf9d2632ca195c30318fe0c5419588ef06d3178c0b4866e865706740d0832a86cf08ac0b788ef038206740d0832b0316099c0ff432b98fe2ca43658518850709b4276836903ce067c0ff863d04ce27f42e382010c1610f411e41ff9bfa32da0cfc26d09da0da46428c81033e18f430b84210b8e05c470b832b02a60e2c30581830dc5079e1368e9f060608ac0b6816f02e207040aa818b082207fc6428b77050600740f3426d98ea31c4632861704220f3a0cfc9fd0b9232dc4cb899b18ea17b42e584ed0c8a190c1b386d70d7a1ad43678475069e15ec0c58187033e09b226cc4d9045a319233dca830f36329c6548dfd18f90c4e33d87b082970e144544107885a16b416a8325135a385c22a814b062610dc08340498b560122392c5ab0f2d0a4e1498db910fd1c361808314839f073c4528a108d730dac18844d998ca1364101463386d618cc1a645258a4a0c922f7c1e9000217bc0b3467b839a19be508844f039d196611f87f1116d18ee3dd8547100107d60fa8e828c330e0c18b44b18e7e030c258816e8c2f05ac0b681c104561b8c46189fc8bd3) (q (ReplayFast.packedGroup 6 0xb54069857501c22a1a028c24d007a01d41cb82d50aea0144070c08704aa234c712851b00321efc25281c511aa06fc0f587d10ad90146126803d01c2034c03f861b02e2014454a8779195a110465b405198e631b42208c70807b093403a8303083600940438295007a01440a281470a8a05e47358e530e32070470f8160828f00f4568841b00a200f403a824d052a021c0a28ad30c2e05c40a38a9b03c73a7c52041478606187454d8a710d5e2b3a0a2cd0719f6341467f8d030c2e05c40bc8cbb0d5e302c2f486791661014601e841b00a2114414a80ed958e2b0c33c8a4080a300f4568803d049a106c14a8281158601d42ba87bf094a07040e281d10cb6030c11b87c915a618f4371838b1c2e0c8c46b857d0842109419480ed076201444fe830f061a08bc22184ab158e19ac1c6818703160a1c0f181450d7e051c38f4281955e00f6126841b00ea00941818281076600f42a281791cd61c640b0819d06e623947294373957e185c560403d852a0dcc01e8aab161a07fc1088b0a86e7103c55f4281849a106c03a802506060a04228854506e6122411686a107e20c7e1168295063e19e45264373957e01d47128451081a0a541b9848515710a06126841b0502121c12684898ef22c32243c29500790fc67498ae085032afc03a824d08360a540438575081e0a04283850f084a17a429283f10f7e0e2427e851b03d500f61168e93007a33cc17d8da0807b00f4556440f80ea08b4140848713fa108470b840f0521121e69988df19910a5604380750572146c14a4485876a2af220dc0d3150e034c03a86a9049a121403f8a8d045a2a2471a8203041212f420d448598e61de465c441b8cf210421f9c259087d0e4625d85af00ea01fc01280871cca124c73e8e2502021094053848881a70e4406943ef8c7a18321c8c6a900e90a0611682030ab62ff44f08cc481a70e4406983911c620a0412683911c622b4a1c8cabf049a2abc26c8ac086e7349433c8b368503142c56340df86d61a62069c44515a10266116847b0405023e1168e3506e6172a03ac08f047212ec14080e1072201d45bb8b83170a2dfc1168e9306a62dd203aca57011e12ec070839101a602641f78269011e12ec06980751c6a037a1f7c08f097629a21dfc2e30cbd0e4633985ad085a023c11c80d305de267c19285c3135a0f241a14281811e08e4043802d05010c7e1038203063e099c60782131a41091625e824500e50c7e6d089e11881034e06980e1011f023c52e40e1863e03840c8c3251c2e0e640c842ff8ab60b620a9c3911c71034e04780d30472054c5d942858e2e04da0a9c08f01a608e43ba8bdf045a08e40478b8f11be2f72069ca5701a619cc0a98b9517d608b446f8be88503124414082950a360a344d2839905fd054e06981530ce62e6411680030002023c5c78285173638d4749825904d22e1c5b9814f02e6124409e810282a7054c06983bf0ce61bda1dfc22d077e27f4101820708420844134800300020c9470b83f1135a0e6428d82d30e5a2e021dfc00300020a1446f8bee82a7034c047867317be0efc0c084b302a62f821dfc4a303be2c640078b6886a7053c393817285ff0b0426382ff01f210941f74295850212441f882dd07e610ac1a9848482a708b400180011c6a185c17d89fd04b205c4210815307e2067428d81991a410376107829481a7121c12680d3171203745db43598df214fa06ec0dd000e02145de854b051a0b741c585ad17760bf424f40dd84c602845898e9f1739036e74f8b2081a7121c12680d317362e2c06d808516c2152c1df83250652203c5cb40db8b7a098c049849b1731034e243824d09ce021404387af0a32148c21685ad0b86267c20d80db05ba034c1ac822707da130c26882fd077203741338b748a47093424384e7010a1464043852303be2dba291c22d03be081c1348b5e8a3302140ef8b7089cf16f413180930142139c24d8b1f175a145e0d089f889d708ac749449b845a1de424d820689cf2fc45d78e311709121e243808f171d121e04784871766021404781df16d1121e243808f049a0c0c0068bb3005601fc2de808f17c22f7c26cc2691c69121e243808f171e023c2518b18899b2cec74f8cfe890f121c266824d011e2e3c042808f0606136470b838b17662f845ed8b691072083c2d6849f17bd13662a683be899b0934181800d0042023c5d98be1098b1de45d144bb8aaa16bc16e44a39d3e2e8a244c549083e130416144878cea01fc04784cd176511f60fc84a0888308b41e9440d80322ac2158c1d3022104de0b782b102d5023e1268137011e10b419285ad068a267c4d683030a420f8c2f0845b08190f8e27385890759023e09b8441011e295a1dac5eb0c7a01442ed84211ce63982047c08f076a2fc45f7822d07a62784101817116e208241f143b580ea1de452a40df8ef22eb2047c08f17360bec5f7408f8dfe0d143bc822d011e080c1da8baa811f023c71a816f0a2a09a411a807f0056066a047c22d01be080c2ba81cd011e0ed61088b8681bf07041da838b1c2e108406f85c1011d0ed611686e304060ed45ca4441826e298203ac1fd0606153422081ad1072236c2b6856f098a01d43e3863888a3004433a4441835a0b9c0e687b10a7a17ba21bcda31bfa33e2126c5af0dbd09161268937044504de09b82ef0ce6) (ReplayFast.packedGroup 6 0x33ac65e822f199a13ac431435b99c636346888c2f0f0e350a1accd9b18761e1c6a6433b83aa1efa18bc2fb1b1101de03b847f0c56011c1178317181a250467e4317958a01dc23f843e84c30ffc130429b9d3e2caa0edc3590a8101de315804700ee076a0f2c02905360ec41b1404780520e840ea80470959076e6728d451b2234543c38c3280ef0e4403b868913ee118407781db05b2350a0edc3d705b213c469a40778a960e442ba862b00360d6c03b802906760dd418b83f708ae1c0c0b881e515f61abc0ed41e59c9a07921adc02906be0e7c1ad836f06c10d7e014804306de0d7a1d9c5090a1e10621d8c13100ce129a1d4c50907520204036404780da011c0b543a7847e15ba14dc10301f60a6c21c827c872315d411743218a02143c2198320871f385c0218434867b0e7406b8742867301fc3828762859702d4674423d8a0204e2117c36d06e62e241b98a9f047a08bc09984a9056a2e2a117ca9f047a04cc19c8373045e0124165423d847a0dcc54f8339071e2e3c017832b06790e3e11e8a9f01d62a8211ec23d153e06441b98133071b2e2c3c48b96847b0ce454f8373032208bc099823d14d907ee3dc81fb11b50b2e5b08b971726041c5cc422f868a37b46f984e1045d06461658373153e0ce45c78191005a191c19e42cb86e62a7c19c838d171e05540c8ca83088a2a620aac02d0182055424a828901ae06443a6862f05961efa1c6c373153e08dc1998b8e86e72a6c54f833907c20d5c1b98a9d0f122aa21b9ca9f06720f841ab8373067108f65528049155611ec11e8aa886e729b40248aab1c922aa21b6c03d153d0d7648f85b281eb09a407a4357826633b209fc5d3030604fc123434f8646190446b43398672090452943498e7e10a42f3433d80361e145c5433995362a643bc8aac86670f140f286fd016d0cb63bc8cbc8347068c35d42a58ab2133a137c0031b7907be01381cb02f609bc15281008367004c1c286f3036620dc0f7834880ef00b40f28077090202741ae81f705da18e41e04327860a187209dc003000e00ec09d42958bfe216427f838e850f0a1c04c824d0266012414a428781160934099834512fa01fc100809900920a1a18fc1f3065a081a14ac1df0529026604c8345049a04cc181897d03be01fc53f861d0402292c74f8abe85b7005c4758474852b1e0c540428782660a5409983451d3e25f4143807e852b1e0c560428786060a1c3bc82948133077c1268133013209541a282d5840211d204cc0991d3e0bec55e409981320bec524409982660d14181897d00fe187404c42c3952e0a56526861d15010a1e51f8a6f0c3a2a12140cb650c3a2c5213dc3fd0d710936099828105f600f402e827b0606093439a828685030bec56e427b84f60a0417d828789da0dac524428195623a7c521427b82660d14181897d00fe1874126c24d0b16095617d8a7c849b077c539423780020ce2117c41d075908962d085f70805062e17d8be4826700f40c58132840300ac0ffc0830f5506fe361816a826700f455181bf026607fc01e82fb1d3e2d620ffc3030c3a00f417d81df188504ce099834503db111403f41eb807a2bea0dfc133007a062e1208a5e826700f455b4107880228aa068c8f511bd01d62368e2880d70bec5e24063804a00f470b806b026610d202bc3a7091500c625e8167035a00c201ec075007a10b42d68649133e19cc2de8327064a021412685c500ae116c0684057807a16b41818839007a01d44cf842d0b5a0c9c12685c50c920c9422d86731c4a16f42898745031617e40968063151a001c02b8ac7020e09a4733410799e634940c48b5681a3062c09685f90d81018e01e85ad06da01d401e85bd010a10b419283270ce6267c2d68107049a17142fc853b0d82018c03a803d085a19cc71281070b7a0214346899f049a0ecc068838b0c921b3409c8225044e11ec1dc848f0ec21042031c075007a10b43398e25020e16f4192899f0b5a0c9c12685c50a7617e4324827b000e015e1c386cd028a05ac061806300ad041e03a803d085a0c94193899f0c9216b408385c508b6062a083c5ad060614842168325020e22fc48f845b0b9a0fb20c5c455077e17fa0a3c18b069e07042ce411d823a04020a2c1c503da05aa01ec075048e00f2070c557099d034e2e385b50401029e2cf84e51c2d023e2d78e65092639f42a484d70c6a0b0a028c0871cca124c73e8101014e130c26b403d80ea01441cb808f01a600f2047c075074e218c38d81d50d5a10c201ec03d159a00f4028808f06ae1de4584408f9a5e34ac696822d0882080c0b882110c36330a028c07500a20b6c01e8acd00a200f43cd8abb1612099c734850d03fe2a9a028c0750d5201d412e8051007a2b32028c07504ba00f4583803d00a201d412e80e1011e08b40128303028a051c2288545045a3a4c18f4147845a3a4c21b41459d2635f2047ce650856108473e849300ea009418181450a8a0f7c19e808e828b01d412e80d9045a081c12c839081c301d4012825d060634bc1168d2d13c20bec60a85451985014603a825d007a09340288d9f196235ec6d287c308e60e2c7148e1706462d6c212842b003a13ba028c07504ba00f41268051045a38c41e7405198de34c426c8d2e807b01d401e839700a2034e1998ded0a4a0fa430c405180a2093401e8075072e)))) (q (q (ReplayFast.packedGroup 6 0x20c03b8ac700ee03640ef8c0e81b301dc05dc78714ed029e5638ab504ce081c1168af480f30dcc0138003009e01e42dd83970c9203e44558077012a020c38280ba80f3031c013804f00ee1c2406c846d01ea01e403f8227014e32ec6638697198503d6041837281b3333c6788cef197e06440418338818f009c02780770e120364063828715a5031e69280c71aa5036613e86f1072233e2063c44503be1b9a03bc397073a1d1419e83230f9e3942027c241009e009c04a807701b2359c6848d3508be356c23680f500fe36fc07380c7115903d604a845f0106250461340d980ee009c04a8cd480ef01dc0138aed01b233f407a8269040a084468b40f599fa077c2fe40d995da013c01380d9000624d41fb831d06ca1a6457140d995da013c03b80270006036407a82931a8103d613387a5040903ce4a08c2c81cb000c14940d9810601fa03bc07710c608ac06c4077809e009c001822f010633ac08b807e809f0a940138095009e01dc684404f804e025402780770ef234d206fce311b2d01de013805f800600ea027c027012a000c01d8d6680870754431804f0742154417880f3102e1272013c0270086017c036c36115dd017e3548043804e010c02f807f00da206c1158d8d111e350a036c02700be010c03f806d00ee089c03c80df01d2039407a8d011a3a09a4239871081eb01e413587110ef21f02072cd29088a355a06fcd111a8606245a4406d804e338a02fc027008601dc67182a5060a03a46c6805f1a2209ac3a38b4880bf0a6c635402780be03d402180df00da01dc2f4813f004e039209fc07f12fa02f426640e5903603944de40f58086017c06f80770bd201b403f81ef04f9029e03f8723014d01b606f80770bd2017c184804300520e743a28323069e19041b3808103c201b40e889b681b333ac06c8cbc81bf010c03b80df0396009c030873502de05ac072c19b01c7009c0e5855d07861cac11e862481bf010c072807900be01dc11380e3068e01fc23f871101ea03a409f8d0f01be2cca09fc13f088a2ce209fc5171c52350207ac0bd1a95038e02180e281cb18ac03b800f00be010c15280e301ca18ac00782a501ea04fc05e8cfc827f03d4135813f167236dc5a6413f8a2e2b1207ac0f518ca0bec63840f59d3e2ca42088db71659039668d847f0e8e2d42071cccd18aa111465e405f808601dc0bd80f50d5201e409f824100fe17a4113805f06b609ac4be87471675017e03f805f050e2ad202fc97d15ae21d449a843b04d211c407284af01ce135407184211c2e1c243d586c700ca017c0fd84f70e7622540ec87470cca0eec343413f808603d40bd86a904ae04fc14ccd71050e34fa12bc07f04ae25f46a94257888a0a1c69240f5808601dc12b82990586009c3d5807f01ea34d2161c077008605ec12b82c305320c7c03f878b19f90c7e03f826b063e1d1c59c431f90ea11c4135835f01cd0a6603b8299004e1eac6b342999a3601dc021817b04ae0a64161c22700f20074344800f001a123c3838710853301fc6a58265096a2d4212bc62b054a005c6b3848f190e11c43aa417b808601dc0bd825700f21c1405d813f153902ee1138a990e1201fc13e8723014e192436681390fd225f466b88750b7602ec124875e814f09f4053889b12fa33c431e8cee84fb25f467942578c561d1400b842118a621d466f417b80ee010c6758c5519aa005c315811799c221fc1fb831d06ca1a6206cce9319990156023862a8087090402a8077004a07fc02185e901b203b408b8d4d0cfe34da08bc1331a3a366c28b8b5281db0d5c66840d98d52010e02a80431a850156120805480eb377c12b84530b85015603b802503fe01542f4811701da015408b80770bd20364045817b04fa0bec14c8779166a01d4690429986060b0c33c8af684fb17a40bd8aad03df2a8403a8a3c82f700940ff8a9d15c22ac401281ff04ce1d1c52141178d52015656280250086072c030821f00aa188c27d8559103626f40bd822b063e05fa030c51d099d015603b8043031e003c0e5825480870154366832d03de01dc03080430c3a003c08a825f0d46125c28384b70492101a030c0550d9a01dc03088b5001e045412f4061850607ba02ac299065a07bc0128077008618740078115022e074412f828f0d46018424b84b900a9097e13e82970bb1045e0b78515094e097c163828e8087010c24b8507022e12dc12480af04120b62021c4dd008509560b784a7058e095214cc07703de009414188b5022a10e407d84a704fa018414c83f486b3342c2368d0c865b07bc03b83050c3a0a0e17d8d171d3e2d3212ac0250d3601a41e1816a83df0cb4675407780ee0a0c12a417b804e072c0d2817b06ce07bc30184df0752125a12ac24700ef01dc12a83591a0204cc3548d1c86b30d6403b825506c304cc564435984aa01dc38483590d5236621acc25507220d841ac435b92fa33fa12ac36314e20d8c12a835a86c70dbc1b18aae86df0d841ad836f03c62b1c56987991585078e34481e286df01dc1b0835b0f0e0a1c57b436383be0d6a1b0c6a900ed0d6e03b8709072233e4661877919a501de1ad807715650d7e0638e9280ef01dc1af836118721de460d436186c205bc0b681c102e20d8c57687a3148a1a2407b87991a690d8e2938d4086c308ac1b08e9315890d864828d4a86bf) (q (ReplayFast.packedGroup 6 0x126010804d00922972026c033004211dc30281330b162962010c033004201345b3805508f22c5a02ac10b16f61aec5e6820f012e10045e8404d804201340d98b16809b00cc0268557179a2d9c5e8821500fe00ac423404d8042155c2d78ddc804300cc010855700aa2d9a010cbbf00662d9c0268b170042155c423404d96ce01345e5836b09ea2b92026c04d0cfa2ba202ac02f108d00ce02a803300b601d403680d7147d01b60248ab480670154019805b00ea2eac363801700922ad4049806d0456237a03acba100b7015400b805b04c6012403c406d82da1d241f3817e8093012404c405b85f62f4202aca5500aa016c52c860502161c8202dca5b0aae15dc04c404d809a1aec03f4055807a12cc5d0403b804e1e6c013803b008700f4562403b848e010c013803d00aa021401d8d191c7e303201dc05500760d14013808700fe001c01e826501be11cc073812b028d01560218027007a029c01380430ef200f41838e9f03be2d440748c38808700ec1a28027007a010c0428087072201fc67281a510c61a7c38940438482010c0ea8863039e0cea021c03b068a009c01e8ce519d233ac65e8055008601fa02ac26707dd010e0138307072203a401e8ceb140e095201dc0270f3600ec013803d1a8200ec0138043010e01fc02a8241010a00f402d805f84ca03ca02dcd2509b2348a02ac02700760152021c0270076010c01e8d4080ab00f46704043848200ec013803d1a1e00ec013803d19c20c1c02180e9017600f46c340438076009c01e8ce11b0e145c5a3403b804e18b4021854b0052009c01d808700b601d201dc043004e00f4152805500b6352401e8cfd007a00ec036405b80b60bec021405b8086152c014802700b6021c02f807580ea072c08486eb1092067413f8981044101d601e803b1a9200f467e803d010e01b66a58d4508fe1f143a3846113ee2ce202fc02700b6010c1208087010a00f402f8d190a0a08141078c3680bf021c01e81e680b7009c01e8d47054a010c0138055007a345c183844503be2fec74f80e9165901562a5849103c9010e01d8027007a33346728ce9072202143ab8ceb19ce010c1528cbc808718f413380f70c1607044c380d28077010c02a4027804e00ec1f0806d004e00ec18180b500ea016c013803b01c2017c04c80c71a0a1b4468140c7804e00ec03a805b00be026404a8679018e17a406486d11681031e01d802700ea016c02f809908120ad202fc0e107c2031c1f0805f015f1e246a7405f812a0bec2c58c3d0bd23a7c5aa405b804e00ec18180b5015e01d4013803b07c2038404c805b1a0a33ec681897d06d200940ff8e491815016e057803b00ea026456180af004e00ec1f0830305b602bc013803b0e1201d41f080d90f4e07ec4be836900b606746fb8365070a017c1a540d9807601d4057809903c5032674f8b3e818f13e467f40af8076009c1f08ac7004e00ec1f0807500f30bec5794075804e00ec18180b500ea2aa43688aaa80eb00ec013807507c225f41b4802501ea38141b98017153901d6013803b01c21c241f08303197e335c6778ccf0722005c47581ec80bf0e2c1c740478906052408e403b804e038401d8d43008e002c01380b50076362c09184488077011c013803b001608a40ea84a71bca168419d403b80be011c04a800b0006009c69a80b5007635246a08dbb08de180473784011a8d017e02380950016009c02f8cbd00ea342468780b51a3209bc71f85fc80eb017c0238095000600ec684405f808e0254013805f00ea01e46ad80af018e01fa057c0950016020c61380b51aca09b47374079801601e405a826f1c62361203cc00b00fe020c05a8079186e08b4077820280f3083c101822d019223e46c94075808e017c04a80270276358c1088db7143609945a28647190d017e04a800b004e339466a8391011617d402f8ce108de0ba41654047808e350c03a8047958a011c03c807f0c7e02ba063c46f04ca1b82057c04700f201fc6708d0f04ca36dc6c14079953e01e417d8d16814f34646fe8d1680f32a7c21f82d905060964104810f01dd01de31b8620808f011c6a1804700eb0c5c671405b87d6055a027c3c103ee0242023c0470c56009c2aa804f19fa3a7c59c800f18360dec1568d46809f18ac141800f01de0b62023c027197a33343428305197a15546f88029092a0304182862b008e33941c880e9199a095403383f30205009e1208027009e016c03a86a9159204cc02e8d6880eb013c688804f1b1a1de46a1405b809e009c02d807700d9016e572804f809e029c40d822b099e146c0e58515137a174c03c8709004e02540018007018e01fc38380d901e2045c32486cd011201d40a2813901c6030c31281af023e064c02d829706ba02ba08bc9bd02e2072c3848095000e045c69c83131a79045e2e98709012a09341348d6b0f8a35ba078c5d305310366665888f19bd031e02780a700f2009c04a8ac30106025438480f10ed629ca053c079009e009c06380a701b103c61c88cda81b3025403f897d15ad031e03c804f004e025404180a706e62b0c04a808315c22ac404a82670f06250461440a78d52013a03cc04f004e001c3d38079039626f40c184f703f207cc0af80f1032501e6063804f0f0601e40638027009e01dc1cb8003014e19242dd80f901b2022412886a681b3) (ReplayFast.packedGroup 6 0x84297806d0a6214cc5f5895517ce2eec5d68bdf0b32166c2f885f3087e096c6dd82df08c6119c36b410582ee1524088823f020904de00d816b058a075c0db876c821f006c0bc80cd1cd6394c01c82c50299042600a88a1047e043c0b140a38146296a05ec015114208fc08783e48147006c084861b02e207d419480a30a8e0b7401e81370b6202f41c18a61118a396436441098036028c2a382dd007a04dc0848073028e05c40b783b711ae113c2c785970b621774192832902a505561a180a6821308e408483250842299452c88c901ed042609b801b014604240b783b711ae0ca42a382dd089e163c2cb816b02e2054e2988a608213006c05185470212054c048856e82a708e40a785870d25053e35b8322821307340e08239033a29640c38b110cf22e8a051c23902f21d9c71d8e53014601cc08481d3117608fa0a5c5b1017a0e0c3ce81bb047e1cfc17c84390caa074c168414780e606f425e854705ba074c08889370fe20e043e688d6826f296c0a38547003602fc0a58be3176a0c0c11c855f14ca2f9c09b81cd174a11145be806d1782017409f80f680db07d4036861a8297151c00d80bf14b6157c532814b03ea186c194817114ce3984530414b94b6299400d855f0a8e02fc52b806b80d62f1c2ef8bc280d70a2c15a405980d612f403986f3070a06f402c814a829b075c2d3853e819b05e40fe81ad0a9a0334735812702c1051e01e8a5a823f05dc08f411d83fa047406a4145824a0cc4197803d004e186c0bb8019012e043c07c865303a60e54218413f803e1d6a095c16502ce06ec08840d583fa04ac0f487c701a904e60cb819903920634091829d02220584093874a826707f410c811d039207a2095c1cd03d1049601e81f5004d035e127825302c900be0fe802f0f3e06b43758185031a048c15f817701ae0582091c1ad0f6e1bba090c1fd023a069a08fc93d02c104761388274822f006c311803a817f1bd42d580be821f044411f89ba80af075402b40bf82f2028c45d80be808b05e402280a311761be205cc46d0171042e0a8809e8213151c11240f7807a2c6c33c8bd681eb00f406280710262022203cc0791a8503ce43785d080d7004403981bd0c760e14379854900d503c613388cc81df030c2d283a681db193c42c4035934e043401a8730809f0dd4027831d0cc61e72075c31901fe0c72073c13100d1038e43888770639038611f879c81bf2d2c5168b4e81b7152c1ba814c81b3067410481608167099454b40ab816602aa06bc7f101a716a43da85090e161bba065c015043a06e40b340b38daa02ca064c0c30292031e098828e817f02fc37c80a2814b153c328860f047e15b204ec14b070a06f425e80a90735005e00b8083022a101403e8251013901f600e837f00f9016605485d500b1027604e80a505ed02f62dd86311c8603e205dc6490b760e5c07c40b9869a16dc43f40b785262eca023c2eb008d014600080508063000401840a7807a1ce2050c03d0641015e01e8056813f090400d409d801e101a01dc03b0035017601e805c8133054400d4027804e006a04bc383082a22a2048c5a30b0e235a027c091013a013a045c5a3068101d632680748037006c5294079812a34d200dc01b14b501ae2ea812480ab119404a8c26809301546c4401b94ae01243bc804900360c0c22281df170a2dc430e80da8093006c02482870c09012611c8a63009201ac03c803d14be162c17d808b06a6026404b8b6c8133026405e8b828117026405e8b8480d701ac03cc2fb175501ae01e818b02e60e2c0a781c114d223c40458a60809301ac02480788133053c0e181c902e608e415b81b1066e0f24061817d0a85025e0b98399029e070c0e4802f0ab2054c2df8683049203e409080c281170b6415a820b041a0fec1fc857f0b0219ac0654079847207ec1ba8393016d006e00d8a5680ef1e245d840218a921d64024833306ea02dc0008319123e008200dc01b14b5004e009850280eb152403b403385ee116438a401b803600cc5298075007a0174181804d17162f14222821103be2de450d8280806700cc5298075860601d43024033803600cc01e8b9117ca01e4050800f03be2daa03cc03d17221eb406840338036060403c838d0066111a03cc01b00f2028400782fd05b101e617d8e9f163901d605a809880db05c404f405b95920254561401b8036295a019c049005a07fc0aa401b803600cc5c68003000e00f43c28b8b170e00f402680ed0f4e002c2948b99172e177c5c94033803600cc5d08003000e00f43c28b9f00da013600180070aaa1d641468399074a0b4c3bf403380360134259803300a5015604a8d6280a72f3404a8bbe809b006c019800b0a52013439b8bd31c7e2d9a026c033009a155c0038bcd1796211c5b3826f040201fa026c1a3027500ce0198007007a000c3c28a588067002c294809900662f7c6fe8bdc80671d640b980b906620e9200dc01b170e2e341818033009a2d8439a8b0f00a62e3c5c5803d172209ec5cb4053807a2e445c5810b017a2dca026c033007a022c1c88b91171610f45c78b950a7a01fc2378dcd172d00ce01e8033009a03b45b082d5171d013601782390f560e44602403381160e445ca8b970d021ec200dc01b00660bfa024c23706650086029875c8037008402480eb009200cc131832b0035))) (q (ReplayFast.packedGroup 6 0x8c01a80a7019200b40608495051216ac05480df08d605e4735800302c21db409380a281530024073808b011e008c01a80c9014e0a2424a80c1005a02a4051809515c9028e2a4862f020213a44d3856d014601042c18660806b012c2a48365051215c46fb8d5b168e360415982790069032604585490dea039c025808f014e0c1405a80c901bd029e073804b0012032c6ad402381ce022c04780090096008c6ad80a71b01039e04581090106002402580e701ee124c07640f784ee152431482cf1c56006a076c461092a356c6c18dcd1b01039e00a851f11d6006a051c27700820b24166816e8013002404581b70376039c00780a3021209dc2a480ed0b5e39f42498e65081638bc31440ed81ce002404581b70376003c5728ae907aa2b9a073c08b0146005417740a38012022c025808f0146394c73582c5047e092c405832915aa2b94278830e81470024047808b037a012c0dd81b7001e028c06fcd631abe309c6ae81071ac9028e1bb831106d62d34591821301bd003e39f816d02ee035c08840098116003c051836b0196042400a80830012388c00d4009914209dc041836b001202dc34e810281af16ac11980ec819b01ec31340cb811e03261bb83108153096413982770222263c0b0408f80960c1c38d80b5011d028e0258ad4801f012c56a804b01460d945228017070e029c0078027007639f47328427083d003e00b800f185e13cc6c440a787a2009c0088073097a21bc0ba8149012a007c00b84f104460f5c08c84c881472914040c0170102022e3cd80268103152400884bd0ae221bc31b8222801f39f4732844d010e012c007801f002206f425e886f05e6107c023822280970c0402280b5007501163cd80128067090c031401380320c0405a804b0e1a004c0198125028a186c1988e43038e03fc0bb80a70292130404080408067004c0258301016a01140518109082600cc6f2808b1d05028e009804b060202d41d980a30162075415384a7070a222403e40a58ac60102009c04b0c36006418e837d00261cac18080b50146075403e84a6810302943288585094d00ce084827706fa094424681350ca602a40198040809700641778301016a020400c8301003623ac064804b15fa112c53c404b818e29fc200804a81932b245688e4914e1031e2ef842311f229ea040c7bb15d2049430d81fb065e05d4082808100fa299205bc2e1058e0be203ec02503a2039a03dc5710ada0f1c41a404b8c122782019c569116d005e1ed8027001f045400f800f010604b401980fb0262005c0da821b01ae1c5200bc033116a003c0418115025a007c07d8131019a097c139801707b6077438e80f70186086c05b403381060f6c08a801f001e00cc27f81bd03ba027409b40338106045400780330a0e12dc369403380960774096812f00f601f419383db092e03e4019821b0292031c0da404b825a04bc03d832707b6003c25c804b092e032c43780c8825f0454007813880fb020c09683db022a003c284850f00fa04ba09cc1bd1c0504de07b812f882e1b4a096c115003e003c0de807308fa0fd207bc507097e1b4a066c3db022a007c0078083004e063c0fe81ab094102de17b89b30e29029e45587a0804305e473580211ca501de45f8db1014d016623488d7075a13fc26d88be809f126418d82168037006c532402f8a9600ba010c1f103b5006e051801b14b600f4010804f00d607ec02c854b107600bc05b8001002a0a341cc80cd0ade15b41b283790fa219740b7822b0b6210a403b8325065227841868b64819b006c0db815b02d639040b640b794b60164027807714b200f402e80930e4101de01e80771769016602c8a5680d7006c0bc80cd01d50166051801b00b20004035806d83fa06b42a6813880d7006c02c8011009e296c0108a5900da03da02cc04f14b6008400d80a305de07ec04b806b016e11a407580f102ce04ac0ce805902de07040c38ba717522eb41da8bae80b3006c01080a305de07ec04b80eb02e20b1402c40f18e161cbc2b940eb826e05b205bc14f10b613840cf4097835a15343be406b80360bbc0fd806b046208cc09b8111047e04ac3f882a30a3615cc0a783bd10b60f8c27084ff08a901ae00d816d02ee1d240b781d7059a05b4489806b0b9e04b4192406b8e9205bc0eb82cd1226146c32e81fb00d6179c191842f1222216c295406b83f605bc32e81d7059a12c42f383490a361bec1a1814f0a1214aa027ca5b0042006c05181f50032186c3b3832906620cbc089817102ee03c405b810f08720354027809701f22984035823307b2195c2f3406b9cc201aa02cc021003605bc1158a6107a601aa027c01b00321d9c027861b03ea1aac087843905c205dc089832f0662016401e80e30446059c018814701d6231448888ab0d92385c07e851b025d051e01e83030ac20e0c29080f90b62144426e8135826a03f2087c01b0c3605d40bb81f50d56044c1978659047e146c2a683cb03ae0e0c16b84a6816f006c01080a300321d9c027803d016d03c600d8021014600643b3804f007a03c405bcbbd016e2ed2078c01b00321b6c01e8a5f00db29a43c184c480d72fc40788bac804300f452f8a57014615241818df1021e01ac0518549060637c40878a6100360c0c01e85491be2028c08781fb0c3604141558177023a05c40fa83290032) (q (ReplayFast.packedGroup 6 0x2c02011c0230092002c02b8035012a2b6c581804d15e10126005802300ae00d41a28b03001201ca011c03507a2009c02586a100ae0abc55c400b80ae2b9c01a83d1004e002c02580350092177c01183d1027600246c18dc31935002e0058aec8093002c57680230eee00d41e8813b001236141378c9c8017002c01a80950092358401a809507a2009c1578d090096000c26985b91aca082402986cd0255012601a83d102762b8c072803480171bb402380490456002a024c86314b5011e01a83d1004d008e01a809515a9002e005803507a20c54025809500aa16c401180490bbe3592011c03507a20024044813b008e008a02ac03507a2002c114805d00aa04ec57680b915c50156025803507a201544f0804880bb002c114804302ee020c08482270466074c32a80b705a1016e1ee803480af00d41e8800305de009a025c03507a2012c02d4045824a0cbc30d817502ee0112025c04b00ba001c1998ac6808b015c022405d806a0f44025813b1a81015e01a83d1001608a402b404b806a000c1498dbd15a6012c543403580ba017c01a40438006164201ac043010a00f401a8c0100f20abc6064079807a0214001808711a22fe201ac079006a021c01e8701151501e601e8003006a001c36d80870f3611fc6da8d1680cf32742258c9a806b021401a822e80bf017401e81510216017c033808b1a35019e0a8808b00ba021c0a880850076002c2d6852100ce017c2a5807f007a19dc61c405f82a20174043806700be0d1403f80dd007a021453a405f80ce002c02e8151007616b42908085010e00f42a586c500be01fa033c04300b900be00182ef0016001c17381fd0a5200bc0b1816710de019c1708297032606640b4851b10b20a5427182a880bb2b9402e80810eee01e2040c079004e186c0bb8175024a0cbc022805780ae009a03cc07900bb2b2402e8ad880fb1174229832480f3009c30d8171004e000c1778ac915f22bf42208afa807f05640b6803f02d501d657a897d152901ce548897d15e101ae468802680cf07f4067406393c208ac47c84210d15013e092832f0662000c455804e8067000c2c88177007a022401980030b2202340bb8175008b16ec00182ef03f6049400580b50226018c1c180bb01f2011432b810e80c70494089800b016a000c18e879d0d9206ec28d84b0808b02ec1ec810f0466179a019c045006601f41c180e080b31b3400d40238a8e02f40e986511bca37a4011816f07560a9c15e84dd0149015e001800b062a16440bb81c7007a052a023c00b0452012c003891903aa1c6c0bb84a7011202dc6f2809d021a01a201cc1d510c6015c31d8592806b00ec3ba8026805f06a4067402183a2006a00fc02f024206b408f400f835a153404b870f0ada000445387d08013002401a800f00961524045801f0d6605e417a80bf1be200e40608021073a03aa01ccac3008e00e40578d40808f1f5459c403986d605e436e8d471ab239ac0b580eb00720704031853f0716175a01ac00f0096152402c86b3001205e43cd80bf003e350c69b80eb167a0ae433c8d4c8043003c2a486f500ce007c0bc804b092a03041448355006a159c0b181610006005449e815d0ce2028a007c00f0042021c025800900f1008600780870096011c02d400f801e050c24a80c105120dc4013802100ce01ac00a88a1021218ac0a4814109d20b3c1d780410ac63792035c00f060a02d414480210286012c0048d43183635244708d3480b3009c01e8074801f01d401e800e8047168c6f2400f8116020403581bb001e019c00f804b0606011c04780c3004605ac0ad80771c46143c0398058804706ec02582c50046143c03b408f837622840bb85150b2201dc000850f025204f446b40818116019c0258549029205dc03a82dd004205ac309856b0122236a03ac009158901ae0258549001201ac2b78ac503f601ce12e8a5680d700240108ac4801f022c033801f0096152405a85ab001e0c140dd863704e60332033c1b702ea1db200fc017003e06f40088073097a0204235886f02ea088c170829f020a1ed443182350b5601d2004c0470011018e01e838e808f00f402580270abe018c010800305de017401e80a70ee1008601e80270abe0c0c0258549027e019c0bc80bf1cd601ac01c80250d2a02c429f83350712159c023811f0041019e181803d004e04fc0258549029e0ef403382ed037618dc139856d0f6a160c11c88350081019e025803d004e157c181813f011e053c43b8067005a125435483990581019e0a783bd00cd023e0a783bd007a009c1818545005a019e3ca815480c70c0c01e802700c61514012801a80c700f4013855f060637ac2a4824500c6047c2b88df70c6e269c3098611004203f40fd80b701dd018e01e8027060637ac122855f0a9206dc0dd808f0dca02fc735806b1ca608ac01c802510160f3403180670eca04a2047c03d0512157c025808f15b6029e56c8adf0bbe2b72047c03d004e06ec2af804b00ba01dc28780230456029c0478202814f00f453e8a7f018e29e2047c2130b1607aa011c8d7007a009c181816d02de056c08887cd1c46379402c40098012008c1448ae28047008c0738365019500d60bc89790f0214fa011c0230ace039c045808f0012012c6ad830506e202d406f817912f20cfc29f402381ce022c04780090096) (ReplayFast.packedGroup 6 0x2001c005802700062284002816f0382061c0ce88b7043a007c00d40038016001400d802700320c040018033001a004c0b780651c2e1084004800f15262a3c47c8a6a801f002c03580068013002c5638ac91b862a1a002c00b0012009c00c80050456397402240098016009c00c830100360014366823b047e02d43ce838301762b12002c0130016001c01380190602006c11d823505920af41638e7500061d9c11581250c360284194833102e2003c1488383115623142608041000a081c13380b2800b2b2c5678e6115a1000600d8037000a004c00580090002291c33c86a915dd00060048001056a00a41ff8a770cf228ea004c0110092004a000c009002e0054026800100350026004801300aa006a004c01505de002c450810905c200241728015002600bc01f802100ee17fc00e80230962236c28d87f08043141c48f804e801300540104005800a004c56b86a914b1001601b8025000e002c0048c8b1a6e00144684025802600244be8a88804312f402d40058012001400a8021016a0094015802d1a7631dc237852d183100b60168bf7191a32440838c8e8057001c0bc8e531cd60704115802b1585009600580070012322c69b82651cd2002c0038009191600140108d3704ca02d46bb8d731aea0a140094009801200860098ae10f06002c56c40018002002401280030a3a0084084812b0b1a24f401f822305420a8c03d80348043009417081310872008402c40078002004c52a803d007200ec0248007006225f459340318cf200c201ec6a9156900ee018803d007214d401d403d80160054013403b856a004a01cc00b156d00c60058ab71562004c0058027003200c44be8a55008e2ad2018c019060229540018a84805300a41ce866706520c341b285790e8900b64be80138016009c0188a45001600b45718ae500722b546e180b9002500e60168ae300160dac57286dd15d100c65628011007212f410488d10b7200c45454039801600040168d0f1a2200e46848019052636f468d800918d100e60058001005a343c6888d1707fa0c2c634800910fe346a016c00b15ca152c01c8001005a036c01d803d0012098469a8d631ace084c2dc8d08807b326c2658c86805b00a40168b7a8077152c06d8305008630d42658c26807300045598445158900de00580268067002c0138019008d00c60048aec8057061c06c82028043002c01380b1004a2284061801f004206fa00ec02b05c20072015c00b004e071c39f816f056205b200ec00b0212009a009c00b004e2bb40098a8a801f01bc038801d0e55002e01e8ac50016003c01e8307148a012c52d400b80160db2007c00f0c5a00aa007c00f005616bc01e805315c5007e0e281d10185003e005802b0e3600c4007803d15a9003e015800f0b5e00f41838019006e00cc468801f00ce2fe2019c725005500c601e803b19aa0aec117402b807a00045598779007a2bb200fc00314b5002e0078e9f001e00ac133826504b2007c107809902a2002c18380310c5a01fc0288002806300f41838b5100ae30e2015c43f001d007e01e8ae90e82237a005c099001e002c01e8a4503420344574400f807a2acc000c01f0002027c1778241001e1b6a00fc001013e07f42a981cd0f62007c0b381270329007e0d6809e801f00ac000800f013e07f400f81ad006603cc018400180020b9c036809e801f027c00a8039013e005400786da8073018401c400f8056027c00a82ef03fa007c0d681090062003c437811d01aa034c15e87b0801f027c00a81ad001e21bc099400d8602006400640038006388a02dc00301550166001812880af000c0744055800617a2029c0030c65013e00180ac809b000c049404b8006392a024c0030189011e001862a8087000c6eb40398006087a006c003001900d60018100803f156400f811680671534091402f80fa377a011c2e301ad008617180b68017000c34440078006009470240038016000c01c80070665000e0118043005e299c01c803507a2009c005802f0042129c170800302de0af4163804f011203f40718033041212f2021c039001600bc01084a705c2000c0b782bd058e013c01a83d1011203f4071811b004e001c12180f48073012c02b8035005e002c00d802102de08ac1e880270086129c03b850f058e001c034872b1cba12f2019c4490095008601a83d1004e00cc01081088067002c02b803507a2009c019802f00ee143c46b813d0f9a141c0218049074605dc0448009013603c41a880fc8067006c0058125065e00d41e88027008600e40e887bb02121cac0194023810600bc01a800b0046012c023807512fa177c5794049806a0f440138043009200840884049806a0f4401380030376059a023c02f006a002c011804b01061e3c03a404580b204aa017c045006a025456e802f00921a940228047006a012c10980950b722b82017c03507a20114013802f012a2ac2024c045001600d41e88027009216ac02380430096018c01a809515b901260238045006a0f44013802f00160254024804d00b635b2026c52d0069012601a809506b2012c01a8095009235b43bd8d70809300d404a846d15c1011e022803507a2009c017804b012a29cc5588083088a2a22022c03507a2009c022800a8047011c005802300ae00d404a8adb008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25263 : (runProg 6 (evenMask 217) (s25263,get4 s25263 0) p25263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h53 h57 h68 h75 h83 h89 h114 h115 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u11 (R u3 (R u1 Z90 1) 3) 11)
  have u7 := (R u11 (R u3 (R u1 Z99 1) 3) 11)
  have u19 := (R u11 (R u3 (R u1 Z102 1) 3) 11)
  have u35 := (R u11 (R u3 (R u1 Z103 1) 3) 11)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s25263 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5309,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z6566,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2146,(R Z7206 u35 35),Z2146,Z2146⟩,Z3105⟩,⟨⟨(R Z405 u68 68),Z5712,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1516,(R (R Z6763 u4 4) u68 68),Z1516,Z1516⟩,⟨Z2330,(R (R Z7441 u89 89) u122 122),Z2330,Z2330⟩,Z3392⟩,⟨⟨Z669,(R (R (R Z5986 u4 4) u68 68) u89 89),Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6872 u4 4) u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2474 112),(R Z7636 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3881⟩,⟨⟨Z1042,(R Z6308 u89 89),Z1042,Z1042⟩,⟨(R u118 Z1966 118),(R (R Z7079 u7 7) u122 122),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7769 u35 35),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5070⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5413,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1355 u89 89) u122 122),Z6632,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2189,(R (R Z7245 u89 89) u122 122),Z2189,Z2189⟩,Z3153⟩,⟨⟨Z497,Z5749,Z497,Z497⟩,⟨(R u96 Z1557 96),(R (R Z6798 u4 4) u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2347,(R Z7465 u122 122),Z2347,Z2347⟩,Z3514⟩,⟨⟨Z716,(R Z6030 u7 7),Z716,Z716⟩,⟨(R Z1812 u115 115),(R Z6900 u7 7),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z7664 u122 122),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z4751⟩,⟨⟨Z1101,Z6364,Z1101,Z1101⟩,⟨Z2019,(R (R Z7109 u7 7) u35 35),Z2019,Z2019⟩,⟨(R u118 Z2867 118),(R Z7816 u122 122),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z5139⟩⟩,⟨⟨⟨Z281,Z5578,Z281,Z281⟩,⟨(R u32 Z1431 32),(R (R (R Z6720 u4 4) u68 68) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),Z7271,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3226⟩,⟨⟨(R u11 Z522 11),Z5810,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1601 96),(R (R Z6828 u4 4) u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),Z7505,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6124 u7 7),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1869 u68 68),(R Z6990 u89 89),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7697 u35 35) u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z4896⟩,⟨⟨Z1148,Z6468,Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R Z7130 u7 7),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3005,Z5185⟩⟩,⟨⟨⟨Z334,Z5647,Z334,Z334⟩,⟨Z1480,(R (R (R Z6742 u4 4) u7 7) u68 68),Z1480,Z1480⟩,⟨Z2295,Z7409,Z2295,Z2295⟩,Z3262⟩,⟨⟨Z634,Z5870,Z634,Z634⟩,⟨(R u96 Z1643 96),(R (R Z6847 u4 4) u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R Z7531 u35 35),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3828⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6186,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1922,(R Z7039 u7 7),Z1922,Z1922⟩,⟨(R u118 Z2770 118),(R Z7737 u35 35),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z5028⟩,⟨⟨(R u32 Z1215 32),(R Z6512 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2116,(R Z7151 u7 7),Z2116,Z2116⟩,(R Z3046 u115 115),Z5259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5363,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,(R (R Z6592 u35 35) u122 122),Z1307,Z1307⟩,⟨Z2164,Z7213,Z2164,Z2164⟩,Z3121⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z5716,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1522 32),(R (R Z6783 u4 4) u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2334,Z7445,Z2334,Z2334⟩,Z3397⟩,⟨⟨Z677,(R (R (R Z5996 u4 4) u35 35) u68 68),Z677,Z677⟩,⟨Z1712,(R (R Z6880 u4 4) u68 68),Z1712,Z1712⟩,⟨(R u112 Z2478 112),(R Z7643 u35 35),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4172⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6322,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1972,(R (R Z7084 u7 7) u89 89),Z1972,Z1972⟩,⟨Z2827,(R (R Z7779 u35 35) u122 122),Z2827,Z2827⟩,Z5083⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5417,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1359 u122 122),Z6650,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2223,Z7249,Z2223,Z2223⟩,Z3157⟩,⟨⟨Z504,Z5760,Z504,Z504⟩,⟨(R u96 Z1561 96),(R (R (R Z6803 u4 4) u68 68) u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2352 48),Z7472,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3533⟩,⟨⟨Z723,(R Z6058 u89 89),Z723,Z723⟩,⟨Z1818,(R Z6935 u89 89),Z1818,Z1818⟩,⟨Z2647,Z7672,Z2647,Z2647⟩,Z4769⟩,⟨⟨Z1126,Z6388,Z1126,Z1126⟩,⟨Z2024,(R Z7114 u7 7),Z2024,Z2024⟩,Z2891,Z5143⟩⟩,⟨⟨⟨Z287,Z5584,Z287,Z287⟩,⟨(R u96 Z1445 96),(R (R (R Z6728 u4 4) u68 68) u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),(R Z7290 u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3235⟩,⟨⟨(R u11 (R u3 Z532 3) 11),Z5834,(R u11 (R u3 Z532 3) 11),(R u11 (R u3 Z532 3) 11)⟩,⟨(R u96 Z1605 96),(R (R (R Z6832 u4 4) u68 68) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),Z7511,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3708⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6134 u7 7) u35 35),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z7002 u35 35),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7703 u35 35) u89 89),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z4904⟩,⟨⟨(R u83 Z1185 83),(R Z6484 u122 122),(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨(R u112 Z2071 112),(R Z7136 u7 7),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5197⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5658,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1485,(R (R (R Z6747 u4 4) u7 7) u68 68),Z1485,Z1485⟩,⟨Z2310,(R Z7425 u35 35),Z2310,Z2310⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z650,Z5879,Z650,Z650⟩,⟨(R u96 Z1647 96),(R (R (R (R Z6853 u4 4) u35 35) u68 68) u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),(R Z7537 u35 35),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3832⟩,⟨⟨(R u83 Z967 83),Z6204,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1929,(R Z7045 u7 7),Z1929,Z1929⟩,⟨(R u118 Z2780 118),Z7741,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z5058⟩,⟨⟨(R u32 Z1221 32),(R Z6528 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2125,(R (R Z7167 u7 7) u122 122),Z2125,Z2125⟩,(R Z3051 u115 115),Z5263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5370,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1316,(R Z6600 u35 35),Z1316,Z1316⟩,⟨Z2171,Z7231,Z2171,Z2171⟩,Z3137⟩,⟨⟨Z475,Z5729,Z475,Z475⟩,⟨(R u32 Z1533 32),(R (R Z6787 u4 4) u68 68),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2339,Z7451,Z2339,Z2339⟩,Z3437⟩,⟨⟨Z695,(R (R Z6004 u4 4) u68 68),Z695,Z695⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6889 u7 7),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2482 112),(R Z7653 u35 35),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4536⟩,⟨⟨Z1083,(R Z6338 u122 122),Z1083,Z1083⟩,⟨Z2004,(R Z7088 u7 7),Z2004,Z2004⟩,⟨(R Z2836 u115 115),(R Z7793 u35 35),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z5104⟩⟩,⟨⟨⟨Z244,Z5505,Z244,Z244⟩,⟨(R u83 Z1395 83),Z6696,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R Z2237 u75 75),(R Z7259 u35 35),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R Z3182 u54 54)⟩,⟨⟨Z509,Z5781,Z509,Z509⟩,⟨(R u32 Z1575 32),(R (R Z6819 u4 4) u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z7484,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3566⟩,⟨⟨Z764,Z6080,Z764,Z764⟩,⟨Z1846,(R Z6971 u89 89),Z1846,Z1846⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7684,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4806⟩,⟨⟨(R u118 Z1130 118),(R Z6450 u89 89),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2030,(R (R Z7118 u7 7) u89 89),Z2030,Z2030⟩,(R (R Z2942 u89 89) u122 122),Z5147⟩⟩,⟨⟨⟨Z293,Z5602,Z293,Z293⟩,⟨(R u96 Z1452 96),(R (R (R Z6733 u4 4) u7 7) u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R Z7400 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3252⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5859,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨Z1624,(R (R (R Z6837 u4 4) u68 68) u89 89),Z1624,Z1624⟩,⟨(R u48 Z2405 48),(R Z7515 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3758⟩,⟨⟨Z883,(R (R Z6158 u7 7) u122 122),Z883,Z883⟩,⟨Z1899,(R Z7008 u35 35),Z1899,Z1899⟩,⟨(R u113 Z2719 113),(R Z7710 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4916⟩,⟨⟨(R u83 Z1191 83),(R Z6494 u89 89),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2083,(R (R (R Z7142 u7 7) u35 35) u122 122),Z2083,Z2083⟩,Z3029,Z5217⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5671,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1501,(R (R (R Z6753 u4 4) u68 68) u89 89),Z1501,Z1501⟩,⟨Z2314,(R Z7431 u122 122),Z2314,Z2314⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z656,(R (R (R Z5957 u4 4) u7 7) u68 68),Z656,Z656⟩,⟨(R u96 Z1651 96),(R (R Z6857 u4 4) u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),Z7544,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3873⟩,⟨⟨Z989,(R Z6222 u122 122),Z989,Z989⟩,⟨(R u118 Z1953 118),(R Z7052 u7 7),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7747,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z5062⟩,⟨⟨(R u96 Z1236 96),Z6540,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2133,(R Z7172 u7 7),Z2133,Z2133⟩,Z3066,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5389,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1333,Z6616,Z1333,Z1333⟩,⟨(R Z2185 u122 122),(R Z7238 u89 89),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3145⟩,⟨⟨Z489,Z5745,Z489,Z489⟩,⟨(R u96 Z1547 96),(R (R Z6794 u4 4) u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2343,(R Z7455 u35 35),Z2343,Z2343⟩,Z3454⟩,⟨⟨Z705,(R (R (R Z6020 u4 4) u68 68) u122 122),Z705,Z705⟩,⟨(R Z1761 u114 114),(R Z6893 u7 7),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2487 112),(R Z7658 u35 35),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4733⟩,⟨⟨(R Z1093 u81 81),Z6346,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2014,(R Z7093 u7 7),Z2014,Z2014⟩,⟨Z2846,Z7799,Z2846,Z2846⟩,Z5127⟩⟩,⟨⟨⟨Z263,Z5520,Z263,Z263⟩,⟨(R u32 Z1419 32),Z6712,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2241 u75 75),(R Z7264 u35 35),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u11 Z518 11),Z5786,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1581 32),(R (R Z6823 u4 4) u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),Z7488,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3616⟩,⟨⟨(R Z773 u75 75),Z6098,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1856,(R (R Z6983 u35 35) u89 89),Z1856,Z1856⟩,⟨Z2673,(R Z7693 u89 89),Z2673,Z2673⟩,Z4852⟩,⟨⟨Z1138,(R Z6458 u35 35),Z1138,Z1138⟩,⟨(R u48 Z2048 48),(R (R (R Z7125 u7 7) u89 89) u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2965,Z5167⟩⟩,⟨⟨⟨Z297,Z5629,Z297,Z297⟩,⟨Z1466,(R (R (R Z6738 u4 4) u7 7) u68 68),Z1466,Z1466⟩,⟨(R u112 Z2281 112),Z7404,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3258⟩,⟨⟨Z618,Z5865,Z618,Z618⟩,⟨(R u32 Z1632 32),(R (R Z6841 u4 4) u68 68),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2411 48),Z7524,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3763⟩,⟨⟨Z920,(R Z6166 u7 7),Z920,Z920⟩,⟨Z1911,(R Z7019 u122 122),Z1911,Z1911⟩,⟨(R u113 Z2726 113),(R (R Z7727 u89 89) u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4980⟩,⟨⟨Z1201,(R Z6502 u89 89),Z1201,Z1201⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7146 u7 7),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3037,Z5242⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5701,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1512,(R (R Z6757 u4 4) u68 68),Z1512,Z1512⟩,⟨Z2326,(R (R Z7435 u35 35) u89 89),Z2326,Z2326⟩,Z3335⟩,⟨⟨Z665,(R (R Z5964 u4 4) u68 68),Z665,Z665⟩,⟨(R u96 Z1655 96),(R (R Z6863 u4 4) u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2468 48),Z7563,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3877⟩,⟨⟨(R u83 Z1019 83),Z6232,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u118 Z1958 118),(R Z7072 u7 7),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2797,Z7753,Z2797,Z2797⟩,Z5066⟩,⟨⟨(R u96 Z1244 96),Z6556,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2138,(R Z7193 u35 35),Z2138,Z2138⟩,Z3087,Z5303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5312,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6568,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2156,Z7208,Z2156,Z2156⟩,Z3108⟩,⟨⟨(R u65 Z437 65),Z5713,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1517 u89 89),(R (R Z6779 u4 4) u68 68),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2331,(R Z7442 u89 89),Z2331,Z2331⟩,Z3393⟩,⟨⟨Z670,(R (R Z5990 u4 4) u68 68),Z670,Z670⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6873 u4 4) u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2475 112),(R (R Z7640 u89 89) u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3884⟩,⟨⟨Z1044,Z6310,Z1044,Z1044⟩,⟨(R u118 Z1967 118),(R Z7080 u7 7),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2821,(R (R Z7773 u35 35) u122 122),Z2821,Z2821⟩,Z5071⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5414,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1356 u89 89) u122 122),Z6640,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u11 Z2205 11),(R Z7246 u89 89),(R u11 Z2205 11),(R u11 Z2205 11)⟩,Z3154⟩,⟨⟨Z500,Z5750,Z500,Z500⟩,⟨(R u96 Z1558 96),(R (R Z6799 u4 4) u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),Z7466,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3515⟩,⟨⟨Z719,Z6034,Z719,Z719⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6908 u35 35),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2628,Z7665,Z2628,Z2628⟩,Z4757⟩,⟨⟨(R Z1119 u54 54),Z6372,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2020,(R Z7110 u7 7),Z2020,Z2020⟩,⟨(R u118 Z2869 118),(R Z7850 u122 122),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z5140⟩⟩,⟨⟨⟨Z282,Z5579,Z282,Z282⟩,⟨(R u32 Z1432 32),(R (R Z6721 u4 4) u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),(R Z7275 u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3228⟩,⟨⟨(R u11 (R u3 Z529 3) 11),Z5813,(R u11 (R u3 Z529 3) 11),(R u11 (R u3 Z529 3) 11)⟩,⟨(R u96 Z1602 96),(R (R (R Z6829 u4 4) u68 68) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),Z7508,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3653⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6126 u7 7) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1870 u68 68),(R Z6991 u89 89),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7698 u35 35) u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z4897⟩,⟨⟨(R u83 Z1175 83),Z6472,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u112 Z2065 112),(R Z7131 u7 7),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3006,Z5186⟩⟩,⟨⟨⟨Z336,Z5649,Z336,Z336⟩,⟨Z1482,(R (R (R Z6744 u4 4) u7 7) u68 68),Z1482,Z1482⟩,⟨Z2300,Z7410,Z2300,Z2300⟩,Z3264⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5871,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1644 96),(R (R (R Z6848 u4 4) u35 35) u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R Z7532 u35 35),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3829⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6188,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1923,(R (R Z7042 u7 7) u89 89),Z1923,Z1923⟩,⟨(R u118 Z2774 118),(R (R Z7738 u35 35) u122 122),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z5053⟩,⟨⟨(R u32 Z1216 32),(R Z6520 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2119,(R Z7152 u7 7),Z2119,Z2119⟩,(R Z3047 u115 115),Z5260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5365,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1309,(R Z6594 u35 35),Z1309,Z1309⟩,⟨Z2166,(R Z7227 u89 89),Z2166,Z2166⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨Z459,Z5718,Z459,Z459⟩,⟨(R u32 Z1523 32),(R (R (R Z6784 u4 4) u35 35) u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2335,Z7446,Z2335,Z2335⟩,Z3399⟩,⟨⟨Z679,(R (R Z5998 u4 4) u68 68),Z679,Z679⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z6881 u4 4) u68 68) u122 122),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2479 112),Z7644,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4212⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6324,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1977,(R Z7085 u7 7),Z1977,Z1977⟩,⟨Z2833,(R Z7780 u35 35),Z2833,Z2833⟩,Z5091⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5453,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1360,(R Z6664 u122 122),Z1360,Z1360⟩,⟨Z2226,Z7250,Z2226,Z2226⟩,Z3158⟩,⟨⟨Z506,Z5766,Z506,Z506⟩,⟨Z1572,(R (R Z6804 u4 4) u68 68),Z1572,Z1572⟩,⟨(R u48 Z2359 48),(R Z7476 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3534⟩,⟨⟨Z724,Z6062,Z724,Z724⟩,⟨(R Z1839 u35 35),Z6939,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2648,Z7674,Z2648,Z2648⟩,Z4773⟩,⟨⟨Z1127,(R Z6392 u122 122),Z1127,Z1127⟩,⟨Z2025,(R (R Z7115 u7 7) u122 122),Z2025,Z2025⟩,(R u113 Z2930 113),Z5144⟩⟩,⟨⟨⟨Z289,Z5585,Z289,Z289⟩,⟨(R u96 Z1446 96),(R (R Z6729 u4 4) u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),(R Z7291 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3236⟩,⟨⟨(R (R u11 (R Z535 u9 9) 11) u139 139),Z5849,(R (R u11 (R Z535 u9 9) 11) u139 139),(R (R u11 (R Z535 u9 9) 11) u139 139)⟩,⟨(R u96 Z1606 96),(R (R (R Z6833 u4 4) u68 68) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R Z7512 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3710⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6136 u7 7) u35 35),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7003 u35 35),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7704 u35 35) u89 89),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z4906⟩,⟨⟨(R u83 Z1186 83),Z6488,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u112 Z2073 112),(R (R Z7137 u7 7) u35 35),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5203⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5659,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1486,(R (R Z6749 u4 4) u68 68),Z1486,Z1486⟩,⟨Z2311,Z7427,Z2311,Z2311⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z651,(R Z5942 u122 122),Z651,Z651⟩,⟨(R u96 Z1648 96),(R (R (R Z6854 u4 4) u35 35) u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R Z7538 u35 35),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3859⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z6206,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1931,(R Z7046 u7 7),Z1931,Z1931⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7744,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z5059⟩,⟨⟨(R u96 Z1229 96),(R Z6530 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2128,(R Z7168 u7 7),Z2128,Z2128⟩,Z3054,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5371,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1317,Z6604,Z1317,Z1317⟩,⟨Z2177,Z7232,Z2177,Z2177⟩,Z3138⟩,⟨⟨Z478,Z5733,Z478,Z478⟩,⟨(R u32 Z1534 32),(R (R (R Z6790 u4 4) u68 68) u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2340,Z7452,Z2340,Z2340⟩,Z3439⟩,⟨⟨Z697,(R (R Z6008 u4 4) u68 68),Z697,Z697⟩,⟨Z1749,(R (R Z6890 u7 7) u89 89),Z1749,Z1749⟩,⟨(R u112 Z2483 112),(R Z7654 u35 35),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4620⟩,⟨⟨(R Z1089 u81 81),(R Z6340 u122 122),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2007,(R Z7089 u7 7),Z2007,Z2007⟩,⟨(R Z2838 u115 115),(R (R Z7794 u35 35) u122 122),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5110⟩⟩,⟨⟨⟨Z247,Z5514,Z247,Z247⟩,⟨(R u83 Z1404 83),Z6700,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2238 u75 75),(R Z7261 u35 35),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R Z3184 u54 54)⟩,⟨⟨Z510,Z5782,Z510,Z510⟩,⟨(R u32 Z1576 32),(R (R (R Z6820 u4 4) u35 35) u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),Z7485,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3569⟩,⟨⟨Z765,(R Z6090 u122 122),Z765,Z765⟩,⟨Z1847,(R Z6973 u35 35),Z1847,Z1847⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7686 u122 122),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4838⟩,⟨⟨(R u118 Z1131 118),(R Z6452 u89 89),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u48 Z2039 48),(R (R Z7120 u7 7) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2958,Z5158⟩⟩,⟨⟨⟨Z294,Z5603,Z294,Z294⟩,⟨(R u96 Z1456 96),(R (R (R Z6734 u4 4) u7 7) u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z7401,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3253⟩,⟨⟨(R Z614 u75 75),Z5862,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1627 32),(R (R (R Z6838 u4 4) u68 68) u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2407 48),(R Z7518 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3759⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R Z6160 u7 7) u122 122),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1900,Z7009,Z1900,Z1900⟩,⟨(R u113 Z2720 113),(R Z7711 u89 89),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4926⟩,⟨⟨(R u83 Z1192 83),(R Z6496 u89 89),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2084,(R (R Z7143 u7 7) u35 35),Z2084,Z2084⟩,Z3031,Z5224⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u7 7),Z5679,(R (R Z374 u4 4) u7 7),(R (R Z374 u4 4) u7 7)⟩,⟨Z1502,(R (R Z6754 u4 4) u68 68),Z1502,Z1502⟩,⟨Z2315,Z7432,Z2315,Z2315⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z657,(R (R (R Z5958 u4 4) u7 7) u68 68),Z657,Z657⟩,⟨(R u96 Z1652 96),(R (R (R Z6860 u4 4) u68 68) u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z7545,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3874⟩,⟨⟨(R (R Z1014 u4 4) u19 19),(R Z6224 u122 122),(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z1955,(R Z7068 u7 7),Z1955,Z1955⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7748,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z5063⟩,⟨⟨(R u96 Z1238 96),Z6542,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2134,Z7190,Z2134,Z2134⟩,Z3067,Z5272⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z5395,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1347,(R Z6620 u122 122),Z1347,Z1347⟩,⟨(R Z2186 u122 122),(R (R Z7239 u35 35) u89 89),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3150⟩,⟨⟨Z491,Z5746,Z491,Z491⟩,⟨(R u96 Z1548 96),(R (R (R Z6795 u4 4) u68 68) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2344,(R (R Z7458 u35 35) u122 122),Z2344,Z2344⟩,Z3455⟩,⟨⟨Z706,(R (R Z6022 u4 4) u68 68),Z706,Z706⟩,⟨(R Z1762 u114 114),(R Z6894 u7 7),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u113 Z2515 113),(R Z7659 u35 35),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4736⟩,⟨⟨(R Z1094 u81 81),Z6347,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2015,(R Z7094 u7 7),Z2015,Z2015⟩,⟨Z2847,Z7802,Z2847,Z2847⟩,Z5133⟩⟩,⟨⟨⟨Z267,Z5569,Z267,Z267⟩,⟨(R u32 Z1425 32),(R (R Z6714 u4 4) u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),Z7265,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3211⟩,⟨⟨(R u11 Z519 11),Z5787,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1582 32),(R (R Z6825 u4 4) u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),(R Z7501 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3617⟩,⟨⟨Z774,(R Z6110 u7 7),Z774,Z774⟩,⟨Z1858,(R Z6984 u89 89),Z1858,Z1858⟩,⟨Z2674,(R (R Z7694 u89 89) u122 122),Z2674,Z2674⟩,Z4854⟩,⟨⟨(R u118 Z1139 118),(R Z6460 u35 35),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2050 48),(R (R Z7126 u7 7) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5178⟩⟩,⟨⟨⟨Z298,Z5644,Z298,Z298⟩,⟨Z1471,(R (R (R (R Z6739 u4 4) u7 7) u35 35) u68 68),Z1471,Z1471⟩,⟨(R u112 Z2285 112),Z7405,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3259⟩,⟨⟨Z621,Z5866,Z621,Z621⟩,⟨(R u32 Z1633 32),(R (R Z6842 u4 4) u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2428 112),Z7527,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3764⟩,⟨⟨Z921,(R Z6168 u7 7),Z921,Z921⟩,⟨Z1918,Z7032,Z1918,Z1918⟩,⟨(R u118 Z2763 118),(R Z7733 u35 35),(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z5001⟩,⟨⟨(R u32 Z1203 32),(R Z6504 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2110,(R Z7148 u7 7),Z2110,Z2110⟩,Z3038,Z5247⟩⟩,⟨⟨⟨Z382,Z5704,Z382,Z382⟩,⟨(R Z1513 u89 89),(R (R Z6758 u4 4) u68 68),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2327,(R Z7436 u89 89),Z2327,Z2327⟩,Z3337⟩,⟨⟨Z666,(R (R Z5970 u4 4) u68 68),Z666,Z666⟩,⟨(R u96 Z1656 96),(R (R (R Z6866 u4 4) u68 68) u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),(R Z7633 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3878⟩,⟨⟨(R u83 Z1022 83),Z6302,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u118 Z1960 118),(R (R Z7073 u7 7) u35 35),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2807,Z7764,Z2807,Z2807⟩,Z5067⟩,⟨⟨(R u96 Z1245 96),(R Z6558 u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2141,(R Z7199 u122 122),Z2141,Z2141⟩,(R Z3101 u122 122),Z5304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5349,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6574 u35 35),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2159,Z7211,Z2159,Z2159⟩,Z3109⟩,⟨⟨(R u65 Z441 65),Z5714,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1518 u89 89),(R (R Z6781 u4 4) u68 68),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2332,(R Z7443 u89 89),Z2332,Z2332⟩,Z3394⟩,⟨⟨Z671,(R (R Z5992 u4 4) u68 68),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6878 u4 4) u68 68) u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2476 112),(R Z7641 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3886⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),(R Z6314 u35 35),(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u118 Z1969 118),(R Z7081 u7 7),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2822,(R Z7774 u35 35),Z2822,Z2822⟩,Z5072⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5415,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1357 u89 89) u122 122),(R Z6642 u122 122),(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨Z2217,(R Z7247 u89 89),Z2217,Z2217⟩,Z3155⟩,⟨⟨Z501,Z5751,Z501,Z501⟩,⟨(R u96 Z1559 96),(R (R Z6800 u4 4) u68 68),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),Z7467,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3528⟩,⟨⟨Z720,Z6042,Z720,Z720⟩,⟨(R (R Z1815 u67 67) u115 115),Z6910,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2645,Z7666,Z2645,Z2645⟩,Z4761⟩,⟨⟨(R Z1121 u54 54),Z6376,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2021,(R Z7111 u7 7),Z2021,Z2021⟩,⟨(R u118 Z2870 118),Z7851,(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z5141⟩⟩,⟨⟨⟨Z283,Z5580,Z283,Z283⟩,⟨(R u96 Z1440 96),(R (R (R Z6722 u4 4) u35 35) u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),(R Z7280 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3229⟩,⟨⟨(R u11 (R u3 Z530 3) 11),Z5815,(R u11 (R u3 Z530 3) 11),(R u11 (R u3 Z530 3) 11)⟩,⟨(R u96 Z1603 96),(R (R (R (R Z6830 u4 4) u35 35) u68 68) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R Z7509 u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3654⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6130 u7 7),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,(R Z6992 u35 35),Z1871,Z1871⟩,⟨(R Z2679 u115 115),(R (R Z7701 u35 35) u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z4900⟩,⟨⟨(R u83 Z1180 83),Z6480,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2067 112),(R (R Z7134 u7 7) u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5189⟩⟩,⟨⟨⟨Z342,Z5651,Z342,Z342⟩,⟨Z1483,(R (R (R (R Z6745 u4 4) u7 7) u68 68) u122 122),Z1483,Z1483⟩,⟨Z2303,(R Z7423 u89 89),Z2303,Z2303⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5872,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1645 96),(R (R (R Z6849 u4 4) u35 35) u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R Z7535 u35 35),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3830⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6190 u89 89),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1924,(R Z7043 u7 7),Z1924,Z1924⟩,⟨(R u118 Z2775 118),(R Z7739 u35 35),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z5056⟩,⟨⟨(R u32 Z1218 32),(R (R Z6522 u89 89) u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2121,(R (R Z7155 u7 7) u122 122),Z2121,Z2121⟩,(R Z3049 u115 115),Z5261⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5368,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1312,(R Z6596 u35 35),Z1312,Z1312⟩,⟨Z2167,(R Z7229 u35 35),Z2167,Z2167⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z471,Z5720,Z471,Z471⟩,⟨(R u32 Z1531 32),(R (R Z6785 u4 4) u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2337,Z7447,Z2337,Z2337⟩,Z3433⟩,⟨⟨Z680,(R (R Z6000 u4 4) u68 68),Z680,Z680⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z6883 u4 4) u68 68),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2480 112),Z7651,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4236⟩,⟨⟨Z1070,Z6328,Z1070,Z1070⟩,⟨Z1991,(R (R Z7086 u7 7) u35 35),Z1991,Z1991⟩,⟨(R Z2834 u115 115),(R Z7781 u35 35),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z5095⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5455,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u11 Z1376 11),Z6672,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨Z2229,(R Z7257 u35 35),Z2229,Z2229⟩,Z3164⟩,⟨⟨Z507,Z5771,Z507,Z507⟩,⟨(R u32 Z1573 32),(R (R Z6805 u4 4) u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),Z7478,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3563⟩,⟨⟨(R u11 Z736 11),Z6074,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R Z1844 u4 4),(R Z6943 u122 122),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7682 u122 122),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4775⟩,⟨⟨(R u118 Z1128 118),Z6398,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2027,(R Z7116 u7 7),Z2027,Z2027⟩,(R u113 Z2933 113),Z5145⟩⟩,⟨⟨⟨Z290,Z5597,Z290,Z290⟩,⟨(R u96 Z1450 96),(R (R Z6730 u4 4) u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z7292,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3248⟩,⟨⟨(R Z591 u4 4),Z5852,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1607 96),(R (R (R Z6835 u4 4) u68 68) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),(R (R Z7513 u35 35) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3715⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6138 u7 7),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7006 u35 35) u122 122),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7705 u89 89),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z4910⟩,⟨⟨(R u83 Z1187 83),Z6490,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u112 Z2074 112),(R (R Z7138 u7 7) u35 35),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3026,Z5211⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5661,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1489,(R (R Z6750 u4 4) u68 68),Z1489,Z1489⟩,⟨Z2312,Z7428,Z2312,Z2312⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z652,(R (R Z5954 u4 4) u68 68),Z652,Z652⟩,⟨(R u96 Z1649 96),(R (R (R Z6855 u4 4) u35 35) u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),Z7539,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3860⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z6208,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1937,(R (R Z7050 u7 7) u122 122),Z1937,Z1937⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7745 u122 122),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z5060⟩,⟨⟨(R u96 Z1232 96),(R Z6532 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2130,(R (R Z7170 u7 7) u122 122),Z2130,Z2130⟩,Z3055,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5372,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1327,Z6606,Z1327,Z1327⟩,⟨Z2180,Z7234,Z2180,Z2180⟩,Z3141⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5743,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1535 32),(R (R Z6791 u4 4) u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2341,(R Z7453 u35 35),Z2341,Z2341⟩,Z3451⟩,⟨⟨Z702,(R (R Z6014 u4 4) u68 68),Z702,Z702⟩,⟨Z1751,(R Z6891 u7 7),Z1751,Z1751⟩,⟨(R u112 Z2484 112),(R Z7656 u35 35),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4720⟩,⟨⟨(R Z1090 u81 81),Z6344,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2009,(R Z7091 u7 7),Z2009,Z2009⟩,⟨(R Z2839 u115 115),(R (R Z7795 u35 35) u122 122),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z5116⟩⟩,⟨⟨⟨Z261,Z5518,Z261,Z261⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6704 u122 122),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2239 u75 75),(R (R Z7262 u35 35) u122 122),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u118 Z3192 118)⟩,⟨⟨Z511,Z5784,Z511,Z511⟩,⟨(R u32 Z1578 32),(R (R Z6821 u4 4) u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z7486 u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3595⟩,⟨⟨Z766,(R Z6092 u122 122),Z766,Z766⟩,⟨Z1850,(R Z6979 u122 122),Z1850,Z1850⟩,⟨Z2671,(R (R Z7688 u35 35) u89 89),Z2671,Z2671⟩,Z4848⟩,⟨⟨Z1133,Z6454,Z1133,Z1133⟩,⟨(R u48 Z2045 48),(R (R Z7121 u7 7) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2959,Z5160⟩⟩,⟨⟨⟨Z295,Z5614,Z295,Z295⟩,⟨(R u96 Z1457 96),(R (R (R Z6736 u4 4) u7 7) u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R Z7402 u35 35),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3255⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5863,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1628 32),(R (R (R Z6839 u4 4) u35 35) u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),(R Z7522 u35 35),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3761⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6161 u7 7),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1901,(R Z7013 u122 122),Z1901,Z1901⟩,⟨(R u113 Z2724 113),(R (R Z7715 u89 89) u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4932⟩,⟨⟨(R u83 Z1193 83),(R (R Z6498 u35 35) u89 89),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z7144 u7 7) u35 35),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3032,Z5230⟩⟩,⟨⟨⟨(R Z377 u7 7),Z5692,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1507,(R (R (R Z6755 u4 4) u35 35) u68 68),Z1507,Z1507⟩,⟨Z2318,Z7433,Z2318,Z2318⟩,Z3331⟩,⟨⟨Z663,(R (R (R Z5960 u4 4) u7 7) u68 68),Z663,Z663⟩,⟨(R u96 Z1653 96),(R (R Z6861 u4 4) u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),(R Z7549 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3875⟩,⟨⟨(R u83 Z1016 83),Z6228,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u118 Z1956 118),(R Z7070 u7 7),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2787,(R Z7751 u122 122),Z2787,Z2787⟩,Z5064⟩,⟨⟨(R u96 Z1241 96),Z6544,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2135,(R Z7191 u89 89),Z2135,Z2135⟩,Z3075,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z5410,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,Z6624,Z1350,Z1350⟩,⟨(R Z2187 u122 122),(R Z7240 u89 89),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3151⟩,⟨⟨Z492,Z5747,Z492,Z492⟩,⟨(R u96 Z1549 96),(R (R Z6796 u4 4) u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2345,(R Z7459 u35 35),Z2345,Z2345⟩,Z3456⟩,⟨⟨Z707,(R (R Z6026 u4 4) u68 68),Z707,Z707⟩,⟨(R Z1763 u114 114),(R (R Z6898 u7 7) u122 122),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u113 Z2516 113),Z7660,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4742⟩,⟨⟨Z1095,Z6348,Z1095,Z1095⟩,⟨Z2016,(R (R Z7107 u7 7) u89 89),Z2016,Z2016⟩,⟨(R Z2864 u54 54),Z7806,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z5137⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5570,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1426 32),(R (R Z6717 u4 4) u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z7269 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3222⟩,⟨⟨(R u11 (R u3 Z520 3) 11),Z5788,(R u11 (R u3 Z520 3) 11),(R u11 (R u3 Z520 3) 11)⟩,⟨(R u96 Z1599 96),(R (R (R Z6826 u4 4) u68 68) u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),(R Z7503 u35 35),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3618⟩,⟨⟨(R Z775 u75 75),(R Z6112 u7 7),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1865,(R Z6985 u89 89),Z1865,Z1865⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7695 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z4869⟩,⟨⟨(R u118 Z1140 118),Z6464,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2058 112),(R (R Z7127 u7 7) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5183⟩⟩,⟨⟨⟨Z299,Z5645,Z299,Z299⟩,⟨Z1472,(R (R (R Z6740 u4 4) u7 7) u68 68),Z1472,Z1472⟩,⟨(R u112 Z2286 112),Z7407,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3260⟩,⟨⟨Z622,Z5867,Z622,Z622⟩,⟨(R u32 Z1636 32),(R (R (R Z6845 u4 4) u68 68) u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),(R Z7528 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3826⟩,⟨⟨Z923,Z6174,Z923,Z923⟩,⟨Z1919,(R Z7035 u122 122),Z1919,Z1919⟩,⟨(R u118 Z2764 118),(R Z7734 u35 35),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z5003⟩,⟨⟨(R u32 Z1209 32),(R Z6506 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2112,(R (R Z7149 u7 7) u122 122),Z2112,Z2112⟩,Z3041,Z5253⟩⟩,⟨⟨⟨Z383,Z5706,Z383,Z383⟩,⟨(R Z1514 u89 89),(R (R (R Z6761 u4 4) u68 68) u122 122),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2328,(R Z7437 u89 89),Z2328,Z2328⟩,Z3339⟩,⟨⟨Z667,(R (R Z5974 u4 4) u68 68),Z667,Z667⟩,⟨(R u96 Z1657 96),(R (R Z6867 u4 4) u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),(R (R Z7634 u35 35) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3879⟩,⟨⟨(R u83 Z1024 83),Z6304,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u118 Z1962 118),(R Z7075 u7 7),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7765,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z5068⟩,⟨⟨(R u96 Z1247 96),(R Z6560 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2144,Z7203,Z2144,Z2144⟩,Z3103,Z5305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5362,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6580 u35 35),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2162,(R Z7212 u122 122),Z2162,Z2162⟩,Z3115⟩,⟨⟨(R u65 Z450 65),Z5715,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1521 32),(R (R (R Z6782 u4 4) u68 68) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2333,(R Z7444 u35 35),Z2333,Z2333⟩,Z3395⟩,⟨⟨Z676,(R (R (R Z5994 u4 4) u35 35) u68 68),Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6879 u4 4) u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2477 112),(R Z7642 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4124⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6320,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u118 Z1970 118),(R Z7083 u7 7),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2823,(R Z7775 u35 35),Z2823,Z2823⟩,Z5077⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5416,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1358 u89 89) u122 122),(R Z6644 u122 122),(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨Z2218,(R Z7248 u35 35),Z2218,Z2218⟩,Z3156⟩,⟨⟨Z503,Z5752,Z503,Z503⟩,⟨(R u96 Z1560 96),(R (R Z6802 u4 4) u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),(R Z7471 u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3531⟩,⟨⟨Z721,Z6054,Z721,Z721⟩,⟨(R (R Z1817 u67 67) u115 115),Z6934,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2646,(R Z7670 u122 122),Z2646,Z2646⟩,Z4763⟩,⟨⟨Z1122,Z6380,Z1122,Z1122⟩,⟨Z2022,(R Z7112 u7 7),Z2022,Z2022⟩,(R u118 Z2879 118),Z5142⟩⟩,⟨⟨⟨Z286,Z5583,Z286,Z286⟩,⟨(R u96 Z1444 96),(R (R Z6724 u4 4) u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),(R Z7287 u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3234⟩,⟨⟨(R u11 Z531 11),Z5816,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1604 96),(R (R (R Z6831 u4 4) u68 68) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),Z7510,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3680⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6132 u7 7),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1873,(R Z7001 u35 35),Z1873,Z1873⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R (R Z7702 u35 35) u89 89) u122 122),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z4903⟩,⟨⟨(R u83 Z1181 83),(R Z6482 u122 122),(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u112 Z2070 112),(R Z7135 u7 7),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5192⟩⟩,⟨⟨⟨Z346,Z5652,Z346,Z346⟩,⟨Z1484,(R (R (R Z6746 u4 4) u7 7) u68 68),Z1484,Z1484⟩,⟨Z2306,Z7424,Z2306,Z2306⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R (R Z5875 u4 4) u68 68),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1646 96),(R (R (R Z6850 u4 4) u35 35) u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),(R (R Z7536 u35 35) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3831⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6194,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1925,(R (R Z7044 u7 7) u35 35),Z1925,Z1925⟩,⟨(R u118 Z2776 118),(R Z7740 u35 35),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z5057⟩,⟨⟨(R u32 Z1219 32),(R (R Z6524 u89 89) u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2122,(R Z7156 u7 7),Z2122,Z2122⟩,(R Z3050 u115 115),Z5262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5369,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1315,(R Z6598 u35 35),Z1315,Z1315⟩,⟨Z2169,Z7230,Z2169,Z2169⟩,Z3132⟩,⟨⟨Z472,Z5724,Z472,Z472⟩,⟨(R u32 Z1532 32),(R (R Z6786 u4 4) u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2338,(R Z7450 u122 122),Z2338,Z2338⟩,Z3434⟩,⟨⟨Z694,(R (R Z6002 u4 4) u68 68),Z694,Z694⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6887 u7 7),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2481 112),(R Z7652 u35 35),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4512⟩,⟨⟨Z1071,Z6336,Z1071,Z1071⟩,⟨(R (R Z2002 u7 7) u35 35),(R Z7087 u7 7),(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,⟨(R Z2835 u115 115),(R (R Z7784 u35 35) u122 122),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z5100⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5459,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u11 Z1379 11),(R Z6692 u122 122),(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2232,(R Z7258 u35 35),Z2232,Z2232⟩,Z3181⟩,⟨⟨Z508,Z5780,Z508,Z508⟩,⟨(R u32 Z1574 32),(R (R (R Z6818 u4 4) u68 68) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),(R Z7483 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3564⟩,⟨⟨(R u11 Z737 11),Z6076,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨Z1845,Z6945,Z1845,Z1845⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7683,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4779⟩,⟨⟨Z1129,Z6400,Z1129,Z1129⟩,⟨Z2028,(R Z7117 u7 7),Z2028,Z2028⟩,(R u113 Z2936 113),Z5146⟩⟩,⟨⟨⟨Z292,Z5601,Z292,Z292⟩,⟨(R u96 Z1451 96),(R (R (R Z6731 u4 4) u7 7) u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),Z7399,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3250⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5855,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u96 Z1608 96),(R (R (R (R Z6836 u4 4) u68 68) u89 89) u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),(R Z7514 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3733⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6142 u7 7),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7007 u35 35),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2718 113),(R (R Z7709 u89 89) u122 122),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4912⟩,⟨⟨Z1190,Z6492,Z1190,Z1190⟩,⟨(R u112 Z2076 112),(R (R Z7139 u7 7) u35 35),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3028,Z5213⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5662,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1500,(R (R Z6752 u4 4) u68 68),Z1500,Z1500⟩,⟨Z2313,Z7430,Z2313,Z2313⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z653,(R (R Z5956 u4 4) u68 68),Z653,Z653⟩,⟨(R u96 Z1650 96),(R (R Z6856 u4 4) u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),Z7542,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3861⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z6212,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1951,(R Z7051 u7 7),Z1951,Z1951⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7746,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z5061⟩,⟨⟨(R u96 Z1235 96),(R Z6534 u35 35),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2131,(R (R Z7171 u7 7) u122 122),Z2131,Z2131⟩,Z3061,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5381,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1330,Z6608,Z1330,Z1330⟩,⟨(R Z2183 u122 122),(R Z7235 u122 122),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3143⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5744,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1546 96),(R (R Z6792 u4 4) u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2342,(R Z7454 u35 35),Z2342,Z2342⟩,Z3452⟩,⟨⟨Z704,(R (R (R Z6018 u4 4) u68 68) u122 122),Z704,Z704⟩,⟨(R Z1759 u114 114),(R (R Z6892 u7 7) u35 35),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2485 112),(R (R Z7657 u35 35) u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4732⟩,⟨⟨(R Z1091 u81 81),Z6345,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2010,(R (R Z7092 u7 7) u122 122),Z2010,Z2010⟩,⟨Z2840,(R Z7796 u35 35),Z2840,Z2840⟩,Z5122⟩⟩,⟨⟨⟨Z262,Z5519,Z262,Z262⟩,⟨Z1413,(R Z6708 u122 122),Z1413,Z1413⟩,⟨(R Z2240 u75 75),(R Z7263 u35 35),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u118 Z3193 118)⟩,⟨⟨(R u11 (R u3 Z517 3) 11),Z5785,(R u11 (R u3 Z517 3) 11),(R u11 (R u3 Z517 3) 11)⟩,⟨(R u32 Z1580 32),(R (R Z6822 u4 4) u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),(R Z7487 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3615⟩,⟨⟨(R Z772 u75 75),Z6096,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1852,Z6981,Z1852,Z1852⟩,⟨Z2672,(R Z7690 u89 89),Z2672,Z2672⟩,Z4850⟩,⟨⟨(R u118 Z1134 118),Z6456,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2047 48),(R (R Z7124 u7 7) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2962,Z5164⟩⟩,⟨⟨⟨Z296,Z5624,Z296,Z296⟩,⟨(R u96 Z1458 96),(R (R (R (R Z6737 u4 4) u7 7) u68 68) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),Z7403,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3256⟩,⟨⟨(R Z617 u68 68),Z5864,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u32 Z1629 32),(R (R Z6840 u4 4) u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),Z7523,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3762⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z6164 u7 7),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1906,Z7015,Z1906,Z1906⟩,⟨(R u113 Z2725 113),(R Z7717 u89 89),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4957⟩,⟨⟨Z1198,(R (R Z6500 u35 35) u89 89),Z1198,Z1198⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7145 u7 7),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3035,Z5236⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z5700,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨Z1508,(R (R Z6756 u4 4) u68 68),Z1508,Z1508⟩,⟨Z2319,(R Z7434 u89 89),Z2319,Z2319⟩,Z3333⟩,⟨⟨Z664,(R (R Z5962 u4 4) u68 68),Z664,Z664⟩,⟨(R u96 Z1654 96),(R (R Z6862 u4 4) u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2466 48),Z7551,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3876⟩,⟨⟨(R u83 Z1017 83),Z6230,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1957,(R (R Z7071 u7 7) u89 89),Z1957,Z1957⟩,⟨Z2795,Z7752,Z2795,Z2795⟩,Z5065⟩,⟨⟨(R u96 Z1242 96),Z6548,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,Z7192,Z2136,Z2136⟩,Z3078,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z5411,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1354 u89 89),Z6628,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2188 u122 122),(R Z7241 u89 89),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3152⟩,⟨⟨Z495,Z5748,Z495,Z495⟩,⟨(R u96 Z1556 96),(R (R (R Z6797 u4 4) u35 35) u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2346,(R Z7460 u35 35),Z2346,Z2346⟩,Z3458⟩,⟨⟨Z714,(R (R Z6028 u4 4) u68 68),Z714,Z714⟩,⟨Z1796,(R Z6899 u7 7),Z1796,Z1796⟩,⟨(R u113 Z2518 113),Z7661,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4750⟩,⟨⟨Z1100,Z6356,Z1100,Z1100⟩,⟨Z2018,(R Z7108 u7 7),Z2018,Z2018⟩,⟨(R Z2866 u54 54),Z7813,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z5138⟩⟩,⟨⟨⟨Z277,Z5575,Z277,Z277⟩,⟨(R u32 Z1430 32),(R (R Z6719 u4 4) u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z7270,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3225⟩,⟨⟨(R u11 (R u3 Z521 3) 11),Z5801,(R u11 (R u3 Z521 3) 11),(R u11 (R u3 Z521 3) 11)⟩,⟨(R u96 Z1600 96),(R (R Z6827 u4 4) u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),Z7504,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3619⟩,⟨⟨Z777,(R Z6122 u7 7),Z777,Z777⟩,⟨(R Z1866 u68 68),(R (R Z6989 u89 89) u122 122),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7696 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z4875⟩,⟨⟨Z1142,Z6466,Z1142,Z1142⟩,⟨(R u112 Z2061 112),(R (R Z7128 u7 7) u35 35),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2999,Z5184⟩⟩,⟨⟨⟨Z330,Z5646,Z330,Z330⟩,⟨Z1476,(R (R (R Z6741 u4 4) u7 7) u68 68),Z1476,Z1476⟩,⟨(R u112 Z2287 112),(R Z7408 u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3261⟩,⟨⟨Z628,Z5869,Z628,Z628⟩,⟨(R u32 Z1642 32),(R (R Z6846 u4 4) u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),Z7530,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3827⟩,⟨⟨Z926,Z6178,Z926,Z926⟩,⟨Z1920,(R Z7038 u7 7),Z1920,Z1920⟩,⟨(R u118 Z2769 118),(R Z7735 u35 35),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z5007⟩,⟨⟨(R u32 Z1210 32),(R Z6508 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2113,(R Z7150 u7 7),Z2113,Z2113⟩,Z3044,Z5258⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5707,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R Z1515 u89 89),(R (R Z6762 u4 4) u68 68),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2329,(R Z7440 u89 89),Z2329,Z2329⟩,Z3341⟩,⟨⟨Z668,(R (R Z5982 u4 4) u68 68),Z668,Z668⟩,⟨(R u96 Z1658 96),(R (R Z6868 u4 4) u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),(R Z7635 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3880⟩,⟨⟨(R Z1041 u68 68),(R Z6306 u89 89),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1963,(R Z7078 u7 7),Z1963,Z1963⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7767 u122 122),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5069⟩,⟨⟨Z1255,Z6564,Z1255,Z1255⟩,⟨Z2145,Z7205,Z2145,Z2145⟩,(R Z3104 u122 122),Z5306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25263 ok25263)
