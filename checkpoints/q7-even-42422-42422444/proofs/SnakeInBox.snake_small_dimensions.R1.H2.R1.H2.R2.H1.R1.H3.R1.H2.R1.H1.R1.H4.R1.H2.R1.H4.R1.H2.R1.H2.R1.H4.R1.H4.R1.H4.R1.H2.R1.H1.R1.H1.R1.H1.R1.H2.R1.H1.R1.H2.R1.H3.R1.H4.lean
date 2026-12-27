import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s33262 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9297915703657241051164) (lf 1106053) (lf 1106053)) (node (lf 11879686309) (lf 1157540562082611208) (lf 11879686309) (lf 11879686309)) (node (lf 122059751022790) (lf 9224479997138087886856) (lf 122059751022790) (lf 122059751022790)) (node (lf 16443662547) (lf 1044950572606488658) (lf 16443662547) (lf 16443662547))) (node (node (lf 918828892453732493) (lf 7822320299542938452008) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7986421815) (lf 141298384551956) (lf 7986421815) (lf 7986421815)) (node (lf 1098999269854716100) (lf 1126008767890014278) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2056315)) (node (node (lf 7895918115861830975622) (lf 9298059832039456702516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12684992669) (lf 1157540563961659428) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 1044950571801182290) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375389)) (node (node (lf 99517413531813) (lf 9298239987019668127816) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 78074452541448) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 747682210605482006) (lf 1892547) (lf 1892547)) (lf 1080983770423492698))) (node (node (node (lf 11208302727) (lf 9372080982320913285148) (lf 11208302727) (lf 11208302727)) (node (lf 12819226791) (lf 141298251169828) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 91268860657684) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618513108) (lf 9224119724561060380708) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 927837191354318991) (lf 9298275998224501112872) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1107989974287311014) (lf 141297580163094) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415315) (lf 115458251046932) (lf 135804250415315) (lf 135804250415315)) (lf 1135045111048782010)) (node (node (lf 972878685320454280) (lf 8043681236124437119030) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819226783) (lf 1157559255793827878) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 1098960780235292692) (lf 14832804045) (lf 14832804045)) (lf 3359035)) (node (node (lf 100617059377319) (lf 9298140911126400680014) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466154191170060422) (lf 882780298318872584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 7231871356900223533078) (lf 16577781959) (lf 16577781959)) (lf 7379508356586416799760))) (node (node (node (lf 39585103151113) (lf 9371900839435329765406) (lf 39585103151113) (lf 39585103151113)) (node (lf 11879702673) (lf 137449759146106) (lf 11879702673) (lf 11879702673)) (node (lf 133605361361107) (lf 107762475434052) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204444672183) (lf 9076843009546522525732) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10403111059) (lf 8855256906177794457646) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 1157562553255018518) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 91269801033766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204578889951)) (node (node (lf 1279072875734892573) (lf 9372026953419035902006) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1548465) (lf 1157540566243360838) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 1044925280483049492) (lf 17114587355) (lf 17114587355)) (lf 3424597)) (node (node (lf 57727649128457) (lf 9372081014206750490710) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906183) (lf 882790198487318536) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 9002956946363166375958) (lf 136905372803273) (lf 136905372803273)) (lf 8043492068447412797464))) (node (node (node (lf 7379454313395251101828) (lf 8043591156435308150824) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094074917) (lf 141300532887622) (lf 4094074917) (lf 4094074917)) (node (lf 64327403610181) (lf 891803995080278054) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950812216) (lf 9076843010646034153510) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47282624069655) (lf 9371909855430677545006) (lf 47282624069655) (lf 47282624069655)) (node (lf 138001528610971) (lf 141301338292306) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368537) (lf 882796795959738406) (lf 14564368537) (lf 14564368537)) (lf 3449251)) (node (node (lf 8191210140627843104918) (lf 9150566947541339553850) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46184589230149) (lf 1157559260223012968) (lf 46184589230149) (lf 46184589230149)) (node (lf 2105567) (lf 1126007667169984532) (lf 2105567) (lf 2105567)) (lf 3473785)) (node (node (lf 8560118009301034123428) (lf 141296774742024) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 7748380183268449107976) (lf 1679437) (lf 1679437)) (node (lf 138554572898476) (lf 945847191548346406) (lf 138554572898476) (lf 138554572898476)) (lf 9371765728147973521432)))) (node (node (node (node (lf 1597575) (lf 9371756723147742019612) (lf 1597575) (lf 1597575)) (node (lf 11611185293) (lf 1157559253780561928) (lf 11611185293) (lf 11611185293)) (node (lf 999913480378695822) (lf 90169484083236) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1126035163149394130) (lf 1099005862762938472) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 96216999387271) (lf 7896134297435675148328) (lf 96216999387271) (lf 96216999387271)) (node (lf 7986405415) (lf 108862456250388) (lf 7986405415) (lf 7986405415)) (node (lf 52232641470535) (lf 1099005861823414376) (lf 52232641470535) (lf 52232641470535)) (lf 69827243499579)) (node (node (lf 7896026205551422750854) (lf 9150548929844295155764) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 1157559255659610148) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 1099005861957632104) (lf 6241869901) (lf 6241869901)) (lf 3408159)) (node (node (lf 125905424130181) (lf 9372081006510169096264) (lf 125905424130181) (lf 125905424130181)) (node (lf 5771952199) (lf 747675612596191240) (lf 5771952199) (lf 5771952199)) (node (lf 16443580645) (lf 1044919786012475414) (lf 16443580645) (lf 16443580645)) (lf 7379382255796850196496))) (node (node (node (lf 13355835527) (lf 9371702681051725103134) (lf 13355835527) (lf 13355835527)) (node (lf 855780697969049742) (lf 141300398653508) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432081) (lf 127552744914964) (lf 14027432081) (lf 14027432081)) (node (lf 9298262528114529304756) (lf 9002893903664964468772) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1225023082331373585) (lf 8855419034664868462636) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1107989974220062870) (lf 1157516373765963798) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804250415255) (lf 137448483930132) (lf 135804250415255) (lf 135804250415255)) (lf 68727329235005)) (node (node (lf 120407060603027) (lf 7896134305132256542774) (lf 120407060603027) (lf 120407060603027)) (node (lf 516157) (lf 891820489163980868) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 91269800181780) (lf 14832738461) (lf 14832738461)) (lf 3473729)) (node (node (lf 127005875364007) (lf 9372062995410194464846) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1098953083653881864) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 9224119716864478986262) (lf 1908841) (lf 1908841)) (lf 8043600150440423374864))) (node (node (node (lf 84122371432581) (lf 9298275992726942973982) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174686381) (lf 88520753528854) (lf 16174686381) (lf 16174686381)) (node (lf 120410953375891) (lf 134150754500724) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204310323383) (lf 8560172046994641551398) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29139004497941) (lf 7600959373956556062766) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 91270270894118) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 127553684750440) (lf 8120901719) (lf 8120901719)) (lf 9445881521099733975230)) (node (node (lf 990895282853224602) (lf 8855337977568157040698) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515681) (lf 1157559257941311558) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 882796790993436692) (lf 14967038111) (lf 14967038111)) (lf 3440993)) (node (node (lf 92919941079177) (lf 9298276025712291807322) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 1098962980601495560) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 9224470997635414523926) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 7895963151853741735960))) (node (node (node (lf 86321394720901) (lf 7379517376979811090472) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987297813) (lf 141302814589032) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 1107976777194455078) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554777) (lf 9076743947946906239044) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118207768879251) (lf 9371927869829187059758) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074925) (lf 141302814687336) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 1098969578073915430) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 270365) (lf 9298276008120105762874) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 1157562559563251828) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105565) (lf 1107994367903711252) (lf 2105565) (lf 2105565)) (lf 3416479)) (node (node (lf 8560118009301034107016) (lf 1157507576733286408) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724033677) (lf 8560172030501967134728) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583948847) (lf 1125991176643493926) (lf 7583948847) (lf 7583948847)) (lf 8855419023669752184856)))) (node (node (node (node (lf 11074084997) (lf 8043708243428550230044) (lf 11074084997) (lf 11074084997)) (node (lf 1417357) (lf 10805690508) (lf 1417357) (lf 1417357)) (node (lf 5436448841) (lf 115458251522130) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 1126034057596977268) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113811198713999) (lf 9371873823335123632168) (lf 113811198713999) (lf 113811198713999)) (node (lf 101717107859607) (lf 127554154201108) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 1126034056657453172) (lf 47834326425623) (lf 47834326425623)) (lf 69277487677498)) (node (node (lf 84628054252200188107210760) (lf 9298239976024551850036) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 1157532867514368038) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 1126035156303298678) (lf 6241820701) (lf 6241820701)) (lf 3424553)) (node (node (lf 1026919682362613892) (lf 9372081008709192351820) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 113812943986823) (lf 1044913188003184648) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876165) (lf 6125057705276382412822) (lf 1876165) (lf 1876165)) (lf 7895918111459421437968))) (node (node (node (lf 7305658333200028598407) (lf 6715425577628246376478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703017) (lf 127552744914977) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 738672811656380438) (lf 1728595) (lf 1728595)) (node (lf 69827109511223) (lf 8560181053094384680996) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97316511015053) (lf 9298276000423524368428) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639465) (lf 945844442500841494) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 882787999866716182) (lf 135804116164807) (lf 135804116164807)) (lf 16980599029)) (node (node (lf 120409073868947) (lf 9371900852629469298742) (lf 120409073868947) (lf 120409073868947)) (node (lf 466993) (lf 1044942876494856260) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 127553684439060) (lf 8523604059) (lf 8523604059)) (lf 3375433)) (node (node (lf 1035927981531652230) (lf 9372062998708729348180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485877768) (lf 6124994647185017716744) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 9002893895968383074326) (lf 66527500509225) (lf 66527500509225)) (lf 9371846788543219826704))) (node (node (node (lf 110511187370117) (lf 9297933724652820332584) (lf 110511187370117) (lf 110511187370117)) (node (lf 8855234388183685070992) (lf 17248239758) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8929206032956583854226) (lf 882795696313892900) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9372063017957968363702) (lf 7748524314949199642662) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 28589181566997) (lf 7896134300734210031662) (lf 28589181566997) (lf 28589181566997)) (node (lf 1531963) (lf 107762945310788) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 747687707626749988) (lf 8120901705) (lf 8120901705)) (lf 1056895)) (node (node (lf 10551960982613844549654) (lf 7896134307331279798330) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 2105505) (lf 1044950573076250706) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 1098969576328445972) (lf 778329) (lf 778329)) (lf 3441009)) (node (node (lf 101716168335497) (lf 9372063014101892137072) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769540) (lf 7231862342004387381256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579047833768) (lf 891802896508174372) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 7379508360984463310872))) (node (node (node (lf 112711552868493) (lf 9371765736944066543656) (lf 112711552868493) (lf 112711552868493)) (node (lf 103366442524836) (lf 141303754113142) (lf 103366442524836) (lf 103366442524836)) (node (lf 134704470319301) (lf 1044942875085570116) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775325369) (lf 9224480030123436720196) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118209782161559) (lf 9298276001523035996206) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107741) (lf 141303619993716) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 1044942875219787844) (lf 138003542139091) (lf 138003542139091)) (lf 3457297)) (node (node (lf 1319069) (lf 8855365006862502707272) (lf 1319069) (lf 1319069)) (node (lf 117111478853765) (lf 738667313829806088) (lf 117111478853765) (lf 117111478853765)) (node (lf 1777825) (lf 1108000964973576212) (lf 1777825) (lf 1777825)) (lf 878301994975412276)) (node (node (lf 1425580) (lf 747686057956655112) (lf 1425580) (lf 1425580)) (node (lf 13758931085) (lf 9076689871766028861448) (lf 13758931085) (lf 13758931085)) (node (lf 8456355886) (lf 1098986071553638468) (lf 8456355886) (lf 8456355886)) (lf 9298275989428408090648)))) (node (node (node (node (lf 13221798021) (lf 9150566931048665137180) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 88520753512470) (lf 3288719399) (lf 3288719399)) (node (lf 5436416017) (lf 137448484077690) (lf 5436416017) (lf 5436416017)) (node (lf 136905641320661) (lf 7748380198661611896868) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113811198828687) (lf 9298140890235679752232) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322663) (lf 141303753916436) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 90169483231252) (lf 65426780905495) (lf 65426780905495)) (lf 140204578660539)) (node (node (lf 828750302635278472) (lf 9372080995515052818484) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114325179) (lf 1157540564095877158) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 882787994900283412) (lf 14832853205) (lf 14832853205)) (lf 3506477)) (node (node (lf 29689901285415) (lf 9298122896727891165262) (lf 29689901285415) (lf 29689901285415)) (node (lf 127007486173319) (lf 675614712372822024) (lf 127007486173319) (lf 127007486173319)) (node (lf 15369543845) (lf 8560027923010472411158) (lf 15369543845) (lf 15369543845)) (lf 7895963147455695224848))) (node (node (node (lf 40134926016521) (lf 8855256897381701435422) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703081) (lf 134151224262772) (lf 7583703081) (lf 7583703081)) (node (lf 6040502355) (lf 1044917586318131222) (lf 6040502355) (lf 6040502355)) (node (lf 69277286588470) (lf 8560235096289913225252) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 7674566190327676371080) (lf 7379517380278345973806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639513) (lf 1157559254720086038) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068439) (lf 1098960781980893206) (lf 135804653068439) (lf 135804653068439)) (lf 16980549821)) (node (node (lf 981886983818403986) (lf 8855419040162426601526) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564849) (lf 1107993271278157892) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 747687700647411732) (lf 6375989279) (lf 6375989279)) (lf 3391821)) (node (node (lf 57727112241161) (lf 9371927891819419615318) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 9076473698983914684424) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 8560181045397803286550) (lf 132506789404873) (lf 132506789404873)) (lf 7379400274593406222360))) (node (node (node (lf 110512261177481) (lf 9297942731852075089960) (lf 110512261177481) (lf 110512261177481)) (node (lf 475188) (lf 141298385403942) (lf 475188) (lf 475188)) (node (lf 51132995624981) (lf 1098968478428069924) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372058511608756486326) (lf 9002956955159259398182) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650343447) (lf 9298086850338686091310) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845873339) (lf 108862456938566) (lf 16845873339) (lf 16845873339)) (node (lf 16711885015) (lf 1044925283033743396) (lf 16711885015) (lf 16711885015)) (lf 2105597)) (node (node (lf 122606218076311) (lf 8043744288718243676218) (lf 122606218076311) (lf 122606218076311)) (node (lf 1728707) (lf 1108000967859552338) (lf 1728707) (lf 1728707)) (node (lf 106390194915959185433296928) (lf 945863679390810132) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375481)) (node (node (lf 128104447385737) (lf 88520753422358) (lf 128104447385737) (lf 128104447385737)) (node (lf 6107553869) (lf 9002749773083725561864) (lf 6107553869) (lf 6107553869)) (node (lf 16980222125) (lf 1107975678622351396) (lf 16980222125) (lf 16980222125)) (lf 7379517368183718068248))) (node (node (node (lf 112711552966797) (lf 9150422822457658785832) (lf 112711552966797) (lf 112711552966797)) (node (lf 134153036538020) (lf 141297310679060) (lf 134153036538020) (lf 134153036538020)) (node (lf 990910679573217476) (lf 945864782794866758) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445854497302812360920) (lf 9224416980828165046342) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 118208171532423) (lf 7896026217641687826484) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091067) (lf 747687708901818404) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 945864782929084486) (lf 122610245066907) (lf 122610245066907)) (lf 3424537)) (node (node (lf 28590255439909) (lf 9371909869724328706120) (lf 28590255439909) (lf 28590255439909)) (node (lf 7822338331541218279556) (lf 1044912088491556872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 1126027458379579412) (lf 1892581) (lf 1892581)) (lf 1135020368882270286)) (node (node (lf 1351112876781576228) (lf 1157532865501102088) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 5436465223) (lf 9076743914961557405704) (lf 5436465223) (lf 5436465223)) (node (lf 16175145137) (lf 1044943975536721990) (lf 16175145137) (lf 16175145137)) (lf 9371657643955939688476))))) (node (node (node (node (node (lf 1204357) (lf 9371702679952213475356) (lf 1204357) (lf 1204357)) (node (lf 11879686285) (lf 1044923633363648520) (lf 11879686285) (lf 11879686285)) (node (lf 999913480378695822) (lf 9530605588) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846348531) (lf 1098993768135032914) (lf 16846348531) (lf 16846348531))) (node (node (lf 918828892453707908) (lf 8855337967672552390696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228309031) (lf 107756703195156) (lf 4228309031) (lf 4228309031)) (node (lf 1761367) (lf 1044950571666964562) (lf 1761367) (lf 1761367)) (lf 69827377979483)) (node (node (lf 7896026205551489900690) (lf 9150512901047276126260) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16980091053) (lf 1044925284308811812) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967399051418) (lf 1098993767329726546) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3391773)) (node (node (lf 95119098552453) (lf 9372026963314640552008) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834058006599) (lf 675618018558132232) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 882790199426842646) (lf 1990851) (lf 1990851)) (lf 1144034165206794330))) (node (node (node (lf 13355786375) (lf 6715371534432717832222) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 91270270779430) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 107761535320084) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513076) (lf 7305793448880598712356) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 927837191354310790) (lf 9372062974519473537064) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1107989974287310998) (lf 738678859641421846) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748119) (lf 127552879132692) (lf 119311441748119) (lf 119311441748119)) (lf 1144052310303523002)) (node (node (lf 87421711769747) (lf 8855337975369133785142) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325167) (lf 1107976778603741222) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 1107967979624251412) (lf 16980353237) (lf 16980353237)) (lf 3375425)) (node (node (lf 96218610196615) (lf 9371927887421373104206) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489704943750) (lf 891787497707831304) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 7305658333195195957270) (lf 16577781927) (lf 16577781927)) (lf 9371756716550672252944))) (node (node (node (lf 92918464454791) (lf 9371909846634584522782) (lf 92918464454791) (lf 92918464454791)) (node (lf 16174686383) (lf 141304022532218) (lf 16174686383) (lf 16174686383)) (node (lf 120410819158163) (lf 108861987061830) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775440087) (lf 9224416962136467374116) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14161207443) (lf 9150404811357684154414) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 90170759266340) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 107762475450436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204578889919)) (node (node (lf 10478164998020239958036) (lf 9372062982216054931510) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1548449) (lf 1044943976006484038) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 1098968476816801812) (lf 14967070879) (lf 14967070879)) (lf 3539287)) (node (node (lf 89464347826477860678582280) (lf 9150666044325327929434) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502125705) (lf 891797397742075912) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803241) (lf 9076743922658138800150) (lf 136905372803241) (lf 136905372803241)) (lf 6641584554839210524696))) (node (node (node (lf 7379454317793297612932) (lf 9150395800859894513704) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3557072917) (lf 115459526606930) (lf 3557072917) (lf 3557072917)) (node (lf 64327672045637) (lf 945847190608822310) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445145505848) (lf 9224416963235979001894) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47282624118807) (lf 8855419035764380090414) (lf 47282624118807) (lf 47282624118807)) (node (lf 16845856923) (lf 127553684439073) (lf 16845856923) (lf 16845856923)) (node (lf 16711885001) (lf 891803995214495782) (lf 16711885001) (lf 16711885001)) (lf 3482023)) (node (node (lf 8191210140627843104910) (lf 9150666026733141884986) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5100863557) (lf 1157560359734657128) (lf 5100863557) (lf 5100863557)) (node (lf 1826977) (lf 945864778902454292) (lf 1826977) (lf 1826977)) (lf 3506553)) (node (node (lf 8560081976655523119240) (lf 88519813005320) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5436448837) (lf 8560036922513145774088) (lf 5436448837) (lf 5436448837)) (node (lf 138553767592108) (lf 1044926383350677542) (lf 138553767592108) (lf 138553767592108)) (lf 7822320290746845429784)))) (node (node (node (node (lf 1597587) (lf 7379517370382741323804) (lf 1597587) (lf 1597587)) (node (lf 1417381) (lf 1157560353292206088) (lf 1417381) (lf 1417381)) (node (lf 122059683840142) (lf 91268995711014) (lf 122059683840142) (lf 122059683840142)) (node (lf 2007157) (lf 1108013062017695848) (lf 2007157) (lf 2007157))) (node (node (lf 113809185431687) (lf 8043708250025619996712) (lf 113809185431687) (lf 113809185431687)) (node (lf 7986405399) (lf 141300532297748) (lf 7986405399) (lf 7986405399)) (node (lf 65427317907539) (lf 1108013061078171752) (lf 65427317907539) (lf 65427317907539)) (lf 69277555056730)) (node (node (lf 1253401) (lf 8855419039062914973748) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 1157560355171254308) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 1108013061212389480) (lf 8389369947) (lf 8389369947)) (lf 3440927)) (node (node (lf 99517413499013) (lf 9371900864724097204300) (lf 99517413499013) (lf 99517413499013)) (node (lf 5772001351) (lf 882783601417551880) (lf 5772001351) (lf 5772001351)) (node (lf 15638241477) (lf 1098962981541019670) (lf 15638241477) (lf 15638241477)) (lf 7895891089861657165840))) (node (node (node (lf 11208417415) (lf 9371720695450234617886) (lf 11208417415) (lf 11208417415)) (node (lf 3288719405) (lf 108862456823878) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 134149814779924) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040562678857908) (lf 9076680879959936892964) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10035389090458612408328) (lf 9150566939844758159404) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 3825655849) (lf 882794047717539862) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631495) (lf 84672462831638) (lf 122609976631495) (lf 122609976631495)) (lf 14020102025499227619420)) (node (node (lf 120409073885339) (lf 8855364996966898057270) (lf 120409073885339) (lf 120409073885339)) (node (lf 516153) (lf 1157533969039278148) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 107762474844180) (lf 16980353181) (lf 16980353181)) (lf 3506497)) (node (node (lf 819750800968704134) (lf 9372081009808703979598) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 40136939708425) (lf 1107960283042840584) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 7305793441184017317910) (lf 66528037642313) (lf 66528037642313)) (lf 9371765723749927010320))) (node (node (node (lf 92918464454789) (lf 9372062969021915398174) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879653521) (lf 141297311662102) (lf 11879653521) (lf 11879653521)) (node (lf 8929206034056162730178) (lf 135250266128502) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204310192311) (lf 9002893904764476096550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190542357) (lf 8855337970971087274030) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 91269800927270) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 134150754517108) (lf 5973385289) (lf 5973385289)) (lf 1153061709118423230)) (node (node (lf 990895282853224588) (lf 9150485882748046737466) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105529) (lf 1157560357452955718) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 891803990382395412) (lf 17114587343) (lf 17114587343)) (lf 3514795)) (node (node (lf 128104447402149) (lf 9372063002007264231514) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 1107970179856252936) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063144) (lf 9224480004834669281302) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 8043537104443686584344))) (node (node (node (lf 95117487743109) (lf 7896026211044618059816) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593222676) (lf 134151224279156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771155) (lf 1125991175703969830) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554745) (lf 9003056050843736145988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100615985504407) (lf 9150666020136072118318) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107765) (lf 134150754304033) (lf 8389107765) (lf 8389107765)) (node (lf 6376087635) (lf 1107976777328672806) (lf 6376087635) (lf 6376087635)) (lf 3375377)) (node (node (lf 270361) (lf 9372062984415078187066) (lf 270361) (lf 270361)) (node (lf 125907840344261) (lf 1157562559697469558) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810593) (lf 1126008766681628692) (lf 1810593) (lf 1810593)) (lf 3506557)) (node (node (lf 12550791341) (lf 88521021915144) (lf 12550791341) (lf 12550791341)) (node (lf 14027432077) (lf 9076680864566774104072) (lf 14027432077) (lf 14027432077)) (node (lf 8523472943) (lf 891820488694218820) (lf 8523472943) (lf 8523472943)) (lf 9150566928849641881624)))) (node (node (node (node (lf 13221568645) (lf 8043744272225569259548) (lf 13221568645) (lf 13221568645)) (node (lf 11611185293) (lf 17248141452) (lf 11611185293) (lf 11611185293)) (node (lf 7583965261) (lf 127552879427688) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 1126035157108605046) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938911367) (lf 9371900844932887904296) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669479) (lf 141302814277652) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 1126035156169080950) (lf 65426781003799) (lf 65426781003799)) (lf 140204713140411)) (node (node (lf 84628054252200188107194376) (lf 9372026952319524274228) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 891803996489564198) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 84672461848596) (lf 8389369933) (lf 8389369933)) (lf 3522857)) (node (node (lf 1026919682631049348) (lf 8043744299713359953998) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127008023060679) (lf 1098956383531728904) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876133) (lf 7231862349700968775702) (lf 1876133) (lf 1876133)) (lf 9371657637358869921808))) (node (node (node (lf 1122313) (lf 7896017198347805163550) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 127554154496104) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 747680010911137814) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440148023) (lf 9002902910864219226148) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697059469) (lf 9372080991117006307372) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639449) (lf 1157540563022135318) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 891795199121473558) (lf 118211661586583) (lf 118211661586583)) (lf 139105067245789)) (node (node (lf 837756402579759250) (lf 8855401025763917086774) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 96718788214909369626001440) (lf 1157552660737228868) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 134150754304020) (lf 6376087583) (lf 6376087583)) (lf 3424585)) (node (node (lf 1384489) (lf 9372081013107238862932) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 7231799291609604079624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 61579698176040) (lf 9076680872263355498518) (lf 61579698176040) (lf 61579698176040)) (lf 9372026932528314974224))) (node (node (node (lf 110512261111941) (lf 7379481348182792060968) (lf 110512261111941) (lf 110512261111941)) (node (lf 3959873589) (lf 90170759168036) (lf 3959873589) (lf 3959873589)) (node (lf 8929206034056095482002) (lf 891802895568650276) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9372063017957968232630) (lf 9002902911963730853926) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 46182978224149) (lf 8043708253324154880046) (lf 46182978224149) (lf 46182978224149)) (node (lf 8254890043) (lf 107762475343940) (lf 8254890043) (lf 8254890043)) (node (lf 8120901657) (lf 882795696448110628) (lf 8120901657) (lf 8120901657)) (lf 1056893)) (node (node (lf 1288081174635479071) (lf 8043708259921224646714) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 9445588753034933305504) (lf 1157552661676752978) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 1107976775717404692) (lf 778321) (lf 778321)) (lf 3457393)) (node (node (lf 128105521160359) (lf 9372081028500401651824) (lf 128105521160359) (lf 128105521160359)) (node (lf 7969930299079227113608) (lf 7305649318299359805448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052578913616040) (lf 945846092036718628) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 7822230218754297856024))) (node (node (node (lf 95118293049477) (lf 7379535391378320605224) (lf 95118293049477) (lf 95118293049477)) (node (lf 1098981675520925860) (lf 137449759162490) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 1098986070614114372) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641238745) (lf 8560235114981610897478) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100615985488019) (lf 9372062977818008420398) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107381) (lf 135250736005238) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 1098986070748332100) (lf 121510733439131) (lf 121510733439131)) (lf 3490065)) (node (node (lf 1319065) (lf 9150512912042392404040) (lf 1319065) (lf 1319065)) (node (lf 117111747289221) (lf 747674513084563464) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105553) (lf 1126015363751493652) (lf 2105553) (lf 2105553)) (lf 963877534855512118)) (node (node (lf 1523884) (lf 747672313591545864) (lf 1523884) (lf 1523884)) (node (lf 14832738445) (lf 9224263824355973709832) (lf 14832738445) (lf 14832738445)) (node (lf 1974385) (lf 1107993270808395844) (lf 1974385) (lf 1974385)) (lf 9372080980121890029592)))) (node (node (node (node (lf 882795696314450053) (lf 9298239962830412316700) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 4228243495) (lf 10805788812) (lf 4228243495) (lf 4228243495)) (node (lf 7583965201) (lf 82472767504404) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576181) (lf 8560036937906308562980) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 783713206245908614) (lf 9371927866530652176424) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802505322647) (lf 137449758998548) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151126) (lf 91268994875412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1144052860663513306)) (node (node (lf 972865490711134344) (lf 8043618185729653817398) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819292335) (lf 1044926383820439590) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 891795194289242132) (lf 14832853197) (lf 14832853197)) (lf 3391797)) (node (node (lf 3087335463) (lf 9371909873022863589454) (lf 3087335463) (lf 3087335463)) (node (lf 8486466157489772093634) (lf 84671522308104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577798375) (lf 9002749780780306956310) (lf 16577798375) (lf 16577798375)) (lf 9371702673355143708688))) (node (node (node (lf 40134926082057) (lf 7896107270340352737310) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 141303619879028) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 1107967981101432854) (lf 120410953392339) (lf 120410953392339)) (node (lf 65978684325942) (lf 9002956954059747770404) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 7674638256168252850316) (lf 7600878309163263246382) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 1107974029086474262) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1107967981235650582) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513900345000124)) (node (node (lf 981886983952621714) (lf 9298140897932261146678) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564833) (lf 1157560357318737988) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 882795691481792532) (lf 8523603999) (lf 8523603999)) (lf 3440973)) (node (node (lf 57727649128485) (lf 9150666042126304673878) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 9224047651573859532808) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 9002902903167637831702) (lf 128108608430249) (lf 128108608430249)) (lf 6198817661073102192664))) (node (node (node (lf 110512261243017) (lf 9371729708147047514152) (lf 110512261243017) (lf 110512261243017)) (node (lf 475190) (lf 107762945212484) (lf 475190) (lf 475190)) (node (lf 64327135158341) (lf 1107975677682827300) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 9076743931454231822374) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 9150539919346505515054) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393243) (lf 108861986971718) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384921) (lf 1098968478562287652) (lf 14564384921) (lf 14564384921)) (lf 2105593)) (node (node (lf 105014032031887) (lf 9298122885732774887482) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 1157560358258262098) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 1044942872669356052) (lf 1827037) (lf 1827037)) (lf 3408249)) (node (node (lf 128104984289417) (lf 88520082391048) (lf 128104984289417) (lf 128104984289417)) (node (lf 647245) (lf 9076536749378697986056) (lf 647245) (lf 647245)) (node (lf 138554573095116) (lf 1125990077131866148) (lf 138554573095116) (lf 138554573095116)) (lf 7896026202248525037592))) (node (node (node (lf 774704907479523460) (lf 9297996775047603634216) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1098981675520925860) (lf 10805788692) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716114) (lf 1044943974597197894) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445854497302812229816) (lf 9003056058540317540434) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118209782210711) (lf 9150404814656219037748) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 882795697723179044) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855771) (lf 1044943974731415622) (lf 138003407855771) (lf 138003407855771)) (lf 3473689)) (node (node (lf 2953117733) (lf 9150566955237920948296) (lf 2953117733) (lf 2953117733)) (node (lf 8412634141899923931268) (lf 1098955284020101128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 1126034055449444372) (lf 1990885) (lf 1990885)) (lf 1144027568137027662)) (node (node (lf 164930771091501) (lf 891801246032773128) (lf 164930771091501) (lf 164930771091501)) (node (lf 647239) (lf 9003056017858387312648) (lf 647239) (lf 647239)) (node (lf 1153054011328954544) (lf 1098987171065266246) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 6641584557038233780252))))) (node (node (node (node (node (lf 1597573) (lf 6715425576528734748700) (lf 1597573) (lf 1597573)) (node (lf 1450157) (lf 1157552656710696968) (lf 1450157) (lf 1450157)) (node (lf 114363102445710) (lf 82472902688790) (lf 114363102445710) (lf 114363102445710)) (node (lf 16577880275) (lf 1108000967389790290) (lf 16577880275) (lf 16577880275))) (node (node (lf 7527046286980976582788) (lf 9150485872852442087464) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7986470967) (lf 107762944606228) (lf 7986470967) (lf 7986470967)) (node (lf 48934106587207) (lf 1098993767195508818) (lf 48934106587207) (lf 48934106587207)) (lf 69827377979451)) (node (node (lf 7896026202252887867526) (lf 8855392017465150701620) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228341815) (lf 1157552658589745188) (lf 4228341815) (lf 4228341815)) (node (lf 1126020867820241050) (lf 1108000966584483922) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3490077)) (node (node (lf 125905692598437) (lf 9298276015816687157320) (lf 125905692598437) (lf 125905692598437)) (node (lf 47284235075655) (lf 84671925911560) (lf 47284235075655) (lf 47284235075655)) (node (lf 133056343867586) (lf 891797398681600022) (lf 133056343867586) (lf 133056343867586)) (lf 1144046259834699888))) (node (node (node (lf 10134610055) (lf 7379454321087469649950) (lf 10134610055) (lf 10134610055)) (node (lf 12819226767) (lf 141298385387558) (lf 12819226767) (lf 12819226767)) (node (lf 14027432137) (lf 108861046964244) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618382004) (lf 7748515306650433257508) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1187857) (lf 9372080988917983051816) (lf 1187857) (lf 1187857)) (node (lf 1107986675685179542) (lf 1157515274254319638) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804250415303) (lf 134149948997652) (lf 135804250415303) (lf 135804250415303)) (lf 2072701)) (node (node (lf 120407194837147) (lf 9150485880549023481910) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325151) (lf 1157560355305472038) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 1125982378402168852) (lf 14832803997) (lf 14832803997)) (lf 3408193)) (node (node (lf 127005875314855) (lf 9150666037728258162766) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 945830694041583624) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 7748380190965030502422) (lf 15503777959) (lf 15503777959)) (lf 7379517363785671557136))) (node (node (node (lf 110510650499207) (lf 9150566932148176764958) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686313) (lf 10805690388) (lf 11879686313) (lf 11879686313)) (node (lf 133604958691475) (lf 115459056828498) (lf 133604958691475) (lf 133604958691475)) (node (lf 135805995245751) (lf 9076897052742051069988) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14161240211) (lf 9297978763947629002798) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 141298251284516) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 108861987078214) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204578693311)) (node (node (lf 103914386186381) (lf 9372080996614564446262) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105533) (lf 1157552660871446598) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 1107975676205760532) (lf 14967038159) (lf 14967038159)) (lf 3359067)) (node (node (lf 97318121824421) (lf 9298239996915272777818) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 945840593270620168) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 9076843001849941131286) (lf 132506789159081) (lf 132506789159081)) (lf 6715371531134182948888))) (node (node (node (lf 7379454317793767399558) (lf 9297969753449839362088) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7852171301) (lf 141301338194002) (lf 7852171301) (lf 7852171301)) (node (lf 64327135043605) (lf 1044926382411153446) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955257345633878072) (lf 9076689904751377694788) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87421443301523) (lf 9150566940944269787182) (lf 87421443301523) (lf 87421443301523)) (node (lf 1126004373065261210) (lf 127554154610792) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 945847190743040038) (lf 14564270233) (lf 14564270233)) (lf 3514795)) (node (node (lf 8191210140627843072142) (lf 9298239979323086733370) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5637734469) (lf 1157562558757945448) (lf 5637734469) (lf 5637734469)) (node (lf 1810649) (lf 1044943972181000212) (lf 1810649) (lf 1810649)) (lf 3375485)) (node (node (lf 8560118005452542083208) (lf 141296371138568) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1495245659191222340) (lf 9076545756577952743432) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 8523751503) (lf 1098969578879221798) (lf 8523751503) (lf 8523751503)) (lf 7896107267041817853976)))) (node (node (node (node (lf 106662426886276) (lf 9150404801462079504412) (lf 106662426886276) (lf 106662426886276)) (node (lf 12684992653) (lf 1125988426656464904) (lf 12684992653) (lf 12684992653)) (node (lf 5436465225) (lf 107761670127684) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 1126027460527210600) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96217938927759) (lf 8855364989270316662824) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633159703) (lf 115459526115348) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 1126027459587686504) (lf 52232641470487) (lf 52232641470487)) (lf 69277555056698)) (node (node (lf 13745439023113) (lf 9150566944242804670516) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 1157562554194542628) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 1108019658282156148) (lf 6241869853) (lf 6241869853)) (lf 3490079)) (node (node (lf 1026919682631073957) (lf 9372026965513663807564) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 118211393167559) (lf 891790800672309256) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241445) (lf 1107970180795777046) (lf 15638241445) (lf 15638241445)) (lf 7379400270195359711248))) (node (node (node (lf 13355901063) (lf 7600842271570151194654) (lf 13355901063) (lf 13355901063)) (node (lf 3288719377) (lf 115459526590546) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 135249326424084) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 9224254832549881741348) (lf 2023543) (lf 2023543))) (node (node (lf 10035389090458612408328) (lf 9298239971626505338924) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 3825655833) (lf 891801246972297238) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068499) (lf 738672811790598166) (lf 135804653068499) (lf 135804653068499)) (lf 114852675792889672658288700)) (node (node (lf 102815008776339) (lf 9150512902146787754038) (lf 102815008776339) (lf 102815008776339)) (node (lf 516145) (lf 945863684692525124) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 108861986488340) (lf 6376087639) (lf 6376087639)) (lf 3522881)) (node (node (lf 1035923583082487942) (lf 9371909876321398472788) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729259986953) (lf 1125974681820758024) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 7748515298953851863062) (lf 66528037642281) (lf 66528037642281)) (lf 7822320286348798918672))) (node (node (node (lf 110510650499205) (lf 9372080983420424912926) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174686377) (lf 10805788814) (lf 16174686377) (lf 16174686377)) (node (lf 8043744303020015894674) (lf 137449289384058) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 135805189939383) (lf 9076680881059448520742) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801155093) (lf 9298059828740921819182) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 141298385502246) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 135250266144886) (lf 8120901717) (lf 8120901717)) (lf 1153061708849987774)) (node (node (lf 1302559) (lf 9298059835337991585850) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 1126008769299300422) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 945847186716147732) (lf 14966972575) (lf 14966972575)) (lf 3539297)) (node (node (lf 97318121824393) (lf 9372081016405773746266) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595131529) (lf 1125984578365767688) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 747687708432056356) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 9297915701458217795608))) (node (node (node (lf 95118293082253) (lf 8855256902879259574312) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025317) (lf 141303619895412) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330785989) (lf 891820487754694724) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775456473) (lf 9076843027138708570180) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118208171548823) (lf 9298239972726016966702) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094009373) (lf 134151224377460) (lf 4094009373) (lf 4094009373)) (node (lf 8255135827) (lf 1125991175838187558) (lf 8255135827) (lf 8255135827)) (lf 3408145)) (node (node (lf 270353) (lf 9372080998813587701818) (lf 270353) (lf 270353)) (node (lf 112713432342661) (lf 76974940913672) (lf 112713432342661) (lf 112713432342661)) (node (lf 1777873) (lf 1044950569250865172) (lf 1777873) (lf 1777873)) (lf 3383707)) (node (node (lf 12483674284) (lf 738678858701897736) (lf 12483674284) (lf 12483674284)) (node (lf 14832738501) (lf 9224254817156718952456) (lf 14832738501) (lf 14832738501)) (node (lf 8456634446) (lf 945863684222763076) (lf 8456634446) (lf 8456634446)) (lf 9298239960631389061144)))) (node (node (node (node (lf 11074117765) (lf 9371909845535072895004) (lf 11074117765) (lf 11074117765)) (node (lf 12684992653) (lf 10805674004) (lf 12684992653) (lf 12684992653)) (node (lf 5436448785) (lf 134149949194356) (lf 5436448785) (lf 5436448785)) (node (lf 68177774944308) (lf 7231871364596804927524) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 113810124955783) (lf 8855419032465845207080) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802102669463) (lf 134151224066068) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427317907527) (lf 82472901722132) (lf 65427317907527) (lf 65427317907527)) (lf 139105067229371)) (node (node (lf 101715094462601) (lf 9298276004821570879540) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325103) (lf 1157533967026012198) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 738672804676943892) (lf 6241755165) (lf 6241755165)) (lf 3391789)) (node (node (lf 1368103) (lf 8855401038958056620110) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 1107963582786486280) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 7305649325995941199894) (lf 16443547845) (lf 16443547845)) (lf 6715371526736136437776))) (node (node (node (lf 22541666230281) (lf 9371756724247253647390) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703085) (lf 127552745119848) (lf 7583703085) (lf 7583703085)) (node (lf 5772050515) (lf 891795198987255830) (lf 5772050515) (lf 5772050515)) (node (lf 69826975031351) (lf 9076689887159191650340) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316510998665) (lf 9150395804158429397038) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639541) (lf 1044923634303172630) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 945838394650017814) (lf 135804116164759) (lf 135804116164759)) (lf 16980599005)) (node (node (lf 981871590655615122) (lf 9150548930943806783542) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564861) (lf 1098986072023400516) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 135250265948180) (lf 8523604055) (lf 8523604055)) (lf 3457353)) (node (node (lf 22542605918217) (lf 9150566962934502342742) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 7748308125674411048968) (lf 114912455614661) (lf 114912455614661)) (node (lf 65977744687144) (lf 9224254824853300346902) (lf 65977744687144) (lf 65977744687144)) (lf 9372062961325334003728))) (node (node (node (lf 92919001391241) (lf 8043564134837543878696) (lf 92919001391241) (lf 92919001391241)) (node (lf 3892756532) (lf 141298251186212) (lf 3892756532) (lf 3892756532)) (node (lf 1744981) (lf 945846091097194532) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 9224263840848648126502) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46182978256917) (lf 8855364992568851546158) (lf 46182978256917) (lf 46182978256917)) (node (lf 1414197357364871227) (lf 141300398768196) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564384981) (lf 891802895702868004) (lf 14564384981) (lf 14564384981)) (lf 1056889)) (node (node (lf 10551960982613844549654) (lf 9298086856935755857978) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1614019) (lf 1098993768604794962) (lf 1614019) (lf 1614019)) (node (lf 761937) (lf 1125991174495322132) (lf 761937) (lf 761937)) (lf 3482023)) (node (node (lf 128104447402121) (lf 9372081032898448162936) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 7748371176069194350600) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980517069) (lf 1044925283839049764) (lf 16980517069) (lf 16980517069)) (lf 7896017195049270280216))) (node (node (node (lf 112710479093893) (lf 8043618178033072422952) (lf 112710479093893) (lf 112710479093893)) (node (lf 134153036562613) (lf 141304022548602) (lf 134153036562613) (lf 134153036562613)) (node (lf 134705007206597) (lf 1107993269868871748) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238713) (lf 9076743949046417866822) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 118208171532435) (lf 9372080992216517935150) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685107373) (lf 141303754211446) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139035) (lf 1107993270003089476) (lf 138003542139035) (lf 138003542139035)) (lf 3522833)) (node (node (lf 1319057) (lf 9371873840927309676616) (lf 1319057) (lf 1319057)) (node (lf 125908377182341) (lf 882782501905924104) (lf 125908377182341) (lf 125908377182341)) (node (lf 1712289) (lf 1099005860212703252) (lf 1712289) (lf 1712289)) (lf 1144021519950659638)) (node (node (lf 1523886) (lf 1157516372826439688) (lf 1523886) (lf 1523886)) (node (lf 990906280989720716) (lf 8560235080896750436360) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7584161841) (lf 1126007669317910596) (lf 7584161841) (lf 7584161841)) (lf 7379409283991684235292)))) (node (node (node (node (lf 9597689991) (lf 9372026939125384740892) (lf 9597689991) (lf 9597689991)) (node (lf 11879702695) (lf 17248239756) (lf 11879702695) (lf 11879702695)) (node (lf 14027448525) (lf 10335911956) (lf 14027448525) (lf 14027448525)) (node (lf 134706483601589) (lf 9002758795676143108132) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 927828394321764486) (lf 9298239969427482083368) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135801968320663) (lf 141304022384660) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 107761669537812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1144052860663513274)) (node (node (lf 972878685320454294) (lf 9297996782744185028662) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819292319) (lf 1157552658723962918) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 945838390622994452) (lf 16980353243) (lf 16980353243)) (lf 3359031)) (node (node (lf 3624206375) (lf 8855419053356566134862) (lf 3624206375) (lf 3624206375)) (node (lf 7896134315035445444742) (lf 738665108095533064) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257863) (lf 9076536757075279380502) (lf 15638257863) (lf 15638257863)) (lf 9371720687753653223440))) (node (node (node (lf 21991843299337) (lf 8855364983772758523934) (lf 21991843299337) (lf 21991843299337)) (node (lf 11879702701) (lf 135250735890550) (lf 11879702701) (lf 11879702701)) (node (lf 133605092925651) (lf 90170289389604) (lf 133605092925651) (lf 133605092925651)) (node (lf 69277219209270) (lf 9076743930354720194596) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 7674638256168252850312) (lf 7822239238048180518958) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 1157560354231730198) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 1125982379745165334) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089087)) (node (node (lf 1279055281669775380) (lf 9150666024534118629430) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 2105535) (lf 1157562556342026308) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 891802890870751252) (lf 14967070935) (lf 14967070935)) (lf 3490125)) (node (node (lf 57728185999397) (lf 9372026971011221946454) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 738675010411200520) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 9076689879462610255894) (lf 136904835899561) (lf 136904835899561)) (lf 6641539518842936737816))) (node (node (node (lf 6198790635083801870468) (lf 7379508369780556333096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1482805) (lf 141300398669892) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1125990076192342052) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393833) (lf 9224317884044176670758) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832447000599) (lf 9371900848231422787630) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325083) (lf 141300532985926) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 1107975677817045028) (lf 14564368585) (lf 14564368585)) (lf 2105585)) (node (node (lf 105014031999119) (lf 9371909862027747311674) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 1157562557281550418) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 1098986069003108372) (lf 1827033) (lf 1827033)) (lf 3424633)) (node (node (lf 128105521160329) (lf 141296640524296) (lf 128105521160329) (lf 128105521160329)) (node (lf 745549) (lf 9224110701968642834440) (lf 745549) (lf 745549)) (node (lf 138554573095084) (lf 882796796765044774) (lf 138554573095084) (lf 138554573095084)) (lf 8043600154838469885976))) (node (node (node (lf 918820095555379332) (lf 9371783751342576058408) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1499191) (lf 90170758299668) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109380) (lf 1098987170125742150) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302006923448) (lf 9076843034835289964626) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 118209782145159) (lf 9371765743541136310324) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058205) (lf 1157532867380150308) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967399051474) (lf 1098987170259959878) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3490073)) (node (node (lf 3489988645) (lf 9298140907827865796680) (lf 3489988645) (lf 3489988645)) (node (lf 8412670170696942895236) (lf 1107962483274858504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1126035154961088532) (lf 1876163) (lf 1876163)) (lf 1135024766928781398)) (node (node (lf 164930771066916) (lf 1157533965012746248) (lf 164930771066916) (lf 164930771066916)) (node (lf 114912858267791) (lf 9076842994153359736840) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 1107994370320023622) (lf 16577896691) (lf 16577896691)) (lf 7379454319987958022172))))) (node (node (node (node (node (lf 1204359) (lf 7379508363183486566428) (lf 1204359) (lf 1204359)) (node (lf 12684992677) (lf 1098966828892192776) (lf 12684992677) (lf 12684992677)) (node (lf 122059751022734) (lf 10335928460) (lf 122059751022734) (lf 122059751022734)) (node (lf 16846315731) (lf 1126015365899305042) (lf 16846315731) (lf 16846315731))) (node (node (lf 87420906365063) (lf 9371846801737359360040) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691307031) (lf 107760797122580) (lf 3691307031) (lf 3691307031)) (node (lf 48934106587159) (lf 1108000966450266194) (lf 48934106587159) (lf 48934106587159)) (lf 68727731871803)) (node (node (lf 7896026205551489900678) (lf 9150539922645040398388) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228341791) (lf 1098968479837356068) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967331868826) (lf 1126015365093998674) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3359007)) (node (node (lf 99517145063557) (lf 9372062992111659581512) (lf 99517145063557) (lf 99517145063557)) (node (lf 5235081287) (lf 738668413341433864) (lf 5235081287) (lf 5235081287)) (node (lf 1908965) (lf 945840594210144278) (lf 1908965) (lf 1908965)) (lf 1144052856904466556))) (node (node (node (lf 11208351879) (lf 7895963155152276619294) (lf 11208351879) (lf 11208351879)) (node (lf 105015105872015) (lf 107762945196100) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 115458116829204) (lf 16174948557) (lf 16174948557)) (node (lf 9150688575524852891828) (lf 8560172045895129923620) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1225005489071464456) (lf 9371729710346070769708) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 9076653869361651826838) (lf 747686058896179222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 135249460641812) (lf 119311441649815) (lf 119311441649815)) (lf 68727732084797)) (node (node (lf 102814874558611) (lf 9371846809433940754486) (lf 102814874558611) (lf 102814874558611)) (node (lf 9371806279240076607646) (lf 1157562554328760358) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353229) (lf 90170288537620) (lf 16980353229) (lf 16980353229)) (lf 3440961)) (node (node (lf 100617059360903) (lf 9372026966613175435342) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 1044909887320129544) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108013067185733798) (lf 8560036930209727168534) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 7896026197850478526480))) (node (node (node (lf 110512261111943) (lf 9372026940224896368670) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686289) (lf 17248141332) (lf 11879686289) (lf 11879686289)) (node (lf 133605361377491) (lf 127553684734056) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310323415) (lf 7748515307749944885286) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 115459056910483) (lf 8043618181331607306286) (lf 115459056910483) (lf 115459056910483)) (node (lf 16711622837) (lf 91269800181793) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 115459056844882) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310257855)) (node (node (lf 121506572230797) (lf 8043681238323460374586) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515697) (lf 1098987171535028294) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 1125990074983677972) (lf 17114587351) (lf 17114587351)) (lf 3408225)) (node (node (lf 101716168335525) (lf 9372026973210245202010) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 1044919785072951304) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 9076897045045469675542) (lf 136904835670185) (lf 136904835670185)) (lf 7379454317788934766616))) (node (node (node (lf 7379454317793767399556) (lf 9371756729744811786280) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7852171285) (lf 127554154512488) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400518164) (lf 1098969577939697702) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775554793) (lf 8560235113882099269700) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100615582834835) (lf 9298140893534214635566) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124077) (lf 127553684643944) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 1044926382545371174) (lf 16711884953) (lf 16711884953)) (lf 3547567)) (node (node (lf 270367) (lf 9372026955618059157562) (lf 270367) (lf 270367)) (node (lf 5637767237) (lf 1157560360539963508) (lf 5637767237) (lf 5637767237)) (node (lf 1810641) (lf 1098987168514752532) (lf 1810641) (lf 1810641)) (lf 3391869)) (node (node (lf 8560118009301034123400) (lf 725162012505718792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432133) (lf 9224119709167897591816) (lf 14027432133) (lf 14027432133)) (node (lf 8523751471) (lf 1107976778133979174) (lf 8523751471) (lf 8523751471)) (lf 8043744270026546003992)))) (node (node (node (node (lf 9463472261) (lf 9371765730346996776988) (lf 9463472261) (lf 9463472261)) (node (lf 1548461) (lf 1157562552315494408) (lf 1548461) (lf 1548461)) (node (lf 5436465169) (lf 108861181755462) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 1108019659087462516) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113810124972175) (lf 9150512894450206359592) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407757334) (lf 141301337702420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003847) (lf 1108019658147938420) (lf 65426781003847) (lf 65426781003847)) (lf 68177976049722)) (node (node (lf 84628054252200188107210772) (lf 9150666023434607001652) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341871) (lf 882796797234806822) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 1126034056791670900) (lf 6241820749) (lf 6241820749)) (lf 3522847)) (node (node (lf 1026915284316102788) (lf 9372062994310682837068) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127007486189767) (lf 945833996200853512) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007269) (lf 1125984579305291798) (lf 2007269) (lf 2007269)) (lf 7379409277394614468624))) (node (node (node (lf 13356032135) (lf 9371729702649489375262) (lf 13356032135) (lf 13356032135)) (node (lf 7583703087) (lf 141301338177618) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 137448349712404) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 7748524313849688014884) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 79724190736521) (lf 9372026947921477763116) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639543) (lf 1157533965952270358) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631447) (lf 747680011045355542) (lf 122609976631447) (lf 122609976631447)) (lf 14020102025498824769596)) (node (node (lf 120409073901723) (lf 8855392018564662329398) (lf 120409073901723) (lf 120409073901723)) (node (lf 499769) (lf 1157540566109143108) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 115459056353300) (lf 6376087631) (lf 6376087631)) (lf 3547567)) (node (node (lf 1035927981128999046) (lf 9372026969911710318676) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259970569) (lf 6051207670890045292552) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 8560172038198548529174) (lf 62129453998121) (lf 62129453998121)) (lf 7896107262643771342864))) (node (node (node (lf 92919001325701) (lf 8043555127638289121320) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174686353) (lf 10335928449) (lf 16174686353) (lf 16174686353)) (node (lf 8929188018558074372242) (lf 747687707492532260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372063017957968363734) (lf 9224254833649393369126) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 46732801187861) (lf 9371846805035894243374) (lf 46732801187861) (lf 46732801187861)) (node (lf 9150418326558640242840) (lf 107762474844193) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385241) (lf 137449289400442) (lf 5973385241) (lf 5973385241)) (lf 2105473)) (node (node (lf 1288081172622204950) (lf 9371846811632964010042) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 2105521) (lf 1157562556476244038) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 1044926379994693652) (lf 17114587295) (lf 17114587295)) (lf 3408241)) (node (node (lf 128104984289447) (lf 9298276037806919712880) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 6125057697579801018376) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 882795697253416996) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 6715425574329711493144))) (node (node (node (lf 112710479126669) (lf 9150404808059149271080) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702859460773) (lf 135250735906934) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206611) (lf 945863683283238980) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775456441) (lf 9224416979728653418564) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118207768879239) (lf 9372026949020989390894) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107757) (lf 134150754410612) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844770185298) (lf 945863683417456708) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3440913)) (node (node (lf 1319071) (lf 9371864833728054919240) (lf 1319071) (lf 1319071)) (node (lf 125908377215173) (lf 84671791693832) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105561) (lf 1098993765584617492) (lf 2105561) (lf 2105561)) (lf 963877533110681628)) (node (node (lf 12483674284) (lf 1157515273314795528) (lf 12483674284) (lf 12483674284)) (node (lf 121509793800333) (lf 8560181037701221892104) (lf 121509793800333) (lf 121509793800333)) (node (lf 7516831790) (lf 1044942876025094212) (lf 7516831790) (lf 7516831790)) (lf 9372026936926361485336)))) (node (node (node (node (lf 13221601413) (lf 8855419025868775440412) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 17248124948) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 135249460822134) (lf 7583965257) (lf 7583965257)) (node (lf 65978550091828) (lf 7305658340891777351716) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 113811198697607) (lf 9150566937645734903848) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015642742935) (lf 141303619682324) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907479) (lf 10335928340) (lf 65427317907479) (lf 65427317907479)) (lf 139105067032763)) (node (node (lf 119307280507017) (lf 9372062981116543303732) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325087) (lf 945847192018108454) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 747680004065902612) (lf 8389369885) (lf 8389369885)) (lf 3457325)) (node (node (lf 30239724216359) (lf 9150548944137946316878) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 1125977981296001032) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 7748371183765775745046) (lf 16443547813) (lf 16443547813)) (lf 7379454313390888255504))) (node (node (node (lf 40133852274697) (lf 7379517371482252951582) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 141302814572648) (lf 3288670225) (lf 3288670225)) (node (lf 6040485971) (lf 945838394515800086) (lf 6040485971) (lf 6040485971)) (node (lf 69277286588502) (lf 9224263839749136498724) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 114908697043081) (lf 9371756733043346669614) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639529) (lf 1157552657650221078) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068487) (lf 1044917586452348950) (lf 135804653068487) (lf 135804653068487)) (lf 16980549853)) (node (node (lf 981886983952629915) (lf 9371909859828724056118) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564857) (lf 1157559257807093828) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 137449289236500) (lf 6376054815) (lf 6376054815)) (lf 3539273)) (node (node (lf 57727112241189) (lf 9298140915524447191126) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125765) (lf 8559964864919107715080) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803303) (lf 7748524306153106620438) (lf 136905372803303) (lf 136905372803303)) (lf 9372080975723843518480))) (node (node (node (lf 110511187435657) (lf 8855220874082240544808) (lf 110511187435657) (lf 110511187435657)) (node (lf 442420) (lf 91270270795814) (lf 442420) (lf 442420)) (node (lf 48933972369477) (lf 1044925282899525668) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372063017957162926262) (lf 8560235097389424853030) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1237015) (lf 9150512897748741242926) (lf 1237015) (lf 1237015)) (node (lf 12685107355) (lf 108861986488353) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 945846091231412260) (lf 14564384969) (lf 14564384969)) (lf 2105599)) (node (node (lf 87421577519247) (lf 9371873833230728282170) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630403) (lf 1157559258746617938) (lf 1630403) (lf 1630403)) (node (lf 729169) (lf 891820483057057812) (lf 729169) (lf 729169)) (lf 3539313)) (node (node (lf 128105521160357) (lf 17248141345) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 8560027915313891016712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16174915757) (lf 1098968479367594020) (lf 16174915757) (lf 16174915757)) (lf 8043591147639215128600))) (node (node (node (lf 112711552835717) (lf 8855274917277769089064) (lf 112711552835717) (lf 112711552835717)) (node (lf 134152768102564) (lf 88520752545812) (lf 134152768102564) (lf 134152768102564)) (node (lf 9003002018649834406084) (lf 1126007668378386500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641107641) (lf 9076843028238220197958) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 118209782145171) (lf 7822239241346715402292) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685107357) (lf 141304022646906) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 1126007668512604228) (lf 138003676356819) (lf 138003676356819)) (lf 3408153)) (node (node (lf 1351717) (lf 8855401035659521736776) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 891789701160681480) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445732885817342951584) (lf 1108013059601661972) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 981897981551394894)) (node (node (lf 1417261) (lf 882794046778015752) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9002956938666584981512) (lf 1695823) (lf 1695823)) (node (lf 13577380161131920359472) (lf 945864783734390854) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 8043492070646436053020)))) (node (node (node (node (lf 10134560903) (lf 9298275991627431346204) (lf 10134560903) (lf 10134560903)) (node (lf 11879702671) (lf 90170759151652) (lf 11879702671) (lf 11879702671)) (node (lf 14027448521) (lf 90169349013524) (lf 14027448521) (lf 14027448521)) (node (lf 136905641205973) (lf 9076545771971115532324) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 927837190414786694) (lf 9372026945722454507560) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 855785096552431766) (lf 88521022029846) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441748167) (lf 108861181181972) (lf 119311441748167) (lf 119311441748167)) (lf 1144052860663316666)) (node (node (lf 7969822190145161576584) (lf 7896107283534492270646) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 1098969579348983846) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 1044917583901540372) (lf 14832853149) (lf 14832853149)) (lf 3473719)) (node (node (lf 3624255527) (lf 9150566958536455831630) (lf 3624255527) (lf 3624255527)) (node (lf 8486430125394151096454) (lf 747672307484491784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 9224110709665224228886) (lf 15638257831) (lf 15638257831)) (lf 6715425569931664982032))) (node (node (node (lf 39585103085577) (lf 9371873817837565493278) (lf 39585103085577) (lf 39585103085577)) (node (lf 11879702697) (lf 141303754096758) (lf 11879702697) (lf 11879702697)) (node (lf 118211795902611) (lf 91269801017382) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204444672215) (lf 9003056033251550101540) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7674638256168252833928) (lf 7896026214343152943150) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 1125988427595989014) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 90170289405988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523833463)) (node (node (lf 1279072873855819796) (lf 9298239977124063477814) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 1548473) (lf 945864784204152902) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 945846087204503572) (lf 14967070927) (lf 14967070927)) (lf 3391829)) (node (node (lf 57727112224777) (lf 9372062999808240975958) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 747682209665957896) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474212521) (lf 8560235088593331830806) (lf 128108474212521) (lf 128108474212521)) (lf 7379409281792660979736))) (node (node (node (lf 7379382255801213173892) (lf 7822230227550390878248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825639461) (lf 108862456840262) (lf 3825639461) (lf 3825639461)) (node (lf 64327135158293) (lf 882796795825520678) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943288) (lf 9003056034351061729318) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 47832447049751) (lf 9150548926545760272430) (lf 47832447049751) (lf 47832447049751)) (node (lf 16845889723) (lf 115459526705234) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 1125990076326559780) (lf 16711885013) (lf 16711885013)) (lf 3416479)) (node (node (lf 122606218043535) (lf 8855419042361449857082) (lf 122606218043535) (lf 122606218043535)) (node (lf 46184589230149) (lf 1099005863232700520) (lf 46184589230149) (lf 46184589230149)) (node (lf 1827025) (lf 1107993268392067092) (lf 1827025) (lf 1827025)) (lf 3449251)) (node (node (lf 6789194545579406164104) (lf 88520216608776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6040436812) (lf 7231871349203642138632) (lf 6040436812) (lf 6040436812)) (node (lf 131956697825452) (lf 891803996019802150) (lf 131956697825452) (lf 131956697825452)) (lf 9150404799263056248856))) (node (node (node (lf 918828891648401540) (lf 7600959370658021179432) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825655847) (lf 91270269943828) (lf 3825655847) (lf 3825655847)) (node (lf 1098999269653364932) (lf 1107994369380499526) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445854496202495295672)) (node (node (lf 6715326495144419672198) (lf 9150485879449511854132) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980091061) (lf 945846092506480676) (lf 16980091061) (lf 16980091061)) (node (lf 999920078253867162) (lf 1107994369514717254) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522841)) (node (node (lf 3490021413) (lf 9371927884122838220872) (lf 3490021413) (lf 3490021413)) (node (lf 8412670172895966150788) (lf 1125976881784373256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 738675011350724630) (lf 1990887) (lf 1990887)) (lf 1144031966183538774)) (node (node (lf 1351112876781576228) (lf 945844441561317384) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 122609439662223) (lf 9224416946743304585224) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846332147) (lf 1126008768829538374) (lf 16846332147) (lf 16846332147)) (lf 8043537106642709839900))))))
set_option maxRecDepth 524288 in
private def p33262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0f44937869e0d2c0f081e7126300447434927855a05ac36e86d70d9e1bbc39380ab06661ecc184808d11dd23f636d86d906960d142ca862b06fe0064138487181820032407c6010b091bfe1b484808b7708ec20d80ac80f31b5c36d89430db225142b785690dfe01e42c885870b1e2d843068481126101e636b86db12861b7436c856f0ad2176c2dd8079099a1344498892706d211e23f0c23b083617da3a7c2eb0d5d01e62dd86dd0db2176c2ee86d70ad20d441a288fd0e9e203c03c814a8e9f1bfc36b86db12861b744a086d9128a1b3c2b783510696145c17886af0f561d9c19882b705721b7c43887e10e9e04842fb805b082e249a47ec6d70db6250c36c89450ade15a4305860d1d951eae17885170cca1abc3ad87758ed21d9a2ddc6dd0db2176c2ee86ff0dae1b6c4a18941128a1b3c2b48351068a16ec43882b7047223f43ba86650eb61d7436f86e10ece1d442fb855508361abc3d582f100e23cda3bac6d70db6250c3ba856f06a20d2c26484cd09a2134c49b8931124e1f8421f81211e76014400648fd8db21b5c36d8943128a0d2c1a2860b0c1e23f475b827a8b771b7436c85dd0db60d2c1a285bb0c023d1c31145bb8dae16ec36e86d90bba0d2c1a28f491e9623f27a4c6d70db6250c49384d10dba1b642ed85dd0dfe2514367860f05d60ad4332875b0dbe1d9c3578517101e01e451d45bb8dba1b642ed85dd0dae1b6c4a189450eea0d2c2dd8ee911fa183c36e86d90bba084451d45bb8db61b642b9856f0c0218842c283690b763d341e846ff8dae1b6c4a186dd12821dd436c85730ade16a42d685ab10e2249c37f8f490b1e18042ee85db0c423d341b483d09e931b5c36d89430db21b744a085ad10e20d2c7a785dd1dd23adc36b86db12861b647a489449e9f1b5c36d89430db225141a583450b2609cc7a4c8fd0c1e3cce7998b088dff1b5c36e89410db6250c2d589270db23d2437f85dd0bb63d3c1f883690db21b5c4a286db128624c43068a3a9e9f1b5c36e89410db6250c2d6887106960d147a78f4b830209ea37fcf490dae1b6c4a186d9128a15bc2b4859108ee24c43068b571e962cda373c6e70dfd3d3e36b86db12861b644a288fd0c1e2d5c2b7856908ee2cdc4988f4b88ba2a5a7a4c6dd0db2163c2ee8f4b1e913d3636d86d9069e0d2c2c286230b4a06040f04f498ade15a423c86d70db6250c36e89410b5a21c436c834b068a3d227a5c6dd0db2163c2ed85dd0dae250436d89430b56249c2d6887106960d141b48f498c563d1e0c082709e8b014c0064f4396ca13b45a94f41953219745494f3f9dbe1d6a79ec6dd0db2164c2ee4f3b8ade0d441a5811d003e048279cc56906a20d140a54f378296203a79ac345067a3abc1724f3384c62a5a793c6071e4d3cc60db889e9e5f0fec5a74f2d82ae04d2795c5730ade005c00783d69e5301a40a54f278db21b5c34d84fb1d5d3c96143819e9e4712cc78c4f21805a3c6278fc0c500193c7636e86d90bb53c6e122818103bd14b636a84c90a5a156278cc35707453c3e2128f0e9e2f15842044f15824e0032789c1710291144e2ac851308cd3c462ff85849e1f0da41e94f0d89ba11ea784c3550a7e3c2477d4a29944e28a41a94f0b86d214841fa4f098a32146c1bf4f078e4a0cca77dc41f1df615da782c44d089e181c2814f0383be07a42cf81b09e030d541be4eff830207a2018c653006219442c18605001a0e5425f4efd8bfa194277dc3b708053be61ab83910019194e329857f0cad3bde1438d529deb1b9c3a64ee58dc21d7209ecee502791cfe19981f90e7b1c943b487148a271d1c3b4873e83ff144c0ff83e50e321d2c39e4ef383ce00bc1ea4ef189c619f2777cafd15f60d4a776c58b06f9288612282fb0302287e5108a1f06a512360b9848d0ade0d4a775c6030b093ba60c082fb04e53b9e2c38584823305cc08c4ee58e0a0ccc372872a94ff29fc54083529dc705bc0b987ba891b05cc08f40318b02168c2d080310019121e24684870ab11c863b6872087370d5c1cd4ee18da6145c19981430e4a3b7e3b487029dbb0d541dc839a90f3082403d48778b2e1612439c6dd0db621e443985ab10ed3aae3028eaa9db7007404e4ed9896600b40844ed78dba1b6c2e483a5070d3b56009800c927b1b7436d85af0b6224f2769c0c300193b46247838a9d5f1b6436b8eaf0d3e1a6c3018ecd1d9f0a2457a4ecd85a2096a765c47b12613b261688ea29d8f0d2c1a282749d6f1b7436c8eb69d5f15a42b08eaf09fd3b16105818e925717ac2f3892a9d87123c21c4ec1803e003275fc60f04b13af613a89189d771b7436d86d90dae274430789d29d7307ac2ee4eb78416177275ac6dd0db61b5c4a1893d0bca24b2759c3b90b913abe0ca86d90dae181c34e82d11d3a3aac7574eb1836e0672757cea315e93ab600b800c9d571b6c36b834b067a193c32884b5053d3aa60668a969d4f15bc2b4801909013a961438abc9d470a2412d4e9d8af23a72750c6db0db20d2c1a28e9f84e2188a74ec6dd0db2287474dc2110bb93a6613282589d2f02bc00e809e9d2b18d44794e938c6626a2748c02900193a3e58481b716c13a3636d86d70962193a745c05102413a26012800c9d0f00740064e859346179c4ce4e838966114a740c6dd0db616c42d7890e9cff0d3c1a581a103c1) (ReplayFast.packedGroup 6 0x134c36786650eb61b7c38a81f8906b00cc1a5834f0dae1b7401a889f1ec6077c0bb803713061e8c2d486db13a20ae426986d913a61b3c7b28f1b1226183c41a826a9ecb1b6436b86dd13a60d2c17589131e363d8e0138a469ec305ac08980ad0df21d7c3774f5f8ae615bc1a7834b03ce0f544a14f5d8dba1b5c2b7856106960cf426282a71eb726f406e8078872b1b7436b857306a20d3c0118395017a260c3d98f59806e2782201c561081e100c4d34f539e763d347a98f578dba1b5c36d89d101d2039c0608f55937a01e4329863315e93d4e7a78f518dba1b5c3c2800c9e9f15bc1a8834b001e04827a6c351069615bc08e4f4b8ec61d2c37e4f4994120eac59b4f4787f62d12595c027001927f6185833292df0bc40a1474f8c1e1d3a354c96f0d522cac1d68b32902b2c841a5833d15720a7c40a49bf8dba1b5c4df85ab13f926fe36e86d7137e260a77fc34f06963bfa404c5ad10113cf636e86d90b0e177279bc6f90ebe1d22779c70702a53b2e3b687069d77044c2e981429d530a2c03c4ea78db61b5c2d086509d4b1b6c36b834b067a0a7c15085fd0b4212ec327496f8d520ebc4b749fd8b62227a4fcc597032126fe2d6888693631b6436b86db13aa1b744e985730ade0f5c4c485ab006e28124d6c6331379263e36d86d90dae275431989c0931b022404588f50bd226aa4c5c34f06960d1419e8021005612324b7c3ab1689250e36e86db03161b5c4e887ef113e260c2d8803b1409249e7528b24914f1b7436d85730ade0d3c1a581df07a6167c2e4484b8c662af2421c34b068a0cf415181a101820b940fa48418c1e3aa241ac6650e361da43ad482f86960d14138482b879a0dea414c6dd0db6167c0ea85ca902b0a1c03c4809806a28123fcc6db0db215bc2b486230c4a180423c47b5804a02f23d1c5730ade0d3c1a580471de51e762b98351069e016405f479b8db21b5c1448b6b0f271a741718eae8eff163436e86db0b3e072c2e5462b851201e21afc61d0db21b7436b86db131e26444c685730ade15a4315860d13163c742bc857b0b0e164423b877f0cba16ac4b783d11d1a0d7c59d477f86ce2cca315c6dd0dae1b6c4c7862b13191d16062847a8c573c742c3859116c22cdc2d583628c3b1b7436c858f0bb5174e38187690ded14be305827a881b0d2c1a2827a846b1b7436d85cb00b61722117c6dd0db62d8458481d90317174c2bc85d080db035c03c80d9081a0ab436e86db0db21b5c367856906a20d14117860b03162134423884b0b561eac33287f90eba052c37087510bee08d411d882b00da1e4a0c5c22f0c16035c03c80d9081a0374156856106a20cf40b281610a5e18ac30e818a8d5327f44fc83a91409062e06b86a900f21b6c36b856f0ac20d2c1a2827103161d1432886530b42168c25f80c5001a007414389f48e8b1aa43a280c5001a007401389f50512282a3a2c6dd0db61b5c367856f0ad2158423c84c106b626f44df85ab0e6b19941d987610eaa1cd2315c3a501ae01e436e86db0db21b5c2b785610b1e188c2bf85fd0c02172426089bd137e16ac1458b628a5f182c03c80dd01ae0ab436d86d90e8a14bc312c62b0af618923a2c6dd0db61b6436b86cf019626bc4d989b10b561eaa297c34b068a09c436e86db0db21b5c2b785690ac20d441a285970c4217f430084c1102a052c10985dc845f035c03c80d9081a03742b08351067a08bc3a2852f02c91d161d286dd0db61b6436b834b068a2134423884b108216ac30680cd14122d8441a85870ba6076413d4731819a032c404452f86960d1413a852e8d531b5c2b7856106ae0d6425f877e8317062c79e452f80f2035c06c80dd081a08bc19e856106a2058435482ad0db61b5c29789b1019a245a297c3a501ae01e436b86cf0ade15842d587310a5e17dc3a886e10e661d741d983b10cc611941c0862d098a26b2398c6dd0db62d842c385c90b360a2c5b346a98dba1b6c36c86d70ad20d441a583450f0a274c4e889af0c1a03340658a091226207400e827b0296048c277c0150019103636e86d70ac20d4419e84170832103442387b3134e023c0b2422f8ade15a4240835508f60ab436e86d70ae615841a8834f067a13bc11781651086211c21f8239047620a43c980bd0176003c021800c845f15bc2b4848106aa11ec36e86d70ae60d441a786a91086211c21f822f047620bc3c98089001a3ab400980be8d5315bc2b4848106b611ec36e86db0dae15841a8833d02c203144a183b30e6a1b8c3b086a913a208bc11d88f3011a1ed2354c56f0ad211ec19e856106a20584062848106aa1b7436b86cf06960d1433286630c5a14bc4de8ebb098a244c014827b1d4e0032297c6d90dae08bc11a8239047614bc30787b7011a23d2297c6d706960d14297808d0f461e747a5879a8a5f1b5c1a58345116e229c7a5885a89df0d6c2b08351067a14bc27781648a5f1b7436d86d70d9e211c42585ab076617dc399875f0ea113be218835b055a05ac36e86db0db21b5c367856106a20cf40b080c512860ecc39887330e6a1ba437086e30e8a1bbc3a88761015617dc3d989d313a226f4493808f0cca10ec35386a9134e271c29784ee92870d5436e86d7069e0d2c2d48ecb0b5616c44a1889e9d9716a41aa86dd0db61b5c1a7834b13a216bc4518943926e009c00680191283)) (q (ReplayFast.packedGroup 6 0xd1419e82190292182c40e86610a2e0bc43ac875b0dd21b7c38e8767051e1ab4182868105ca259a045c0870dba1b5c3c286db13a207e4045800d0182070442380f301ea3d520e0c6d90dae1b744e98345011607e40438785001a03042b48351029220741788f530fde086430580d70db6274415c84d302d61b3c1a7834b067a0cb436f86f70e4a1d6c08886650cc200cc2d4862d03ce0a8444f8079038227f2196c6d90dae1b744e98345011607e40438785001a03042b483510292207417885171ea61fbc0b587030281086636c86d70dba274c36d89d10ade15a41a8834b068a030c060827508f6052448989af0e62183c54b408b83f2021c36b86dd1ea61fbc3c2834b068a022c006821906de09d436e86db0db21b5c2b7856106960cf42cb832d053e188403c80dd137a10fc25f8ea709810dbe36e86db0db21b5c489836f0b2e0cb4311436f8db21b5c36e89d30db62744307881484331b5c36e86d913a61b6c4e8882f1226183c40a8f5301161b5c36e87ef010e1e140fc800d105e086436d86d90ade15a41a7834b0c4a0cb431185890b2a078423c805d018a02bc52842198db21b5c36e89d30db62744489860f0fde15cc2b7834f0696077c44f89430432189419686230b120dbc1eb432d8dba1b5c2b7856106960cf42fe8601054e13047ad421b81ba26f210ccb21161206d450441f98dae1b747a987ef0db2274c36d89d10ae615bc2b4834f06960d1400a800f002e077c4a18f2b07a616742e58589014f120413d8097935e2104489408b869e0cf404b808b045102562c585c88117021c04a86d70db61b744e88f530fde0ae4269816b069e0d2c0458033001e02bc08887b300ba017c37c83c50dc207843778209014e08cc457408b81160e544f48aa90dba1b5c1a7834b156e079c0fc409795521b5c36d86dd13a23d4c3f782b902d61b644e986cf11de086c10c8a4b012e022c0bb8209115e0bbc39f41fd8e7a0cca0fcc1b9113d025636b86db0dba27447a987ef0572134c0b586d913a61b3c1a58345012a00cc08886fd0dca1d8c0fc85a90cca182c3078275122507e636b86db0dba27447a987ef0572134c0b580950066044437b86df0e2a2aa41a7834b156e07e40f08f31154907e636b86dd0db2274c0bb8209115e0bbc0fe4095867a07e41a78229012907e65548f5303f2085c1968f5f01160e562c68eb6865b021c7a9800f015e0c2602e822d8366066a0fcc6d70dba23bc04a80978dae1b6c36e89d11ea61fbc15c84d302d600cc05781110f661be41168f64812b022c10481f0811727a455486dd0dae0d3c1a581df154a06d444f40878dae1b747a987ef012a025c01480250116269c04383fb155d021e36b86dd012a3d4c3f78097010e211c013802506960cf441a40978dae1b6c36e89d10ae615841a8834f06960cf405e801f004201140218165137e062c4238835156d025636b86dd069e0cf43d98403012a00cc00e801f0046008402389830832025c2d481f9045223ba0fcc6d70dba1b6c4e88f530fde0ae4269816b0d9e08b40568a4b0dde3d74370862d0eba198a04bc6d70dba1ecc2018095008e260c20c802100660d3c1a581e102ee1b5c36e8f530fde05ac36c89d3041222bc177823303f202b438a87690dd9025620186d70dba1ecc7a987ef072a02544c1803713c2001c36e86d70f0a1b6c1a7834b004a009c49b89e903be3d742c6859b0b91025620186d70dba1ecc36d89d11ea61fbc15c84d302d61b644e986cf06961e8c2d48f17004a009c04a89a7081e0c244778093108e14e404b832d046622bc78d89130c1e19943ac86e91de5025e36b86db0dba27447a987ef0572134c0b586cf06960cf405486ef0dc61b84185809686131b5c36d86dd13a23d4c3f782b909a605ac367834b067a08b405486ef0dc61b8418480978eba01e4331862d054d025678b802708061e8c2d486d70dba3d4c3f787b3072a1bfc36d89d10572134c0b586d913a61b3c2b78095012e211c477830d045a1b8c05480a70aa61054086835f02aa3c3c38389af0dd218343ac86648dc71b5c36d86dd13a20ae4269816b0db2274c367834b0dde1bc437086e30eba1ca433283330c1e0bbc4898f1b115d3c5e36b86dd1ea61fbc1ca85731e2e1b5c36e89a707f629827b3c34f067a3d8e0d18228872b1b7436b856106a20cf4016802902ca211c1ca89bd01b6292a201c6d70dba1ecc7a987ef02d6227c01a82370806250c7b18f658dc21bbc0534f63846e00d436b86db0dba274415c84d302d61b3c2b9856f0df21c443ae811101ae3d8c1ea85a90386198c0ca862d1eb93d8e01489e088071b5c36e87b3113e08dc7a987ef006a1b6c4e882b909a605ac2b0835106960cf400e801f004600840b28847080602b437786e10df2044441ac0d9053e01e2201c6d70dba15cc20146ff8dae1b743d988350dfe103c20c89a7130600040038ef90ae6158420048358dae1b6c36e89d11ea61fbc15c84d302d61b3c1a7834b045a08dc11988ef113e22bc0d188350226279437e801f00461b9453c876304123d740f0862d0b52198a37fc6d70dba1ecc00086db13a23d4c3f782b909a61b644e9856f0ad20d3c1a58f61006600dc01a8983113e1e8c2d48f6303be20d4457807f1eca182c30686ff135d3d9636c86d70dba274c17781770db627447a987ef0572) (ReplayFast.packedGroup 6 0x3943058ec6814f183c15a826a812f022c36f80e50c161b7436b80a7135e15cc1a78351010e02fc3d987390db2274c28b856f0ad2025c240835b06d20d7c20a83e481cb1b7436b808b0dbe1d9c36c89d305e2145c36786ae812f1b5c36e80971305029e36b86dd0ece1b644e982f10a2e1b6c4e886cf0c1a1aba04bc6d70dba15cc1a78351010e02fc3d9856f0696277401b81210fdd022e36c86d70dba274c1788169010e1b6c4e886cf0ae615bc2b48351069e1bdc3ad808b1226025c3f784d3057204440878033019602fc4d787b3006a00dc44f898301ca05dc0c088af01d20f5c053848081d308cc1ad836906be10540ff40e58d9e0d3c1a5834504f607a4053c60b0b52199204bc56f06a20d2c08e80870dae1b6c36e89d10ae60d441a780970f6602fc10c805500ae0baa04bc6d70db61b744e88097137a029c15b80e5113d029e36b86dd0116244c04b89bd0dae1b74367875b0db62744264856f06a20d2c1a2812101d20044053827b0c161992074cf3b06961b5c36d86dd13a213243c286cf068a00340e082750c161982072c351069615bc0908f3b0dae1b6c36e89d109921d1c36c89d30a2e05a43c286cf00b6013c4c184190ab214dc42380e50019025e36b86dd0e4a1b644e982f102d21b6c4e886cf01da03a407880ef108e01e4157830b06661b5c36e80870db627442b783510696048404b82370f66015410c82eb831628da11bc6dd0dae1e1411b889f009e003204bc6dd0dae015c02d87b3046e227a045c7090dee1b5c36e81690db6274404587ef012e154426489bd1e9a03b4078884700f20c2c0aa421980aa015c4df41c18dae1b6c36e81c113a1025e36b86db0dba274415a86d913a6183c367875b0cc2199437b808b0fde15bc1a8834b024204740538097038303a407389bd0c6601e2053c051009e26fa04bcf3b1ea1022e15a816909a6032408740878db21b5c36e89d30db627447a987ef02d6134c15c808b1226025c1968097014e1b5c36e81c1108e021c7a987ef02d61e142b48351068a052478a8219001a259c3b28129060e1ba44e387070a66054210cc6d90dae1b744e986db13a2022c489860f05d6029c04387850d9e3c5400689670252271c28586870d59025e36c86d70dba274c36d89d10116244c30780a70382211c0438f530fde0ae426987850d9e0d2c19e80d701b603644de8079054618b432286610eb61b7c3818553103a103c00680c5012e08642ca86228aa705ac28b80c912dd103e2b48351068a05221cacae90cba2bd2186cf41152d022e04580a706960d1476382710b2e08240c741f982d63aea045c0a70dae1b740e088470116021c7a987ef0ae615a41a8834f06960d14138827502ee1dfc2cb81c90302182c45781f9061a01e406c83950362100c29c840f01fe03040a4807b044602f229cc6db0dae3bf2207c6d70db61b744e8856f0ac22af426089ac88071b6c36c84710c0218821cac6d70dba07044238f530fde01e406c808b010e1b6c4e886d90ade15842bf85a50b46188423884bd137a041c425430d8db21b5c36e89d305de0704423808b0db627447a987ef057205ac36781a111de0c34115873e83f31b6436b86dd13a622bc17780a70382211c04580870db627447a987ef0572134c0b587850d9e15cc2b7834b067a0f5c4c186a90b4a0e7c1d081f9034223bc186822b06661c9c370875d0cc218b415180f7001907e636c86d70dba274c17781c1108e022c04386db13a23d4c3f782b909a605ac36780790362036418581f90f6608cc01b833302221c9c1b7c75f0df107e62b98351069e024405e40a78dae1b747a987ef069e0d2c1a28015001e005c05381f903d2162413887f8814f1b6436b86dd13a61b6c4e8856f0ad20d2c1a280a683f3005c0078f530dba1b6c2b9856f12863cac1e9859d0b12172a0e0c0871ea61b7436b86d913a61e1436d89d1069e0d2c1a2833d038207e415180f3001a0054007801704e2244c3078f330ff2162479581e9128507e604580870dae1b747a987ef0db2274c3c286db13a215cc2b7834b068a168c0fc800d1d5a005400782711226183c10c86051d1a0f4c4c189430d52229c2c4821b9e922d2210cc6db0db215bc2b4809708f218920fcc6d70dba0cf42b083510382022c14e81610c5a1b6c4e88f530fde0ae4269816b0db2274c3678123018a207404b851705e2182c0a08f3f0cc1070604586d70dba3d4c3f786db0382168c32885fd0c0a025e36c86d70dba274c36d89d10ade15a41a5834504ea11ec04b41c180f2022c04386d70db61b744e88f530fde0ae4269816b0db2274c3c2856906a20d2c1a281c1001a0054007801703f209c43198913137a183c10c80d704360524196c81d0a2e03244b785d3021d086e0ab8a470dba1b5c0438785038200341a2834b002a09c44898f530fde1b64064881d00e601d42f042198ade15841a8834f06960cf40b284c50b4a06bc0d881e901320e7c2df87f9157228240868a9683831b5c36d86dd13a215bc2b08351067a070431989bd01ea1304062816083831b5c36e8f530fde15bc2b081c10182031455e84c1043507062b08351067a07040b041238ad20d441a28123029107e636e86d706960d1400a827116162a6413189128383035c04581950dae1b6c36e89d11ea61fbc15c84d30db2274c367856906a2))) (q (q (ReplayFast.packedGroup 6 0x15841a58033001e003478a80c5024604a4060896d109a273408e86ed060e059c29987f30c5a17f415c84d30cc218843ac84790eda0d6c383873102a2262406d83bb0e71061e1a886d90dae1b6c4ea806d0ac20d2c19e8f3b0fe6061c010801f003a05944268331131216ac55b80d9053e2512198c187003e008c36c86d70db6275403685730ade15841e880470806229425f85ad0e29061e36b86d91e761fcc36d89d500da0d442b9856f069e0cc44c487a307aa22940148809017a1eda02ac6d90dae1b6c4ea806d06a215cc1a780551e761fcc20b8331030e262405f87a30f6e121e40488a4882f1b6436b86db13aa0154410806d0046007420b89890b5629a220bc5730ade121c1e841878dae1b6402a8f3b0fe6000441083510ae615bc1a78187066226241ea865f005202f403e43318dae1b6479d87f3030e0d6c36d89d50572182c03686cf06a215cc1a785ab0e622a4c01b810d0f6e1ed455b41878db21b5c1a885730ade0d3c1eb89b113121edc35480290179015636b86d90e4a246436d89d50f0e01b41a885730ade0d3c1a58055082e04841eb87f3131216ac5498331140a00ec08688a5156e07a406181870019105e02a86d70db21b6c4ea806d0ae615bc39485ab082e2622394c6d90dae01543c38331146e003c00680c515d11c6e007800c882f022c1e843318db21b5c2b7856908f21c6c4d940558dae1b6441081690c161b6c4ea806d0d9e0d6c39a8989082e16ac268872900661cc41d98331056e0ae439988a50fe61d7c02a86ef015a1eda394c06d0db21b5c36d89d50b562a4c3c383510ae615bc1a7834b024228143f98037021a1edc55b80bf0e523ab239ac6d70db220842b9856f090e022c1ea472981822ba232fc4030b1e1b6c36c86d70ad215841b489b30c42032c2ff8a8f153a13f427689cc890f1b6436b86db13aa121c24bc2b70572229402d87f2890f0eec01984030c161b6436b86db13aa01b4367856f0ac2197c3f984d3090e16b445280590f6e08ec20d87350cc218b425e89c1092e26441b489b301962a3c3948a8a892f05a428a80ad0dea1bc439787550e9a1bec2ac849702211cd6036841b047605a439a44878db21b5c36d89d50cbe1fcc26983bb0066100c0b4860b00da1b3c2b7856115262d4c33280cb0eba1d8c4d9875f0e960da43a486fd13220444209851501ae121c39cc4bf1381197e1dd8033080605a430586d90dae1b6c4ea806d0d9e015c02d87b7114a08ec20d85ad16a62d14394865f0e6b1d743af86ef01591ca636c86d70ade1584316848f097a2702392c6d90dae20842c7860b0db6275403686cf06a215bc1a5825d056a1fe4312835b0e521fcc09080330e4a1cc620b85ab09a21cd2394c58f0db61b6412e87f90c4a1b5c4ea806d01922a4c2d5872593120da430e471d85461bfa38dca93166611745a94715968a2d4c55b849113811c163008ea08e071b6c36c86d70ade158425f81c1128a194c24646ff891a251237cc5fd0b121bde2cd85848ddb1b6436b86db13aa15bc2b0834b067a130415189c100f218cc06f8abc8dd312cc08046e58db61b641a58345001a0dcc00c82710c491b8e1b9800c8dc30d5c00983bb06f5100e2ca84028117022c0ff448d8db21b5c4c7848d13811b7e0b582b909a6043c7a586648b7f1dac3a5870487470d5c2b9856f07460e742a9c59d07ad0bae36e86db0aa5022e175820b0115154e2ce85ca8aa30eec031448d81ba2af2045c3450b1e0d5c36d86d90ade15841a5861d011616942c286010bfa09c4312848d0ff114be0ab822881170d5c36d86d90ade15841a583451d4a09c404586250c461fe42bf8601091b0da41b983a1001a030426044198dba1b642f042eb86ae0bac75785ff159a16941af42eb867a0d1417282ea881f16542c2435f8b1e1612175c32d05d60d7c2bd857f03e607dc78e83e104161b7436d8af7158a103c57485c9074a0ee420ac36315a9103e03686db0db21b5c0bd81b30b5a03a44ea868713950d7e36d86d903e6163c311820b105d0cb636c86d70bfe1a72175c5690ac2140a135c5a5045108de1ab80c30c023a0a119c6d90dae1a7a10cc6d90dae15a42b0850309fe181c34e41ff8dba1b642c785dc81df0eec03040e980da1b6c36b896b0b5a21f2045c5fd1d4d021e58e828916c501b636e86d70ad20d441a2808700da052c40e406d810e1b5c36e834f06960d1419e808b01ae01b424687ef13ba043450b406d8116035c36c86d70dba274c1788517010e1e1436d89d10d9e15cc2b785690ac20d2c19e803301d226bc07787ef09a60ae40fc81ff0c1608641af8f0b07ea260c238806d0d5e1eac3b389bf0dbe1d6c330862d09820a9c4de8021034a124c24c83a1168108661f0861d03ff1b6436b86dd13a6145c178803301de1fbc36d89d109a60ae40fc80c91d8e244a074c6d70db61b744e886d913a6022c06b82f10a2e15bc1a8834b01d213340b482b901963aea0e0c34b067a0a7c2d182a281df022c06b8f4c81d304743f74097887611e2045c6d90dae1b744e982f10a2e1b6c4e886cf06960d1404586df0ece025c3a786af0a5e244a072ced308f1029e2cc837c812f025c00886d70dba1e1405380e5122603243f78f3b001a0d441a5856f1eae0472053c17701161b7c38d86d90dae1b744e982f10db62744053891301cb) (ReplayFast.packedGroup 6 0x1b6c4ea806d06960cf44ee83b3006a2624452836914421062022c0430db21b5c1a8856f0ad20d2c1a2804500ea04840a587f31042285c0648ebc80eb1b6436b8075104215cc1a78351008a02f43db86db13aa01b42b7834b02421fcc10d841706b60ecc4c48433006a22940428a46886701144f043b389a6106c11d816d0b5600dc05683b30dea1cbc39b44178dae1b641a8834b0ade04843f980430ae615a41e98481131226cc01b80cb13c9086e02186d90dae15cc2b78017002a0f4c0a8821b131101d601886d90dae1e1c219800d00ea01cc20b88b288671b6436b8497131215cc1a78351008a02f43db80310006010c36c86d70f0e0d442b785690ac20d2c1a2812102921fcc43880c5025200dc23d84bf139a28044d984331381125e01880450ade15cc1e98017148e061e02186d90dae1e1c1a8856f0ad20d2c1a2812102921fcc00680c51e1a09d40c0c9b3019a2462022c0310db21b5c36d89d50f0e01b41a885730ade15a42b08345067a00cc02285a90b5616b44c488a507220f4402d805900a61fcc3db816b0572134c20d80ad1ec21bc43aa86fb0222035c0b2884d01b6270425f8a13010a3c7c0a4408580861b6436b834b068a208406580c9136624641b4827b03020212072c82101922462022c6d90dae1b6c4ea8187092e061c1c88a69079a039436b86d9006613ac3ab872f0e261d4c3aa87610db627543678045114a016c0ec87f309a6054433244eb80da1b3c2fb40458386065402244178db21b740fb85e081cb00cc02186d90dae1b6c4ea806d06a215cc2b78569069e155c2aa841b08261edc4c880bb00b2015c038806f114a1fcc4598821056e0bb40fc80cb01c90f66549827b04d224621c8c06d0db21b5c11c823b114a01643db4187830e29a2175c0430db21b5c2b7856906b6119407241878db61b740c581d5008b15cc2b0834f067a01120a8c0430db21b5c36d89d50ade15a41a5834504f6120448c86111365039624089b28063158419e80310042008c2b9834f008b1024114804480631b6436b803113120d442b9856f069e0d2c05e87b701ca00b408f8f590fe5039603686d90dae1b6c4ea8031131216ac5348573069e00c436e86db0ac20cf40c584091ec6011636c86d71356061c0364031808a1b5c36c8031135501563a586f28063001c00086d90dae01b436d856f0ac20d3c19e85e911ea08a44c581a70056008401787f3128a00c40a840438db21b5c36d89d500da1b3c30580550b52039479d87f302d60ae426986650eba1d7c37782eb00861edc11d841b015a00dc01a8989114a01144d58f67030d01162b9856107221022021c6dd0db60d442b9834f017a0114021818a85d71b6436b86db13aa182c0728f3b0fe60ae402a85a90d9e134c332875d0ebe1bbc0b5806d046a26343db42358476106c05441878bd223d2072c0550b52163c30586d90dae1b6c4ea86dd0d9e0d442b785690ac20d2c1a2833d030e00cc41483d9078a08d40a5882102d203943f982b909a619943ae87630ebe1d2c3a886fd0222035c175879d0b96166c26282a70dfd0bae2d4806d0db21b5c36787e10f6d039636c86d70ad20d4402a818707b20f34175858f0db61e1c2b7834b01c908d602a818707b20f34175858f0db21b5c36d878706a215bc2b4834b082e1fcc072c11d046a15fc0728620882f061c01980550b52182c36c86d70db6275403686cf02d60ae426986650eba1d7c37784170b761eda20bc6d90dae1b6c4ea84d30572061c019816b0c1601542d486cf0cca1d8c3a586fd0222035c1ec83c50b1e1b741a8856f0ac20cf4057805902ca172c426859b01b613144e043d9868a0d2c02a81870dba1b6c0c581d90b1e1b642e4857f1d3d0bae0c380550b52182c36c86d70db6275403686dd0d9e0f644c4818b09a2013c02587f30f6e0ae417543d98db21b5c02a85a90c161b6c4ea806d0d9e014402687f30f6e0ae426982eb8cca1d743af87510fc1061e2b9856f030e0bac04583d285d71b6436b86db13aa0d441a5856f02421fcc26982b90c1601542d486cf0cca05ac17581870eba1d7c3a4878708060f6420b8369132201b420986d90dae1e1c36783510ad215841a288710292208428a855909fe27342758ae0882f1b6436b8787030e0f64367860b00aa16a41a8834b0ade04843f986db13aa0bac06b86df0b1e15a41a289b306fe032c410814901821b921ecc36d06e223f2175c18700aa163c20b83b905d616741ec858f0ff2015436c86d70f0e15bc2b0834b068a0cf413881cb053e14e440784c087b3015420b859d0dae1b641a8834b0ade04843f986db07b1105e0c386d90dae0d441a5856f02421fcc2b983d30806105a246c6db0dae166c32744178ade158425f86db0dae1c0c1ecc3310bfa193a198c6d90dae0d2c19e871c830f1b6436d834b00aa163c36e818b0b9215fc2cf86231e363cf20a8c4c50919015636c86d70db627543c3806d06a215bc2b4834b068a01540a4814b030e054409087f3066226242d58a93140a00dc08687b7156e01a443843318db21b5c36d83510ade05440c383450ad201540a581490b1e1e1c2b983d707aa3cac201800d024604a4060884d139a1bb42fe85a10c42193c1b4838d13220f644d54151830e0d142b4835100aa052c0a4858f0c161b6436b86db13aa1e1c03686cf0ade)) (q (ReplayFast.packedGroup 6 0x1a2402346fd867a0d2c1508a5914e21bee35f862a8a7314e45b146f78182055c08446f58182055c09d46f384fa096a378c58106a215cc1a780250202003404e8f4f0ddb012405f46a98dba1b6c354893d124616b449246eb85122c2c0088a0a8dcb0a2449346df963a021c0cf46a98dba1b6c436886f0b5621a2344c581001a1a1e1a8856f069603fc02481208cbf24cc43585ad126917de446888f0b5621fa2f5c6db0dae26fc45145bb8d7e17c22abcf2f169e15bc2b084c515821264145892884d71b6c36b826a8aab1b7436d88d711aa16ac4644539956e1afc75445339336179c4ca426b84d614cc318862f117d14ce36b86db04d601e431988e08a5b00940ab80a28a2b0d2c19e82a1010e01e2284c9b70d0a26e2275c6350d211346008800c899b120c1c54497939e22742d88980891b16042b9856f07a20f54243c01d1da9111636c807912361a0c48e44438d121a1c018443f8832268c219c6851341106e2c08579002e0dea20cc6d90dae254c4ab868312a90f962f585e900d90ece03685e911d10e4636e86d7107e20f42f3882c80cf23244ba85e712e10196033800100c90df6180814a8663091c05d43078a821b32175c547097909ae4618e9511bd08be212851b0aed03b60b980ed02c9086e21680ba829705c40a5421981123c520c3c6030ded0526009858b1055010e07882bf0085048e2c8837a823f135c2a2841f0aed044e1a3833704d502ae1ae841107c9011e012809a808b0ae426985591e6e043a021c4db023900c636b86d90226047c01886d90dae1e1c03683510ad20d140218033003a02bc00687b7008e05b411d841b0156208437581491e2a048c094876d12da21344e68707060e14cc0a9404380860d2c1a286d70db215bc0228569090226cc36d89d505d61b5c36c8351069615bc09087f3008601142b484811366047c0188787068a282454b80cb021a208455c814902a30094438411f808a003c00a815082273ce4023882080eb180c34e4047808a010c36c86d70ade15a41a58345090226cc02380cf1d79011e36c86d7008615bc0228569090226cc36d89d506960d141758a96808b011402186d90dae1b6c4ea83510ae615bc2b4834f06960d1400980170032052c05f827b024220843db89190fe6032454b89e50c2200dc4d983711311011601880430db21b5c3c3834b068a011c0068027004a09d440a822f0dae1b641a8834b006200942b7801d023e1fcc0138045082e16a436d89d50ac20cf414f894500ea03744e084bf098a166c755407589a60ae40b586cf021e2aa437e82890e961d8c33140478226011402186d90dae1b6c4ea83510ade0d2c1a28047152e0f3409087f300ea0eca089c007008a1b6436b83510ade0d2c02383cd02421fcc03a89b30196061c4104075808615bc2b4847b088a10fc061848d0661011e022858b00861b6436b87870dba1b6c1a8856f0ad20d2c1be85c908f6166c21f80c3066204743f9404580861b6436b86db13aa01b42b9856f06960d1402280471366133403a85ab0b5a262445283d500b2016c01983910f6e1fcc0b6841b01560ae437887550df6044c0668ebc80eb1b5c36c804713661b6c4ea804300ea2d82023c419008a010c36c86d70db627543c3806d0ae615bc2b485ab0b5a262445283d506d20dc4023805900660e444c8800d0f6e104c0b680ab0dea1cbc3a6847b087e110c4e089cd0a1214b20c0c59106f9011603686d90dae1b6c4ea8045131216ac018802900861e1c2b7856904360064053800d0e8a01b436c86d70db627544c485ab15d1029611181f4808b00c401486d90dae1e1c1dd80450032029400640e5843208ca052c0430db21b5c1a8856f0ad20d2c1a280e50182031408e80a504ea11ec0c087f281cb010c36c86d706a215bc2b4834b068a0484052814904ea03943f9441980862d8436c86d706960d145498275045f099c48c40458db21b5c36d89d500da0d3c1a581e9114a16b410d40318db21b5c36d89d500da0d3c1a58045006208bc20b8a690b5616b44c488a5077607a220bc6dd0db60f662ce809587720252042c5a1010908be021841682a3010c36c86d706a215bc2b4834b068a09ec0908151090224643f98a97019a26ca10dc04316c22c1436c86d706960d141ec40ad8b263ada018c177008a010c36c86d70db627543c3806d06a215cc1a7834b068a00c43db80bd0176004405689890b5608bc10d859906f601c41d8c275032502b602186d90dae1b6c4ea806d07760f1402c821b114a16b45b04031806200cc036841b047605b402283810db21b5c36d89d5015a1bd43978737083226242d584d10761106602280430776105e536821b8db21b5c36d89d5008615bc2b48481136601d61a5834505d500c602280430db21b5c36d89d50ade15a41a5834500ea005410d898900622a5c05283b909020ece4d982eb8c223af2052c043152e1b6436b86db13aa15bc2b4834b068a0c342d08275123218444d9847b010b181474640318db21b5c10d898906a20d2c2b781210fe60294022803100861b6c4ea806d0ad2061c41080cb136612041dc8085090d086e36b86d906a20d2c2b781210fe6010c36d89d500da00dc1d98a0905d6279203ac6d70db20d441a5856f02421fcc0bb80430ad20d140a58a171042032c06489b3123212041ad86d90dae) (q (ReplayFast.packedGroup 6 0x26942d789728def183446e46f186a2158419e816301820592354c6dd0db61b6436b8951132a266c4cb8999111216b43428b648d131ca44cd404f809e07a22fbc6dd0db617da32fc6dd0db6197a0a7cb4f029e2daa0e0c1c116491a1e0098ec08a732d145b1848f16a5070658a848f1631053e2478b5c810f15fc36c86d7010e1a741718e9c810f021c0e08223029e07c42c08027001a169434443a382021bb404d41c18afe15e436e86db0db2177405681f714aa05fc12e82650c4629b20a7c007010e16942b98561068a0cf411181f505ca04b420080a2810f15fc36c86d7010e1a741718eaf05a215fc2bc86db0db21c12043c14f0b4216742c0857f0ad215841a5833d03820a8437e8029126e00340438687089e114c1d185390e7e140a29cc33d06960a8429c43a38af215bc2b4838f06e20e8c00887368d0f168419e834b054216741c984b30a731b9437886a90a71125e0ab8686810f1604014800d0b3a24dc2d0833d06960a842b4856109fa021c37b8b25092e1cfc0ab83970d0f1a1c04e46f7810e1bdc2b4856109fa168419e834b0542167435f8b2716ca0a2424b86a907261cfa37bc0290b420cf41a582a10b3a1c4c03c83930dee1b92043c5a115ea0d1419e82e50ad2158427e8af70b420cf41a582a10b3a1d443a380870e9a1d3a3a8c4ed15c11d3e36d86d700da272c2d6889a8e9b1b7436d86350c6226d44e18897072616bc4bd41c1829e07043a4c5690ac2140c39ac0c509f907062d0833d06960a841a281c1018a030c17286e515ee111622284430e8d07062d0833d06960a842ce81c101821b9403c8497164e1afc5924497867a0d2c15086e500f215842b784c10db61cd45b28b6b16ba2b042498725126a16b424b886a8e6b01e436e86bf16b613b449c85e7033d07065668345067a0b9457b81f30b420cf41a582a1000616042bf85790dba1b6c36c85730ade15a41a287350e8e176c056821104e20fd4311847b03020e4c0e08af50db61b5c35f863313951d1e36c8079088a1a1449d473588863b3c22247318dba1b6403689c50d0a257a0a7c57f0db21b5c0a7869d05c63abc566470584b209743118b2104ce2a0237fc019031d1a262bc86dd0db20d442b985690ac20d3c200809f00d602fc00983f50bb5193636c86d71332266c341899283831b6436b81c108862574341895a88671b642f88419088610ca246c6dd0dae2d6c1fd84ed0919142635f807889931afc348448d9d0a234a0e0c6d90dae14244ac414f8b021b6c36b814f0992070424680250dfe1934329827d15ba03040ab800d0e0a0402326c48d004a16042bc86dd0db2193456e80c102ae1a24398800c8dff070424680250b021b6c36b86ff0182055c00687350ca6040413e87048ddb3d3c1a88573069e1bb2382c7051d9a04ca39ac581004a030400681570af21b7436c864d0d121cc607f87051d7204ca382cf4f1e711bfe36d86d70e6a09f432985558906155a24bc34f06961d1a246c6db0dae15bc2b087308383166c2c086db0dae125c58a8b4515ba03140e08937091a194c35484b5050e2aba24bc59b0b0215e436e86db0db21b5c3a680c5126e12340e08653090612d4378874f092e2c742f585550e0a1d4c75c86dd0db61bfa382c581126e123458e85eb0af21b641a583450e92094c34280ad0e0a09cc4808e8110c9155624183e50715125e24180c5091a160449b85790dba1b641438ab70bd61d4424b8eb90ae6158420083fb0aa9125e2c08937091a0a1c55b85eb092e1d4e2f2838a8ea31b742b9856107ca065c2f3840111191d3e3548b1d0e2b3b3438a46f1964e2d943a286a8838303142b985610c9a07040ab84010de11d3636d86d7068a0cf417281f5042e1d34329827d033e2b323a6c4b50e6a2b341438aa08e93160436d8937091a21cc24b85af0b5a252a3a3c0ad03c11d161438ac08e6b0d1419e82e5159a1c5639981f48aaf0fec1c544c9829e1b742b7856106960cf4150871d0aae12f438a873f0dca132403c89330e8a1afc2f387348e8b0cf41a582a1164a1ce639c819e8e7f009437b473980f21b742b98561080224aa2abc5a7067a0d2c15085730ac21c5406287390dca01e4200873d0d7e155a39ec33d06960a84372839116491ce62c083510ade0d2c0128157001a03fc39c804f02411ce636e86db06a215bc1a58e8b03151cde38284808e6b067c593471d867a0d2c1508b4f16961bec58a47158e1e2bd41448acc8e1f0cf41a582a100f22bd435f8af68e0f132438e8b4a89931c54383414f8db61b5c2b98561069e0d1419e8a7514b2298437e8229081207d416882e5029e299427684390937120c379865287231b7439a414f83ea18b44eb85810afe1b7436d86d70862031439b864d0382114c06b812f07f60e442998537029e1c3c3978743093613244d488d70bce2692299c6dd0dae14cc46847378dba1b6c36b8653096a292c1438735833e24ac03c46fd8dfa29d2399c217033d1cc60e084bf0ca51ca64948631132d1c9636e86db137618c4499471d9682124c5574715891e126455946e58dca2aa414589268e2717ac28a44978bd61b7436d84970d0a21cc4b185b11291125e36e86db0db2125a383cb5b09222af22f5c6db0dae01b44df85eb0b5e261a381c6d90dae216c42c868310a91bfe47588570b62232a344c157004a) (ReplayFast.packedGroup 6 0x1bcc168841916ba2b0424886a90a65069e0c280fd14b1061602780870db61b5c2b9856f0ac20d3c1a58345067a10040c28223004e0e440d681f503e2028c04f829d05ca04b425f864f0b0600340c18712830b15a42b084fd0ae6100402780fd0dba1b6c1a2833d163a2c9c58c875b09da1bec1fd8777133a267c17285ad018224dc445414f844607d41a2833d07460b92027c48d01fa021c36c86d706a215cc2b78561067a1004344814f06b206141fd8a750c0e161434d869d09f60b440b18a710eba131422486f30056021c1a7834b009d06161ac8087068a0cf43bc876105ca181c0c28584829f03f424686890ae6158420086d90dae15bc25e80f307f6053c3bd82e30d3a07d42c181a70a73062453841a78ade15cc1a5833d0546069c0d080c1001a0e2c29c85af07a2004c1ea477b891a03f434480f314e212342b98561080203f434483fb029e1b5c36c856909fe1a7c168856f097a1d7637981888eaf15842b784bd06960cf4151818915e9053e2b78561097a1b7436d8b6b16ca053c0c489970a6626542d681a1111103ce2b985610802021c36c86d706a215a41a7834b067a088c01383910146027c3bc81ad054603cc27f8af70d3607c42c187568d5306843544185810e0d3c1a5833d0446009c1c880a3013e07c40d682a301e606140068713809607a2344c5730ac2100436c86d70ade0d2c19e8b25164e0fec1508189097a181c34d84fb1599062638986db0dae1a22027c00d035e03fc0c4804e891b0fec26686810ac21e142b98401091a0d6407e877b0ec20fec20c87490eb91d86043834b067a088c013839101461d8407982a28f0b0fec26680fd091a15cc2b084010ef61a041a2833d05ca1de41fd80c50ebb1e1453483590f361b6c36b85730ade01b44d485ad0b5622443ae89748f0b1e1436b899b0f371afc538479382961e1e10881f28f0b29c424c8a4a8ef71b6c36b85730ade2c7459286bf07f601b44d4865d0b562c844ba840307a11de6043834b067a0e4437582a28ed707a4025809a8ec3021c1a88573069e088c013809f03da06b43abc00d00d6012c05f43a3810e0d2c19e8223004e0e440d682a31086055c1d1800c891b15bc2b084bd0d0203f436d86d70ae615a41a7834b068a0cf420084fd0382123438385390df60b9406086eb14e21afc03683fb0dbe26a405685ad0b5622444ba876703d11bae111852c891b15cc2b08401091907062b485610d0213f42b784bd038212361fd864c80ef01dc00643918446009c0d840fd8db21b5c246857b01fa0e443c98b4e87231bac043848d0db615ec36b865104fa193c24183908dd703f4246857b032a0d2c19e82a10f361ce22f5c2e303e914267578af6886708a40f8439188660e2a07ec48d0af6065404386db0dae03f41c8864f09063aac3b48b4087232d1424681950ae615bc1a7834b16961afc056859103c20f442f540fd891a065404383911d561bec2bd86db0dae021c3278651032a3aac3ad80fb01fa03dc2b485610d0213f42418573080215f41a883451e6a04d4006876b1e520272219c3e5033d0e462198391032a0cf41a582a10d0214243ab85730ac210040ca8f470dfa1bac10b852c87230e4437d4509867a0d2c15085730ac2100437285090e791d763b383d48ddb0b443b0449b804a003404e86ed01fe1914080448d893612343ae8b4f1d5e1db617180748ebb126c2b0848d010e0654755875b0ad21d7403a84fd15ee14be1a7833d018204ec29781f480eb1b6436b80748ebb126c24680870db61b5c1688f3505c63cbc3ae449b8936123404381951d562d042768b450ad2158434084fd0ae610041a7834b0eda106439885e5015a07843a7476d8936123404381951d561584340857308021d6c36e86d9068a0cf41728a611d7214b23b5ca650ed313b421c449b891a021c0ca8eab09361bee2b485610d0213f42b98401087f0fec20cc419088610fa24dc3fb05a21b6c36b849b07151b7e36c86d70eee1de4341877a887f1b6436b843e891b065419e834b091a021c1ac85850542180479386db0ae6158420086df16d62d945b48f2f0512197449646df8ae615842008195091a3c9c38e86df032a0cf41a582a10df61cf41fd87578716120c39f86fc8df7065419e834b05421bea36fcf35032a0cf4246834f03ea085c11486df0dd70d640ca819b036e06e40cf86e501860094375800c88670654757871d067a0d2c15085730ac210042198b6b1e5e1c4c1c544338ad23abc2b085030ae610040ca871d1e6a1d5c10b83fb08651d5e79a81f4891b15bc2b084bd032a0d3c1a5833d07220a843ab848d03e91d5e7578af70ac215a47578501032a0cf41a582a11d9e11121c8c56f0ac212f40ca834f06960cf41508f350722123610b82290e7e1d5a1c8cf3505c606542b0871d067a0d2c1508573080212345b58289072112362b4856109fa065419e834b05421bec2464767803e3d123b1c36d07a51d8612c826715151d7612d827d099a195a3adc0870db61b5c2b7856106960cf414f84bf0cad1d5e372819e8ea7021c7734747810e3b5c2bd87468e9b09940bc4747810e1b6c36b865104fa067a3a2c49907151cde3a28b268e53008c26847138db61b5c3898e9300f11c4e317863512591c160108ed48bef197431d45af8dba17dc2d785b10b5a25c22d7c6dd0db6))))) (q (q (q (ReplayFast.packedGroup 6 0xb8615e82a285b70b6c170472b84da071c4fc472784ce095a364c5990d911c9621480bc85c30b841a9472387de0dfa38ec25d0c4d1c5e1d583888e27116c22f8d3a8e2338a422e8d428e1f06fc0bd470d84c6095a383c45f08691ace2ff86b30d411bf613282568df70d54376c5ff081d1b7e22f8d288d9b0a2c2fb46cb8b3200641bf46ad805a0d5c35646c98032064a35dc5ff10ed1aae1ab86aa8d5f0eec011805e8d5b005443846ab805a21c2354c63d08721af427486a2827b05a409e418186aa0602344c08706bd01160b580448cff0d64782467d82d23b8233dc72500d91546009855081df004c07740ab8a1e02aa332c6d50cc9198e36a8662828305a40a0413f82d204fa0a1c1690285198636a8660815305b4054410f82d6043a088c16b022119e636986ac8caf1b4c357464d8da61aaa2fdc74b0e1917463aa871686fb1d7c3a043338e560cca0b3c3551d59054e0b3815282ab059c0aa40ed8a9203b2039c07306f90c1e36b83068b5f1b6c778433182ea0cc210dc1750435029e00c80a682470d54091423582da08d22acc02d1e4514e62128f0a8a67005443c452f86aa3bb2284c2c31dd102fe0ba80be817305d405c40bd82ea02f21bdc35506f502ee0ba80ba82cb05bc0b2416182de0582275c6dd0bf50de61aa837886ff0d541bf444f86b2113a226c3590899112e1ac844a86ef0d541bb43a186ae0e821cec35707390e7e1ab839e88a30d64228445386b2114a090c1730241046e0b9811a823b05cc08e449b8db619fa24bc6d70d99112636d867c887f1b6c33d44198db619e20b1c16f02c5102e36b86ca880b1b5c36443b38db21aea0a4c3550291010e0b980428387070c19987270ebe1c421a8c3330ab23bd4396432d8e460cca0e0c3330e5e1cb20c4c1570139053e057807e80d7096c2758438809f102c2af84048097012c027806b0c0a0d643a9404b80d60d640278087009601d63038ee68097012c530804f00ea0d2c19e814f0546161c03583590056030c006804f010e1b7436d85c90382172a0a7c04f0b0e01d40438189005606bc0358359029e003402786dd0db617240e0c4491e3906262b08573009610242b784c507f614e20a7c5610ae6012c204806b0ade0d1419e80c3018a1d2426282e507f606240e0404b80ea01ac1ac804f010e0d2c19e802707220a8c061800d010e0e44111814f01f6012a03ac0750e3903ce10b81f480eb1bf42b98561080201ac1ac856f0ad20d2c19e82a101e6140c3a4807481e70cf41a582a10ae61584200806b06b215bc19680c500eb01d419e834b05421cfc079873c865b15cc2b08401067a0d1417281c10e1e0a2421f8b26838310fc5b540f387f6062203ac4c5004a125c006406b8db21b5c2b4856100d603cc30180750d360b8c27f40f380d60704196868101e62982196c04f03821dfc2b78561097a01ac04386dd0db61b6436b85730ad210041fd835109fe0b8c34e832d03ea07cc2bd81f70b9606cc0d0818916ce1d345854351838201ac34080f307f615cc2b08401009e15bc25e86d90dae0d4419e869f0d360b44171857b02c61d5c414802b0de60d442b7834b0242041a0e0c56f0ac212f42b9834b067a0a840e08b4b162a0a2403c840103123ad42f2862f0e490706035833d06960a842b78561097a1a0402780870dba1b6c36c86d7069e1a2428482e30d3a07d42bd82290b961cfc0d986e5033901ae0e08a61083201ac1d9441987661d6c0e08b4f168215cc2b48561080213f42768b4f08321b7436b86df0f0617943c04419809e1be45a486ed0a5e2b721d9c41903822d3c5a586bf16821b5c2b985690ac2100427e84ed14c2268c11183b288331c740e0c0870db6013c36e81c10dae106424d829d0ca215ec2e483a50cae0e1624183fb0709126e2b081c1009e021c36e86db0dae15bc25f864f0af617241d2812d87f60e1a035c04f0efe021c36e86db0dae15cc2b78561068a0cf41118027072202940d6829d05ca075425f864f0af6160c2e488a70802021c0138223035a061404f812d1d5a1e72025c0870dba1b6c1a88573069e07c4023806b017e012c02685d08833106453a833d069e106411485690ac213f42b9840103821d6c02780870dba1b6c1a5834503ea0fec17286df0182126c2bd85c90b961d9c05681de883315cc2b0840103821d6c0278345067a10645938f2f0e8e085c0fa852d05c910660e0875b004a15cc2b08401009e021c36e86db0ade0d1419e86fb05ca055c04e8419093615f41aa85c90b9601641e9449b8ea6013a20cc1570182160c24d41c1838229d41fd85690ac213f42b984090ade12f420c82d10de614e2246c5870b9111262b9856f0ece1d8a0e0c5730ac20d1419e8401038202943bc82e4838315a42b084fd0ae610041a5833d054207045938b6b05121ce20e0c33d06960a840e083fb0ade158425e864d08321c1c39f8f3487470b4407ec1f703e5013e0278a6101fa013c58a8087034f0e4413e8ecd0149061611180270145013e0c2804f0c0a021c36d86d70aaa193a0c2c04f01fa021c36d86d90dae15bc2b081850c061a6c328864f09d2120c25f829d08722c620c2c04f010e1b6c36b856f0ac206140d383a3097e00ac14e8651036215ec53a86dd0db23ae437d43a3809e069c0c286d70db6194c14e85610ae610242b484fd07f6) (ReplayFast.packedGroup 6 0xc3c20b83f1080628fc35f843d8af61b6436e85db07e2290c2f58a1c88070d2c19e82a10a2a01e4372802d147e021c32e863709060e841d285b5032e2892187c925009610f423b8403082e0c3a201c5fd0806183459d430f809610f423b8ea50bfa18042ff80310dba1b642bd85dd061e022c03c802d0dc90c3e2b4856109fa1b7436c856f0bce249c284893f12720c3c34184c116d62b04249867a8a13179c36e834f0696233435f8b25032e13b444a820b03c10c3e2f3830f0dba1b642b98561127e24ac49c84070a62142c341864d0eca3b2c57b815302ae20e223bc925009600bc284841708ed1426201808a88ef021c025802f035a234c2fe86dd0db215ec2ee85db0db616ac19e834b08ee0a8a21ec9250af61b6436e85db166e09ae1f88a3a806315ec36c86dd0bb600c40258417010e09ac01781ad11a6177436d834b067a10f42fe82a30a1216ae1dd83691dfe1892284c41708ef0d5c04383a10a1203dc371443d8062012c20b808704d600bc0d683570ade15a423b83a10a1210f423d4509869e0d2c0538941030111de018804b082e021c135802f035a0d3c1a583bb122500c6025808704d6234c13e802f035a249436e86d90af6177436d856f0ad200c42018b370c1e2cec35f85ab167a23c430384770a12236c30988b48c1f2cdc04286030e6e2cf22d5c403166e1974599877f0dfa2bf2201c5ff0bfa2cf435f8b3a8063021c025826b005e06b449286dd0db215ec2ee86db0dae00c4479840301162cda201c60b0c1e142445b426b924a012c36d86d70ade15a4135803111e6100c37b80850bfa18ac02586d70ad2158420b84fd11d23d0c20b86db0dae23cc036834f069616aa37bc6db0dae09ac479806d124a012c1a7834b0dee2cec20b85ab16c51bde36d86d704d623cc036892500960d3c1a5860d082e14542d5c5ad0b56216c43988ce8c572cdc23b86f68c1b2c441a5833d054218aa201c26b124a0d2c19e860308060a84588862b167509ae49286dd0db61b642b7856906960cf413585ff0c0e180c150840316222cec23b8b37051222f4461860d1189100e2bd86d90dba176c1f88a250bd63aba135c9250096021c1a5833d04d63a9449482a1053e02140168f190742100c3818b370e6f2cbc2b4856109fa13b449147038af61b6436e85db00960d5c2b985690ac20d1419e836d080e13f40a882e50ea2231c34288e688072cf4593841707762d943a58a0e84d7249402586dd0db61b64201826b090612ec25988d91186230446285e50e6e22ec59e838d082e24b445c426b809600b4492857b0db21b742ed8357010e1b6c36b85730ad215841a7834b1e3209ac32983a116762dac59283bb06da105c50581e7080e2d8c0dc81510a061c0a46cc6d9009615a42b08483097612cc49388cd0e6e13f427688e6919b2c9c1448b6a8e6f249c3418438880724942bd86d90dba012c36d86d70ad2158420180850bfa194c480892f0e6e2334476868309fa238a466c737010e1b7436d86d90bca239447888d9071a172446685ab163a0a1c55b48e58db615a42b08683123a13f4472492f95720a1c5904901810e1b7436d86d91186230446285e511760e342e488b90b562d9448e8b6088071b7436d86d90ade158437288c3118a24bc35f826b167a130421e8403120222f2497c6e5033e2c92496c5ab16c922f649785e7117924a6322891b09661822493cb5b0d7e2d72492c35b0af61b6436e85db0ae615a474d83f492471b6c36c86d711d22394473891d8d0a3afa48dc34b067a0a8a48cc21107e9244e05681e8920318345b448fd839223d601081ac91df23bc50281b713e923be0da81bf163923ae007806091c305dc0d98e8f1642021c01781af04fa1c3454b48df8582112246ec5190a05235e04c816291ab00641bd48d3805e06c20b1c32102c5234602d82c90241232e26e84d50735232652d8a5d0aed22fe30384fb1167031422848af874a1732453c1cb108e06bc0c882bb06360a8a452cab7156a0d4a451c27d035d227e144819c913b0a340ce489b88aa113a448c4fb018a1ed2447c341068e09d2446c28b04b5222e1ac8f1e91130bec11e835290fb28bc516835290f319742da48778512095a439c3bb03cd21b622d8d5090b3138408e485784ba0642423c59f108d21561d58bc6909b123c1c4484b88420e7a423c1cb0359210e16181e69083093c04f433188520cc241fc483086920f621a83a509060e8241ac2a101fd20be017802919c91d861e68760905b12cc2ac83a1083e0e843da83c109ed20ae350869d063e0c1a154c2c1087d0a961548337054920a61d48362904306e40ce481d8b160ee41bd48158b2a11c41bf4809859610fa3fcc7b708a113de27884f70aed1fce00b837a8fdf11c43f0c44f0f6f000c1bf47b58c0e114a3d9c0b100f51eae2cf81d3052206ba3d1c13502e2051c2bb479d8bfe16242c2479b85161bf23c2c02f0eb91e0e00983bb1e011e061da839e8ef716741dc839e8ef3108c2004763836a05ea3b0c0130a5d1d7e20e837a8ebb16743ae45fb851a067a199c5fb06651d761dc83a08eb70f8422a837e8eaf162c00b852f06f6135429085768eab136421f475384ca05fa3a6c3550b1616123a5c1b903351d1e1d284551e011d0631d85b103391cf61d483888e730ebc5e1472f8cba185a396c157008d)) (q (ReplayFast.packedGroup 6 0x4f451288eb13e904f60db819a80f304f40428b3316c201e41b38465152507fe02b83a50062021c306839e83f307240c7408580ae0e9404386dd0db6123202bc08500ae105c02540f784d205f202bc057010a164478e83f1146d021636e86d90ae615a4042858701ee177209ec6dd0db215cc2b4858f03fe03de48c85da810b015c599836300f31b7436c83e10bc2084451b40578062021c36e86db0db21b5c2b985690b52015c0568079046602143c3813d07ea176c2bd86511cfe03da09ec0850f0e015c03c82330b5203d407bc06d148503d6056804b0062021c2b98561069e0d2c0f081e90446068c1dd80f6810b015c01881eb010e1b5c36d86dd0db217742bd865104fa3b3203cc04b010a15a42b084fd0eda13fa02bc0310db21b5c02b82b100ae08e421885a90062021c2b985690ac20d3c1a5804b015a14c411980f507e213fc171860d00f207a40f083bb044603de203839e80f300c4025860d0ad210c42b084ff06ae02b42b9856f069e0d2c07b8223025201e40a880bf023a1542094c04b0062021c2b48345000607e41cf814b013204ca07bc0310096183404385730ade15841a7833d080e08a478c839f035e13040fc80f7027901e61a5833d054216a41a781e1068a09cc21883570ade158400680ef018204a409084c10dca197c03c8b670dfa2c2a03cc0790db618bc249880d0fbe23ec0648a7880af015c13582b316d109ae02b81ff0422290a11cc05704d62d7415a8b690c0208e215ac05704d60ace0568b0d16d6197430585a90db60d3c1a58345067a09cc13282b3164e23340f082a1036e21ba159c6db0dba243c36b8917006215cc2b08223080e1794481426b8b521b6c1a7834b068a09ac5ad82b316ae197402580ad01ea2c04139826511fe0eec50081e9037e218a159c0310db21b5c158c5ff03fe07ac34e426b8dae1b64303869b09f60d6404385310b0a0f842c8841484730d6434440f58ae615a42b0853104660fd427f80e985c61e1a045c1b310ad01b630980e880af09ac2d480310dba1b642b9856f0ad2012c056805701ea1e1c09e800103f20f5c1fa80530bb615ec2f38681010e15bc2b4856106960cf403684fd0116120422784b3047107e62c8836d1e3904f61ab860d001901b603685a9069e0d2c1b085ad027a0eec0f480e981d2110c3a7413d86ae1b5c2b9856f0ad20d2c1a283d707ea008c30e800d00a609ec240814b061a200c43380cf112503d6025835700621b7436c85730ade15a40f585e10bba0dac1eb83f500b3008c38d4057815a09ac34085a90062021c36e86d90ae615bc2b4834b067a000c003874901ea07ac2f081ff0bba0dac20683d707ea04f403d80af00b21bc402b81f9018208e61518079035e1b920fcc68108ed04f6003800300960d5c2b483451e2a3c4a02bc0330dba1b6c36c86cf00f6016402b82b30d0607e445089151162273c40f88490fe208e417482b10622032409e41f98db20e540fc88010f9a219428682ed056907e636e86d90b5a0adc48887ed10360ba426980c90a1a07e21cac6dd0db221442d688ac85671b741598445072a22a42d6884e888b1b7436c89c50b5a22621cac2ef088a1ffc43087cb0a2e0ad615a8394888b16b415b88170fd2242c28b839589a603240fc42b38dba1b6c36c89c31392225c422881911561fac486823906220bb415980c90cf903d63408749000e012c2d480310f0e3ce407a84450729184e36e86db0db2184c221868312ca25a42d6887a8c271b6439886130b5a226434288748c271b6c36c89c90d0a2582222c7870bcd0e56045839506c103d6003804b010e0d2c19e86f1044602641508f19088a03d43724395826e0e5457843618db61b5c4e5844312d509ae322826b0db61b5c1b08b3b0cba1afc4c3436184d6182c01886dd0db61b6436b834b068a02b4326865d130a261c342894b03d6178413983e111fe184c1b0464d8dba1b641b183e10bc2084451f46458096164401886dd0db219342ee81eb0c8919362c883570d0200c404386dd0db215a42b085850bba07ac33d84fd0882111c7808001074109ae02585a90d4e19343718b370b2209ac78e46e38dba1b641b183e111c2183c2f046a780960d5c353464588861b6436b86448d4f163c3408031010e1b6436b85690ac207fc2c281eb0c0213f433d84430c8919ee36c86d7128e25fc342897c8c9b02b45844645929e1a0c4a6462b829604d2307c1f702f518361a7833d005200bc11445e78d7e28fa2d5c3e106c514c601886dd0db21b5c2f085db03d615ec34e423380621b7436c86d70d3608cc2bd8eb88a2b008c1d04031809600c404388d304fa3b340fa450b842207c223bc345067a0b92018c04b06ae00c404385850b0e02b40f881f7042228dc23b843c8a1306dc0bd447782f606dc512443d869e0d2c1a2833d143d100e2c9858487cb008c006404d809a02fa1a8c13300d2026a187c6a706a100c6025830f082e15ec36c86dd010e00c401781ad11a617741ab85730ac20d3c1a5820b03d20eec009839f0742101c322891b01ee3a1a187c087009600c401781ad0366249436e86d90af617740fb820b02f62bf2018c6dd0db215ec2ee85db0ae615a448c804b061e0214018857b0db21b742ed83f107ca0f841a7834b068a0cf421e83df09da21f2187c04b0af61b6436e85db0062) (ReplayFast.packedGroup 6 0x239e5118003000205bc0b988e711d309f407f82871431239e0d9800102ea05bc0cc88e3842e238a405c17502e205cc3c687b9006a1ff447282170fea09f40d0819914451fd60b981710f7205bc3fa8003000203fc40580d9143123960b781750002238e04d8a108f43000c000834902ea05bc0b8834d02e600640098017142a276c3d0878d0f72043401a8a190ffa239407f47a18026005c4ed88e303661e82471c013002e276c50a8019000600041a4817502de0d0c1a6817311c604340648a1901fe09c442e88e583be06840238a1091c7004c00b804113b51e8600b801911c61e8450a833b069a0d241a18a1f02e609c413187d08f4328541a481750686032401a82710f41238e50a8349068605cc47148e1869205c41a1834d067605cc4708019002e287c0ef8a1513b6288c0da87fd11c71f1c064827110b9238600180010ae20d240b78171068615ac1a6833b02e628a458789f7002a2bec0ef8a85036a1ff43e3810d01962b445558881026a025c08048db875e0ea44fd486f884621ba46cc2c3057606ba469c3af06c9234600a82130325233e0ab86f501822336099851f02951e461e28023073d1e2e3c880d90f15231e1ab84210801131e2c1857d0c42189c17f82c304f1130e263855d098523161ac835709ae12f2330c2b90cc1230e2a781649183007c08448bd89ba13541d048bb8ab6159c203485b86ae0e3442d88d50a42029a45cc803109613aa45bc5a5005e18bc78c84d707ad18de1218637100618ba45ac5a31dd522c60158297036122b62488434915710b405e48a98a563c4a450c1c9002200842c6859f108e064403c8899835e0c6c15d80308fdb16640c840858042004404282c5057e1fb40c8421b841207ca042c05d0436021244bc3d7074122562c980ac91270eac1c348398b2620e2444c1f303ea081c100887b844209e240fc209103d21d610585930bbd07662c6801103b23b12439c58d030d207e0f881f3091a207a438c59b06d921be12080910175219e22d836690cb082c0f948638a821a64202486189c6137c053485f86361b3a3f4c3230fd1216e08f8545014e13541a9422f8a7a08ba42bc20b0b26178a428c54902c5213e10581f090931234114481f802a0824056880d103e064a422c4ed086d20e6000882d83e607c40c7819310320bcc416481f85e6207a416c315103f08fc13c481b8a52052a40cc1930586063a40bc3af06c520361048015015a0b0c0c9462f805e18ba401c42b09d51ffe00881c90ffd200629083528fff063c17d81908ff712ec08247f3805e3c623f8c20703e51fb62bc81ae8fd7107420347e98a96125a3efc5a511a51f3608680408f97139446847bb87520d923d1c1f505ea07c23c9c54b08151dfe16b8133060207ca3b6c1d511e91d9632583068eaf1afc31e422f89ae08ba3a8c60106bd1a7e171869f03e604dc18187928e9f0fd42ef4749841e1cde16c81f28e6308443c3808102570bdc0958f128def169401786f68e0707c418982bd0db51bde0d682bd03ea0c4c36ec6dd03e91bc62a481648dcb013c017831d0a9a013c20381650b4a107c07d83a08dc708340f946dd83e21b6e12282f504f11b6623283648daf06ac367c31303e91a9e10081f08d13009c33e468582ea05cc010801103920172341c17502de19f6111809a8ad316842b4467b89220e2a32fc1b5033519360b781730716067406e80df0f75191629383b28c6f108412184ea8c5f16941cf461d803e21c2309c3170a8604bc0b0460d817e09040f845e789b211222e9c0c3096a1814227457789ce0b340904573849e02fa2b7c1b90b6915a601684bb1e3115862e9810e8a63139c24d450d8f86217c06587fa820f16340c641038206001c08344f787e21fca246c1f1062a07ca23bc51b0a421142223c1d3052606ba018c03111111116018882c888700c43ab443d80621e8a20bc03109ed0b6e01882da845f00c4117411f8062047a20ac0311e1110360188efa86a700c42bb427980620d4a13bc279067e09da1cac00f004a045c186436d89d6090c1b5c20503e10d8601881f1035a06c410282bd06a50d3e16881f486970fdc1c3434589061c1a19ec0c509f604d2186c0af00bd0bb617181f2856f003c44542b5904621ac06d87c485670a1c12b42b189760a82135c4b308a5053e007814e8473116c1b24233805e06ba0ffc21703e107e601581ac8253124c21c40f5803a222a077c0210019039601783a0815b082400a818e810f0a2c31d4085804200440e4806280f300440fc406d8c0e161202bc6bf0c6d012e01180ee806301e42c8804b010e015c1d280310c1a0e842b981ff0ac2101c1ab80850dba1b642b480ad01ea3c742c285dd07e207ac0728a4302522c14036844709f904a6025857303fe158420380310c1a01e436e86d90b2217740fb80850446024407a80ef11de05ea072c0310dba1b642c885dd03d63c741f880870b0a15bc2b086030c0e0394260812902a101e602580ad0ae607fc2b084070062088c03c823300ae0d3c1a58345067a3bbc1d782388467012c2b981ff0ac2101c018822300f2085c119813d162108e6042834f0696078402b83a5006218340ff85730ac2101c04889ef00c2003c21e423380f2015c1d78031009618342b981ff0ac2101c111808500f202b41a7834b03c2024402b83a5042e))) (q (q (ReplayFast.packedGroup 6 0x24e62cb826f031924de0be893584ca098c65249339946336407b8d08925f159c2b6841f06f60de42ca847a8a0f11c422780031e011416283855b0a0924b622f8436925712641c449298b460a740d8471385f21a541d946638a82102a15cc2b90cc51a4e3498712924f166c77349258aea0d3427549238b3624763018ee69237145c32b491582de05c409b87871435244e0b781730002000c08049118b461612050c2170141243e30284b108a524361e980968e27158c19d840a8b97162433385c88667162433385ca855b190424b415581b20ab419981548d67146c35947118e261c4244bc8fb112d242e2c08e86920714f425f4901844606b207dc0fb0a92058247fc247017d11d6239847506a523ee1d0841f1e3123d617d827091e717f41af48f18bfe1ac435048ef86b2180420148eb87761452474c0031e5910162a7840491cf116c39748e5844a087c13c4723802e1c8a471c621058e18a2093c003024e020a2a9c55d0abe3c642a9839c84330844285878706aa0fc400b807f0432020a470c263074705fc1d1825891930b440f94863876e3c02403c4690a5d1fd622e8436814f0d5405347e3801e3a1a3d7c59b0e990ca62ff86b10d421a741918306827f15ac0b8816f02ea158c09f843109fe13f43d780e90d120b8c2f58133042e030419447d187e201f23dcc59d0772162c2e647b1800601f23d7c13f086215ac2b184fd09fe0bb43d6c21114211e9610b85ba85630d240b7833b02e600b407f82b102011e8610b834e8f1f019402f801103c11e3616882588f1315ac2ba85630ae2232400783d713be0ebc04b476581fe040c01684bc8e63009404e470b891e124455d470988ba0d9a380c4910e0d1ba61d281b30b9d19f60ba816f1db519e63028ee68a7727fc1d68b50865715c40ba857502e60174032801307a104fe09f816f02e2293453180c502660b44508817502e214cc5298561148904fe09f856302ea05bc0b885750a761004050809d030a0004003802500fa05bc0b88a1b065604ca29dc13f069205d40b78343069a0cec014809b0d06085c29d8a2310fa0dbc7928a188a7705d42b58730827f04fc29d456184c6096229dc17502de02741fb83e10a2313a41ef44cf93ce06d4551436f82de05cc06186e8827f0f842748029027e2b641fd83de865f199c311432b82ea05c410b81eb00f60ca2188c6050b0904fe003817102de04cc012802709d204fc18881f1042e0ca650c8f2514450c461f0817502de07ac050814387ee0f7a09fc00102e205d4067c21100f5025e0ba816f02e205cc00080030f42033c3c68789027e032c3d68143012e04d44778ad0828705d40b7878f02e61e240b8878d02021ebc06d88ef155504fe0ba816f019e1e3c0b9878902e21e343d0800300020cec33c8311012e04fc3d68a770a22133c07f83290286055453d853b02660cac3d841438e121c2c76f836f02860cbc087432b8c96218a194c329065615840a1431182de05c409a8a7a827f05c40ba80cf0f1a1e8400080030cf2025c3d68511067605bc3c781730f1203643d2813f0e023b2c3b287b102a714ec18881528cf305d40b7878f02e61e2408087af01b629da067c7e3019e1e840018001150a05d40b78171148a29ec04d813306c605d40b883e103d602020d0c2f10cf1033e3f1800f0f4200042b8856302ea05bc2ba856b019e238433e88c8819f05cc0d081710f721f8c00a834906860d9406782710fa10686000800302e605bc40387a10fc6003c4fb810d155603fc01a80150fea15c42b1834902ea0d0c2ba856b11c209c4131885d0342026c464480791de201a405c5890cce173a403c00100061f8c00a800f100e1fd2377cee50ddd201e1a48171068609c413188068feb0d240ba816f02e20d340b989ed021a00d455180ff0fea202c3fe47f582e605bc4f6810d154603fc01a834902ea0d3406487f510ba202e0ef81a10136294a3fac349068609c23f1c00302de05c44748a1511d605d40b887f50fc61e323fac8eb11c623c44058a2311ce1fd413e8198901723ac50a87a1144e05d40b9880b13b6019447788e503421fd2405ca1511d6202c3f1c7e311e503361b280cd02f923ce064825491e305d40b981b3006a01944ed48eb82e205cc3dc88eb11cd23a6168813314351f8e4738003000215c42b1817502de05cc13e80ff14321f8c0d98065035e276c2d185a5147a131451584990f1600d43f247e38002000c0b9816f04fa03fc50c88e911ce1f8c0e489db0f9a28523f1c001000605cc0b7827d01fe28643d08a2706920d0c1a6833b143e285447787bf11e2037c3f280970fc6033c0be48eb91d62842477c0cb06c923ae000868291d305bc0b9882501b21f1a473c8e71429238e000817502de238a473c17502e6239c03289db14461e845138571069215ac19d801b11d221a447787c7037228cc2c688f3054e166c2e7866711d523ce47788f111ce05d40b9806513b6288c3d088e910d2289c0018001069205bc19d8101012e1f8c22e8a2d0ba60a8204bc5710ad6025a478c16f000605c409a8a1a91df239c0ba817300ca276c51187a111d221a4001800102de032c0868a19020223bc01a819c91df15c41a481750ad60cec3d6847911db12d4150486982ea05cc43487d9006a1e92474c003000205bc0b988e891d7120451c84650fc5) (ReplayFast.packedGroup 6 0x314250ec45d08b630aa50bc5931b31284e0608d28941f163c6a84a0b84c630aa504c58f1385281613189ba9403116c3dd49fd993a276c6a449fb994a276c6a849f98b0e26ea38ac2870e2927d613283a293df03046b789511a3927a6131817c93cf098c4f2c1b502f9278632d85b493bb33cc72589db800e1c0a4ebc1b702f927562c785871cd507fe0bd81ff0279274e0db89c693a306c415e81ac939f273c6ae858b1ae9273e2c485951ab52736057807a939734544e4c0c11a4d271e143819c938b13a421c49c39a42030469949c1852606c24dfcdd5018236624dec10b01a526ee68f80c11a611c0e341857904460e440f28703014926e61118928936f06b40d882bd03d125360df894c936b088c0f849b3853a19524d8c3ab0db126be0d981e4935b0eac11c49ab815e001c001830d05930b2403049a98ab6159c20049a784d211940694119823201724d2cd6917e2268e22e88d28f9b0eb40df87cc933f1644712411d89220e2208cc119023a1394030499d89aa11e24cdc55b0aca12fa4ccc07b00fe14a478943f387e60d4a4cbc53f11b9265624187f2932712cc1d04991836e06d45c8498f8afa0162392c07b0e4a020a49fc17102ea01ea17ec2fd05f624fc1a082fd05f602f403d4969839e09e2454c1b302f91e2639981f08a231444454878912d125f61f580b700fd1e261ad892f131e03143c449699322161c22a857b125e25a4227848312fa11542bd8991125e113c24189690b0e119439e8ca2932324bc062898f992e1194665498d864619424c5c221036124fe041842900f524ce18982789153144449988a9127d261e19a8341067e0a8c0f481ae930b15ec2bc8986916f0bdc78948a98b0e0d6c10887870a1618dc45487898b0e142c31b8787042200bc2be800d001e26143c4856d0aba101c45b49858ace22ec45b47898af625c425585870f1212041f584510bc21a5e34b89849153000c06288a907c20d9a454c5e101060be4454498984ce09623c4c57d0af615e4006878906a6261e24f88bd089d1e263c48a66930b0be41d948f984f20a4c47c49838ab6157424049818ace15b4240497f804206ba47cc1d1035d20c647c883101b61f3a499c587126624d43ea483387f6331215bc021056d1f563c687868f7b1ef441980d90fa924ce4998cd492fb1cf4684497b857e04723dec0df01ba1ef24b8c44f12e2114a3e9c11b0fa525ce190816492e31464240496f893e0f04072496d890211424b0c3230815085610a820304f124fe288893f12c225bc21a848306ca0e94072496b84ca228a4b0c3dd19f2161c3dd8d0092af0b443c3494782fa0d942d88616914705f40d988a304ad24fe2c3893f19ae255c66c493f99aa161c499c7bb19b114560ea80628a2315ec28a8455125e24cc49f8ce90a2233f44b58483096212cc6868cb9051a1d5c66588bf1a1d144622a83fb0aae0e1c241835d0a22112a49fc93f12da119422a857b128e12c425989610f3632524b6c4651936119422a857b128e120c2ab8c9e92d7113c65280c31972259613182b2928f113c4a88964928306d402049339282336a28ac97312e225b428a8933128e142a499c97312e225b428a858706ca0e942bc896b0742008c5c881b5126525ae25884b31a1625ac65b451599d2161c6738515096212cc675879b195d25b64b9897112da0d9c1f083650b0e25f41d4897b1a1125f62c38cfb11a608442858b8d091a08a4007824100fd25ee2c38365075233241b283a907562e442be861d12a232da4b6c96d19c525c64b88cd50b0e33644698b87001e008c4458cbe92eb0eac1b2497392e60f744b7c96f1a0525ce1ee8cd692e30fec1c3858707523362253c02d0782129c1d0496f86ca25bc30b817d0b6225c20fec1fd03f525c62c38d0092df09a4650496d8b0e0d941d48ce692d70a342c3819d036a06dc5c88cc9001e008c445492f925e216c681492f88b624ba4b4ccfd08ca327a4b3c26510ed25960618c9492c7042c02049619a1a1194653495f818615f44aec00f1d81256e0da8763033607fe0fb81fe92af20fc4ab49598a320d4a28ac57911a60d9428a8b8892af15e44698365170e14561d2851492ab008c1e283a092a7232412a43dd86ce0f7421b495184ca0aca4a7c4bb08ff00b41d0447d88fe159423e494d82fa18442da494b836e2526132817c928f085c09e47a18f42067a4a2c6171287120c13e865b0ca925062328c98927f119464d4737841a1cda280c501122924be2328ca090b7116c22e8ca482ab05ac0aa435180020d42222c59d088902160e480848f13005c3c446d58b32216a022c6d50089240620e892e8a0f1804283461d801e187236bc2210dad183647f860c8def1bdc3ef46a7843a1a9a186c00f06191fbe2ca87ee8573134c15c45cb8b36172a199c59b0665068628b81a083cb009c48041e383ca0d1c0f148078796201a41cc20b10711986269866084d7030c13544478b36111a2a8c0230aa124a6015892881f70c7407d436f805a0dba3f9c5a50fe5231e2a588c68f2316743c84405864a1012461c325118503962d280e491431a144504531859a14c2430c35510c115ce217857289ef164427b48d58b3223523d5c02b0f5501ce292807290f713a42418452838b06bc0d881c7038a21ea49ec00d00be0304164c2c9023924ee1ab85a50b09)) (q (ReplayFast.packedGroup 6 0x2cf465243bf89da0f7459e8a1d17522a541df408b9af6022c4a88265162235525a5c7d50b42002c2c285fd166e180c5a58b51168235d25a8c71511a6116c6a88b4f95c232925a5cd791af6116c46943bf800e16844ed83c307d60efa045c7d5000e000c5d68d4711b2022c6aa49e184ba27843134b4988b620f2547c5a1151d2cde2d08b37129e0e940608b490016282447986d91c052cde59b8b490016168447989f51b812d263ea85a1001616142fe8603166e2d2c060894f16920e9411c8e1096972d145a4c8e113852d164708d249677098c5884b37966e030459d87d515022b7c4164b3b8b422cdc4a783a5167603043ea89cb14f620b259dc45d06c92cde3ea8b371b2e2ac4416c003041620b259bcb370b421f5400585850bfa2cec54e89c393862d062768b3d88b610da59dcd9f1b9223246924501867615ac1a182e50a011f2e2d0800701821f2a464c26704b2082c4644b378faa16840058eea8817151c205460f8c1e07b255ac28b15692cce143828b1cb52cbe17e8270964f07940d989e8964b35c40628d3481fb0b4407e817a96432a6412b808708aa1c7258ecc950182325a3d2c3f70f492c660608d36962b0f0433985c89623001c4514a939526193a586cd350182348a38ec65b0e39207e52b881f18152c2e47d88970aba101a46cc68511b12c262fe86670c4d066610b8198877f001c4ed800307860efa582c6670c9d2a7622e8a9c95eb1f5457a4b0184f2239457ec2dd03d92bde5708cd691fb0b5c10681ec91b31ffc47e81c900f206bc0c8823d0636236413c4af58006022a44cc8470396064444c818e951f19543278a8f1e312bc634d8319092d2ba640f8209127d2b860038a258d06088c37b408b850e095c045819c8bcf18a431082c70bcd1f2e3e58929144a15a42a68162956b36341438de6955f1a9412e8628939307dc0f649bf8b423baa3eac70113921f544df80c11a5926fe38089bf1392346c3eac9c90e022ad40608aaf04ce1f546214ab58e0227244df857b001615e42018d9504c61f5461a4aa1954203040618df6954336140628db694eb07dc1764a2b84d21cba512c5690f96026449449c9937e289455080c10b26272453a8ab514552a864df8a251542161c2c789bb1a422ad61328ab502fa06dc5094aa1937e28942c98d14944b23845508a24942f161c50b4add8af615e425d865495ab0c8c3c94a25937e164c54049fb836e27a23e5c29d0976253c0d787cb020526fe38a859313f603144df8a2494b30bcc13a49fb937e27ec52c8593156f27bc6e94a5d8e66142a52cca5d050e26fc4fd872714b129764df89fb0b2629721f9c1b719050fae1f583f2877f02bc4d5807d077e2ada4a3c46504d2251a0a7cb9f029e3082566c46511a52b161f08126937f27d44df4ac1821a034a55ec58f0b0e342255cc1bf13d128de1ff83fd06a5276e25b83ff1e3126fe4ed89fb13a626fa4edcab9146e163c4ed4a3793f6031451b4ab9957203142c78de4957327ec2c78e5893f729b42c7859313f61c047198aa11a8527ee4fd8a6d88b60f724fdc3dd0b1e27ec55c845d13a629b255cc7011ca62a846a849db93b6332a4fdc58f032a0f7422d845d13f52ade0a38352956b15e4559c00712d524f649e806091f3087447c41ff836e07fa557c58f1bf52aa60fb850891f3088447c4aa589261b321e1c4a507860e82550c45d0af22a76003883d907a0d9254cc49308692a5e352862495271954547c31f0f252a2e241828b0ead290e1e089dd894a0e824eac5911485267e160849a8e03164c38089d513ba267c0628a6495032a0406280c31afd2a066e980c11b2d27764ea870113ba1644510c59313f927762c884910e2a27724fecd930182373a4eec9d50e0210d44fe8a2108be165c4ee4a3d818a03046d649d591c21c044ea85911479293668b80c31a99284e5098d16947b34ac0608d18945337b40618d8293ab16443808a2913aa27e451e80c512a2391a4eac9d513a6163c7254a29832a27e438089db145203146774a4b9a9a03146944a298e0228a251dc5930b1e161c71f42b99a6203146b6416b88b610d20b4c169018a030c6c441699c0203046df40d182d205ac068411185723d2c0884a2f8b1e161c72f49f98922155a4f7c0c51a7d1c064f78701145e27e45198a59018a164c2c78dd694670ea436c4a2f8e02164c2c389f91c7203146ea49f991c227ba4dfca2f018a28ea380c9ef08ba1eec4f789f90b0e164c4708701137d27e62c3858f0b2627bc4708e3e93df27e44f78a099412292c0618d129413031452549ef93f2164c2c78a0913de28cc4a88d2693df03144f78d3e941329340628d3293f327e453c8a01141129e6248873c93f327e45364a718b0e36224fcca7113f129d62c38d3094e3116c4564a6d8b1e161c6ba434b86963a5a50fc593143d29962c98a6494d3165c2ca8dce94cb16446e74a618b1e16447144a5d9c32276c66b4a598b1e164c71d4a378b1e28da52ac465128d29462c78587191129362c78d6e949734740608d2e948f15340b04a438b1e37c251fc3f7099928f64a88a2893ab16444ea4a3b8b0e163c70449ef93de32844ed8d4c946f340c4ed8e589467325c4ed8d28945f163c2c38e7a945b375c2cc8df09457163c6994a299bba276c6614a259b9a276c65f4a219c2a276c6694a1f8b22) (q (ReplayFast.packedGroup 6 0x167425349558b3a25524a7c5a1129d2e3600780af003a01825b5c13b064208a25b4c1b504b60b440cc81f496c711746964b61804e00342c082e096af0d5c74842e187220794052868306260b825a9c5ff1677163c49d4b2186ae2c5e2d088f28d371ac434d4af58b1e3c4236ec2631ad11a0e2d1802704461a0c4e086dc95d31ac43104ac5802a2ba2559c3c50b9d25a62cf81e5004e1a0c11381d312d11c0e0138702955f0a1c52e4a778b1a2d82512c5870b3e1e444aa83c503aa15142e784d90981270e0178a24935b167c0ea897e8c7b009c2cf863c928700bc4b548af88b6099430b84351286095a36ec1e50446089c36e432f86ae1be212fc5fd065d021e58e88af010e097c5a58b0c915f270c043825f163a26ec44cc3fb0fff0ea41c34685966e1a12043cb1704be226458b825f0ffe22bc5b3826308ba021c3ea894706ce05fc4d683e103ee272e35885e28fff2c5c12f8b6713861ffc3a78a770b3e2cea4e1c0870faa002c0c349ad9b7603046fd48af9b7203046fc48998faa272a3ffcdbd018237f23e9c6b10422178a3acc20b0d62177236dc2d101491a161c388af0335199613e8aaf02f518f63418223014a07940f882df03a61b6a100c7ff0d0a072403c82011385097e4fc8b1d162e18f46b480870faa1d6412f8d668c7b2c5c043863d0cca34f231ecb170faa18f40434759962e35a422d8a988da7082c17646658faa002c45a8af51a9518f60058187116a35944e98d4a877f0774167425f8bfe2c82043c3bf010e2c7456241538e420b52043c6d3010e11744564087877e021c6a386d30922054c6aa873d01ae0efc3ea800b000e000c6bc859f0fa6226437c89ad1af5054e1df808715ea351a043c3bf0e2a355436984910faa002c559845b08ae35ec488873d1afa0a2c2488257010e097c33280e30c7a1d647658152969b196c2e74ab3915a1b4a44cc8d9141a2262369c3bf162e2acc71b8b4d0da52ace58b83bf16c52ab66e880c11b2929de6d180c11bbd272e5ab80c11b2a2ab441642278532089c0d846d38faa20b21dfc433077d1b4636886d30d19270e36b8278877f2acc3ea89c313f2272c1df882d018229da4e1cab30faa2d4c4e183a304ba2da4586848f0eae1afc02b843504a61a3432d8455152d2da600589110df2284c0ff89ba96a727e4559cb1716ce1f545598b5296cf34b40608d1a95672c5c38a8d4b162e2acc5a78d6895672c5c3ea800b0b4624445598d669133226446c8bfe96cb123c21a4b6391c235aa5b0c59f11312d762fe86670c411a3e34782588fa7167c3e94aaf836606aa347caaf0d1d24462fe891096b70e440f2885f05c10efe416820b077d2d5e56c882d1ba12d4e544882d1a792d2e1fd8ed0962f10c40934af78d62176a570c6bf0d152a3e249861a841f083c16b81f2914f17f43338a8e8c370a343ab443389da1fd2093c08b08660a1c5a5870d0866022c14388a714ba186c2ce812718a9186e453861b18a910ce5a984330b3a229c0938a8088672d4c219474f85121c32219c8a70c362a02045cb4b114e022c3ea874f0866169458b8b330e1910ce5a588e10e9e035c3ea88a7162e2b842198af68e9f2d2c470874e96a723845a5474f914e2a043ea88a7162e16943a748af836622ba5a5cb4b0e2a2d4a58bcb17105a38625a9c8a714962b846504b4b914e28223a7c82d0e9e2ac2453c8a7163b11741ee4aa5836e03f47514a9d864a125a453ca9d114e1e8614487a11d452a76453808b0e2a2c32453c8a701162a745528b1d11c2117454c8e1e963b2a944708a9d114e2bc2552ca9d01162c745a5857f0b3a2a946a94b5185a22232552c7d51a9e2a945908d509697002c3ea8a9d163a022c4538d391aa60a2c249879b1aa23c443ab8d54963b2a745094045808a010254eca9d163a022c45385a516762b8466e845d15312c7654e8b1d16962d3e14584930ead2d2e0458ae1194d2c7658e8ae119512c762d28b1d15661f5400585850bfe2d3a58ec8a715c2326254ecb1d0b4a2a72312c6b90c492c765708b1c966f17cc2f74b2189260a2c5904b1980163c42578cd9101823732562cb191a492ade3588af111e1287635886288867022c3ea835b000e000c41684330ac615c446c87d3143910ce416820b06760d34219474f8182002c3a74a1d8982225a453c8a70c35249608680e08d2b1a542f148a78b3a049e3ea882d124a049a30dc7d506b6002c001882d04160bf42c2856b0aea064c49f83f50c36178a093c7d506b6000c416820b024d1f4e0038003114d1d3e416820b05fa1aec1dfc33b06860b940f941278ad615d449f874e81170efc0938b37011616843e988e100163864143886791e61c9c71d47d38b42049c1df808b16762bda1dfc5a10faa002c2c285fd05fb000c17e43b181ae00cc08687d285fb20b4105834306920ec2093c5a1153a022e045800b0b4223cc3ea8a8d1ade20b44fa8ab6819f0bf413a408b966e035c06387d50b42002c2c285fd0116300c652886704222b143c3408b8b422cdc06b80c701160efc0038a430006049c0b88175019e2852093c4ed000e16844ed87d5001616142fe8437143a08440938786877f001c2d08a430faa002c2c28603153616840038c2f195208443c389db024f0fac093408b966e2d2c2d087d50016161430185fd0116035c06383bf09da) (ReplayFast.packedGroup 6 0x120c3cf40cb8562032c0b9816f0726040c24181a901fe0e242ca8003074a3c0451c87d8835305cc0b783930206120c0d480cb0b2a0d5415883810ae2158c2ba80010056009400f87cf107610241ea86471e02019c22a84350a750e4e0d480cb06aa0ac41c085710ac615d414e8393004a007c3e7883b08120f54324876500cf15d41a684eb0692079c19d822914ae277c53380670372220c2f28886872706a414e80cb0b2a14041a481750aea0d340b983930026017402f83cd03c213ac3ac43938aea0d341c984eb035217a4065439385620e4c39883810ac615d42004393819606a41c985e986aa14042cd86ec87270d240d4829d069a079c2b882b1070215d41ea8563067608a420485e90eca0ac20d4c0cb0b2a0d5428085ff05620e042b8856302ea05bc2ba834d02e612f43568103005624ec41d8393034a2d0c0d4832b09d6026c308864b0ecb277c1d68a668c9715d41c08563081215c425e8a6314de123c03389770bca25e2065c50105620e042b8856302de05cc065864b12761d92325c2b1070215c42b183490aea0d3419d87e507a2192c0158025003e1ec40f384eb081208a42f4ca5713be299c0dc888310a617a443f464b82de05cc28080cb0c951f960b781730a02032c3e7864b81fe040432585ff0ac615ac27f869a8f9f166c2c4850100123c42065c2b107021c0406583930d5a166c58c46ad8ae2158c1a4816f067605cc25e82a102050e4e005859f1e21032e2b5857108f20ac438085ff0692032c2248ae881970e040038175000605cc2ba857107a2017c3d8856b08f21c041a48171069a2c643ec85a3010e079c5428b3113ee2c3c0dc87fd0f8e032c44042b18d5a0ac40608501138a0e4c2d08b908727271440282b101821ab41a4816f067605cc48f82a10206021c48f87cf0906002c00187e510760e4c7808a3988aa10d2503c34f04b11f960438ad08f9f0d2419d82a10ae20d0c2b585950b2e11e459c8a85161e09c43e782890fc9271615880c115b124ee2b88563069205bc19d8173097a0a84015810085630ac4402816f02e624ec2418101004a297a49dc79f15b10ac6356880502de05cc01682b10202120c3cf891f96a614023e7ca8504c62bea3cfc16f02e2271409a46ad900a1ab4544891f14f514be1dc852e806b05d40b987cf0f3e00d40be491f805a2a540b78173018203fc080827d0906247c37e8a7c923f0d5c21a845b150a20de00c800c8d5b20dc48f826304ce2c1c5a386ad1471247e060816f02e21e3409948f782de05cc1a28100906f15ac2b18aed04ce13fc3c68914900b05bc0b98b3f100a20dc13e87d91cbd20de5468837165a049c47b88050b4a0d5c0b7817104ae096c13182d115fe04cc35d850091ef2d543938a8c906f2a34016834906860d3419d883702ce21f241bc8050b4a0d5c06088371077165478885018ac6140241bc72716a91f960b881730fc920163ec82b08fcb23dc3e780cb10091f660608ade8f7f05bc0b988370fb21efc06f87e4906f20ec48f80db106d20ee06e80d910752216248849916b11ec63d888db1651217632e856e8f63236c59883ad13ed18462b8857512763afa2d8c17502e21ec213dc349068609ec0b88173075e27b450389e30c2209a448385b10a19184623289e3037e0ebc42e861111093b3e21d89149d97158c0b781710ad604d409982e309f93b1e01585710ac605bc0b9835700160d6472f8101053a12f275fc59f07a91cc60ba816f0e613af61ad89198aea15ac48c4ebb837e06e457c4eb986860cec17243998ac615d41cc84089687158c19d88b5092d236e46d8a0307562d0a75bc40101391fee01687fa9d6b09140f34eaf89c2046a755c52108f53aa62a284c090c321842244ea78a4a22da437c86f00c93a9626d84e1089d25ee270897a9d43092c05f4e9f803e03fa74ecdf709da37fa74dc593031d3a562bc85da9d27109c1fa4e3f853e0a8c2d181ac885f10bc71f4e91841207b2747c5a511b111be2378dbe92670aec4994e8d8d6223c434e85410a3213fa3a0c48f05121d044264e8b853a00ac0d748318b3a16123dec7bd10613a1628c854106a53a0e6fa84ed1bd93a066ed84ed1ba5058e02786e50a9a058c3ef4e7f8766177273dc21d06d5397e01580fe8fdb00643f64e5b9bc213b46f44e538a36140a523c00f01dd21b6523886d1a99291e232845d1cb1027e04d8a47013d06ae01381aa9c7f093c05d40cd819a01026e4c601000e113c000859519f536fe30084509b7b0c6c12182788607177c2ed83030a460eca6ddc60108e2113a0ddc1bb02f936e628c84d50a7a0d4a67dccfb1e0119de33b84e7020a040418e82a09b4713b434542c185760b043114d4385e609c267dc37f045e1142671c53f06a532262a2840690033c041bd84d51001212e1de884b0b912fc6099854302712dae2418658962b08f45b54a69850e23e610587888617168c47c415586160552100c02104010bf62c982fc86a3000c1a84445805a11123e9c58f0fa5236601088d8947b167458a4a29947a28a2516ca6914591456010851492fb003c4be4085868e021212fc58904bd089e2d1822696bb16245ae4b918b1e2c62416c593105901b61ac806c9383168c4e049db8052276a1e1c5a10785290e2ce8a428a0f1654283430d803a0c32357c0130d5d1fbe30087ee894f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe12195c00f06560dba0aac005127d050e0a1813f0811050e0338a4902aa2afc1c9817502de050c04e440980ce001c2808a9e8727019c27484ed153e2ac4062850082ab00d40aa438594320206108808086573af449f42a782e205d429942738c0619520efc34d0676169401a82290f5a07c20aac0671491022e2c885848073082c74d4035869205d40b7834d02e61a2401a801d0cfa00e40458155071e1e3a045c039006a00740ba816f0d120d241a6808b06b2181c0ef832b080607820efc173006a05d4357808b00da0d6403381df15561f543f18a1883bf0d240ba816f0d1205cc01a86af011601b430383590072007433e8571069a077c49881e100ca0e342c7897083bf0d641a48175069a05cc00187d500ba2a1458781e1050e1aec3938b34811705d401a817302aa1abc0ef817502de1a240b986af0116007404d823b842e3c920efc0671556049c7658a9e81172c3c0458ecb1591055601a801d073100e601a801d07320d5c2ce891d06ae16742b8803512aa019c2b18075098100d60ba816f0d12019c1c2803906ae00a404d821702aa00d40ef819b099e067c439853a83bf3c9401ac17502e200d457c8533144500d6033834906760a7c1ab859d0f3a2c7c553834302ee0994139803505162474591415582ea05bc3448155027e24541718ac882ab05d40b78689070a00e4014809b013a05540d28349069a079c10b81df00ce0d240ba816f067605cc143829f0f8a208c3ca80db006e21ac1c6886883bf019c1a48343069a0cec452813d154506a6143878882ab15d41a684eb0692079c050c17502e214cc2ba856b0416164c2ef818f00320fd201cc17500ce05c40508039154614cc50c4039870a10241a6833b0692019c1a180a1035222941d681750072180c153816f0d12079c55381b90f2e15d42758883047605cc3e3882513b20a7c1c483930a6e05544f282e90a1106a62f28923007102862f280390c0610241c2817502de1a241a4834d0b5a0eac0d487af161e21cc0ef8afb036a02822f2c009073102861d5817502de1a2430187af01422c3a0d4c385081216b41d6817502de1a2403385710ac60d240b8834d03ce06a42f285e9097e0cf457240a182ea05bc326819b07ee02822f4c5e9070619322f4c17502e61e6401b87c88bcb1ec41a4834d03ce069400c85991d8916b601c8603054e0e140ba816f0d12019c1a4833b0b5a179414f87be8bcb019c2b88563069205bc0b8833b097e0cf414f8393050e2b222d6c0390c060a9c1e987bf0072019c2b18571097e0d6449143d382ea05bc344806706920cec14f42a78ae215d41ea87af07a500e620480670ae2158c262817502de1a241c282a70b5a0e2c1c483f7013a001c29d834902ea05bc0b8834d02e61e2c01b80390f92077c299813f0a02286a2d6c53b09320a1c591453b80ce2aec1448aa6854f05d40b7868906920cec03382a70a7605d40b987a70fb600dc1c4453b82de05c42d6833d0a7516b6033870b110a2ac229dc067153e12645794409827e24541718ad88733158c0ba816f0aea3ada1c2c13f122a0b8c4f543738ae215d400b890c86df05d40b8800f00f906960d28ebb163506a658981a913e106960da81b91605019e0d2806706de0dcc0ba816f0d12297a1b9c373004a0e121c9c571069215d41a683d503ce21a21b9c06701860d240b7833b02e60dcc080438580ce0dbc52f81a5827e0e6403380c302ea05c41a1834d0676245420482e50f6a12d42d681a5070a0e4c11481f1123201f4508438580ce030c303845106b215c42b5859f0f3a12020d2c06701860cec1a1891508120b94303845107320dbc1ac857102ea05bc2ba856b02e60f441c28e9f0a7601940d285850b1e12022d6c06701860d240ba816f067605cc012868910690e16033836f07321ec4061833b0686245420482e5070a1ed2204c067018614021ccc409073114060b781710269102603380c3069205d40b7833b02e6009408080ff096a1a24150439980ce29141cc847114d6099c033816f02e61c9c12c827d05a23b3c081439980ce030c0b7817106860cec09f8915026a114430382e48727019c061834902de0cec0b9800112260dce47680fe85fb0dcc22842b1948a098c52941a9875a2c6a033c06715be05bc0b8861080cf019c16880cb827e2452033c0670352007c01585e501960ac41c085710ad611ec4c482fd1d3229f217ec9e306760d0c1a6834914fe15c42ba85990b1a0f443d88a8503ce2a4422d81b91101019e0d4801f004a00ac003839301960ac41c0816f02e217a400480010c8e0e64323834d067608a40f885630ad613fc48a859b0ae215d41ea84eb08f63c043d8891900ce1a4c74a41a98bca0e4c06582b1070215c41a48171068615d42b5834d02e606a400580c10e02021c280847b04ea1024323859b09d6126c324845f04ce241c4828ae50b5a0bf428646498ad615c423d8003069215d41a68a851e020f5419582fd85fa0782323ceeb0a0106a62f288f714f605bc0b981a88bcb05bc0b885e50c2303042f4c13f026914ee1a48175069a05cc29d45e581962bb229dc01f0f1d10260b781731d8e0a7472f870111690e4e158838102e605bc2b88563097a040c13e83931d9a24521c9c2b1070205cc0b785710ac612f4081893b018215ac27f40cb8196030476541a98202) (ReplayFast.packedGroup 6 0x4320b2c31702c915ae2a781608ac723a40a8455389ce0b3421f453b8a9a1faa29bc2f3062a039a1a4c471069114ce2118ea08a2b05740ab809903ea14063d182e4899f0a2c77b44c7896e3c62260cd9d04ca371a240c1b503720a2472044759a7206e46a04467836e2e7a222c2870512348a221c3db070d11061f8837e887b1c447128e3b08ca34fa20bc2631a650df61e2894e834316fc0d040ab86ba02ac233837d0e75105629f8552881b16943f988fb0a7e0432098c53f0a3211a413c810d02621d7a050c101021213840504409804a055c08040cb804a032a1f5c02d132509ce380858480a70a7425d85a106ae1fcc072802f036208cc006805307d6225c2e3827315aa194a1f5c55d09c609cc4b0865283a3080c10e81ec839b07340e880e687a70f4c5ec826717390f4e132826317510e6620e8397878e0dea1c9c54506f610741a9438f889e265c22943858c0211c401a407586b201d20a1c58b06f60fa40a14373878a008c0304035806a113a1b7c0050b090d8617980e6806b00d467d4353806a20021a6c0351b790d2601a8dc8868700d4742433d806a36e219dc03512650cae01a83ea861700d453b42fd806a20b216dc03516010ac601a830a84f300d451b4215806a0852124c03508e9071601a81c4845f00d426341e9806a22220f3c0351071077e01a88e4834b00d41174175806a1b520b9c0350ded05c601a8360806300d4018416f806a11120a1c035088504fe01a8416826f00d416d411f806a047a098c0350829048601a840c821b00d41a940e7806a09e206fc0350af23c6429f88fb089e26144ac40dd8af200ac14e81af0caa16f4165861f09be126a06dc249100503664d6851501ce25ea065c1570e7e032608080a1857e0482040c0350186004c1dd84b3073a0e842bc857f03be3c041358477083a11a4671406786aa1654488403580ce00d40b78171027e04d400181750f5a0372033c06702de05c401a813f026a001c1cc4067806a05bc0b8813f026a03140038003026e02041aa80670ae2158c0ba856b0192027404d80db0d02088c1e981eb01421d74297859d098223cc23d40a1810216440b981750d5e00d4062835500ce15c42b18349068615d42b5834d09d6079c2ee80a1076609c406c839711e61302064c0df070203240658173010205d4357803502de05c409f8135000e04dc033856306920d0c2ba834d0676101c508820903d61dec13881e91c7e1f7c0d282b10f85037e09f803502de05c409a800302ea037603d8a1081b700d40ba816f02e20b8c5208a73072601ea065c173010205d4357803502de05c42748135122a050c06580db021a13b41718a9a81b705cc04081750d5e13a448a803509da0b8c50640cb806a03140a18a8d021a27fa064c0cb027e00d40b78171026a000c48a82d10102050c0ba82fd01ba036c3fb80c90fa2285206ec13f01ba05bc033834902ea0cec0b987dd053e1a2409840dd828605bc0b980df01ba1f0217ec03502de05c409f8135000e0e6452f42b58b3a3b720efc579071e0dea098c03502e602040ba86af09060d54033834902de05c41a1833b02620004003802f1d9604d414f8dbb04ea03642c5859d0a5e11042c240d981020d241a681e701b21fb40d241318906158c2ba813103be101c78c41318102120c3ae803502e605d435785630aea102409884070fe504c601a848301020d540a18067069205bc1a6833b02e60a7c0f380d9034a006400681310f82037c3ee41818b321bfa065c03503020b8c0654181806a0604062813f0a01060601a808100ce15c42b1834902ea05bc0b883430ad60d3419d84fd122a0bf425f82b50052140404e809b00060e340f5807b03021154520884510f90ad615a8173010205d42b1856b09fa0d240b88a11002e14cc49f88f505621f5a15ac173010205d403385630ae20bf425f86af02860ad4086843913fd0bf62b1856b09fa2454168817102e61f9c40982b50193032412c42b588722a3201ac563068615ac19d836f010200d400b83f10679036606c82b481170d5404540d981b2050a0d2c1a5140627b40db89f0856b050c0b781730569036606c80df01ba3b8a06cc14302de05cc3e480d9104d0a9e2ce874c84f70d542c888b482ab08a4285409780060bf201ac0351421020609f843d14f60cac09f843d13d60e142b5857501020fd41538097028604344d38ac2812f025c09f843c812f0cac04083851d7a15ac2ba83f502aa15c41a4817502e20d34299893f099e14dc1b98ee715ea0f5c0f4849b16be120413d809686e700d4285834d0676077c1b988db0b3e08a229bc56b0aea02041fa8eb90f0d133e2ba856b01020fd43c3834306760b942ff8aec865715d42b5808107ea0cac1c2443d810215c42b1817502de05c42ba856b07ea246421e800300f50e1609f8a270102246449f80030ae2158c0b78575087a2b42040c081070a00d452d433d82ea05c403e408182ea05c40408385069205bc0b88343069a0cec29b833d0b62133a29bc16f02e20cf476545098b1e272a040c08114350e4e0f5809a870b0e4c1c2834902de05c41a1834d067604fc09a85b1018a133e043887c87270e4c1c244098ac605bc0b8856b122a1cd4099439382de05c409f81350b62289a1c2c563068615ac19d836f85ca140c48a414380ce050c1f0817502e2)) (q (ReplayFast.packedGroup 6 0x2342ff8621084e0d5c175800900160d540028803058e0bcc07385f9049a093c2718a9d00c219042bb41258d6217fc34e869b0a36150c09784fe811b01bc35885ff011a1a74309869a811b01bc2db80090b1e1ac42ee85ff0c42200c16388c70a2e230c046813704862102046c06f0a2e17fc2c786b10c4214242ee84270b6e0d5c1ac82eb0c161a043508125011a1df40d0876e811b200c03783250bfe163c3588621058e230c28485dd084e16dc1aa86b307ea001428b86a1024a1ecc073826f0b020024156807b011a06c42a7810d015e19a4339835707c220b433b42ad858e1ac42ff82f10d421a742a08641153901be2ff858f0d62188428485dd084e16dc1ab835905d60024005858110060b1c18c806f05e21a8434e8541063e0ab2178c2f306260d341788e3e8633109c35885ff02120c6434e887f06750c66163831f0c8215d4360849685d713640c7869b0c7e0baa0c7c51b0a7a0432037c8030bfe163c3588621058e14242ee85b700de0d840c7406f86ae109c35885ff063201bc34e842f0a7e1002217c00901460274120853680df109c1aa851b07ea0d64004800b118e150434c809d09fe01bc099431980121a6c47888c705e60c64051809d0482039a1b0c35906ae130c26c89030c7e1a6a0c7c5090b1e1ac42ee84270bfe18841b0818f16ba19cc55b851b0219063e284858f0d621774213818f049a13aa0c7c5ff0b1e1ac431085090bba109c2db835706aa138c0048005031e10bc22444e389c60f42217c06100c610bc273832a889316dc1aa80050a12163c35885dd084e17fc3108803058e112428d8b2f07e911262c786b10bfe188440182c71a8623c21b0c5b70b0214242c786b10bba109c2ff862110060b1c1b0855d0d5e196422443618b6e00142c786b10bba17fc3108803058e170c2fc818f06c215046a1869c86c31a6c47886c506c120c60538270905b20b424884931cca269473b482d886220e4416848f0e1236aa416cbb91b8a205c6d945b78b1e17fc2db85848d5f15744184677890617fc5c8844f0b1e0dbc28486b10bba109c1f0862110060b1c2a0810d0ce6139c2718669105a018c78083a10cee1abc441849917f239f440b8e688d5f36dc6d686af1769220e7178e7313a639422dbc5090bfe163c35886210bba16dc440c42706d91b062c786b10bfe157c36085410d3a0cec10285dd10ff17e41b646c1858e163c2ae869b11e20c7c360833b11be0a842fc81cf0b9921f64138be9036e2f7a439c4f9021921ae29e84c50aca140a14cc02d11f50a4e14c829301cd21a60078b569047208c1338265183d217630284528de3164c562466d803a02bc04f461f850e20822e4c02f0b4a06b226fc59d0772162c2e48a3d0cda137c30f439987720e6206dc6b10b2a0dec28480db0bb50e162ca838481270d6435d82e30bd6003409d809306421bc242ac1b5037e353a429c2671c7520e668d88391a4520fe41f8d211b6211746e0483f907e34742328dac907f117c22d8d18907715742b284fc9073123c68e483580162fc2418c6c108920d1c275482d849a0782413cbd11c4e06e470a4467974e119c5ce44cb8822143c265461584ca1852412cd3f04ca35ba411ca0b18b106860d081409037006418548138abe15b425f4143802e050a402c3fd00520ed41ce48038bfe163c50e4801800214fc2a180a28aef15dc082469b8bfe1a6a3fec4711b7d037e2bd80de88171954328831908151fde236810c8fdb006429744c78b42131a3f3c3b502191f963ea857b0fb70ea43ecc6d50e790e662c583a1073e0e642c587948faf0e84754839e8fa3153404c89728f9f109c1a940978b2a11c43008377012e3c023e4c0c30946045c082414b8ac61bd417b814a8e031c0400647c7804a059a3e2c3a5107e11fa3e1c59b0ca9089e01382268f8314f428147bf8a5a28fc39f47b7800600043d8c5a109621eb622987a7889e1e7e78c88fb0a7e146445e810c8f331814258897086770bcc19d47978a7e107408647958a8a0d4a3c7c58b002625543b086e10f221354290854507320432098c3b90b3a162c258860507420e6c00080070a5e04c4229478b86ae20c23b2c59911b11d7e2cd8b048eab099c43b40d986aa0f34009876101b203ba39dc3f102911ce609d813505ee206a39ac5a504651c462be87108e63082c01c871183e607c40c98819047e14da385c289104118be55482ec82eb18bc072841d02e914ce023853301451bfe37f83a910a91bfe39c8df8885b018c02e842d07a11bde1d7885c82cb04d40b281388ddb1eac35646d58906226c1b240f981f204ea35dc8bf09f60bb4171807302711ab60f981f105ba0b5c35646af87560d8a06ec57b096a03742e9469389661a4a356c21d01cd037e06f84528d2715ec229802d01bd15ae12088aa8a2f0c942b542f1849a0af407342b180420ac20a0c51705e2050233ec0010105193629f84068c970b9418a81f0899f11142678d168c93165430087f88c8f098c1338dd6871b11b43238649071a26a2324c37906ee000c2bd84508c8f112c226857b0f6d187e2c5852f1d661ee400082cb0eaa1d72308c4d7021917a617c80e68bcb0d642a084fc8b830024005854d0a8a04022dec2df01cd16c617283150a1516be178891a8b5b09342e288028997132c1ae85128aeb17042d745718ce6) (ReplayFast.packedGroup 6 0xb2402f46118a7a1842466c8cd0275236624f8278918f0e941b248c388b6185a45fc4070c9a221a45bc0ef094915062a088dc8c9f193c4cf8658915712cc061802d01911fde3fb881c91372f845fa81b717a9042625d8108823f165423887ef023e0dda439c017010512be06184af004a057c050439b8abe0e6a23dc0c31db10ede2ad855d08f50dee001864906f50326064810886d3031444d842506d20edc439844c914b030c01280a0831300940c4489b8a36148422640f5802603d244ac0230739222623886010895221e229844d0c02260a3fbc0010eb91b26364881914b10f4621283d08bcf007c031451780020d4a26ac4d50fed11b62ca86010bce149c28e851687df043444383ef0b160f521f7c01708da0fba443c46d0e4522161dc814290ff159c2b6887e91071924006487f88f60ed61da8f0106ee000420e8780858f12dc163487d80061924780484981861312420c3b9012d0f262ce879c8483167403a412387ce0f240098122809b0544296809d0482013241cc02d0ef6129c13c482d803213aa3a3c4350e8e2132415c3550d0d209e10586c8900711c4037413f8c0e043409f84af08a51f564618306881b1694227840d08a51f262d1890f09621034227447990fa209c3e481bf1c910f5e29084788737157429e83d707351f260da88268f8b3c04755837a8a6f014427283d68063087c11280310a6d1ede01187648f67151404e440d805e10323cbc4990e791df63d180e68edf1f141b246d9875e253446946d58c9215ec0fec6d50711037e36c876f01be1bf406f86d90ede09942c381fd0b221df44eb8c5e8efb09f436c876f01be161c0fe859104ca15e4309817d16ea06cc4bf43db870e0f6c41446d98b0e07f436c858f0efa319c06f857d0af215ec201882313ad1df636c858f0e06305236cc0df0dfa161c0fe80df0efa06dc0df81b30db209942bc827d0f2e29546104797835e1cd40108b768efb252406f46d981be09942c381fd14661b640be81b718411b6606f86fd01be161c0fe8a3304ca09f40be8579036606fc0d7802116d9037e2c381fd0afa15e42bd84030b1e287c62c80df1466307a06fc57d0af215ec201858703fa287c629877d0afa15e42bd84030c921b645b8802301be31542c78b4918b11df62be85790af6100c2c381fd143e1b645b88c530046163c62c84830f2e313c3be8b4918aa1d942fb8c5a8efb09f4144828718b61df461847978b0e07f450f857d0af215ec20186d916e2314c011858f18b22d243cb8c548db3163c2be85790af6100c62c83af0db2307a3cbc649005e112406f87651862120c3668c5a8f2b099c56040ef8c9215f400880ee8ecb19243b2477d8c921fec2988adc8edf163c2c88c728edb0d6437c475f89061cfa071c49101c507f6380875f0dfa099412c8305146a28c40bf817d04620b9c15581fc8ecb12c406f475f8afa15ec2bc85870806315a230c54912e10e9e23083a706c91c063808abc8e6319244c747018c9215f438087310fc62942398c58f0b0e2fea380ca3b0e06256c51745e9862a17a2198c071066102e621480b88d8b135c25f469786721a5a360c65d0c711aee1fd87448d6711ac250844a8d5f0edc24f83a08d4315ec2bc826708be1c9c4a287068d370a1c1458e1e8d330d1447546978496027a33bc3b713b9136e26d830c87df0fbc1bc46498b221922331cdb3018237ca324c6490ced14de29b81f28c931c0c33186490faa164c70a466391c2198a349c2870e4d19263248693036e27a433146938faa198c349828714411a4e2c9872714c119de3ea85930b1e334c4fa8cf2817b22dc2b380bc8cc71f542c9858f1a7627d46ae447d8442039a1d8c27708fa0ec2324c5870faa33c43ea87031c921f546f780c11b5e356c143825704ce098c73585971c4d190632581f28c7f227c14481b30c72196c0c5431f8cce150c32a831f0cc5184e1328576868713741a1412b8a3e04aa206c519117a1032119c1cb046516de01785a5002623ac1dd85ad0f2a0e7a2d6c9010f0115de0df817c8a67009429945759d1a01ba127c571049d024e27d809281970304065457181ae2ad2029c7cb00a51036017840c84271664109454f8afa1c022a4c01f0f91151e00186ba8a8717f43af451788e2192227fc0130ec913ae2c9873089cf0044747440981821022139c00b04e50206011808089c714fc72944a58022236224bc589161105be061816e88eb18143db44678a361e5a224c0c30d2510be28e8696884f167c3b643f58a9e2a721e1c5a113b50e6601183c285ff199c2fe85890c420bfc58443618caa151c328421389ee0fc410988950b5a177a1a6c00700060cf62ce8398864b204c19e42fb85f60e2218cc2871bc50c1e32c86511336204c2a484d902190bee070803b03390bc6120884885d709c431341a5834a10ac2ef42df8842101a163c4a502190446143828902210ab61438c3a84df0a246e1424f9b020a246c6415382a60cb2102c2631aa5068619183150d3904de415831305410496233885508e901be401806f0bfe163c3588621058e0492097c5650ada0fd2092c2fb040a039c16f869d03ea0c8c018408d8ae213aa037c5ff0b1e1ac431085090bba109c2db835900de04942a78325011a1a84359810d0cd20c1a046c06f0a1216dc1ac8125064a153c2c786b10bba))) (q (q (ReplayFast.packedGroup 6 0x3346ec8e0504aa37f41fc88991c150fe61fc8e04892b38140618b25049e1c32231c3590fc6312a1fcc3591bb23b9c30089f51c1d09566f38255074f382c187c1b705a727a469a42559bce0d6477386011c1e09944f2895117961bdc6c640cd8a9237346f0835904aa378c1698ddf075224ac6c08cc1187e030c3f18bbf1a5206fc06642d39b9a0b4c3008de504ca2142169c3590b0a1e9c2c7824f11bd09562a48de1026e373416982551bbe37a413e83591dce180435f83fb1bca25ec2f842559b9a09f41ac8de91dce18046f282a504ca15643d2825485a715246f0813705a63732177c70d14950b4e2d483591bd22b2c5638ee70c02379413289110bee377c0bf81f712a6070e132817f02fa08c41408285061e070c17782d30c2a18c4346430f850a0a04132817f02fa08c41d3871712ea224c24a863308c60fe418786148bef17dc399497784fa25da4bdc265042e09524bcc8991ba115262a487df051225de758819f042e0954499c2631a61248e70681b7122727a469b47df85121f7a2a4c54912252476144870d1a5d244e144819f0fa7085c2858c448a931f4c2a448e784ae098c696884d8d7628223e9c3590b0e1614300891284ab09540bf82d113911cce2ac847b0966153414c84068def12cc4aa45f78ab2145423d45499ba60d642c385850c0224746eb4367890617da139c36508aa113209bc2730a9237cc6e78ddd026e0d9a2a4c54904e609f442687d30a9209cc37b81370e6637944738de28e671bdc09b827d1d6224ca0f7c73303dd1bde6e689230ded1f4e2a4827304fa1f4c426cdd91bce3ac470547d384e609f43e98137109a237e37e8de490a32954694484d84e615243e98137109a0a9449d844910a12136036893a902733145e187e3188504de2ff86b10b1e0b0409b47d384fa1f7c6e6454984e6204c2a48dcf1bba37cc42683668a9315244268a6d1c1d152646f884d0a921f4c4accb4b1bbd1526426854891bf09f442688c791be375a409c27304fa01d442688131c0521362c380750bfe1ac42ba831305820a823b7c029118e0e82139c76f04e637f46f9884d1c16256470283dd08aa116c4b1c06f1c1d2566303894586b20ea436a8584909b213449fc3dd08ba34d2426c0751c0909ce3b782731bba377c49f8de3075225144268de0928b377c6ee8de306b22bd46f28a331a5124fe03a873d9696378237bcdcf1baa3744247873c84e709cc43c86f70fa72d2c3e948799696374237bc4310bfe3b242ba427384e6373c6f68359127d0d9e4b38df084e70d9c13986f710a237dc7008e03036e0ea443c485180da1f4c3f2828914ba311a3e9c9671bf51e5e6fc894b1bf51bde57a835908c32a9470042739ba637546e8860706b22bd41398dd70f2e35fc37b873d177a120c230436786ce01d46f6479d8dfa37c21b3c85100ea0a243ce83671c06099413b877086cf01bc22a836707c21f4c622479d80ea1e7449dc9671c05214603a8dd28edf0d5c3b78851127637646f38df3128a2bd4707494592a22d240168d8c92770d5c49d8de31b9a37744738af51bc9239e13288e6927f259c57a8df09277248c49d81b706ae2bd40be8265082d24ee1ab8af51267259c704492386ae247e48e8af51bad24763aa8d2690a31dbc4288dd91bce381470586070f4e274c6c647a7805a12cc13580c30f4d246e0db891993d234aa428c76f10a124566648c470fc62f1a428c35710a22bd448a8de11bca181c2c284490f36360248ac35715ea21444b383571c12380c30385850892362c1468eb090a30d5c6e68dd30c0e16142248d7f051a1f7e52e8c3c8edf1f7c428876f1be6383c22d835706ce0f8462585870d2a3b9a3b7c8510fbe15246f88dcf12ce37722a4c76f1226379413285490df9244e4b389128d2b084434a87869227105c43b476f9bae116c54c876f1afd214642882411c09244612786fc90a31f7c1208de11c060a24409c7271a5d1f7e1ab879c81ff03fc42881048e8f0eb4426417582ea235228bc1050366258a25bc5a30ca219541b08961125206c440986c50a2d023633385fd0b16168c0178785011a212c22384b7039e1f7c12482fe8b93123c3a3408d805e1dec3c28545077216942ca85c90f72173c1218421011a09241f683768fbf168c14980e7131a1f7a486c36508aa27840be49078b921cd410b827d0b761d5c1fb899486a7004c2d083bb00460d4a2f3c0130bce045c3e245ad8b42000c0038353874216b425b8352920b09944f2490186aa1be247bc3b9129d23b6016833c91d30d5c1f246e98cb61ba2461c28911f115260b58633118503762d1860506b203742c2441981863b021fac0c304fa15244608419121218d41fa891684e30bfc13884968fdf18143d746e987121ba40ce4467869222243f786af08ce3c62472c4b10956127c2ca847108da0ed408648d98c022cea463c8d9073d1f2622a88c68e0f165c56246c38c0a1f2219dc5890f150bce2cd80750b0e180c35886670b9615d412f85cf0bf20cec17982c30ca21b0c0734395872a1c1c69343958c1610c42488d7f1a4e28cc6e783950259237e3938d2691b7123c2fb4395874a0eb45de8013003e32fc2a78c3d072a1f122dfc58f1bae1f946e98e81167916be278846e89bb1d940148cbe80bf138426e805e889b12cc061844c828305042df85ae8593) (ReplayFast.packedGroup 6 0x13b41cf89d70ed2120c0db85fd033a09f432c86bd04a61a421cfc4ed0c160f7462384550e0218cc3c3439b89da1fd41cd8d3113a6344a1cdc0870ad2253c20f8ef90a6e25dc3fd438f8bfa38340db89c71b1e0e6c6ff83a9071d0e6e2fe894f074a0e3e2c7890c86fb10c47408b3d1bad0d8e05c80cd086200dc1b18e8306fa0e3c6f8437d86fa37d21c7c92d1a550d8e05c80cd006e0e3c15784ed0fea0d8a1c7c3f906fb21143b4845509062d742a186a50d7a368a1b1cb3d1a650abe5368e10829327e46bf40cd817200dc0668dcf1bda18140a48def036e067413e82871b0628a42e984b508a6150432c414984be37b209bc9e91a5d033601b80cd026e374c70082af1c020d5c58b894b1c0504de05c803706b2181447985850c9204dc0a487970daa037c3f286ff12be1c044a88a70829337442df8dd4819b0524066825f86b219e20a4c58706ae2c5c3c586051ba6380c132895113ca361c1be8bc4826f12c4302890f071e113c3cf88dd00460e6a079c4b1063e243a05cc0370172052409b868f0c06161c3c58deb07f6097c6f88e9905a203cc342425f8862180c358857504be0b441a2c25d04b105260a48037017204dc1a2836306cf0d9c1cf845b113237ea1cfc7bb0f2d0d9e5368e0886c701bc22a83dc868b0d5c4798a6d1c1206dc4f48d32829300dc05c8149026d0bce2888c068293180c0a488af163a34ca0a4c06f0f920bca09bcdcf07ba115422d806f1bad02e601b80b9026e37b46e98e0102920abe44c8df682930d5c70081b711e625247014137817200dc09b806d029237bc0db894913a9052601b80b9026e05241ac88f3055e22643cb42af93ea38220a4c037017204dc30187a700da05244ea89511b05052630184b10c92113c22a876500521edc1ac88f3073e234c5c241379b9e37541ac86030b0a13744bc40b9806e01d405c80cd9bee161c1fd87d30d0902e630183571dcd00de0668037017205246f081371bd2379c15785491bbd0abe6e68de30aa62efc2bb82631a5104de01b8de70292378406681371bbe1bec1578de4826f00dc06681491bc21bec6f28137177e1a646944137806e033437d8de50172378c09b8dcc829300dc6f380b91b9a03341aa86f706c6377c1a28bbf002605246f2879b083236020a4c1491bcd0d166f383451bca05262ca814886c7119c6f2834511be2efa1a2cde3026f06fc07b8d28817300dc6f380cd0172378409b8de912b20b4e1dc884508aa0e84000852e826f379c2c583551e22379409b8ddf055f1b7c5b241379b9a0d542c58f111bca09941dc8257049e11fc1a28d28817300dc6e680cd0b16379c05c81371bbe05246f2879b1b02030c66087c7187d052604b83a5071224ac2418d81018636ea09bc037019a02e41dc83671bca34a41f5824f0e4d02e609b80cc806f033434a80371bb20e9c70980b91c0a13b40a48bcb0ec2115421b4149836a0b4a05cc5a90172383c13289e517961d8422a8d350c2e1c9c088c2af01a6134c08840b988e21d8469a89e7179500de34a80cd06c6052401b80b888c30e941d040b9886218240454037886214142ca80370e6602e43a0874708c2004c2e7474d84c634b22e7c5c90b9d1d1e27681b71d8637e23a0cdff0e82383205cc1b501721d1c2e747338b2a0e4c3188aa5178d02e64f48d30806f00dc05c8769091e1ccc0f78bc28e6706d42a485cf93d234b205ccdff091e1e745e68a390ec100de3c785cf006e1d3c5cd403789da00dc00b868d0a5d00de01b80010eba120c21c403787721e3c297833d11da2074757802905120a9405c87a90fba00dc49045cf8f3a2f322a9c3bb00460e82230c549178507be346876082930d8c34a80cd029207bc144819d036e34c43938e0883df033434a8363029211843a680cc82931ccc49d8149079a1e920a4c58b0f4a004c0a48807051206740d985cf0aa610fc0318065066e0cfc00e833105ca07ba3e0c1b316991cce399891c812f11c404b850706ee14f4729479d836a244a271c45500690d9e1dc858b069211c4420877b09c60dda1b1c0cd06b61e741b18dd505121c2c5de87411ba20e4c475836714590d8e1b188788f73375c26fc92d1a4d02563dc809509be20223cec0cd0512231c6e9874d86aa1654407446d88e236ec3fe846d0f811cce300874c8d2b033434a859110a2022a34ac0cd01161ccc37d879d0b221a521cfcbc7120a38221c9c013004623ac1dd8393073d237e0098355004623ac1dd839f11060e4a428cc4b0d2b0fc434a47a592b6259c5e4479d92ce3122399c0cd1bb20d5448f46f78c0e022a233c8e508cd0d8e1dc84f7187904de2c5806c819b04dc0668dcf1bba0d8c3478df51be618c45e086150a9237aa1b1c0cd1bba373c1b1868f923637ba1b1cddd1bda0d646f98dcf05121a3c1b185848d1f16243ce43638c0237c43938d2a819b03341b1893e8c670b443474363826e033421883631cb61fd46944363826e03341b1863307f11a3622a88448c6713b43fa8b4b1a591526247876887f32c7469b436387f204dc0668549124613b43fa86311736008c1d083a506c60f8469881b702f616cc0fb85f30c66163c2ef43a18be20e82319c2391a6515262a484ed0fea18544ad8b9a8c6306d444f461592aa17c624187688a9321dc1318d3687f304dc066825588623a043fa8d26819b)) (q (ReplayFast.packedGroup 6 0xe6e4798cca85e70b4c1be829d05e50df61be82d3034e0e6c66681a708850e6e169839b02e1132e2658dd885f3008417c44d390661d146554163805e1abc2ac808102c622aa221ccc51696331a1bec17106fa013c16984d3088513764e886cf0545110e221834905f1134e169802b02e20df417c44cb9ba22d2c6e944b7995627e4663437d834e0b4a07dc1e507220ff475080fb0d1101b6027837d00da013c37d82d3034e12dc01584438886332a25bc6fb034e10ba221cccd0f3632aa217c96b19950fd624183f4882f08840e643bd85a601b41cdc9c3005e0be61708c9684e700bc04a87850ef61084644406d85a601b43418cbe80db013c1698dd904e637541de8dd10df6375c03688db04fa0bce1c88cbe80db0d6c6e98a6500d909ce169863d197d07e633384b6821324a414e802b0f9615a4084854d11ad070e061846c82d7009c0b3407588be1cba027c04f02d60b4c3418cc2809f01d421881f90a0a05c40e1838105a6069c6678c0709da1e1c2d882d105f20bdc02788331d3226840a0881083f30b4c0b581c303f21a0c1fd87ff199105261c8829d0291070e169816b02e2069c6628357162e070a0b8c2d3034e32fa0b5c2d300ea0bcc0b581a7198505ae169816b04e6123c5b2845d073505ae169816b02e2382c31e8ccc82e31eec500845512c505ae247841702e210d40b5845500de332a20bc48f16ca05ac4fc845500de362a179c07505e637ac20b8dff16c6211220bcdfd05a6105c6c281711989105e2498a9902d611540378dfa85e70b4c1798442881f06cc1f2c4c905a2183a179c07505a6270c58e8c968387250c665407585a601d40e18683198d07e63018ee700121d2473d844701ce0a4c4c541c380ea0b4c06e82f30386330c6208027044e088c0f2866d03f10bce16980750c0a0d6447985850d060bca170c2631145070e12f807585a601d40e18e051c0237b42658df7075224ac6c38171198d070e16981c304e7069c66641c385a6070c2218deb0d76360c0b88cc283870b4c03a83e5081e09cc0e180c311ce0b841458caa8387070c26982e1085e008437f836508aa137420b442f89a60b8426e842e89a700ac217860102e2134c6658a33192d05c6015822311621e8c0b8442f86b216144b5858f0e06332a0e1ce0d1bf22b9c5718359032a10bc2c286011c12070c3938d30885f1c0c664441788a221ac227427380ea0f94169840f06b209cc588864904ca1614300841684e70b4c20789c304e610bc26ec60119561e6c665442f805e0d642c280df04221e1c4c789870c95103e6e78dd5077a374465f83a9125635fc11180a5116214021fccc4b0fc633321f2c60706b201d416985850e06330c1ac8af50c0e16143818649081e32fc1fc80df001a003c1f2440f86b22bd430385850c9200bc20689850956037c108850b0f0e0cac31b85e10d6a10bc4b643f980420f9637f86d506ca37e46fd894d178507e634b89b680eb0b4c03a83f903f238146f68e0709ba37da0fcc3f900ea0f94169840f1be637ac6fa86bb1b060fec2dd821703f206cc48c440f87f201d41f282d3081e0d6477386011c1e0994169817d03660794666440f86b23b9c300840f09a613761fd85bb1126085c213850b16dd134e6fd826502fa26bc662440f9c220994207802b11450fe616983f90997270c66343f985a60fe44e18ccc88cf075455943f987f20b4c221c9c31985107e300833a87f30f94169807507f1106637288aa87f30d5c77386011386161c1fc8273081e241c3ab81b3090605ec07281f7074a17142d585de84e712cc2ac83eb053219341d2827287f30d5c7738601005e09f414581af0bee0fe46c5440f9c221e6c6c743f984ca22a203ac2d300ea18f466343e585a6373c6ec8dd300ea376c1f28dd107f616ec4498217084e2ef21f2c2d3077b270c65f439f821a0ef43b7431986b22c5a169c03704ab3734079c8e11a5102e6258860501e6001c453403785a609541cf83e5006e02e41ca81ff0173382470684ed125a34c201bc2d307ca0e7c12a80b9006e0fe418c840f0aa623ac25d89d31b1d103e0db89e9173615dc309841687f30b4c1cf83e50862375c74084de863337547048e0d04ca13b412b892d04fa0c644dd8d890aa61fec4a78bc702160e944a043e5806e0df405c439f81720d541cf8036874f10c46e88ddb1d020fec1d38844879b37e470684ed07f610dc1d3c3df08aa0e9a1cfc5fd081d0e566e883951bad08d6009864906aa0f92020c041007e16cc2da86610dde08d2169c25505a6374c1c7ce01026f06dc09b437d8c06022a1b1cdfb0c262f0a169c0b906c600da157c6050aca157428186b284ab0abc05c803704aa0e7c48082d3071e0df21d3c3e106ee0e94221438f89da0e3c74c892d05a21e1c60e438f8ed221142768aeb15de37ec1c783fb0912279c1ef84cb070d0df67088e9905a21e1c62642d391ee0df414382d30dfa38421cfc2af006e02e412a84311d0224043dc439b8ed234da1c7ce1103de2f221bec2d31b1d0d9e014833c855f02e401b82af0fde240470189511b0e34bc701858b01ee279c0d98bc5079a179a1b1c60501150abe3f78dd284ab162c1aa8eea819b162c1aa8186817300dc05c80cd06c609541c7837d06ce0e6c157425586c609541c7c68f1b9d095601b85fd019a02e41b18255071e) (q (ReplayFast.packedGroup 6 0x1c603880fd85e207c2079c4ad1306112a020c08d00da013c2bc813700820fec07980fd09da2d2c0dd838707be21143ff83a507c211541bb825481fb37a42d18b4b1c2503ce0208137011a01b402785810af203cc0ff838101fa021c1e68dee81fb256c48a40f380da013c020838107f604dc04685791baa1ffc1d38dce8083023402b806d009e01040a9862d01e637fc74e85a709920b44052844281e7013c02080f301b737442d28dcc808304dc046806d009e15e406d80410b4237fc07e8003010e21146f5845506fe0fc462140fd8b02256c4094041832a15e42d380fd1c2604240db8149010e21146f9845510fa1e0c1d28bcb129a01020a4cccd005216044ad800d1796003c62540fd829206dc48984ed01fa132206dc137011a01b402785791baa376c6e880db0e162ef4693884508aa11743c18dce826f023402b806d009e374c703813707f60e3c6f085a31c0a1f4c2dd413780ae374c0368e01009e04dc0e141bb9bc6168c7054153858e37f42d28de6821337e42d08e0a81b737442d08dd8811b0234001868100ae013c06d810904d206f404381bb13f2054c16a88e11426168c58642d58af217220ddc04f00da015c04680db021209a40dd81bd9bc2168c0de42698212036c0468057009e070c16a8ddf0b4623846fe8b67051609a216ac04f01b6042402b81c3011a16842d28de711c2284c2b882698926223416880d8838737842d28df68213036c046800300ae013c2bc8dd31b9a021c2d285a31b9e37442e48dd881b7036c0ff80db011a015c0368e01021237e40ddc9f902e323844dd410980da023402b8e01010e37bc06d804f0af21684705828912b62f1c3c184551532281412b40db811a015c0368dd31baa021c6e78109072a000c06d83f11879042604680571ba6021c6e7806d1baa013c2bf85790b4237643858bbd0f060eec22a8ea3086e10d416884e9090607d435187e911290236340804f021205c40e181bb011a04b444c815311c2118a0a9cddd0b46054a12acddd0b4637ca0e1c17103fe06ee0b8806d05f105c60368dd50212374444c8dcf00ae374c4fc8d7f05fe32fa084c04f021205c4079c5a501e505c6084804f0b4206ec084804f0b4201b47058149851224cc12b4109809e16942d0806d0b0237546e68dd90e162ef465f87e3187903662bf86a880af013c02b85a306fa095202bc057038603646f38d3504c6096436d8ccc81b3013c0a4837100ae070c0b8843101b2030c13488e704fa0a2c5508a091b1e0fec4f484d30b7606cc10b81aa81b3013c036814906e2015c0e180d902e20b542368109006604b41b142d59bea37ac1fd85bb042e34ac127c263140d03660b8843101b2239c1458899154105c621885a50736093a06cc57f0af203646ef82d5075e06fc36c817085ab310c2c0842e83870dc402b81bb954a0c3a02bc371029201b40278ddb1bb20bbc6e883fb0e8a35fc44c8dcf0386349c6eb82770c8e1974096872700ae0fd45de4149809e01b4179837d0292168c0794149809e01b4179837106fa05241fc824f0b4e10c40dd81bd91c2213459241bb825a1a040a9846304c603444f4817f0376095c12c81bd05a20c1417382d5014a1c84527832c88c7118c5cd412d875a04b2231c58100263a1c64b415395a62b3c6f981531a550fe6127868115b62b5c6fe8d2d02a7098c0bf8257050a0a040dd825905ce054a127c5a51bba34a44f48263037e095c5df8081049d05262bc83f90b4616846ef882907c230fc10885df10e225f40a48bbe87f30fe444c808c885f291c5e143f9886216941cdc149177e008c1cd80c304d10e6e2c0871b187d0df61b8804f00da07fc1794371809e01b417982f991c234c2179c43105de37441798dcf05f237342d18dd907f61d1465f8d7f15020bfe3e38c3c85f337541798dcf1a4e0bbc6e8858107f610c409683a5075a0e2c65f8bbd090600740098507001a375c3498a8085e737544bc82ef8b4216946ec87df1b990b1e2d185a11bbd04fe061813e84d3093c1774171921a37ea0a4c57f0af2184c1d781bf121a3792084c57f0af216040848013006a11541fc81490fc630745158c488293325c5158cca821315fc2bc8bc917962e6c5b78269002e138c39740d9875215fc3ec406d809e167c2cd859d00da03646f3873d1bbd0366027859b0b3a01b4265859b01b2238469a40d98b36167406c8557091e247206cc0d91bf903ee2ec864080db013c2cf806d01e6013c03684310b36167c3d080fb1a6a16044f384951796004c7438ccc81f7166c6f9859d0b3637f41fd84310b3e12544498bcb08c6333206cc74f1a5902363a683a280db166c2cf8dcd1a4e376403682890c8e095a036c5810b36167c6e6859d1ba201b46e78d271bb210c41a484710ec22ef41448c3d02ce2a0424c892480db37641fd84310d76224c6bf8a81177a007c38d8c3c809f0b4c027837d00da069c0b8835505f233245c28613073501b606e82d3009e0df4046806d01b212dc66240d983ca06cc07d80d9021205f41328d8b13f2380a084c9491bf503661118027044e027c4b480d905fe031c5b0816706e215cc2e540fb9ba605246e8408d8b160364017808d0f0a0cf43bd887f002e0b1c07d88ba81bb013c3f7837c80db013c169837d00da0a7406e810907220bcc0fc802b085d07e62c585fd03f1) (ReplayFast.packedGroup 6 0x2e1c090c82119b1022e411825680e7022c03981210b4a0d5c303840282430234039c08b005e16941ab807301e718143b2858480e7022c03985a501e604820d6c6bf0d81048609088d9035905063008140835b00bc2d281ad19be25ac68741ad805e16940d68cdd12d634320d6c02f0b4a072c01785a5035a13740d841cb995a25ac65c41ad842e16ec1fb8a8b0fe505061ab835e81e723bc07941218b4a156425982990186101c32688870b4a0482079c6a7005e16941ab85930416161445c85dd0bbe149c38987f10765035600a888a8117022c6608c0b002a079c4454095842e213a045c08b01263302045c0d50b42181404a808b19c1025606a86050962025407982df089e008c22a88d3171103ce2d080c505a5035667580d5012a03cc06184b319c233440408dbb1712184c6744107805a030c25982650dfa09f423d8105080a14c448b86351211035604a80f3018612cc6688ced020e33a43008237089e13a464d845504c62b840a080d4820f251c64d407380e607642ce824112de00bc119830b08ea041c20c8558820f00bc119859d039606b418d82a30576082c08343a780320cf2120c0730b1a207a039c5a9048201ca1cfc5990d910136012804c863f166c18f425582ee09521b8c6490b59025e2ca8096837706ec54043698a7a10521b1c58f0eb10806077820085bf18143d842b58b4219da119c59f04650aa6002871082c7168c74540cd82ee033208fc601071a1eb424f839e812b01cc08f8094824312cc790847f0242058a08fc5a5005e33641708ca2812b339c039c073023e04c42ce82a9012a12ac0b2411f823e01ca154c58b0b3a0d241b1416582ca000416f877a82cb0ee42c587cf1039047e1dc834d056a1fdc20e853b0c9a13dc39c837080e7167403984b301860e9a039c07306e2167406280f30c0a0da2079ccaf19a233ac145825704c6326a039c0730262047a039c07306e102e647d859d01721934079840680e716741ac80731dce0314361896f005e16740b24073805e0d64062800d0b3a12cc79082990f56101c32686ad02b204d4039844c82cb15ec30082a91096119c1ac80c5001a059425584f9110d0596086816500350e9e7908299117d0da605c82fe824300b425980810d5e0da4455854d02410e3e14c8559005a1d7406188be823f00bc2d2811e855310fc15481d30e690e3606284f308dd048609084f307190d8e3ae877b08e212ac1da8406823f1e143bd84ab11761fac2038421023e02520b2c0c50ab6051c279816480a30d5c0a884bb129e102402884e501950cee3d08e3c864b0ff43c04109800e000c084426b82ae1dfc4674149896a174c082845513790336066808d811a024e0628092819b0c9406681491ada098c1ca808c84771f8c5d14171867630a209ec60704d613c4259880506c5033604680cd047617aa066c0cd029202342f58217027a05c2066c325019a05241c783a7079e27e44f38d1f0f8e30a21e7c3a7019a0e3c0a480f913f22de43e38bb6874f0c94066838f029203e41d3895b16f10e9e00b8b5717de279c6b2438f864a0e3c0a488e11ab50e3e19280cd163a05241c789f9011a17ac10b865f1a3e0f3c5d3438f819a2c740a48d65185221a44ad8ba6868703a4046433b8fc62e9a192c62f01190b06112834d1ac508966b181271ab105260a4808d018217ac10b88e10c92002c0c38224821304244d541498292162c1aa8187019a023417185eb042e03a410788cf11c20892156c28905590896222819e83bb00a42ce83b9074e02543eb85d7117a0b520a4c1dd011a17ac10b80cd01260524112865f13ea2fda112c5eb042e2384112865f174108961ee865f08b62ea20a4c0930bfe0cec2c485eb044a0b8c074820f0d6201bc478814906d6233c16083250cea1f0a0eec08d05da07dc06682e3012617ac1c781dd06860fd4131817e87eb20940bf4343812603342f588e101f20d0c1fa89f9079e34621fac0f907ba27e441f83cf8aaa0f321a1cd6714da355a17cc3fb0d0907762ff82e30d6201bc47881dd0d3a0f3c1a141dd8bd608940a4836b03ba0be21e6c15708121dfc08a81de871f1e444348099071d0e7e2ce84ab073d0f262b1852502950e9e014816707720d540ab883909ea1ce42b18525058d01360ab804c84bf166c12f42b380521d7207cc355090d03661088998819b023407c80cd0182036413182b30c5e32da06cc62f1945033604680f901820314324800b019a32d42f58187042e17ec68240cd81f2021c04680c1000e000c1d3833d01b2327c3a780cc874f32744b28cb081b302341aa858b01b2061c0748c1681b3162c24782891d4618ec16880d90dd103360668cfe8737098c1caca7502fd0e3e3bf88cc82a70d540a940f981f202321b9c2e30bd62c54176436b85c60ca42f540f9832a0b8c2f582ed01d2083c11e822906422332049c35909f622442a382e3012603e4006436388d204fa196c26519710c3e24180a1089d0bfe258890f0f32113c2b6864d119501666018059193d0be62cd880a85e715ac03f42f184fa0a5414d878905df080c07342d58b220dda163c58b06ed09a6007879112aa0dcc2a280b7080d01661ab805884ab06540da889a8387180c2d0808a837b0d5c1e441bb810e27f20a9c0c10d0d05263a480e703be0daa09bc45500de10f2084c0af00bd))))) (q (q (q (ReplayFast.packedGroup 6 0x10c01c805300b60d5c05c8c51036e27a461140b98b52187409f8d9301722a3c715413f836e274c4f48d1880b700dc71281b713d23562029c0390086014c08080cd06ae34ec4df80cd1c561d541b58e2880a7010c01183570c921344066864900460d5c38d8c508073010c020801105fa00e447c827d050e0a246c18df300b6253a021c0530086008c1ab8037024e1c6c0068011014309bc627405993561c6a029c043020204fa021c2690142010c02c85a509ce013c01b81271386014a146c45d1a89016602c802306ae139c01b81270e360a3414ccc1f08663172146c0590046139c2d2803706ae3c4421e883c83ab1694170405980460d5c01b81270e3607542d2802306ae0e041708c2d185e01644838b5b0ece0e820eac5a51286008c1ab8037024e1c6c78888e11855010e2d2826909ce013c0ea80a104d2010c2d284e7009e0a3462885a500460b84611428d89ce169401183570e360a344fe8e2b1c4e124c14586cd1c521d5c7888e2c851b0d5c30e8193004616941708c9c814300dc13480a109ce008c1ab81270e363154050802306ae00dc093871b0b4a0b8461340a189ce00dc0508e2483ab083c15881728143169401180370141014e011817300a60752137c8e1184109a601183570c921c6c06f423784ce1cba0eac2b10efe25cc3e884c680b7016c3fd41ad86ae220a040c5a51285010e0218080820f039c11088b081e30bf447440e586ae037617e8930817f23846a6404392aa0f143c88043135902861708d5881332ccc1378da4810300dc4aa83c50f2228944d681d5084e03c4134886e806f00dc01480dd01860b7c040835b01ca028404c8195017e0d5c02b84ef189631243aa8c1c810302640ca8081020e02fe01b802901ba030c16f84b306ae055c0a884090e7e0afc150833906360c4c051804706a20ff405f4107806e00a406e80c306ae015c41b803700520374061835709de3102040c0dd018600dc434808106ae12cc01482df01320654620815702a2102439f811500920a8418d80468173358473789fb1c59026604c80b881e701b425380ca8133039407980dd006e02642ce84a70ab21454455409986ae00dc01480dd018613bc04c80e5035a0d6c0508c6516e6319c5668c20817302641ad81ad01ca00dc06e80a10966015c39f827d0171039601b80dd01860d5c498828c813300dc01480dd01860d5c1468837051a041c07980370052037406182df096602647278e4d0142392c0728e49094e032c6ee40e58d7e1b0413e873f1bb9028607980dd018612cc01b80290c0208dc227836911ba055c050409981ba12cc01b80290fe603942538847013222aa146c0370052037406182df096606b402b824b88121cfc15f885f054108ce7108e630aee2f9a0b7cab91a91039606e80c3096600dc01485a50fe6039444b83ff0aca22f427284090cfd041e06e80c3006e0d5c49880dd0966255404080370052030c16f816f04ee06b47268e151c96392407980370052037406182df0cba041a0d6c9c3006d05be06e8081018612cc300840d027f385409ec8e11a9103ce1ab80dd018600dc01484b30c0e113c09e816f01e604fc2778971130204bc1b68874827f0374259889100ad03ce06e80c3006e00a42598607089e1ed4278844908d604fc13c839d0856109457b40dd806e00a41ab80dd0b4203ca032cc5703722dc2021c1d5084e010c032411f851a22743e0863a81bb06b411980dd14d21bc461d40dd846606b408f841f01ba367426083a281bb06b411980dd050e297412540dd835a08cc06e811f823e36746e281b70531047e1438a5d050e322c7588c5a81bb0f14143859d006e06740d980dd171a047c045429993d2348a125c28718b62da45be4233835a00dc11989c30de231a2119c1ad006e064c11942419572354a119ce1f040b08141d141ad8f4200dc0c981ad03b3072c6c886f11865072e4708d16835b0a2c0d68ecd10c906b601b89c30516096c16887870516095c62782631841064e2d28b5a8173095c039c07304c602e20a0c6450bb9047e06280370052047a048c029064901960488064826300bc2d28b0b0fe502ee05d8347049621642a840b984ce3872039cd3904ca354201bc131017200dc039814100e600dc1ab80c3005a003400a81ca828332ec602820905121e22098c6050b4200dc1ab84028203004427540b980e629a401b407783223ad40c9403780e600dc049837c806f00dc18c803700e601dc2bc859d0172337466f86bf051218043ab84830c72196c12b825d0082188c06286a508a613a457040b980e602e40db89e9113e329a05ccd0b05121c346514077828200de01b85a10b3a01cc03b80b919ba336c66f8289035902e603981b702fa099444f8d0c80ef342c66c89671a1100de03b80b900e618143d38101026200dc6564131836e05f44e9832c820318143d38073196e00de143803680ef02e4039819502620d5c25980c3005a112414c83eb0ab2193420388bb089a153423d8101057e0a8419a8339076622e42ed85dd00ee14e2098c1d9046502e612081310c0a0bfc09886050962001c05c8f1884830904259838e848309040398cbb197232b465e828904ca1d5c4f2848312aa2e0a120c1d900e508ce65d8cb912ce32b20ecc28714ba072e3d08c16806f01cc0ca819d006e031416f80231322) (ReplayFast.packedGroup 6 0x2642d2896b00aa00f41ad85a506ae273c7888d7480ab00fc30985a5007a270c37d8ca4807f01540298039007e098c4f480d104ae09640bf81b304fa0a04142823105ce1cd44f98be71e0e13b442287690eea24b422c86350cae368a01fc039007d015601c8041073600fe5cf89c3170100f601f80cd00a60e0402a87a100b22c746be83dd08ae2c740da84ed16d2066c141828704fe27943b1876904c2094c11586910da214d424e87430dce0704087816d0079016601c8b1d1755015601f805500722fac0da89e91abd015601f80550c6200fc14480cd00a600e45f68b8b151e1d5c5d9848301e5015601f82890072014c0ca847916d203345f684ed03320f9201fc055007e1674029803706ae023c02c8029005a0f7443685891e2233b46758b4f195d01660478055007e01642ce8053007220f4036845d0b3a354c6aa8c9b0ed20e8424184930782032c68b405980aa00fc0de807300b1023e02a808f00523382047c0551c9a00fc0298039011e393c2ce806d0ed20e84670848309260f040658da0811f06f4725826500b30e540364055807e01540478053010200bc0ea859d0072228c036883d04ba115405d8059005e167460b8c150152306205dc59d0176079411181b303a6073c47e817b03ee0b6a05dcca9194e13b40948c9504221bb2054c6bf120e13b41d0868b0b8e2a5a047c081005e07540de863d1949015601f80530b3a00bc4b5805505c235846af8c9d09da241c111840e80b3079411180590325015631e81bd19e500fe04780bb01a6014c01f8b1d1a9d00fe1d781bf102e1c3c2bb85b307c60ba42fa81fb0e320154054803e81a702ec047816f1c9102ee01c808f00a62f7c58e8b9e811f014c040802f03aa00e44e1813109061da46528b53195101c616b862a80a702ec0388043006e00e45ea808f0b3a0d5c62a8d3f0f0e23cc02940bb806e010c19d8070811f38e40dc819b042e142c62a4071808600dc70c85a5034e335a021c04312b6010c01b8039171e01c45fc8029011e290c0218039006e01045d2826304ae0a1c05d8bb480e300dc01c828904ae098c5d240438086023c01b882f067a005c631808f0b3a069c3ae877b0a8a162c1dc859d006e0d5c03840998b1616741ab863d116a06f413940718fd6059420382c707b221fc30c8ee6808700dc0218e47008233944178071011e167401c83570132290c05d8da51a9a098c479886d076102ee25d80ca813300dc09380bb1a9a098c12c825705a209f404c86f50e7e055c29e84fd0a3e04ca05dc03705da06f40fb87531cb1010e01b882f011e02ec22380411cf6083c02140bb806e20bc04780bb01a6023c01b80411cf6270c1078d0502e6241c11081d301cd034e047859d006e069c68340bb8b3a00dc31e81bd12d6340a047c08f12b600dc01c825513d22e92047c039006e02ec5f0808f1cad02ee01c803713862e3c6808ab91941023e55c8d4c80e300e401b8be1005e169401c803705c22e9202cc1570a65014e429878c8097117c11b404388fa05ca01cc0390086004c07840438072010c0a980408087012c021803900260eec011803706ae014c020800d06f621f41b881090a42016405d8195054a115421a8483073a0ffc13c808f0492138413b882310ee1ef461d40538082065400983bb004600dc1ab82351e021b8422a843509060e743f5855d076e24f403880528097010401c81530072004c0118043032a06b401b83530132012c00983bb1e020e4c4858109006e1e3c0ce83f318a9012e0118013035a00dc1a98099009502ee02f893c8097008c3c78013035a0e4c370825b05a207d40f9823d02260cc40f0804a808700e40218599077605d4072881e80b71154069405380260eec0118473059210a405d40438082010c01c80130776008c01b835700a60034324887d01820d4c22a805b18662a64634405b877621f422a837b0a4203040118109108a10d421b848309d20e7429d87eb0a961a7c67640538026008c01b8357110616da021c0390086004c275805280b315b4214893c80a7004c1dd8023006e0d5c006815306e219242db8e19027e292a021c0371bc2169427f804e807300dc01c812700460d5c268805b0072016402981370085065e58e8d46826f008c1ab8037024e1c6c09b8b1d1852185461741378532065458e89d3180630bc60d876900a202e6241824a80b7008c1ab80370072049c268802306ae00dc01c81270e36010c02d803718aa00dc6418c270b3a0f143c8826313d20fdc12b81b3032e17bc2f980df0b99016e0118357006e00e4093871b008600dc62a89fb184d016601c804106ae00dc093872880a700dc01c812700460d5c26880430072016401b805280b300dc093802306ae13440118357006e049c38d80cd18a9014e066813707b900e608080530072010c02d80b904d20a8c02c426980460d5c38d861d00b20e641348955078a120c4d5876919ed09a65578dae80b30e64011803706ae399c4aa83c5097633bc02c8c6e8173016c02980b904d20a8e638861518ed09a601b8c6e817300e402d803700a6010c1ab861d0e6202e40ca8e251ab204fe04c870c817302e47138e6d0e9e356a05cc59d12aa0f1430a84831ce2047c6da405b80a600e402180b900b609a409f8051181909a602d83570c3a04fe01b813f1c5a2114590843c8173)) (q (ReplayFast.packedGroup 6 0x3141ac807d1812005c6568c99070a336c03482b70d260392034c60500d101f6302815300d32e1c3d7816480b302e41fd80c50702016407c80690c0a022c00b83850aae0e1c24183a510ba113c27c846907de02cc1f487af002e106c03e864f025625840fa40358c0a005c062803508d202ec42e84f907de0fa41cb40bb895a02ec0a1408b989e30c45b88287011603140b78dba80d3031407c85a3004e088c0b583911382307c5b8827d025a1c9c62b8c5908e209c2026c3fb009a03cc0348cd2821304b471340c9830a1a24211860c80d338ac6e78157004a02e406183590702314438d8d3b00d2385414485570e4e120c714840901921804752406982ae0d640a881850d12108c034840109f2158a026c0b9009a015c0848cdd0f423342084c0c507f63024084802b02cd03d666e8cdb19321d54668404d8172015c1fd80b9009a03d4083c4cd0495013605c80c5070202a40b5804d18621d1462d40f5818a0fec07a869b0e8a35143938e450692059c62d40f59b3a34546c882890aae1c9c2418dbb1b35016607a80c500b2174a078ce21050e367a05cc0b901e2041c04383fb19ae044c6cb87ff1c72166c0d38e19050e01042cd80870016219c4f7411386b6035c0dd4107817203c4043835b026206ea078c11f19ae047c09b80b901e222b422e8c9881e3044c30183fb195a03c43ff804119b217ac176859b047a05b2078ccad07f624a410e8c090e6e041c0784137823e0fec33d80b9022630241fd8cad19be13b459e8cdb04221e1c285848d026e08a43ff823f04860ccc66c41378bfa168c14e840b008219ac35641298aba15142a680c8823f04a405c83fb026e04c43ff8e390b36069c08f41378252365c09b804101720fec0ab877f0aae224c2418bd50e7e0f3414a829b008e07c412380e6826f04a402081370676386209bc15707021bac34484230802151429f873f0dea0a5c14882d71cf6039a094c9f9017204a40b98683026e36441fd87ff008236642f5859b042e285c342413787f604da0c4c20303e105ce05c812902e6367c1fd84ed0ffe2cf41c58d991b36120c2cd85fd0cce0c7c54987770df105ce02081570efe155c241873f04fa0a540b9825a82eb088c2f58040825304a40ba83fb0716120c125804082eb088c05282d104b609f43df804082e7077c1a7413f8932186a05cc0b9027e38944fc81ba827f04fc05c41078f56167c083413f827e010466b821918a905be2418172827f27e402080c118620864656410387f604fa05cc0b919ae27e408140b9820602e44fc816e82e70a1c17d416f8d06047e38a8e18820702e40818d93023e334a0b6c22906460a6c5b5838a826f01042f581570efe077c1c582950ebd047e1fd838b0906314402089b91c2a055c39f877f05e1040e05c8137023e32b413d83fb0c061ebc020860305da17ac11e822907160c8c190829b0342120c32981030d6214c208fc1370c061ebc07c811f1b3204b45d7411f80820b8c08f4137826e32b4415814b181105960968cd88297005c1f884f704220bcc285413f89da0f7c3ad8436826f04dc0208219186104de07c87c707f601041aa8381026e052c2b389a90c1a062209bc38b090620ec06540b9817227e4098c6bb1c79047e3e3826a817302e47158b4b1c4902e60208129023e02e2094c1291b2d02e605c8cd70f8e315205ccb4b07f60e2c05c8cdc823f047c6cb802b02ce315208fc11f02532d2c6ce411f86aa0e040158167001a0134089cb4b19b901363818223009a1bac0ab804710021de2087c3ab03f90426656874519b903ce6c987451c5503c63ff8cd881cb33443f18c4e8093007c74f88c1022e01243d984bc81a70fec44940d180560a7428b816281770f1c26a40a9804e222a02cc35502a20dd402c4099896a217202cc4690f8e013421d80ca809b03041aa83c902ae1ce40a583770ace26a40264055853a07e201fc667081500f63ff8387075a2f42016c02d00aa00fc066803d00a6016400080290a5e1a346884059869a1d740b384830ed2324a016c03f0c62014c01f8289007a01542c583b90b3a033401c8059005200b45c18493023d01661a6875d02ce120c3ab8b7e80ab00fc02a8059005200b468589d31975016602a803f007a00e41ab8059036a02644f48d7681333ac44f48287161a003400b8c2c80b32ff40db89e91755015601f828916d2014c01f8289007a00e41ab805900aa01047588b79151e005c0a88bb680b326440ce4055819a2ffc4fd8bac808b02e43ab403f807e0154022803d00b200a46754059867a005c6344045808a00fc02a82411cc1015601781d5007e270c6534045807e00e45f2802f0b4a0b845d5403f807a014c0228001005e00a4016803f0a5e115454c8cae807f0114014802f007e326c55c8ce6808b00f4022875d0906015402980590ed20cf4047c01718d5011602c8055007e014c01c804504c627a412b8041037e09f4145823319ce369c3af8768808b016402a803f00a6355427688450ed21154245849310aa353c0be804504ba15fc57086a500e615e431440458ed2120c42284ed07423c641d283f70b6a16cc1ef850f0826011202cc1d500aa00f40298041138632a460184ed002e1aac0948c9480ab238402a803d00b2010461086fd002e1aac267405980aa010417185eb0652354202ac1d5007a) (ReplayFast.packedGroup 6 0x2ee5c78b8b172e10cc5c0408b80ce0e6c040c0d31939019e4708b8080ab00d40208055018a36ec241855700f9015603e8041006a022c03380550296304202ac38113f204b45a588e1194e328c02a8c9480cf2e3c5a58067172900d6040804100fa27d45c980c506b20e0460a83fb0aae04b44498d0919e602ec2c580350056343424c8cb8810301f4020808101923a644ab8c10819301f4020808104ca06544fc82571d320c140bf817d04620b9c1558b4b051e1c7c2e881fa81032e4c68183fb0102224c679408186aa032401580c10101032e49a83a2819327e465c40bb99e602067568c1480fb006c040807c8173031438240b3844a021c6ab40818b4a0d5c04088f300590206040802f03aa3292054c0170b22110204cc2f70e49024e00b838481230b84650408b80ce0daa03ec8e1193d01d61ac875080d301a400d404982ea270c024807d00d3088c01380a503e20b440fb80688093270c03a8049010e022c71188e11aad022e024803d010e2d2c4fc80410cc603042d18b271a3101d600d80490116010406080751a36069c2d180a516a235a2045c01b0092022c32480030205022e02080c113f22d1203ec0b91c5d01c62c081a680d3199412d405382c20612024c9c300a601245b081a70446009c2cf80a50f4601a2024c0530092069a029c07100a601f46b18d1d07f61d143418d7080fb006c03ac223049d01c6341805300ca01c427680a505a213246b489f91a4501c66b589f91a4901264dc8223004e160405287a316560b9419b833906261b5c0ae80491e0501a6172833706721b5c18b876a80cb238400d40538446009c37581571352026c21184010aba14fc2a28071015e032a025c0af001e0172022c0c30131006e00d8037007a01140498dd08037006c01c801b008a00f466a803d0e92314c00780af01d2036200dc01b00d20114029804b00ca014c0de843d07ba334a032c075170d012e034801b008a012c032805306ae32646688cd900fa33742d08eeb0df61a8466d407d8e162e1a032c3570b1606f40c380f4809701a402980450036169403286fb0386012a03acc9919a6268c66c404b9932336c66c804b19b9019601787850ef615144428c08803701a40228075008203a400d806480eb011403480411386014c03e81c301d20dac62d87a11a7201d470d407d8b3a06f4153834d0c060ef40ee82ec80eb3874039807480d300f466a803d008a01a470b8dd105c617ac10b8f251b2a2ab40ab877f0f0e233a034c1950446069c2f580da808b00f402280371ba200f4022803700d23352035c013070901a602280c500d200f401b83590fc6314a034c03d008a00dc66a803d008a00dc0358e171c6e374401b803d18a601a45578d9480d3031401b8d3d004a055c0348e3505121c9c7198601061e1d5a035c03d008a00dc66a803d008a00dc0358dd1044602a4285801a80d700f402280371ba2009c01b803d018a059c62940458082011401c803d1c6e00f47178d3d00d610cc711406b807a335410c8c52808b032402980450116024405984ed00fa01ac6698cd1167a336c52e8b210512337203ec4ed173a1fd45e8406b8192014c022808b012202cc27683570f0e0844168806b00fa168447980e480fb03c475180ba80d71e1c168850b042e084402984ed00fa014403587890902066a035c06b1c3d01f627684a7019612ec264807d108902ce02981971c5902460298091138613b466987f5193102464e18cde8117006c604806596ae049c62840458192011400b86ab00ca022c66f8b8700a6334464c8cad01660a1c66e872719b62404090408b802e1aac02983670122022c0798bcf175e2a3c5ed408b802e1a3404540f381e203cc6ce861f1c8103ce547828910423662078cd91169e387a048ce2117ba03c44108e4280cb270c0a540459812014c0798c5d06ae00a42c8820f020e078c02285a10786014415a88f30122046c086827706da0fb42ed83030a56307c627806510461432022c4ed0212316c5478289008a30c2084ce1f169e364446782d10991041e02985f1056503ce4e18c08819300f469e8e371c5e13b406487f51c45032601e8bd31c6e33541aa80c91c2e314c00b81511b2a2a3c1438e350e4e38cc48088211c61032666a8027044603240b388fd155a2d3c71a85a3044e27041c880e704fa3b340e840c999aa03246ca8b4f0d0638d2064c1570191039621e843681672d3c656407180e204ea045cb570c923c04431872307861f9a03ec28d1c55016628f84fc807b02e401e804d818a010201ec3fb009a00f405c8c0900b2334452e87ff0512336412f8cdc80b330241fd8359148e224c5c3404d87f600f405c8059009a1ffc059807d0116316a059c78705a2084405980bb04be386c0d48d98817736740d48e1e81671d147518d9080fb0fec3a28c30809b016402680b906b21f8c1fd803d0ffe01f4045c25f18ad013602c83fb007a1ffc05c807d0c0a097c026407d81720fec083805680b302e411180a50a161e8c168805705ba02e41ac8027001a088c01e835b0036073437981aa809b043c5eb403d8172023405c8057009a016466980b9018a013402c83fb06b231443f18bd100d2364c03e8e15050e00f4713876d1c521c9c69d407d844623f44b4810880d303141ac87e3096a174c0ab88a480b302e402b80b900b2))) (q (q (ReplayFast.packedGroup 6 0xdc681802f0b4a216c41e402b99e600ac681811f024e33a40688035039222840b1809081a3021c5c983ab0712047424180d11971049e00280ca823f34340158d0319e624bc5b2402b8056047c65c80350e2a33a208fc02b197233cc08f8d09075224ac686800519d2168c3028944823f001467488a117260eac4958d0d0c0a043c0018007061500ae061835919e6032c0028ce9005613440698b928197032c00d40f3862a03ca08dc20b003502f610586ac810b0054104821b0e4a02f44cc4011839203bc10080110322021415d82230355044e019801a8213008471040ff8d4e07a416c85bc803f007c14a80fe82070d642cd831081ef033400d402d81ee2404016804a81ef0ee407b84f7185d03de1dc84f71922040c02581b501ed040e1dc878f09ee2dfa06fc1b7036a2fba046c0051c62033473c407d8042006a039c341048a2662010c11300661a0c01040338066044c590817700e501160288040806700cc081804500fa05dc0468343186502361fd867b017d01f60bb804107f6030407485eb00fa085c27483a30bde0f7c13285f307c2037c57b8c66808b05dc04640338066044c08d81030b220fec0228da90cf6397412f8e631aaa1f345f3805b18d5011602280bf02ee010408480728237040c1fd811b1b52393c33d8e5d04be1ffc731411b87f605dc0228041017e097c30280c500ee0f8408d8787023e0b4474c8561141d047e108850b0bbe085c59b411b98ca1ffc62f4109818a047a055c605116500ce0898033020623846aa804591c20fec27688450ed20f7c24283a3070e143c13280aa8067011408183fb0212224c019410981ae0422022c0d7023500ce0198e47008a3382091c21707c9044e01681128243180423880c3089e1ff4251812107ce063a090c2d5078e16e430886b71d29047e2aa8dba822705dc034820502ee01a4089810316961aec08dc0bf0396030c0bb826f012601ce03983a2822705dc0348103169604f41fd86bb1126042613783a304c635345268b9f06b21c6c00f8d16820723846a540f18476327a01fc59b007d036617b89cc817306740d9819f171a085c1d2834a812b1ae42ea88310586062a037c0cd0097001400d40458ba612d402284af114a055c46e40058de20014037804b16420362018c20b0226165c43281f1043e077c01885e91272215c2ee80b90b861892037c00500de012c04a80d9918630b2037c005184a082c0f982d11d46001441684eb00220364614806f16d9001600280f10096167404a81e7074e040c084845d03ce20f2089c59704da075c0c641098de223e41448c74820700dc461804b012a1bc464340f18de2001401c804b04162c840f981f105a2085c7518b7d0e96322a072c31b131901be1d583da800b0014383804a800b20b4025806f000902562cb85fd0b360dbc275400581ca001404a8c81086631e2072c005105a31b204ac095000a097c4618c7e812b20b4025806f105a00146368c7b01e231e41ac8c0f188603144988b77012a1d2a002c82d009623e413e82870512036427580050022039437c8c4b182e0ab45be81030e7d03961fd87ff182630e462384cd0e7d0366105804b18ea13ac002801103e21be45ba82170e9631c2037c20b00de036417e820b06c616bc749850880fb0b8c37a837280ef0fec1ef887b0aad012e378807d00ee012c0728a6d1855039603e8c228097012c03e8037184d01de02581950416164c01c80370032039441380770301012e378810100fa012c612807d16da01f40698c2280fb1bc403e410389061c5a03ec04b119201f46428b1d18e501f6378807d0212312203ec109105a099c12b827d050e0a240818037186a31fc03e8c0e8207040c62041098de200dc08488c918f9042641680c5119213ac0088c7316f60eac0fe8605021104462cc88d1101a019c13a41098f42323a083c57b1589012e00c85990416209c02588190fe209d2081c26708ca1c9c30b836513620ea4088407780ee210a07ac02509dd01de1a3888f00ed03ce11f822881e311744228c8081cb16742cc801906ce0ee43f6881d0f8a0edc3f588ca816319f403f81450162039a06dc0871541036605c850880fb009403e40c98aba135c2818888817700641c240b9825e0f5a02cc327027604cc3638058812332e453c8d0880b71cec02d404b80320e7a00ec01d009500b60bb802c808705dc0214085810a00d2045c0491c3100860bb802080d301a401a4081806e049a024c049006901f6061814880cf0b5c37140558b22005c1f8878704220dfc43985e30a4a0bdc1d9403580fa00f4010c03500420204020402181160154033803500fa0244010857f0b3e010406282b70fb6304a010c02100820adc1708c02812333dc67a83fb0b76085c0fa82d10ac23272045c08d00ab0104045803500fa02e40108c11001e153c02a859f01210156680882907c20154108897c817302044708b4b194d022e03388e1193902061078e7b0b460a4c01081af082e06c2033c03500ce020402b806681030d5405c406780ce2384650406780fa00d402089f902a6238464a405b82460fc402ac21106da177a01ac035008201f402a808b00ce031430083fb0aae0e1c040848304c627a4227803b00b5022e04580bb0192034c67740c993f2034c658812d1696155c6788cf50906167c33385fd1365) (ReplayFast.packedGroup 6 0x102036c06d000602042758af0810300cc036c05b018601ea02dc2fd00da016c04080da80b7016c0dd806d1b5600dc01c8049176634644f381d880db016c041806d11c23462036c0871412020c131889902d201b412c80c505a21e1c61b40838376016e02d81d900f30bf4034405b800a006c041864900b601e40a5408391c2306a03cc21900f101ee17e804880f302a41f8878704223a9c439407583fe012a039c6f1000a3182035c08b006e385a030c06f00c203a436980a080c30bb4105806880bf0d140c6404f80c2013c0338dba809f01843008471009e017c29e845100cf008402ec2fd0035013e027868108e2135c25180a7012e01a402e405f8c02017c033806b07ce0432035c0370aca212423b406780c211c401b86cb00d2007a030c19500c2017c01b80750242169a030c19500ba001402b405d80be18042388037018a1ff4227853d098a01742d3807480bf18042ca8471006e017c06280ab071a13e4035844f0176120c250801b021a097c03a83e70c86008416a8627074a069412e81f70712037c0bc405f84be165402786810c0211c403a805f1b761f8417e888100c2238c31488f50bb9018635c80fa80bf013c34082af0c02165423884ad0c86188435b8503021a0f9c3fc404f809e017c05d806880bf013c3008471069200dc001887d102a017c03484250b2a206c39583d5116e01e42d185d910c2188202fc47110fa031440185650191013e0278803011e013c4018385018a37a202cc2631a95013e00280f7006e00140278e371ad611c402c808d0ec2279c5f94059806e00144fd8e36809f11c402783fb070e0e9443e806b01262dfa027c04b000a0d2402c804f002e222c036405d8b2a0f2c33982c70c4202543134059836a18042ca847113d235e41d6856f0e3a2792027c04f00b2017402581b5113e324a02ec005175a30043a78bdc80b3240423885d3009e3234002805917ba274c5dd4059800a20841438d251572367a027c00500d6031423887611a6e376c4fd8e0c801300244ae404798ce1bc40108e1c807b00243f1400f801e0034004c57d158a00241ac809106ae007e010801d807a385a004c01f00b2002403780af0b061604007801d01b20a5408a80cf00ba2584328401d815e3a5c28a80468013007c057805906b2024400e8115022e017c0048157024d00261ac800900160d5c04e88c10a8a12f200ec0af06b20244004800b003a0c3402e88c5020a013c02fc0cb05410176004815f0b82027200fc01f0f42006c4708ca6809f00240058115057a041200fc01f0422123200fc059001e007c027805d00c2017c3be4061803e07c40fb825d02fe006a02fc295022a033c1df405d803e07c4093805d03ee013c037805906b20244004800b06aa160c1ab8581001e017c07381e106020bd40998835027213f42b2849b085a03ac076865480bf0d5402c80090b060d5c2c0800f052a04540678655095210b40d9817b00350176027805900120d542c183570b02003c10680e7052a045406786550952020c216404f868e085402e80b5068e0d0400f8009001e017c03381db009e018202fc0090b0615f4007805f0cd20baa033c00f016a01fc02c800900160d541ab83d100c206cc039832b02b212e4460827d0339017605a834100de15f4007805d048a09340a0807e80bb003c00f80b50012018402c805d022e080c027c35506ae094403f85f907a1007e037805900120d541ab857d001e007c1a080b5047a08fc121805d00c201fc03d811707a214a41998e7e803f007c2c080e700ce013a041c34706b20d542c1857d058608bc31185231339007e02c85810b06003c06782950caa12a4037800b022a007c1b082170afa020c079851d0a32026a041c059022a085c004800f0612016408a82170016160c2be800f016e04340a3813903d6020c29085270137238c13b822d059d01661ac809100b20cdc1a3809b01720552067c00906aa0d5c16582cd0ce219bc21640b986b2160c1ab85810172034432a8361097e1b1426d40b985960b3400e409b8f4202e46ce80cd013502e61ac8091054a0d5c2618059017227e471a82870ee6039406786dd0ee102e61ac83571cea0a1c05c8d0480b3016406c850a81370d641aa8dcb1b66370c2198d2280b30d6402c8091054a0d5c261809b0ee60d5c07280fd0232123c659411986b232d207ec35906ae12642498cf881cb0d6465d8d0506ae124467f409b85120a1c65d40598036049c0728359012200242c183570b02033402c80af1d2e026c0ad829f0f260c1a02cc0e5023e033409380e506b2160c1ab8581001e1f5402c80fd0312039a079c3590b06160407940fd86b2002c2c18581028a04cc09a82f50106146c079c4fd0bca14f432c405986b2160c1ab85810faa033409380e500160b7402c40e586b20244004800f01b2049c03380e503e603f4079811881cb0d64005858306ae160411e81eb01ce0c6c190832301c9036600781df041a03640f941278b02013a072c0e50cb204ec26c8902823f07d43d181f106260bba068c2bf057a0072067c2c505860072065c00906360c7404d40918afa16042528048806b01f43788c0a805f327444c8ca28057032c60a802b002e00142cc8ce9015a234440681c9019d00ae0158cfd006e00bc674806f1a1e33cc6818433194900be679802b19fa)) (q (ReplayFast.packedGroup 6 0xa44ad8b80802300040028d651946010402889511a3d003600680091ac62c846b7400d800e00346b28b211ae900360018001000a006c066800d03de00446b38ba3036a1d8c5b4819b03ee09f410b803f03d900462cd83b912020e84014802a801b0004002801b001a327c612803d12b62e8a006c00300020024002800d065e0114015400d8c2a13b4002801b019a211421c8483002220fc0068c9480231154002801b050e095c5b4825d092e0f4a006c029114d000e00480070002001400d80cd1af235cc0018d6b005a3584536832f1af5000e0008005003603340038d790b3600246b98381001a35842c582f913f2085c6928ca900821cb4296802500ce000c3bc400d87f600040668ca9185e00f44498bac8013002401b8007001a359412f8d68801b002400680111756329c01e8c2c8023001c006801104be0d64034802e801318b40088037000200140048d5707f6155c64e87450906010401c8d188013003401b83590012021c61240098002001c00980150c02003409f806f0032002400e8ba6803300746144009801a002200ac0130032003401b80011ace2ea4615813f0013002400a4013801a0004002801b019a004a00ec3a50d7e0a2431f87570be60e0c2f64019800200144fa801a802b2e6401e8c9480272eb4617803d1951004600080050036001c00a80130022007400c800b17022eac00080cd175a00141448b9b0eae120c01c401d974e18c46bb40118022001c12f8c28802b00441ac801500ba300a00ac011002a0004002801b0002013c00e8b81036a24da00ec3590106006600080cd0032256c5d640198b1600dc000810312b62eac5d1813f173100560038c288023013c00080050036033402a400d8002001400d800b92b60002003c075000301f400086a7000e0044006870301de002c01d8c070412005404c8640801b000400c8209002a02b446882a904ba00340d1878d1d2100660008019000e1a9c6038071009201e200cc011000e000419b833f101a0b940528c068023001c00080ff066e071c00580ad0022301c01389b5044606ac148809f11fe157c21180528017000419f80070d4e1c0c0778085180d001e0f380010416001c2bc86ad03e6071c168805e800f00041058007067e071413e8ecd03e5001e05e8001822600d4416800b000e0004275801518be22640188c6480170004005804b0016000400c80811c8d0066000800b000e0fec449810117c1002e023800b000e30fc6608a6d1bba018c4fc8d808017008400c800b163a007462f400b808e006422f80210036082417688450015006601080470032352461081111a710076416806100aa313a00cc01d05da2d04005400780fa007c0bb804d000e0064019404d8002318c00a8033806600d200fc073003d000601b8001086201340f9886503ee01ac02c817e809b0b4401b80011a96158470b86f118c10076108820b189d000600e8057009a011c300804f006e01dc1f08035003e317c1048597002a0354406807f0002022457e401d809a011c300803706b201dc03683e1006a00745b980dd003d00763788787042200741688561029d015e02b86f1187d013601b801f009a041c045882d18bd01361fd808b06b200d406e8557070e120c1d2804d00b613a422a83df07c2235462f8bdf00f636843ca8d4881170d6404586050119022e1ac808b011b00d41fd80dd11262f945b9807b0aae12645d8408b86b20fec03687ff006a03744938be28007000c094400f8006003a043c00301e101de00180768107000c744407b800603d203cc003165501be00181fc80db000c0874069800605c2033c00301f1018e00187c6807b000c01e405d80063a1a02dc003089d01360018452801b000c006404b8042022a024c027136a060c10386d701cd002e0058e4f009600dc72a8c6b009200d2025c00b1cba355458e8e4e8093000c01e80d317cd000600080b0807f17f401f403b83d201a2004c003001100e6034824a8067000c5ab400b98d6084c0844007800e00d408d801b000600a41ab84ef1842117438483e110ca0b444228c6b0a1226240234007800e00a401a400780060d5c0198e1509de317a001c00309d601e4089805d000e271c02d4007800a06540338007024a012c0db80391ac9001e02680070006002c19e803b00920bf400e404d80760124019400b8016021c024806d0077013402e803b00b60a1c002800b010e10c40ce8d3b016606d401c8ba08077016c143819f033a06cc10b805b001612441438087000e000c1c4867b01c603841d283f7029a042c01d80a300c62e2a026c04b00b6259403d800700060cf4002806f009a34f2037c00b023a016a026c04d08aa1d8402d800700060cf41438b69174501360038003067a002c026806e80f70e94005887d08aa01340018007067a0174037c06f108a35aa033c00b13f2016a02ec0050036259402d404d801622b402d4049801610c4003800306160122005c067000a0134005805d00ca0bf4045400b80f602fc02d82871d62020c386800b0581020e47082b880bb016c06b80c700f6353400289ee8017020c17e805b01ae031c005828701ee01744f78d731d621bf415c8d6f027e1be46b8405d80b6020c143870d00b9020e17e808b00f602fa040c21318c50196002806480db008417e8e1480b701b402d80050182) (q (ReplayFast.packedGroup 3 0x3094614861516d9003600081b50246066a001c003000e0034008801309da0fec42283df070e11541f083a506f20b1c00b8c288027000c00884ed001a0fec00080050036004c2ab8489090a21141ef838706ba10442878a8715062e84482851280270034001801109da0fec42283df070e0d7464e803d184500460048001000a006c006800100223564650806712b62e92008c3fb11262e94613803d194100360008009000a006c00680431ac5003600080050036003400380110026327c4828c25007a2e8a009c59b0002001400d80030c2a004c4828ba1170208e4014846080270004002801b000618542cd83b90742) (ReplayFast.packedGroup 2 0x300ca0002001c009000e0004002801b019a000c0068d6d1ae635c40058d6307f600741c3400b80162e94011800f184d003600080070006001400d8001019a00346be8b4b1ad6002c5d68023001e30ba006c001001a329c616803d12b62eaa006c4ed16961324168800d0f0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33262 : (runProg 6 (evenMask 217) (s33262,get4 s33262 0) p33262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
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
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h55 h57 h69 h74 h85 h89 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u37 Z2693 37) 49) 55)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u5 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33) u129 129)
  have u6 := (R u37 (R u5 (R u1 Z201 1) 5) 37)
  have u7 := (R u37 (R u5 (R u1 Z207 1) 5) 37)
  have u13 := (R u37 (R u5 (R u1 Z212 1) 5) 37)
  have good : Claims4 f s33262 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5086,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1122 85),Z6004,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6883,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u113 Z2927 113),(R Z7468 u13 13),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z297 u69 69),Z5375,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u25 Z1364 25),(R Z6184 u74 74),(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨(R Z2188 u74 74),(R Z7008 u6 6),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3105⟩,⟨⟨Z560,Z5615,Z560,Z560⟩,⟨(R u96 Z1559 96),Z6376,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,(R Z7152 u7 7),Z2344,Z2344⟩,Z3451⟩,⟨⟨Z920,Z5784,Z920,Z920⟩,⟨Z1765,(R (R Z6731 u7 7) u74 74),Z1765,Z1765⟩,⟨(R u113 Z2513 113),(R Z7294 u13 13),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4696⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5192,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1185 85),(R Z6048 u6 6),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2064 112),(R (R Z6904 u6 6) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2993,Z7500,Z2993,Z2993⟩⟩,⟨⟨(R Z350 u69 69),Z5415,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1408 u89 89),(R Z6236 u13 13),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2218,(R (R Z7046 u7 7) u74 74),Z2218,Z2218⟩,(R Z3156 u117 117)⟩,⟨⟨(R Z617 u74 74),Z5667,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1606 96),Z6440,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),(R Z7185 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3589⟩,⟨⟨Z967,Z5830,Z967,Z967⟩,⟨Z1815,(R Z6754 u74 74),Z1815,Z1815⟩,⟨(R u113 Z2615 113),Z7322,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4828⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5297,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u96 Z1235 96),(R Z6098 u6 6),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2115,(R (R Z6936 u6 6) u13 13),Z2115,Z2115⟩,⟨Z3032,Z7555,Z3032,Z3032⟩⟩,⟨⟨(R u65 Z443 65),Z5528,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1446 96),Z6292,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,(R (R Z7069 u7 7) u13 13),Z2238,Z2238⟩,Z3249⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z5704,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R u96 Z1649 96),Z6576,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),(R Z7209 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3710⟩,⟨⟨Z1008,Z5862,Z1008,Z1008⟩,⟨Z1852,(R Z6783 u13 13),Z1852,Z1852⟩,⟨Z2671,Z7380,Z2671,Z2671⟩,Z4932⟩⟩,⟨⟨⟨Z190,Z5347,Z190,Z190⟩,⟨(R u25 Z1312 25),(R Z6136 u7 7),(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2150,(R Z6962 u6 6),Z2150,Z2150⟩,⟨Z3075,Z7621,Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5576,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1508,(R Z6324 u13 13),Z1508,Z1508⟩,⟨(R u112 Z2281 112),(R Z7097 u7 7),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3333⟩,⟨⟨Z773,Z5744,Z773,Z773⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z6664,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2475 112),(R Z7256 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3862⟩,⟨⟨Z1037,(R Z5960 u7 7),Z1037,Z1037⟩,⟨Z1924,Z6811,Z1924,Z1924⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7416 u13 13),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5126,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1127 85),Z6020,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2028 u119 119),(R (R Z6887 u6 6) u7 7),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2942 u89 89),(R Z7476 u13 13),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z332,Z5391,Z332,Z332⟩,⟨(R u25 Z1375 25),(R Z6198 u74 74),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2200,(R Z7024 u6 6),Z2200,Z2200⟩,Z3121⟩,⟨⟨Z564,Z5640,Z564,Z564⟩,⟨(R u32 Z1577 32),Z6392,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2350 48),(R Z7160 u7 7),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3462⟩,⟨⟨Z925,Z5788,Z925,Z925⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6735 u7 7),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2550 113),(R Z7301 u13 13),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4741⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5207,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u119 119),(R Z6064 u6 6),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2071 112),(R (R Z6911 u6 6) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2997,Z7528,Z2997,Z2997⟩⟩,⟨⟨(R (R Z377 u6 6) u7 7),Z5499,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,⟨(R Z1412 u89 89),Z6244,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2225,(R (R Z7052 u7 7) u74 74),Z2225,Z2225⟩,Z3177⟩,⟨⟨Z651,Z5681,Z651,Z651⟩,⟨(R u32 Z1627 32),Z6534,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2389 112),(R (R Z7189 u13 13) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3617⟩,⟨⟨Z980,Z5836,Z980,Z980⟩,⟨Z1821,(R Z6761 u74 74),Z1821,Z1821⟩,⟨Z2628,Z7331,Z2628,Z2628⟩,Z4844⟩⟩,⟨⟨⟨Z178,Z5310,Z178,Z178⟩,⟨(R u96 Z1242 96),(R Z6106 u7 7),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2122,(R (R Z6943 u6 6) u13 13),Z2122,Z2122⟩,⟨Z3043,Z7591,Z3043,Z3043⟩⟩,⟨⟨Z471,Z5543,Z471,Z471⟩,⟨(R u96 Z1456 96),(R Z6298 u13 13),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R (R Z7076 u7 7) u13 13),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3260⟩,⟨⟨(R Z720 u74 74),Z5713,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1653 96),Z6592,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),(R Z7217 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3760⟩,⟨⟨Z1018,Z5866,Z1018,Z1018⟩,⟨Z1857,(R Z6790 u13 13),Z1857,Z1857⟩,⟨Z2675,Z7396,Z2675,Z2675⟩,Z4946⟩⟩,⟨⟨⟨Z284,Z5353,Z284,Z284⟩,⟨Z1327,(R Z6148 u7 7),Z1327,Z1327⟩,⟨Z2164,(R Z6969 u6 6),Z2164,Z2164⟩,⟨Z3081,Z7752,Z3081,Z3081⟩⟩,⟨⟨Z542,Z5580,Z542,Z542⟩,⟨(R u32 Z1530 32),(R Z6328 u13 13),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,(R Z7104 u7 7),Z2295,Z2295⟩,Z3341⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5750,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z6708,Z1749,Z1749⟩,⟨(R u112 Z2479 112),(R Z7263 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3875⟩,⟨⟨Z1041,Z5968,Z1041,Z1041⟩,⟨Z1963,Z6842,Z1963,Z1963⟩,⟨(R u55 Z2797 55),(R Z7422 u13 13),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5167,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R (R Z6030 u6 6) u7 7),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u48 Z2041 48),(R (R Z6894 u6 6) u7 7),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,(R Z7487 u13 13),Z2962,Z2962⟩⟩,⟨⟨Z336,Z5396,Z336,Z336⟩,⟨Z1394,(R Z6210 u74 74),Z1394,Z1394⟩,⟨Z2204,(R Z7035 u6 6),Z2204,Z2204⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z590,Z5648,Z590,Z590⟩,⟨(R u32 Z1582 32),Z6412,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),(R Z7172 u7 7),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3510⟩,⟨⟨(R Z933 u81 81),Z5816,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1798,(R Z6742 u7 7),Z1798,Z1798⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7307,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z4778⟩⟩,⟨⟨⟨Z139,Z5235,Z139,Z139⟩,⟨(R u32 Z1212 32),(R Z6077 u6 6),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2083,(R Z6918 u6 6),Z2083,Z2083⟩,⟨Z3006,Z7533,Z3006,Z3006⟩⟩,⟨⟨Z382,Z5506,Z382,Z382⟩,⟨(R u32 Z1424 32),Z6266,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2229,(R Z7058 u7 7),Z2229,Z2229⟩,(R u118 Z3189 118)⟩,⟨⟨Z663,Z5692,Z663,Z663⟩,⟨(R u32 Z1636 32),Z6546,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),(R (R Z7196 u13 13) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3652⟩,⟨⟨(R Z988 u81 81),Z5851,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1843,Z6766,Z1843,Z1843⟩,⟨Z2648,Z7359,Z2648,Z2648⟩,Z4867⟩⟩,⟨⟨⟨Z182,Z5325,Z182,Z182⟩,⟨Z1250,(R (R Z6112 u7 7) u13 13),Z1250,Z1250⟩,⟨Z2134,(R Z6949 u6 6),Z2134,Z2134⟩,⟨Z3047,Z7598,Z3047,Z3047⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5560,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1466,(R Z6310 u13 13),Z1466,Z1466⟩,⟨(R u48 Z2259 48),(R Z7082 u7 7),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z747 u13 13),Z5726,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1657 96),Z6630,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R Z7224 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3828⟩,⟨⟨Z1023,Z5870,Z1023,Z1023⟩,⟨Z1865,Z6796,Z1865,Z1865⟩,⟨Z2679,(R Z7402 u13 13),Z2679,Z2679⟩,Z4981⟩⟩,⟨⟨⟨Z289,Z5362,Z289,Z289⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6164 u7 7),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2170,(R Z6995 u6 6),Z2170,Z2170⟩,⟨Z3088,Z7768,Z3088,Z3088⟩⟩,⟨⟨Z548,Z5584,Z548,Z548⟩,⟨(R u32 Z1535 32),(R Z6340 u13 13),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,(R Z7131 u7 7),Z2327,Z2327⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5764,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1753,(R Z6717 u6 6),Z1753,Z1753⟩,⟨(R u112 Z2483 112),(R Z7276 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4424⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5978,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u118 Z1969 118),Z6854,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R Z7450 u13 13),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5184,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u55 Z1155 55),(R Z6038 u6 6),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u48 Z2048 48),(R (R Z6900 u6 6) u7 7),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2975,Z7494,Z2975,Z2975⟩⟩,⟨⟨Z346,Z5410,Z346,Z346⟩,⟨Z1404,(R Z6228 u74 74),Z1404,Z1404⟩,⟨Z2209,(R (R Z7039 u7 7) u74 74),Z2209,Z2209⟩,Z3147⟩,⟨⟨(R Z612 u74 74),Z5652,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1602 96),Z6424,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R Z7178 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3533⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5826,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1810,(R Z6748 u74 74),Z1810,Z1810⟩,⟨(R u113 Z2558 113),Z7314,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4793⟩⟩,⟨⟨⟨Z160,Z5254,Z160,Z160⟩,⟨(R u32 Z1219 32),(R Z6090 u6 6),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6926 u6 6),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7546,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z401,Z5522,Z401,Z401⟩,⟨(R u32 Z1432 32),Z6284,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2234,(R Z7065 u7 7),Z2234,Z2234⟩,(R u118 Z3202 118)⟩,⟨⟨(R Z669 u69 69),Z5698,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1645 96),Z6562,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),(R Z7202 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3672⟩,⟨⟨Z999,Z5856,Z999,Z999⟩,⟨Z1847,Z6777,Z1847,Z1847⟩,⟨Z2660,Z7364,Z2660,Z2660⟩,Z4911⟩⟩,⟨⟨⟨Z186,Z5338,Z186,Z186⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),(R Z6120 u7 7),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2143,(R Z6956 u6 6),Z2143,Z2143⟩,⟨Z3051,Z7615,Z3051,Z3051⟩⟩,⟨⟨Z518,Z5564,Z518,Z518⟩,⟨(R u85 Z1501 85),(R Z6314 u13 13),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2274 112),(R Z7089 u7 7),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z763,Z5738,Z763,Z763⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6646,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2471 48),(R Z7250 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3858⟩,⟨⟨Z1031,Z5891,Z1031,Z1031⟩,⟨(R u37 Z1873 37),Z6803,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u118 Z2780 118),(R Z7409 u13 13),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4992⟩⟩,⟨⟨⟨Z293,Z5370,Z293,Z293⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6172 u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2184 u74 74),(R Z7002 u6 6),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3099,Z7786,Z3099,Z3099⟩⟩,⟨⟨Z556,Z5592,Z556,Z556⟩,⟨(R u96 Z1549 96),Z6350,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2334,(R Z7138 u7 7),Z2334,Z2334⟩,Z3434⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5778,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1760,(R Z6725 u6 6),Z1760,Z1760⟩,⟨(R u113 Z2506 113),(R Z7282 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4644⟩,⟨⟨(R (R Z1116 u6 6) u21 21),Z5992,(R (R Z1116 u6 6) u21 21),(R (R Z1116 u6 6) u21 21)⟩,⟨(R u37 Z1978 37),Z6867,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 Z2879 118),(R Z7455 u13 13),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z5072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5087,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1124 85),Z6006,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2025 u101 101),(R (R (R Z6884 u6 6) u7 7) u74 74),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u113 Z2930 113),(R Z7471 u13 13),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z298 u69 69),Z5378,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u25 Z1371 25),(R Z6193 u74 74),(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2189,(R Z7016 u6 6),Z2189,Z2189⟩,Z3108⟩,⟨⟨Z561,Z5629,Z561,Z561⟩,⟨(R u96 Z1560 96),Z6378,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2345 u101 101),(R Z7155 u7 7),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3452⟩,⟨⟨Z921,Z5785,Z921,Z921⟩,⟨Z1770,(R Z6732 u7 7),Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R Z7297 u13 13),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5196,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1186 85),(R Z6050 u6 6),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2065 112),(R (R Z6907 u6 6) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2994,Z7522,Z2994,Z2994⟩⟩,⟨⟨(R Z352 u69 69),Z5416,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1409 u89 89),Z6238,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2219,(R (R Z7047 u7 7) u74 74),Z2219,Z2219⟩,(R Z3157 u117 117)⟩,⟨⟨Z645,Z5668,Z645,Z645⟩,⟨(R u96 Z1607 96),Z6442,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),(R Z7186 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3614⟩,⟨⟨Z968,Z5831,Z968,Z968⟩,⟨Z1817,(R Z6755 u74 74),Z1817,Z1817⟩,⟨(R u113 Z2616 113),Z7323,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4837⟩⟩,⟨⟨⟨Z173,Z5302,Z173,Z173⟩,⟨(R u96 Z1236 96),(R Z6100 u6 6),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2116,(R (R Z6937 u6 6) u13 13),Z2116,Z2116⟩,⟨Z3033,Z7556,Z3033,Z3033⟩⟩,⟨⟨(R u65 Z447 65),Z5529,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1450 96),(R Z6294 u13 13),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,(R (R Z7072 u7 7) u13 13),Z2239,Z2239⟩,Z3250⟩,⟨⟨(R Z697 u6 6),Z5706,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1650 96),Z6578,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),(R Z7212 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3724⟩,⟨⟨Z1014,Z5863,Z1014,Z1014⟩,⟨Z1853,(R Z6784 u13 13),Z1853,Z1853⟩,⟨Z2672,Z7381,Z2672,Z2672⟩,Z4939⟩⟩,⟨⟨⟨Z191,Z5349,Z191,Z191⟩,⟨(R u25 Z1315 25),(R Z6142 u7 7),(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2153,(R Z6964 u6 6),Z2153,Z2153⟩,⟨Z3077,Z7622,Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5577,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u85 Z1512 85),(R Z6325 u13 13),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2285 112),(R Z7098 u7 7),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3335⟩,⟨⟨Z774,Z5747,Z774,Z774⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6668,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2476 112),(R Z7258 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3863⟩,⟨⟨Z1038,(R Z5962 u74 74),Z1038,Z1038⟩,⟨(R u37 Z1925 37),Z6812,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7417 u13 13),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5128,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z6024,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R Z6888 u6 6) u7 7),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z2946,(R Z7477 u13 13),Z2946,Z2946⟩⟩,⟨⟨Z333,Z5392,Z333,Z333⟩,⟨(R u25 Z1376 25),(R Z6200 u74 74),(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2201,(R Z7025 u6 6),Z2201,Z2201⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨Z565,Z5643,Z565,Z565⟩,⟨(R u32 Z1578 32),Z6396,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),(R Z7161 u7 7),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3463⟩,⟨⟨Z926,Z5801,Z926,Z926⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6738 u7 7),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2551 113),(R Z7304 u13 13),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5221,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1203 32),(R Z6066 u6 6),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),(R (R Z6914 u6 6) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2998,Z7529,Z2998,Z2998⟩⟩,⟨⟨(R Z378 u7 7),Z5500,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R u32 Z1418 32),Z6254,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2226,(R (R Z7053 u7 7) u13 13),Z2226,Z2226⟩,(R Z3179 u54 54)⟩,⟨⟨Z654,Z5683,Z654,Z654⟩,⟨(R u32 Z1628 32),Z6536,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R (R Z7192 u13 13) u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3618⟩,⟨⟨(R Z983 u81 81),Z5837,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1822,(R Z6762 u74 74),Z1822,Z1822⟩,⟨Z2645,Z7353,Z2645,Z2645⟩,Z4848⟩⟩,⟨⟨⟨Z179,Z5311,Z179,Z179⟩,⟨(R u96 Z1244 96),(R Z6108 u7 7),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2130,(R (R Z6944 u6 6) u13 13),Z2130,Z2130⟩,⟨Z3044,Z7594,Z3044,Z3044⟩⟩,⟨⟨Z472,Z5547,Z472,Z472⟩,⟨(R u96 Z1457 96),(R Z6299 u13 13),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),(R (R Z7079 u7 7) u13 13),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3261 u119 119)⟩,⟨⟨(R Z723 u74 74),Z5714,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1654 96),Z6596,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),(R Z7218 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3763⟩,⟨⟨Z1019,Z5867,Z1019,Z1019⟩,⟨Z1858,(R Z6791 u13 13),Z1858,Z1858⟩,⟨Z2676,Z7397,Z2676,Z2676⟩,Z4947⟩⟩,⟨⟨⟨Z285,Z5357,Z285,Z285⟩,⟨Z1333,(R Z6158 u7 7),Z1333,Z1333⟩,⟨Z2165,(R Z6970 u6 6),Z2165,Z2165⟩,⟨Z3082,Z7756,Z3082,Z3082⟩⟩,⟨⟨Z544,Z5581,Z544,Z544⟩,⟨(R u32 Z1532 32),(R Z6337 u13 13),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u37 Z2306 37),(R Z7105 u7 7),(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3392⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5751,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1750,Z6712,Z1750,Z1750⟩,⟨(R u112 Z2480 112),(R Z7264 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3878⟩,⟨⟨(R u85 Z1070 85),(R Z5970 u13 13),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u118 Z1966 118),Z6846,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u55 Z2807 55),(R Z7444 u13 13),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z5048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5178,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u118 Z1140 118),(R (R Z6032 u6 6) u7 7),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2044 48),(R (R Z6895 u6 6) u7 7),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,(R Z7488 u13 13),Z2965,Z2965⟩⟩,⟨⟨Z343,Z5402,Z343,Z343⟩,⟨Z1395,(R Z6212 u74 74),Z1395,Z1395⟩,⟨Z2205,(R Z7036 u6 6),Z2205,Z2205⟩,Z3135⟩,⟨⟨Z591,Z5649,Z591,Z591⟩,⟨(R u96 Z1599 96),Z6414,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),(R (R Z7173 u13 13) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3515⟩,⟨⟨(R Z934 u81 81),Z5823,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1799,(R Z6745 u7 7),Z1799,Z1799⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7310,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z4783⟩⟩,⟨⟨⟨Z141,Z5241,Z141,Z141⟩,⟨(R u32 Z1215 32),(R Z6078 u6 6),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,(R Z6919 u6 6),Z2084,Z2084⟩,⟨Z3009,Z7536,Z3009,Z3009⟩⟩,⟨⟨Z383,Z5508,Z383,Z383⟩,⟨(R u32 Z1425 32),Z6268,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,(R Z7059 u7 7),Z2230,Z2230⟩,Z3190⟩,⟨⟨(R Z665 u69 69),Z5694,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1642 32),Z6548,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),(R (R Z7199 u13 13) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3654⟩,⟨⟨Z989,Z5852,Z989,Z989⟩,⟨Z1844,Z6769,Z1844,Z1844⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7360,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4900⟩⟩,⟨⟨⟨Z183,Z5330,Z183,Z183⟩,⟨(R u25 Z1255 25),(R Z6114 u7 7),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2135,(R Z6950 u6 6),Z2135,Z2135⟩,⟨Z3048,Z7602,Z3048,Z3048⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5561,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u25 Z1473 25),(R Z6311 u13 13),(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u48 Z2261 48),(R Z7085 u7 7),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z5727,(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨(R u96 Z1658 96),Z6632,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),(R Z7225 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3829⟩,⟨⟨Z1024,Z5871,Z1024,Z1024⟩,⟨Z1866,Z6797,Z1866,Z1866⟩,⟨Z2680,(R Z7404 u13 13),Z2680,Z2680⟩,Z4984⟩⟩,⟨⟨⟨Z290,Z5363,Z290,Z290⟩,⟨(R Z1355 u89 89),(R Z6166 u7 7),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2176,(R Z6998 u6 6),Z2176,Z2176⟩,⟨Z3092,Z7776,Z3092,Z3092⟩⟩,⟨⟨Z550,Z5585,Z550,Z550⟩,⟨(R u96 Z1546 96),(R Z6342 u13 13),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,(R Z7134 u7 7),Z2328,Z2328⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5765,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1756,(R Z6718 u6 6),Z1756,Z1756⟩,⟨(R u112 Z2484 112),(R Z7277 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4492⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5979,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u118 Z1970 118),Z6855,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2840,(R Z7451 u13 13),Z2840,Z2840⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5188,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u55 Z1166 55),(R (R Z6042 u6 6) u13 13),(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u48 Z2050 48),(R (R Z6901 u6 6) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2979,Z7495,Z2979,Z2979⟩⟩,⟨⟨(R Z347 u69 69),Z5411,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1405,(R Z6230 u74 74),Z1405,Z1405⟩,⟨Z2212,(R (R Z7040 u7 7) u74 74),Z2212,Z2212⟩,(R Z3152 u117 117)⟩,⟨⟨(R Z613 u74 74),Z5658,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1603 96),Z6426,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),(R Z7179 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3564⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5827,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1812,(R (R Z6749 u13 13) u74 74),Z1812,Z1812⟩,⟨(R u113 Z2603 113),Z7317,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4798⟩⟩,⟨⟨⟨Z161,Z5271,Z161,Z161⟩,⟨(R u32 Z1221 32),(R Z6092 u6 6),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,(R Z6930 u6 6),Z2110,Z2110⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7549,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z403,Z5524,Z403,Z403⟩,⟨(R u96 Z1440 96),Z6286,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,(R Z7066 u7 7),Z2235,Z2235⟩,Z3207⟩,⟨⟨(R Z670 u69 69),Z5700,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1646 96),Z6564,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),(R Z7205 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3674⟩,⟨⟨Z1002,Z5857,Z1002,Z1002⟩,⟨Z1848,Z6778,Z1848,Z1848⟩,⟨Z2664,Z7367,Z2664,Z2664⟩,Z4921⟩⟩,⟨⟨⟨Z187,Z5339,Z187,Z187⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),(R Z6130 u7 7),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2144,(R Z6957 u6 6),Z2144,Z2144⟩,⟨Z3052,Z7616,Z3052,Z3052⟩⟩,⟨⟨Z519,Z5569,Z519,Z519⟩,⟨Z1502,(R Z6315 u13 13),Z1502,Z1502⟩,⟨(R u112 Z2275 112),(R Z7092 u7 7),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z764,Z5741,Z764,Z764⟩,⟨Z1712,Z6648,Z1712,Z1712⟩,⟨(R u112 Z2472 112),(R Z7251 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3859⟩,⟨⟨Z1034,(R Z5954 u6 6),Z1034,Z1034⟩,⟨(R u37 (R u5 Z1875 5) 37),Z6804,(R u37 (R u5 Z1875 5) 37),(R u37 (R u5 Z1875 5) 37)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7410 u13 13),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z4996⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5371,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1359 u74 74),(R (R Z6174 u13 13) u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2185 u74 74),(R Z7003 u6 6),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3101,Z7820,Z3101,Z3101⟩⟩,⟨⟨Z557,Z5595,Z557,Z557⟩,⟨(R u96 Z1556 96),Z6362,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2340,(R Z7139 u7 7),Z2340,Z2340⟩,Z3436⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5780,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1761,(R Z6728 u6 6),Z1761,Z1761⟩,⟨(R u113 Z2508 113),(R Z7291 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4648⟩,⟨⟨(R (R (R Z1119 u6 6) u21 21) u54 54),Z5994,(R (R (R Z1119 u6 6) u21 21) u54 54),(R (R (R Z1119 u6 6) u21 21) u54 54)⟩,⟨(R u55 (R u37 Z1989 37) 55),Z6871,(R u55 (R u37 Z1989 37) 55),(R u55 (R u37 Z1989 37) 55)⟩,⟨(R Z2891 u119 119),(R Z7458 u13 13),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z5075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5115,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z6008,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R Z6885 u6 6) u7 7),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u113 Z2933 113),(R Z7472 u13 13),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z299,Z5379,Z299,Z299⟩,⟨(R u25 Z1373 25),(R Z6194 u74 74),(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2191,(R Z7019 u6 6),Z2191,Z2191⟩,Z3109⟩,⟨⟨Z562,Z5634,Z562,Z562⟩,⟨(R u32 Z1573 32),Z6380,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2346 u101 101),(R Z7156 u7 7),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3456⟩,⟨⟨Z922,Z5786,Z922,Z922⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z6733 u7 7) u13 13),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z7298 u13 13),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z4720⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5198,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1188 85),(R Z6052 u6 6),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2067 112),(R (R Z6908 u6 6) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2995,Z7524,Z2995,Z2995⟩⟩,⟨⟨Z353,Z5417,Z353,Z353⟩,⟨(R Z1410 u89 89),Z6240,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2223,(R (R Z7050 u7 7) u74 74),Z2223,Z2223⟩,Z3158⟩,⟨⟨Z648,Z5669,Z648,Z648⟩,⟨(R u96 Z1608 96),Z6444,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),(R Z7187 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3615⟩,⟨⟨Z971,Z5832,Z971,Z971⟩,⟨Z1818,(R Z6757 u74 74),Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z7325,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4839⟩⟩,⟨⟨⟨Z174,Z5304,Z174,Z174⟩,⟨(R u96 Z1238 96),(R (R Z6102 u7 7) u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2119,(R (R Z6939 u6 6) u13 13),Z2119,Z2119⟩,⟨Z3041,Z7564,Z3041,Z3041⟩⟩,⟨⟨(R u65 Z450 65),Z5530,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1451 96),(R Z6296 u13 13),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,(R (R Z7073 u7 7) u13 13),Z2240,Z2240⟩,Z3253⟩,⟨⟨Z705,Z5707,Z705,Z705⟩,⟨(R u96 Z1651 96),Z6580,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),(R Z7213 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3733⟩,⟨⟨Z1016,Z5864,Z1016,Z1016⟩,⟨Z1854,(R Z6786 u13 13),Z1854,Z1854⟩,⟨Z2673,Z7386,Z2673,Z2673⟩,Z4940⟩⟩,⟨⟨⟨Z192,Z5350,Z192,Z192⟩,⟨(R u25 Z1316 25),(R Z6144 u7 7),(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2156,(R Z6965 u6 6),Z2156,Z2156⟩,⟨Z3078,Z7739,Z3078,Z3078⟩⟩,⟨⟨Z539,Z5578,Z539,Z539⟩,⟨(R Z1515 u89 89),(R Z6326 u13 13),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2286 112),(R Z7100 u7 7),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3337⟩,⟨⟨Z775,Z5748,Z775,Z775⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6672,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2477 112),(R Z7259 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3873⟩,⟨⟨Z1039,(R Z5964 u74 74),Z1039,Z1039⟩,⟨(R (R Z1950 u6 6) u54 54),Z6816,(R (R Z1950 u6 6) u54 54),(R (R Z1950 u6 6) u54 54)⟩,⟨(R u55 Z2795 55),(R Z7420 u13 13),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z5015⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z5135,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 Z1129 85),Z6026,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2035 48),(R (R Z6891 u6 6) u7 7),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2958,(R Z7478 u13 13),Z2958,Z2958⟩⟩,⟨⟨Z334,Z5393,Z334,Z334⟩,⟨Z1380,(R Z6206 u74 74),Z1380,Z1380⟩,⟨Z2202,(R Z7026 u6 6),Z2202,Z2202⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨Z567,Z5644,Z567,Z567⟩,⟨(R u32 Z1580 32),Z6400,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R Z7170 u7 7),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3465⟩,⟨⟨(R Z931 u81 81),Z5813,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1796,(R Z6739 u7 7),Z1796,Z1796⟩,⟨(R u113 Z2552 113),(R Z7305 u13 13),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4758⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5227,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1209 32),(R Z6074 u6 6),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),(R (R Z6915 u6 6) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,Z7530,Z2999,Z2999⟩⟩,⟨⟨(R Z379 u6 6),Z5504,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1419 32),Z6258,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2227,(R Z7054 u7 7),Z2227,Z2227⟩,Z3181⟩,⟨⟨Z656,Z5684,Z656,Z656⟩,⟨(R u32 Z1629 32),Z6542,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),(R (R Z7193 u13 13) u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3619⟩,⟨⟨(R Z985 u81 81),Z5842,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1828,(R Z6763 u74 74),Z1828,Z1828⟩,⟨Z2646,Z7355,Z2646,Z2646⟩,Z4861⟩⟩,⟨⟨⟨Z180,Z5312,Z180,Z180⟩,⟨(R u96 Z1245 96),(R (R Z6110 u7 7) u13 13),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2131,(R (R Z6945 u6 6) u13 13),Z2131,Z2131⟩,⟨Z3045,Z7595,Z3045,Z3045⟩⟩,⟨⟨Z475,Z5549,Z475,Z475⟩,⟨(R u96 Z1458 96),(R Z6300 u13 13),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),(R (R Z7080 u7 7) u13 13),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3262 u119 119)⟩,⟨⟨Z724,Z5715,Z724,Z724⟩,⟨(R u96 Z1655 96),Z6598,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),(R Z7220 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3764⟩,⟨⟨Z1021,Z5868,Z1021,Z1021⟩,⟨Z1860,(R Z6792 u13 13),Z1860,Z1860⟩,⟨Z2677,(R Z7398 u13 13),Z2677,Z2677⟩,Z4950⟩⟩,⟨⟨⟨Z287,Z5359,Z287,Z287⟩,⟨Z1348,(R Z6160 u7 7),Z1348,Z1348⟩,⟨Z2167,(R Z6992 u6 6),Z2167,Z2167⟩,⟨Z3086,Z7757,Z3086,Z3086⟩⟩,⟨⟨Z545,Z5582,Z545,Z545⟩,⟨(R u32 Z1533 32),(R Z6338 u13 13),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u37 Z2312 37),(R Z7106 u7 7),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5752,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1751,(R (R Z6714 u6 6) u74 74),Z1751,Z1751⟩,⟨(R u112 Z2481 112),(R Z7272 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3881⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5974,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u118 Z1967 118),Z6847,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R Z7446 u13 13),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5182,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u118 Z1141 118),(R (R Z6034 u6 6) u74 74),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2045 48),(R (R Z6898 u6 6) u7 7),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7491,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z344,Z5408,Z344,Z344⟩,⟨Z1396,(R Z6222 u74 74),Z1396,Z1396⟩,⟨Z2206,(R (R Z7037 u7 7) u74 74),Z2206,Z2206⟩,Z3138⟩,⟨⟨Z599,Z5650,Z599,Z599⟩,⟨(R u96 Z1600 96),Z6416,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R Z7174 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3528⟩,⟨⟨Z936,Z5824,Z936,Z936⟩,⟨Z1800,(R Z6746 u7 7),Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z7311,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4787⟩⟩,⟨⟨⟨Z158,Z5246,Z158,Z158⟩,⟨(R u32 Z1216 32),(R Z6079 u6 6),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6923 u6 6),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3018,Z7537,Z3018,Z3018⟩⟩,⟨⟨Z391,Z5518,Z391,Z391⟩,⟨(R u32 Z1426 32),Z6270,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,(R Z7061 u7 7),Z2231,Z2231⟩,(R u118 Z3192 118)⟩,⟨⟨(R Z666 u69 69),Z5695,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1643 96),Z6558,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R (R Z7200 u13 13) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3656⟩,⟨⟨Z992,Z5854,Z992,Z992⟩,⟨Z1845,Z6772,Z1845,Z1845⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7361,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4902⟩⟩,⟨⟨⟨Z184,Z5335,Z184,Z184⟩,⟨(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),(R Z6116 u7 7),(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153)⟩,⟨Z2136,(R Z6952 u6 6),Z2136,Z2136⟩,⟨Z3049,Z7604,Z3049,Z3049⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5562,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R (R Z1490 u13 13) u21 21),(R Z6312 u13 13),(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨(R u112 Z2269 112),(R Z7086 u7 7),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z749 u7 7),Z5730,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6642,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2462 48),(R Z7226 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3830⟩,⟨⟨Z1025,Z5872,Z1025,Z1025⟩,⟨Z1869,Z6799,Z1869,Z1869⟩,⟨(R u118 Z2774 118),(R Z7405 u13 13),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4985⟩⟩,⟨⟨⟨Z291,Z5368,Z291,Z291⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6168 u7 7),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2179,(R Z6999 u6 6),Z2179,Z2179⟩,⟨Z3093,Z7780,Z3093,Z3093⟩⟩,⟨⟨Z551,Z5586,Z551,Z551⟩,⟨(R u96 Z1547 96),(R Z6344 u13 13),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2331,(R Z7135 u7 7),Z2331,Z2331⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5767,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1758,(R Z6721 u6 6),Z1758,Z1758⟩,⟨(R u112 Z2485 112),(R Z7280 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4512⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5980,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1972 u101 101),Z6863,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u55 Z2847 55),(R Z7452 u13 13),(R u55 Z2847 55),(R u55 Z2847 55)⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5189,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1175 85),(R (R Z6044 u6 6) u13 13),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2058 112),(R (R (R Z6902 u6 6) u13 13) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2982,Z7498,Z2982,Z2982⟩⟩,⟨⟨(R Z348 u69 69),Z5413,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1406,(R Z6232 u74 74),Z1406,Z1406⟩,⟨Z2214,(R (R Z7043 u7 7) u74 74),Z2214,Z2214⟩,(R Z3153 u117 117)⟩,⟨⟨(R Z614 u74 74),Z5661,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1604 96),Z6428,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),(R Z7181 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3572⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5828,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1813,(R Z6750 u74 74),Z1813,Z1813⟩,⟨(R u113 Z2604 113),Z7318,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4812⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5288,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u96 Z1229 96),(R Z6094 u6 6),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2112,(R (R Z6932 u6 6) u13 13),Z2112,Z2112⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7550,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z404,Z5525,Z404,Z404⟩,⟨(R u96 Z1444 96),Z6288,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R Z7067 u7 7),Z2236,Z2236⟩,Z3211⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z5702,(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,⟨(R u96 Z1647 96),Z6568,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),(R Z7206 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3677⟩,⟨⟨Z1004,Z5859,Z1004,Z1004⟩,⟨Z1850,(R Z6779 u13 13),Z1850,Z1850⟩,⟨Z2669,Z7368,Z2669,Z2669⟩,Z4924⟩⟩,⟨⟨⟨Z188,Z5342,Z188,Z188⟩,⟨Z1307,(R Z6132 u7 7),Z1307,Z1307⟩,⟨Z2145,(R Z6958 u6 6),Z2145,Z2145⟩,⟨Z3054,Z7617,Z3054,Z3054⟩⟩,⟨⟨Z522,Z5571,Z522,Z522⟩,⟨(R u85 Z1506 85),(R Z6316 u13 13),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2279 112),(R Z7093 u7 7),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z767,Z5742,Z767,Z767⟩,⟨Z1723,Z6652,Z1723,Z1723⟩,⟨(R u112 Z2473 112),(R Z7254 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3860⟩,⟨⟨Z1035,(R Z5956 u6 6),Z1035,Z1035⟩,⟨(R u37 (R u5 Z1880 5) 37),Z6805,(R u37 (R u5 Z1880 5) 37),(R u37 (R u5 Z1880 5) 37)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z7413 u13 13),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z4997⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5372,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1360,(R Z6178 u74 74),Z1360,Z1360⟩,⟨(R Z2186 u74 74),(R Z7006 u6 6),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3103,Z7821,Z3103,Z3103⟩⟩,⟨⟨Z558,Z5597,Z558,Z558⟩,⟨(R u96 Z1557 96),Z6364,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2342 u101 101),(R Z7142 u7 7),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3437⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5781,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1762,(R Z6729 u6 6),Z1762,Z1762⟩,⟨(R u113 Z2509 113),(R Z7292 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4688⟩,⟨⟨(R (R (R Z1120 u6 6) u21 21) u54 54),Z5996,(R (R (R Z1120 u6 6) u21 21) u54 54),(R (R (R Z1120 u6 6) u21 21) u54 54)⟩,⟨Z2010,Z6872,Z2010,Z2010⟩,⟨(R u113 Z2921 113),(R Z7459 u13 13),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5117,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1126 85),Z6018,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R (R Z6886 u6 6) u7 7) u13 13),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u113 Z2936 113),(R Z7473 u13 13),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z331,Z5381,Z331,Z331⟩,⟨(R u25 Z1374 25),(R Z6195 u74 74),(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2193,(R Z7020 u6 6),Z2193,Z2193⟩,Z3115⟩,⟨⟨Z563,Z5635,Z563,Z563⟩,⟨(R u32 Z1575 32),Z6390,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2347 u101 101),(R Z7157 u7 7),(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3460⟩,⟨⟨Z923,Z5787,Z923,Z923⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6734 u7 7),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7300 u13 13),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z4732⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5202,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1191,(R Z6062 u6 6),Z1191,Z1191⟩,⟨(R u112 Z2070 112),(R (R Z6910 u6 6) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2996,Z7525,Z2996,Z2996⟩⟩,⟨⟨(R (R Z374 u6 6) u7 7),Z5430,(R (R Z374 u6 6) u7 7),(R (R Z374 u6 6) u7 7)⟩,⟨Z1411,Z6242,Z1411,Z1411⟩,⟨Z2224,(R (R Z7051 u7 7) u74 74),Z2224,Z2224⟩,Z3165⟩,⟨⟨Z650,Z5671,Z650,Z650⟩,⟨Z1624,Z6448,Z1624,Z1624⟩,⟨(R u112 Z2388 112),(R (R Z7188 u13 13) u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3616⟩,⟨⟨Z979,Z5834,Z979,Z979⟩,⟨Z1820,(R Z6758 u74 74),Z1820,Z1820⟩,⟨(R Z2626 u119 119),Z7326,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z4843⟩⟩,⟨⟨⟨Z177,Z5309,Z177,Z177⟩,⟨(R u96 Z1241 96),(R (R Z6104 u7 7) u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2121,(R (R Z6940 u6 6) u13 13),Z2121,Z2121⟩,⟨Z3042,Z7590,Z3042,Z3042⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5537,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1452 96),(R Z6297 u13 13),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2241,(R (R Z7075 u7 7) u13 13),Z2241,Z2241⟩,Z3256⟩,⟨⟨Z706,Z5712,Z706,Z706⟩,⟨(R u96 Z1652 96),Z6590,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R Z7214 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3759⟩,⟨⟨Z1017,Z5865,Z1017,Z1017⟩,⟨Z1856,(R Z6787 u13 13),Z1856,Z1856⟩,⟨Z2674,Z7395,Z2674,Z2674⟩,Z4942⟩⟩,⟨⟨⟨Z193,Z5351,Z193,Z193⟩,⟨(R u25 Z1317 25),(R Z6146 u7 7),(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2162,(R Z6968 u6 6),Z2162,Z2162⟩,⟨Z3080,Z7748,Z3080,Z3080⟩⟩,⟨⟨Z541,Z5579,Z541,Z541⟩,⟨(R u32 Z1521 32),(R Z6327 u13 13),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R Z7101 u7 7),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3339⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5749,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6704,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2478 112),(R Z7262 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3874⟩,⟨⟨Z1040,Z5966,Z1040,Z1040⟩,⟨(R u118 Z1962 118),Z6817,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u55 Z2796 55),(R Z7421 u13 13),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5137,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z6028,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u48 Z2039 48),(R (R Z6892 u6 6) u7 7),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,(R Z7486 u13 13),Z2959,Z2959⟩⟩,⟨⟨Z335,Z5394,Z335,Z335⟩,⟨Z1385,(R Z6208 u74 74),Z1385,Z1385⟩,⟨Z2203,(R Z7034 u6 6),Z2203,Z2203⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z588,Z5647,Z588,Z588⟩,⟨(R u32 Z1581 32),Z6410,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),(R Z7171 u7 7),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3467⟩,⟨⟨(R Z932 u81 81),Z5815,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1797,(R Z6741 u7 7),Z1797,Z1797⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7306 u13 13),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z4774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5234,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1210 32),(R Z6076 u6 6),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),(R (R Z6916 u6 6) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,Z7532,Z3005,Z3005⟩⟩,⟨⟨Z380,Z5505,Z380,Z380⟩,⟨(R u32 Z1420 32),Z6260,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2228,(R Z7055 u7 7),Z2228,Z2228⟩,(R Z3184 u54 54)⟩,⟨⟨Z660,Z5689,Z660,Z660⟩,⟨(R u32 Z1632 32),Z6544,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),(R (R Z7195 u13 13) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3620⟩,⟨⟨(R Z986 u81 81),Z5849,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1834,Z6765,Z1834,Z1834⟩,⟨Z2647,Z7356,Z2647,Z2647⟩,Z4862⟩⟩,⟨⟨⟨Z181,Z5322,Z181,Z181⟩,⟨(R u96 Z1247 96),(R (R Z6111 u7 7) u13 13),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2133,(R Z6946 u6 6),Z2133,Z2133⟩,⟨Z3046,Z7596,Z3046,Z3046⟩⟩,⟨⟨Z478,Z5550,Z478,Z478⟩,⟨Z1463,(R Z6309 u13 13),Z1463,Z1463⟩,⟨(R u48 Z2255 48),(R (R Z7081 u7 7) u13 13),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3264⟩,⟨⟨(R (R Z746 u7 7) u13 13),Z5716,(R (R Z746 u7 7) u13 13),(R (R Z746 u7 7) u13 13)⟩,⟨(R u96 Z1656 96),Z6600,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),(R Z7221 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3827⟩,⟨⟨Z1022,Z5869,Z1022,Z1022⟩,⟨Z1863,Z6793,Z1863,Z1863⟩,⟨Z2678,(R Z7401 u13 13),Z2678,Z2678⟩,Z4979⟩⟩,⟨⟨⟨Z288,Z5360,Z288,Z288⟩,⟨Z1351,(R Z6162 u7 7),Z1351,Z1351⟩,⟨Z2168,(R Z6994 u6 6),Z2168,Z2168⟩,⟨Z3087,Z7758,Z3087,Z3087⟩⟩,⟨⟨Z547,Z5583,Z547,Z547⟩,⟨(R u32 Z1534 32),(R Z6339 u13 13),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2318 u13 13),(R Z7130 u7 7),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5760,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1752,(R (R Z6716 u6 6) u13 13),Z1752,Z1752⟩,⟨(R u112 Z2482 112),(R Z7275 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4168⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5976,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1968,Z6850,Z1968,Z1968⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R Z7447 u13 13),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5183,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,(R (R Z6036 u6 6) u74 74),Z1148,Z1148⟩,⟨(R u48 Z2047 48),(R (R Z6899 u6 6) u7 7),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7492,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z345,Z5409,Z345,Z345⟩,⟨Z1403,(R Z6224 u74 74),Z1403,Z1403⟩,⟨Z2208,(R (R (R Z7038 u7 7) u13 13) u74 74),Z2208,Z2208⟩,Z3141⟩,⟨⟨Z600,Z5651,Z600,Z600⟩,⟨(R u96 Z1601 96),Z6422,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R Z7175 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3531⟩,⟨⟨Z941,Z5825,Z941,Z941⟩,⟨Z1808,(R Z6747 u7 7),Z1808,Z1808⟩,⟨(R u113 Z2557 113),Z7313,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4789⟩⟩,⟨⟨⟨Z159,Z5248,Z159,Z159⟩,⟨(R u32 Z1218 32),(R Z6080 u6 6),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6925 u6 6),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7538,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z392,Z5520,Z392,Z392⟩,⟨(R u32 Z1431 32),Z6272,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2232,(R Z7062 u7 7),Z2232,Z2232⟩,(R u118 Z3201 118)⟩,⟨⟨(R Z668 u69 69),Z5697,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1644 96),Z6560,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),(R (R Z7201 u13 13) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3660⟩,⟨⟨Z993,Z5855,Z993,Z993⟩,⟨Z1846,Z6773,Z1846,Z1846⟩,⟨Z2659,Z7363,Z2659,Z2659⟩,Z4903⟩⟩,⟨⟨⟨Z185,Z5336,Z185,Z185⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),(R Z6118 u7 7),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2138,(R Z6953 u6 6),Z2138,Z2138⟩,⟨Z3050,Z7612,Z3050,Z3050⟩⟩,⟨⟨Z512,Z5563,Z512,Z512⟩,⟨(R u85 Z1500 85),(R Z6313 u13 13),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2273 112),(R Z7088 u7 7),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z761,Z5731,Z761,Z761⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6644,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2465 48),(R Z7248 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3832⟩,⟨⟨Z1030,(R Z5882 u7 7),Z1030,Z1030⟩,⟨Z1870,Z6800,Z1870,Z1870⟩,⟨(R u118 Z2776 118),(R Z7408 u13 13),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4986⟩⟩,⟨⟨⟨Z292,Z5369,Z292,Z292⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6170 u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2183,(R Z7000 u6 6),Z2183,Z2183⟩,⟨Z3094,Z7785,Z3094,Z3094⟩⟩,⟨⟨Z554,Z5591,Z554,Z554⟩,⟨(R u96 Z1548 96),(R Z6348 u13 13),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,(R Z7136 u7 7),Z2333,Z2333⟩,Z3433⟩,⟨⟨Z883,Z5775,Z883,Z883⟩,⟨Z1759,(R Z6722 u6 6),Z1759,Z1759⟩,⟨(R u112 Z2487 112),(R Z7281 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4632⟩,⟨⟨Z1095,Z5990,Z1095,Z1095⟩,⟨Z1977,Z6866,Z1977,Z1977⟩,⟨(R Z2866 u54 54),(R Z7454 u13 13),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5190,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1177 85),(R Z6046 u6 6),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2061 112),(R (R Z6903 u6 6) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2986,Z7499,Z2986,Z2986⟩⟩,⟨⟨(R Z349 u69 69),Z5414,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1407 u89 89),(R Z6234 u13 13),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2217,(R (R Z7044 u7 7) u74 74),Z2217,Z2217⟩,(R Z3155 u117 117)⟩,⟨⟨Z616,Z5666,Z616,Z616⟩,⟨(R u96 Z1605 96),Z6438,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),(R Z7182 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3577⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5829,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1814,(R Z6751 u74 74),Z1814,Z1814⟩,⟨(R u113 Z2605 113),Z7319,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4826⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5291,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u96 Z1232 96),(R Z6096 u6 6),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2113,(R (R Z6933 u6 6) u13 13),Z2113,Z2113⟩,⟨Z3031,Z7554,Z3031,Z3031⟩⟩,⟨⟨Z405,Z5526,Z405,Z405⟩,⟨(R u96 Z1445 96),Z6290,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,(R (R Z7068 u7 7) u13 13),Z2237,Z2237⟩,(R u55 Z3222 55)⟩,⟨⟨(R (R Z693 u6 6) u13 13),Z5703,(R (R Z693 u6 6) u13 13),(R (R Z693 u6 6) u13 13)⟩,⟨(R u96 Z1648 96),Z6574,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),(R Z7208 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3708⟩,⟨⟨Z1005,Z5861,Z1005,Z1005⟩,⟨Z1851,(R Z6780 u13 13),Z1851,Z1851⟩,⟨Z2670,Z7377,Z2670,Z2670⟩,Z4927⟩⟩,⟨⟨⟨Z189,Z5345,Z189,Z189⟩,⟨(R u25 Z1309 25),(R Z6134 u7 7),(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2146,(R Z6961 u6 6),Z2146,Z2146⟩,⟨Z3074,Z7620,Z3074,Z3074⟩⟩,⟨⟨Z531,Z5574,Z531,Z531⟩,⟨(R u85 Z1507 85),(R Z6322 u13 13),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2280 112),(R Z7094 u7 7),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3331⟩,⟨⟨Z768,Z5743,Z768,Z768⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6662,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2474 112),(R Z7255 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3861⟩,⟨⟨Z1036,(R Z5958 u7 7),Z1036,Z1036⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),Z6808,(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z7414 u13 13),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z4999⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5374,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u25 Z1362 25),(R Z6182 u74 74),(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R Z2187 u74 74),(R Z7007 u6 6),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3104⟩,⟨⟨Z559,Z5614,Z559,Z559⟩,⟨(R u96 Z1558 96),Z6374,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2343 u101 101),(R Z7143 u7 7),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3439⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5782,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1763,(R Z6730 u6 6),Z1763,Z1763⟩,⟨(R u113 Z2512 113),(R Z7293 u13 13),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4692⟩,⟨⟨(R (R Z1121 u6 6) u54 54),Z6002,(R (R Z1121 u6 6) u54 54),(R (R Z1121 u6 6) u54 54)⟩,⟨Z2021,Z6873,Z2021,Z2021⟩,⟨(R u113 Z2924 113),(R Z7460 u13 13),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5083⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33262 ok33262)
