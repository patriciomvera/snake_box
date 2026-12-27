import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s39054 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 1107963581578444814) (lf 90117)) (node (lf 128105521160357) (lf 6420178585559972954128) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738507) (lf 8043681228427855724584) (lf 14832738507) (lf 14832738507)) (node (lf 9150666052579048063144) (lf 1098966829294845966) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112161730035853) (lf 3391829) (lf 801730900873592868) (lf 112161730035853)) (node (lf 16174686353) (lf 7600815246673852039192) (lf 16174686353) (lf 16174686353)) (node (lf 14832804051) (lf 9371765740242601426990) (lf 14832804051) (lf 14832804051)) (node (lf 16846315699) (lf 1044926383820439590) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 3391869) (lf 15972810860) (lf 12282175639)) (node (lf 3825639449) (lf 7526983236581629083676) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961290) (lf 9150666024534118629430) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445854497302812360920) (lf 1157562559563251828) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 105014032031887) (lf 900814488306475052) (lf 105014032031887) (lf 105014032031887)) (node (lf 516153) (lf 900822190659272734) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 9298239996915272777818) (lf 14967038111) (lf 14967038111)) (node (lf 1056893) (lf 7453223273088327909388) (lf 1056893) (lf 1056893)))) (node (node (node (lf 22541129293829) (lf 3162411) (lf 115458787917846) (lf 22541129293829)) (node (lf 3020201997) (lf 7527055287578597376016) (lf 3020201997) (lf 3020201997)) (node (lf 122609439694991) (lf 6715398563727063498796) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639378441399271468) (lf 141297311383574) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 113811198713999) (lf 3539297) (lf 801732000385220646) (lf 113811198713999)) (node (lf 64325524299827) (lf 7527055291976643887128) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426781003799) (lf 8855355985369596788782) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641074869) (lf 1157555958064201778) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7969822190145161576584) (lf 774698305241579536) (lf 1071972167417954386) (lf 7969822190145161576584)) (node (lf 138001394393267) (lf 7527055294175667142684) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407855819) (lf 981901279482298452) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578857147) (lf 6567734519353361776648) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1319057) (lf 963870381587324982) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 9298059819944828796958) (lf 2105533) (lf 2105533)) (node (lf 2105565) (lf 1157516372826439688) (lf 2105565) (lf 2105565)) (node (lf 3318163) (lf 9396125708) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187435657) (lf 3326259) (lf 8560027925209495666714) (lf 110511187435657)) (node (lf 3288719375) (lf 9372080975723843518480) (lf 3288719375) (lf 3288719375)) (node (lf 5436416017) (lf 1080966176693944364) (lf 5436416017) (lf 5436416017)) (node (lf 140203773485231) (lf 945844442769276954) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 82209907429036952849055752) (lf 3244399) (lf 130853829984306) (lf 82209907429036952849055752)) (node (lf 16443154597) (lf 7600878297068635340824) (lf 16443154597) (lf 16443154597)) (node (lf 1777753) (lf 9298239972726016966702) (lf 1777753) (lf 1777753)) (node (lf 1684415537855774774) (lf 16510099574) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 119859250954395) (lf 783712101566103580) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094009373) (lf 1144016570403504156) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 8855401035659521736776) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 115457848393736) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125356406538405) (lf 1117004865827602499) (lf 125356406538405) (lf 125356406538405)) (node (lf 15302492360) (lf 837765199477194792) (lf 15302492360) (lf 15302492360)) (node (lf 16443580645) (lf 1157509776025010188) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 6567734522651896659982) (lf 3162383) (lf 3162383)))) (node (node (node (lf 24740957921293) (lf 3195211) (lf 10335649818) (lf 24740957921293)) (node (lf 3288719377) (lf 7526983234382605828120) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157712302146) (lf 9371927868729675431980) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 111225898279994892218925104) (lf 1157540563961659428) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14228357272) (lf 3277175) (lf 127556905664586) (lf 14228357272)) (node (lf 105015642841255) (lf 7896134288639582126104) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 981886985562701878) (lf 14564368537) (lf 14564368537)) (node (lf 9372063017957968363734) (lf 141302814310504) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8117414157133615939724) (lf 963857187447791646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341879) (lf 7895981169550786134046) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 9371909873022863589454) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711704186634616894) (lf 7748272099076415275020) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1384489) (lf 1135039055815114819) (lf 1384489) (lf 1384489)) (node (lf 12175256455500754599946) (lf 8043600163634562908200) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129453998121) (lf 725164211931660302) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490073) (lf 111060204470286) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 872488965) (lf 3309861) (lf 84672461881366) (lf 872488965)) (node (lf 8560081976655523119240) (lf 7895918111459421437968) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14832738445) (lf 9371864816135868874792) (lf 14832738445) (lf 14832738445)) (node (lf 9150666052578913616040) (lf 1125988427059118094) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 43432789811215) (lf 3490135) (lf 11006738468) (lf 43432789811215)) (node (lf 168228903354419) (lf 8855193843688383250456) (lf 168228903354419) (lf 168228903354419)) (node (lf 1745107) (lf 981886985025830958) (lf 1745107) (lf 1745107)) (node (lf 68727597867093) (lf 1071947981584711718) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429708439) (lf 3506557) (lf 134156391448686) (lf 14429708439)) (node (lf 8120639513) (lf 6641584557038233780252) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439179) (lf 9372080996614564446262) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854496202495295672) (lf 7453115184498247565320) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8191075032088930599054) (lf 981879282807103532) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 499761) (lf 963872585442574366) (lf 499761) (lf 499761)) (node (lf 9371950412022486253726) (lf 9372063014101892137072) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2105597) (lf 9076536751577721241612) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852274697) (lf 3309867) (lf 134150485868566) (lf 40133852274697)) (node (lf 59926403915789) (lf 7379517363785671557136) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074416656526) (lf 7895990184446622285868) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856700463) (lf 1157559254720086038) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113811198828687) (lf 3260771) (lf 115459861659686) (lf 113811198828687)) (node (lf 11363716799950966136868) (lf 8043564126041450856472) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12618104422856248672278) (lf 8855364992568851546158) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618513076) (lf 13557309514) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50029725442059) (lf 963849490866397200) (lf 50029725442059) (lf 50029725442059)) (node (lf 138001528610971) (lf 837769596718465052) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956933029675210) (lf 1080983769819512922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9372081034555501134042) (lf 693629116653715464) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 29140078338053) (lf 112162668904515) (lf 29140078338053) (lf 29140078338053)) (node (lf 1450145) (lf 9150548917749667250206) (lf 1450145) (lf 1450145)) (node (lf 1777825) (lf 909815644542287880) (lf 1777825) (lf 1777825)) (node (lf 3449251) (lf 137448349712396) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006739467) (lf 3350935) (lf 9224110711864247484442) (lf 1006739467)) (node (lf 7449600047) (lf 6715317487938654404632) (lf 7449600047) (lf 7449600047)) (node (lf 16174948559) (lf 8043699245025388494892) (lf 16174948559) (lf 16174948559)) (node (lf 140203773255855) (lf 1157555956453589018) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 97316510998665) (lf 3408241) (lf 7748542335944778924082) (lf 97316510998665)) (node (lf 65424767508503) (lf 9150404799263056248856) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401625) (lf 9372080992216517935150) (lf 5973401625) (lf 5973401625)) (node (lf 140204444672215) (lf 1044946175029739594) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 51129237069837) (lf 963856087936163868) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107373) (lf 6641584558137745408030) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 9372081006510169096264) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792886373586534460) (lf 134149546344456) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1324087980348211239) (lf 1135020364117164099) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1477237858288402505) (lf 9150368779262130241576) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 16443547813) (lf 801729253753634828) (lf 16443547813) (lf 16443547813)) (node (lf 3408145) (lf 9002704740385986658318) (lf 3408145) (lf 3408145)))) (node (node (node (lf 42334217674757) (lf 3342667) (lf 137449289236506) (lf 42334217674757)) (node (lf 3288670225) (lf 8043492068447412797464) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970954121427) (lf 9372080991117006307372) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1153054011731804336) (lf 1157555957124677668) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1237015) (lf 3424633) (lf 135253487173706) (lf 1237015)) (node (lf 135802505322663) (lf 7896161310237346398232) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 8855337975369133785142) (lf 1794139) (lf 1794139)) (node (lf 9372063017957162926262) (lf 1126027460996972648) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 52228882915351) (lf 1134993975838007326) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325111) (lf 837765198806106142) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 9372026966613175435342) (lf 6376054863) (lf 6376054863)) (node (lf 140204578889951) (lf 9002650696090946486284) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 57727112224777) (lf 1144052852273938499) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314800843) (lf 900822191330361384) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621357445551554600) (lf 1157516373229092878) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3277083) (lf 130851414065166) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1237129) (lf 3227943) (lf 7453223278585886048278) (lf 1237129)) (node (lf 3154485259) (lf 9150341744470226436112) (lf 3154485259) (lf 3154485259)) (node (lf 12322920488879407095882) (lf 7896161319033439420456) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 137454927306954) (lf 1157516373765963798) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 9961448981879765196810) (lf 3490139) (lf 137449960325156) (lf 9961448981879765196810)) (node (lf 133602945179827) (lf 6420241640352802766872) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443449557) (lf 1144016571611463726) (lf 16443449557) (lf 16443449557)) (node (lf 1675407239156768852) (lf 1157560355305472038) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1253401) (lf 3441023) (lf 137455329034356) (lf 1253401)) (node (lf 16711622839) (lf 7600815248872875294748) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 1080973874214862920) (lf 121510733373595) (lf 121510733373595)) (node (lf 207816154382459) (lf 7453124191697502322696) (lf 207816154382459) (lf 207816154382459))) (node (node (lf 1318945) (lf 1144008871808360492) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 1135009371282964510) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 141303216980001) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3187075) (lf 747674511205515276) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205152083657170948) (lf 3457325) (lf 9076707893861119770646) (lf 9740205152083657170948)) (node (lf 846773498580074636) (lf 9371765723749927010320) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 8855247897879028072492) (lf 1712209) (lf 1712209)) (node (lf 1648386740299874350) (lf 738678859909857306) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 26939175854093) (lf 3211625) (lf 134151559610406) (lf 26939175854093)) (node (lf 12685058227) (lf 9371729699350954491928) (lf 12685058227) (lf 12685058227)) (node (lf 122609976631447) (lf 9150539919346505515054) (lf 122609976631447) (lf 122609976631447)) (node (lf 9298276040562678857908) (lf 14093918290) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1270064574955216906) (lf 1134986279256612880) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 9224227824150620029082) (lf 918836589034569756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 1117024661466447984) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9298289549712696230074) (lf 91268592222216) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1315079681447600132) (lf 136351925076035) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 614467) (lf 9372080983420424912926) (lf 614467) (lf 614467)) (node (lf 2900034) (lf 1157555955245629448) (lf 2900034) (lf 2900034)) (node (lf 3383707) (lf 945832894810177548) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122891) (lf 3473729) (lf 7748434236359582302234) (lf 122891)) (node (lf 131403519221927) (lf 7895909108658213191704) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432081) (lf 9298086849239174463532) (lf 14027432081) (lf 14027432081)) (node (lf 9372026984762365821102) (lf 747687708901818404) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7674638256168252850316) (lf 3506545) (lf 8560235103986494619698) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 927843788020891672) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973286937) (lf 9371864822732938641460) (lf 5973286937) (lf 5973286937)) (node (lf 136905775308983) (lf 1157560357721391178) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 85837127663781805736280076) (lf 756691603313459230) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 7527028273677414498334) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 8855419052257054507084) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 8560199052099731406856) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 161631833538599) (lf 981902372551442499) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027399305) (lf 7896017203845363302440) (lf 14027399305) (lf 14027399305)) (node (lf 15638257831) (lf 945844441829752844) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 91268994875406) (lf 3522833) (lf 3522833)))) (node (node (node (lf 81000834017453136196747268) (lf 3359055) (lf 1125984577426128922) (lf 81000834017453136196747268)) (node (lf 11879702697) (lf 9371657641756916432920) (lf 11879702697) (lf 11879702697)) (node (lf 133055538446547) (lf 9297969756748374245422) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577896691) (lf 1157562554194542628) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 3539321) (lf 130855977467986) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 9372062965723380514840) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905995) (lf 7896134305132256542774) (lf 52232909905995) (lf 52232909905995)) (node (lf 66528440393817) (lf 141303753916524) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 34636696838159) (lf 900812289283219496) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292335) (lf 9297942726354516951070) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 9372026969911710318676) (lf 6375989279) (lf 6375989279)) (node (lf 140203773386943) (lf 6051225687487578062860) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101716168335525) (lf 7895891089861657165840) (lf 101716168335525) (lf 101716168335525)) (node (lf 128657491853515) (lf 981886984623177768) (lf 128657491853515) (lf 128657491853515)) (node (lf 128108608430249) (lf 909815644944941070) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391773) (lf 8560199055398266290190) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1368215) (lf 3424553) (lf 7453286328980669349910) (lf 1368215)) (node (lf 19998801930) (lf 7600833256674315042832) (lf 19998801930) (lf 19998801930)) (node (lf 131405666967755) (lf 9150566937645734903848) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792233005) (lf 1157536164975558678) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671497359) (lf 3440993) (lf 945846088949710884) (lf 10671497359)) (node (lf 133053122248883) (lf 6641611576436974796824) (lf 133053122248883) (lf 133053122248883)) (node (lf 1761367) (lf 7896107279136445759534) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 17248436274) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893321) (lf 684626312694005776) (lf 9224317903835385970762) (lf 10268893321)) (node (lf 12416524441) (lf 6420241642551826022428) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066907) (lf 981897980947415118) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204713140443) (lf 9002650693891923230728) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270353) (lf 1116988373153112110) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 7822320294045380313118) (lf 2105535) (lf 2105535)) (node (lf 2105567) (lf 725157614459142152) (lf 2105567) (lf 2105567)) (node (lf 3252619) (lf 7748434228663000907788) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11342651529) (lf 3195187) (lf 6567779565245240213530) (lf 11342651529)) (node (lf 103365704188044) (lf 7896125277042280857616) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436448841) (lf 9371765739143089799212) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735759) (lf 1157522971104264218) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44531361882121) (lf 3244397) (lf 111062620389426) (lf 44531361882121)) (node (lf 12416622757) (lf 7896017195049270280216) (lf 12416622757) (lf 12416622757)) (node (lf 9076798002144061571222) (lf 8855419035764380090414) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440148023) (lf 2105452) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073901723) (lf 927825091357073432) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548349) (lf 981886983817871388) (lf 1548349) (lf 1548349)) (node (lf 6241869901) (lf 1144050657277231224) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084797) (lf 97865662087176) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 125906229502117) (lf 1117002666804314179) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674953) (lf 9150359772062875484200) (lf 15369674953) (lf 15369674953)) (node (lf 1925351) (lf 725157614727577612) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 82472901722126) (lf 3178765) (lf 3178765)))) (node (node (node (lf 614411) (lf 3424585) (lf 9224173762259030786074) (lf 614411)) (node (lf 855780697969049742) (lf 6641539518842936737816) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1728595) (lf 9298122878036193493036) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 11007172644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295474329) (lf 3162487) (lf 9076743938051301589042) (lf 14295474329)) (node (lf 65424633159703) (lf 9150485864056349065240) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885015) (lf 9372026952319524274228) (lf 16711885015) (lf 16711885015)) (node (lf 140204310323415) (lf 1157555960211685458) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14832345243) (lf 102265185132574) (lf 14832345243) (lf 14832345243)) (node (lf 16980091037) (lf 6420241643651337650206) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 9298276018015710412876) (lf 16980353229) (lf 16980353229)) (node (lf 69827243729007) (lf 6051171644292049518604) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 12282306727) (lf 1080983764853276739) (lf 12282306727) (lf 12282306727)) (node (lf 1044953874766045320) (lf 7379517376979811090472) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1108016365787996326) (lf 1157555955514064908) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3326231) (lf 8560090969007209201678) (lf 3326231) (lf 3326231)))) (node (node (node (lf 112711552966797) (lf 3227987) (lf 9076545771971115532324) (lf 112711552966797)) (node (lf 11879686289) (lf 6715371531134182948888) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230546) (lf 7600878309163263246382) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16846348531) (lf 17248337958) (lf 16846348531) (lf 16846348531))) (node (node (lf 1252047979033116695) (lf 3277179) (lf 15570141288) (lf 1252047979033116695)) (node (lf 1515577) (lf 6420178592157042720796) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 9371900852629469298742) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950812216) (lf 1157560360137310318) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550798350) (lf 1116985074618228776) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325167) (lf 837769596852682782) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 9372026971011221946454) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099197104318) (lf 7748326142271943819276) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128105521160359) (lf 837755302261784592) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249052440094493458444) (lf 7527172394363048755240) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803241) (lf 88520216379406) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359007) (lf 945833994321805326) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 9003083042754686468110) (lf 548869)) (node (lf 128104447385737) (lf 837756401773428752) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980237) (lf 9150485872852442087464) (lf 13758980237) (lf 13758980237)) (node (lf 8855486620552901755048) (lf 1157559254183215118) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918828892453732493) (lf 3424597) (lf 111061680865316) (lf 918828892453732493)) (node (lf 8855234388183685070992) (lf 7822176175558769311768) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134705007206611) (lf 900822191733014574) (lf 134705007206611) (lf 134705007206611)) (node (lf 16309182643) (lf 1157552658723962918) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429659287) (lf 3416479) (lf 16375513196) (lf 14429659287)) (node (lf 8120639541) (lf 7600770212876601507868) (lf 8120639541) (lf 8120639541)) (node (lf 104575551798932480008470554) (lf 9372026953419035902006) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854497302812360888) (lf 1157562559697469558) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606218076303) (lf 918828887084392492) (lf 122606218076303) (lf 122606218076303)) (node (lf 516145) (lf 918836589168787486) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 9372026973210245202010) (lf 17114587343) (lf 17114587343)) (node (lf 1056889) (lf 7748371178268217606156) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40133315338245) (lf 3195179) (lf 127553416003606) (lf 40133315338245)) (node (lf 7315234853) (lf 7600842263873569800208) (lf 7315234853) (lf 7315234853)) (node (lf 131405532717199) (lf 837765199745630252) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 1071945232067444758) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 3162467) (lf 9076599816266155704358) (lf 11745353871)) (node (lf 64324987412517) (lf 7600842268271616311320) (lf 64324987412517) (lf 64324987412517)) (node (lf 65427317907479) (lf 9298077843139431333934) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104664461525) (lf 1157559256599134258) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 783705504496336912) (lf 1108000964973789266) (lf 1269787)) (node (lf 138001394393243) (lf 7600842270470639566876) (lf 138001394393243) (lf 138001394393243)) (node (lf 120410684874907) (lf 1144030866067931220) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578791643) (lf 84671522357256) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1351717) (lf 1116992771199623222) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 7600977379558972555294) (lf 1515697) (lf 1515697)) (node (lf 1810593) (lf 1157522969896304648) (lf 1810593) (lf 1810593)) (node (lf 3326211) (lf 130851279847436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261177481) (lf 3391797) (lf 8781388854094412939290) (lf 110512261177481)) (node (lf 3154436111) (lf 5829873772398985314328) (lf 3154436111) (lf 3154436111)) (node (lf 7583965201) (lf 1135009372222488620) (lf 7583965201) (lf 7583965201)) (node (lf 131407411798191) (lf 1157540563290570778) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 79724190736521) (lf 3285391) (lf 134152364916786) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 7822239225953552613400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401685) (lf 9372026949020989390894) (lf 5973401685) (lf 5973401685)) (node (lf 140204444672243) (lf 17248993398) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 119859250970779) (lf 819740898585133084) (lf 119859250970779) (lf 119859250970779)) (node (lf 8389107757) (lf 9371864809538799108124) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 9150548940839411433544) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 127552476479496) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 125356406571173) (lf 1135019264605519939) (lf 125356406571173) (lf 125356406571173)) (node (lf 15302557896) (lf 7379481348182792060968) (lf 15302557896) (lf 15302557896)) (node (lf 1908965) (lf 738678858970333196) (lf 1908965) (lf 1908965)) (node (lf 3211535) (lf 84671925010446) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42333143965709) (lf 3244363) (lf 130852219371546) (lf 42333143965709)) (node (lf 7583703087) (lf 7600770210677578252312) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157846519874) (lf 9150666019036560490540) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 132507192074417) (lf 1044925284308811812) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14228553880) (lf 3342711) (lf 13556875338) (lf 14228553880)) (node (lf 100617327796375) (lf 9150512885654113337368) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885001) (lf 1080966177365033014) (lf 16711885001) (lf 16711885001)) (node (lf 9372063017957968363702) (lf 1157555961688080488) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302559) (lf 981871586225709086) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9297933719155262193694) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 9371927887421373104206) (lf 6376087631) (lf 6376087631)) (node (lf 115457138711704186097745982) (lf 8559928838321111941132) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 22542605918217) (lf 1144046255204073539) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 8855256902879259574312) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 738678859104550926) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522841) (lf 115458251046926) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 2483101701) (lf 3326245) (lf 7748326147769501958166) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 6346436645261274316816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 990906280989769868) (lf 7822347321140702724136) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846282987) (lf 1157562552718147598) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863553039) (lf 3539287) (lf 130852890460196) (lf 43433863553039)) (node (lf 20535738419) (lf 9150341748868272947224) (lf 20535738419) (lf 20535738419)) (node (lf 16443416787) (lf 1080966176828162094) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867061) (lf 1157555957258895398) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782210711) (lf 3359103) (lf 135255903092846) (lf 118209782210711)) (node (lf 12416639157) (lf 6715371533333206204444) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139091) (lf 954873084648259656) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 6051171642093026263048) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 1080958476085649452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1056829) (lf 981886983952089118) (lf 1056829) (lf 1056829)) (node (lf 778329) (lf 9372081028500401651824) (lf 778329) (lf 778329)) (node (lf 2105593) (lf 9224110704167666089996) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926016521) (lf 3326251) (lf 135249997512726) (lf 40134926016521)) (node (lf 90673421238059478307602444) (lf 7527091316375616405520) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297806) (lf 8855220876281263800364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 1157560354231730198) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927837191354318991) (lf 3309923) (lf 127554489745446) (lf 927837191354318991)) (node (lf 101716973740197) (lf 8855220865286147522584) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 9150512897748741242926) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040563618382004) (lf 17248632906) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 50029859659787) (lf 981863889644314640) (lf 50029859659787) (lf 50029859659787)) (node (lf 138001260109979) (lf 7896026204447548293148) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 1117012566838542426) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372081034555501134010) (lf 9002704737087451774984) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1315079681447624741) (lf 116560715481155) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105521) (lf 8855419026968287068190) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 1157536164036034568) (lf 2105553) (lf 2105553)) (node (lf 3482023) (lf 909804097791148044) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1812045835) (lf 3375425) (lf 91269800181786) (lf 1812045835)) (node (lf 7449468943) (lf 837755302798655512) (lf 7449468943) (lf 7449468943)) (node (lf 14027448465) (lf 9150503889449974857772) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762366017742) (lf 1157559254988521498) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114908697043081) (lf 3441009) (lf 8560199075189475590194) (lf 114908697043081)) (node (lf 34638307680295) (lf 9297978751853001097240) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 9371765743541136310324) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672183) (lf 1157552661139882058) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10478020867438799962124) (lf 1080949679992627228) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12685107357) (lf 6715371534432717832222) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 8855365009061525962828) (lf 14832853205) (lf 14832853205)) (node (lf 139105067245789) (lf 135249057988616) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1324087980348211239) (lf 1144027563506122819) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12101532535098593320968) (lf 6715425583125804515368) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1876133) (lf 1157522970164740108) (lf 1876133) (lf 1876133)) (node (lf 3440913) (lf 90169483231246) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42334217805837) (lf 3391821) (lf 9002956948562189631514) (lf 42334217805837)) (node (lf 7583703081) (lf 8855148807692109463576) (lf 7583703081) (lf 7583703081)) (node (lf 119861130461395) (lf 7379508373079091216430) (lf 119861130461395) (lf 119861130461395)) (node (lf 1153054011731607728) (lf 1157559255659610148) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 30238650343447) (lf 3449251) (lf 137452510462026) (lf 30238650343447)) (node (lf 135801968320663) (lf 9150548914451132366872) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278171) (lf 9150485880549023481910) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372058511608756486326) (lf 1157562558757945448) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 34636696870927) (lf 1144001175226966046) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 7379481342685233922078) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 9372062995410194464846) (lf 8523604055) (lf 8523604055)) (node (lf 140204578824383) (lf 82472767504396) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 89464347826477860678582280) (lf 5829855753602429288464) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1053962173398221003) (lf 927843789094633512) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1621361843598065704) (lf 1157522970298957838) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3293467) (lf 134149948997646) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1368201) (lf 3260711) (lf 7748371183765775745046) (lf 1368201)) (node (lf 163830319906826) (lf 6420241635954756255760) (lf 163830319906826) (lf 163830319906826)) (node (lf 12322848423588720623630) (lf 8043744278822639026216) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68727060930637) (lf 1157522970835828758) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961593097067841052682) (lf 3318163) (lf 7748542328248197529636) (lf 9961593097067841052682)) (node (lf 133603213615283) (lf 7379472332187444281368) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443482325) (lf 7527172397661583638574) (lf 16443482325) (lf 16443482325)) (node (lf 1675407239156768820) (lf 1125991177113255974) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10330573028833030774806) (lf 3473791) (lf 137455463252086) (lf 10330573028833030774806)) (node (lf 12416622761) (lf 7895963154052764991516) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139035) (lf 1117002671233892424) (lf 138003542139035) (lf 138003542139035)) (node (lf 207816020156506) (lf 7748272096877392019464) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 270367) (lf 819750794189783086) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 1144016570537721886) (lf 1564857) (lf 1564857)) (node (lf 1827037) (lf 137449759055994) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 9076545758776975998988) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10268844169) (lf 3506477) (lf 9002956946363166375958) (lf 10268844169)) (node (lf 103365905588388) (lf 981886983012565008) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436465229) (lf 9150395803058917769260) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735787) (lf 1157515274522755098) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361898509) (lf 3260777) (lf 135251071254566) (lf 44531361898509)) (node (lf 12148170917) (lf 6715425574329711493144) (lf 12148170917) (lf 12148170917)) (node (lf 135804116164759) (lf 9298113871936450363438) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 17248698450) (lf 2023543) (lf 2023543))) (node (node (lf 102815008792731) (lf 1143993478645571600) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004373065261210) (lf 927843788289327132) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956382669815962) (lf 1135039059975962736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9372076526007534436538) (lf 7748380183268449107976) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 99517413531813) (lf 138550948364355) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 7379472340983537303592) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1157559253780561928) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 8781596011980690964492) (lf 3178761) (lf 3178761)))) (node (node (node (lf 5033287691) (lf 3506497) (lf 8560090975604278968346) (lf 5033287691)) (node (lf 131403519221903) (lf 6198817661073102192664) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948553) (lf 9371873825534146887724) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762097385646) (lf 1157516374705487908) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7674638256168252850312) (lf 3539313) (lf 945853785531105330) (lf 7674638256168252850312)) (node (lf 65424633258023) (lf 963872585039921176) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901657) (lf 9150548929844295155764) (lf 8120901657) (lf 8120901657)) (node (lf 140204310421719) (lf 1126010968322555978) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164998020239958028) (lf 774706001822973982) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091061) (lf 7822176178857304195102) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 9298140910026889052236) (lf 14832804045) (lf 14832804045)) (node (lf 1153060609606779068) (lf 945830695786921992) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 100617059377319) (lf 1080981565829988419) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638143177) (lf 8043591156435308150824) (lf 15638143177) (lf 15638143177)) (node (lf 16577847527) (lf 1157540562351046668) (lf 16577847527) (lf 16577847527)) (node (lf 3211543) (lf 97866064740366) (lf 3211543) (lf 3211543)))) (node (node (node (lf 95118293082253) (lf 3440975) (lf 9224470999834437779482) (lf 95118293082253)) (node (lf 11879702673) (lf 6346436649659320827928) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 837769597926424622) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 801732003941990438) (lf 16846332147) (lf 16846332147))) (node (node (lf 1252030385236410391) (lf 3187075) (lf 134154512400466) (lf 1252030385236410391)) (node (lf 9076626847213796245654) (lf 9372080980121890029592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 67626341195859) (lf 8855364996966898057270) (lf 67626341195859) (lf 67626341195859)) (node (lf 66528440393785) (lf 137449758998636) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 52228882882575) (lf 918826688061136936) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292319) (lf 9371729702649489375262) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 9372081013107238862932) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106334) (lf 6125012663782550487052) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 92919941079177) (lf 5829873768000938803216) (lf 92919941079177) (lf 92919941079177)) (node (lf 128657491869899) (lf 1080966176425508904) (lf 128657491869899) (lf 128657491869899)) (node (lf 136904835899561) (lf 945844441963970574) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440925) (lf 909805197302775822) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 91269532598408) (lf 3457321) (lf 7748434234160559046678) (lf 91269532598408)) (node (lf 19998818314) (lf 7895981161854204739600) (lf 19998818314) (lf 19998818314)) (node (lf 114912858300559) (lf 9372026945722454507560) (lf 114912858300559) (lf 114912858300559)) (node (lf 1639378441600868428) (lf 1044923634303172630) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 11745239183) (lf 3473761) (lf 9224317882944665042980) (lf 11745239183)) (node (lf 133053390684339) (lf 6715398552731947221016) (lf 133053390684339) (lf 133053390684339)) (node (lf 48934106587159) (lf 8043681231726390607918) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028053) (lf 1157540564901183538) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14563877015) (lf 702640711203520528) (lf 1044946171472969802) (lf 14563877015)) (node (lf 16711622825) (lf 837764099160244252) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356811) (lf 1080977172749746254) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067229371) (lf 9076437670186895654920) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1319071) (lf 1135002771931029550) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 7896107270340352737310) (lf 1548473) (lf 1548473)) (node (lf 1826977) (lf 1157503178686709768) (lf 1826977) (lf 1826977)) (node (lf 3260675) (lf 111060070252556) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13490135177) (lf 3227955) (lf 90170288537626) (lf 13490135177)) (node (lf 846773498580074636) (lf 9371864802941729341456) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965261) (lf 900822191598796844) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 10805788698) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 44533509398537) (lf 3309933) (lf 115460666966066) (lf 44533509398537)) (node (lf 134702591025317) (lf 837769596450029592) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068054) (lf 9298140893534214635566) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69826975031351) (lf 15973228654) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 102265185861787) (lf 1134990677303123992) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094074925) (lf 1080966175620202524) (lf 4094074925) (lf 4094074925)) (node (lf 8389369947) (lf 9371864833728054919240) (lf 8389369947) (lf 8389369947)) (node (lf 68727732019293) (lf 7453286321284087955464) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 98967590600869) (lf 1135017065582231619) (lf 98967590600869) (lf 98967590600869)) (node (lf 15369674957) (lf 9297933724652820332584) (lf 15369674957) (lf 15369674957)) (node (lf 1990887) (lf 1157503178955145228) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 7748308128972945932302) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155085) (lf 3457353) (lf 111061009776666) (lf 1155085)) (node (lf 1071961176731410598) (lf 6715326495137909162008) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 50033618231379) (lf 9371909854331165917228) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695761) (lf 11006910500) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295670937) (lf 3211639) (lf 9224317890641246437426) (lf 14295670937)) (node (lf 93696104730989123407757334) (lf 9371846792941266337816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384921) (lf 900822192269885494) (lf 14564384921) (lf 14564384921)) (node (lf 140204310323383) (lf 1157559258746617938) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 121506572230797) (lf 900806791725080606) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 6715389548831227346974) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 9372062994310682837068) (lf 14832738461) (lf 14832738461)) (node (lf 69827243728991) (lf 6567680478356856487948) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 15503532199) (lf 1135026961187029059) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 7600878305864728363048) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1157559254048997388) (lf 1908841) (lf 1908841)) (node (lf 3408153) (lf 801718806245687310) (lf 3408153) (lf 3408153)))) (node (node (node (lf 94568470151309) (lf 3277139) (lf 97867541135396) (lf 94568470151309)) (node (lf 16174686381) (lf 837761899868520472) (lf 16174686381) (lf 16174686381)) (node (lf 1531287651155116117) (lf 7896026214343152943150) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 16577880275) (lf 909818394999078950) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671562903) (lf 3309947) (lf 130857453863016) (lf 10671562903)) (node (lf 3825655861) (lf 6715326497336932417564) (lf 3825655861) (lf 3825655861)) (node (lf 50033349713947) (lf 8855401025763917086774) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445145505848) (lf 1126030759531855982) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614550765582) (lf 1134999473396146216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325151) (lf 7379517371482252951582) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 9298276023513268551766) (lf 14967070879) (lf 14967070879)) (node (lf 9445881518900173848766) (lf 9076491715581447454732) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 97318121808009) (lf 7600761199080276983824) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249124504285802504204) (lf 7600959370658021179432) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132506789159081) (lf 141296774512654) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408159) (lf 9002956941965119864846) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548875) (lf 3227941) (lf 9076897040647423164430) (lf 548875)) (node (lf 6789194545579406164104) (lf 7379409277394614468624) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121509793849485) (lf 9298059825442386935848) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150634525732254580904) (lf 1107974028549603342) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171471) (lf 3359063) (lf 115459727441956) (lf 1171471)) (node (lf 1466419) (lf 7895963151853741735960) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 918836590242529326) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056519836713138) (lf 91270270517286) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 3441021) (lf 16509747308) (lf 118209782161559)) (node (lf 3825541145) (lf 7895918118056491204636) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357961242) (lf 9298276005921082507318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812229816) (lf 5239505895649074839560) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 122608365592719) (lf 927836086473351212) (lf 122608365592719) (lf 122608365592719)) (node (lf 1056831) (lf 927843788423544862) (lf 1056831) (lf 1056831)) (node (lf 14966972575) (lf 9298276025712291807322) (lf 14966972575) (lf 14966972575)) (node (lf 1056881) (lf 738667311950757900) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40133852209157) (lf 3244331) (lf 10067214358) (lf 40133852209157)) (node (lf 7315365933) (lf 7895990169053459496976) (lf 7315365933) (lf 7315365933)) (node (lf 1071978771065200842) (lf 7527055302971760164908) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 69826572574799) (lf 1157555956185153558) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892837519) (lf 3195235) (lf 9224173768856100552742) (lf 13892837519)) (node (lf 11363464596172608782372) (lf 7822203197156533583896) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12618104422856315822162) (lf 9371864819434403758126) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139104664330421) (lf 1157560356110778418) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 17044376608779) (lf 900799095143686160) (lf 17044376608779) (lf 17044376608779)) (node (lf 105015911276699) (lf 7895990175650529263644) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003407855771) (lf 981902378993926230) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578791611) (lf 7748326140072920563720) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 24741763391493) (lf 1135007169977540662) (lf 24741763391493) (lf 24741763391493)) (node (lf 1515681) (lf 9371864810638310735902) (lf 1515681) (lf 1515681)) (node (lf 1777873) (lf 10805641224) (lf 1777873) (lf 1777873)) (node (lf 3350935) (lf 134149814779916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261243017) (lf 3424565) (lf 9002749782979330211866) (lf 110512261243017)) (node (lf 7449468967) (lf 6198808653873847435288) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 1144016571477245996) (lf 14027448525) (lf 14027448525)) (node (lf 140203773452495) (lf 1157552657918656538) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 97316511015053) (lf 3342703) (lf 135251876560946) (lf 97316511015053)) (node (lf 1499191) (lf 7896026202248525037592) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 9298276001523035996206) (lf 5973401673) (lf 5973401673)) (node (lf 136905775538391) (lf 17249026170) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1286173) (lf 102265050914844) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 9372026939125384740892) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 9372026963314640552008) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658288700) (lf 9127690248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368103) (lf 1144026463994478659) (lf 1368103) (lf 1368103)) (node (lf 15302557900) (lf 7600842277067709333544) (lf 15302557900) (lf 15302557900)) (node (lf 15638241445) (lf 1157515273583230988) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 7748326143371455447054) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42334217707533) (lf 3260747) (lf 134150754304026) (lf 42334217707533)) (node (lf 3288702993) (lf 7822131139562495524888) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 9298239971626505338924) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507191877809) (lf 1157552658589745188) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14228553884) (lf 3375481) (lf 130855440597066) (lf 14228553884)) (node (lf 135801968418983) (lf 9298086838244058185752) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564270233) (lf 1116994974384062518) (lf 14564270233) (lf 14564270233)) (node (lf 9372063017957968232630) (lf 1157559260223012968) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 17044242358287) (lf 1080950779504255006) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341871) (lf 9371720695450234617886) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 9150666037728258162766) (lf 8523604059) (lf 8523604059)) (node (lf 115457138711701987074490430) (lf 639588120148426764) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727112241189) (lf 1135043453861691459) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509478091) (lf 9150404808059149271080) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361844068098120) (lf 1157515273717448718) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3195163) (lf 127552879132686) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 2483134469) (lf 3162407) (lf 8559982887014198624278) (lf 2483134469)) (node (lf 8560118009301034123400) (lf 6420223621556246741008) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695823) (lf 8855364989270316662824) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 1157509776696098838) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794827) (lf 3359067) (lf 134151425392676) (lf 43432789794827)) (node (lf 20535754803) (lf 9297915701458217795608) (lf 20535754803) (lf 20535754803)) (node (lf 16443449557) (lf 1116994973847191598) (lf 16443449557) (lf 16443449557)) (node (lf 66528305913909) (lf 1157559255793827878) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905047) (lf 3383707) (lf 137454926381166) (lf 14429905047)) (node (lf 12416639145) (lf 837761900136955932) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439131) (lf 963880283903017032) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827377979483) (lf 6567680476157833232392) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191210140627843104910) (lf 1116987273641484332) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 466993) (lf 1080966175754420254) (lf 466993) (lf 466993)) (node (lf 778321) (lf 9372081032898448162936) (lf 778321) (lf 778321)) (node (lf 2105585) (lf 6567788564747913576460) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926082057) (lf 3391789) (lf 137449020801046) (lf 40134926082057)) (node (lf 97318390243469) (lf 7896026197850478526480) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065200782) (lf 9297942734051098345516) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1648386740367253582) (lf 1125988427595989014) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1187857) (lf 3342691) (lf 11140956198) (lf 1187857)) (node (lf 12416622771) (lf 9150368770466037219352) (lf 12416622771) (lf 12416622771)) (node (lf 119311441748119) (lf 9298086850338686091310) (lf 119311441748119) (lf 119311441748119)) (node (lf 9150688575524852891828) (lf 14093533217) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1270031589472165898) (lf 1080943082922860560) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 855787295844221082) (lf 9371765730346996776988) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9224371956933029675162) (lf 1135026965348057178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034555501002938) (lf 90169080578056) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1315075283132653572) (lf 119859250413635) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 2105505) (lf 9298239963929923944478) (lf 2105505) (lf 2105505)) (node (lf 1712289) (lf 1157552656710696968) (lf 1712289) (lf 1712289)) (node (lf 3514795) (lf 9002920912068589207564) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106507) (lf 3408193) (lf 8781397861293667696666) (lf 106507)) (node (lf 61026049777679) (lf 7379400274593406222360) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432137) (lf 9371864818334892130348) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762366017710) (lf 1157560354500165658) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6493974569610265067656) (lf 3457393) (lf 909824988512075826) (lf 6493974569610265067656)) (node (lf 34638307680279) (lf 9371765728147973521432) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385241) (lf 981886985428484148) (lf 5973385241) (lf 5973385241)) (node (lf 136905775440087) (lf 1157555959674814538) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10478164982626875817996) (lf 1116978477548462108) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980091067) (lf 837761900271173662) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 9298086866831360507980) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606975708) (lf 137448081276936) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 161631296618535) (lf 1117009263874179139) (lf 161631296618535) (lf 161631296618535)) (node (lf 12101532535098593320968) (lf 7379508369780556333096) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040927463) (lf 10805673996) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 7748371179367729233934) (lf 3457297) (lf 3457297)))) (node (node (node (lf 80999653353768227677749252) (lf 3457357) (lf 9003056027753991962650) (lf 80999653353768227677749252)) (node (lf 7583703057) (lf 9150296712871999160344) (lf 7583703057) (lf 7583703057)) (node (lf 133055269994707) (lf 7600869301964008489006) (lf 133055269994707) (lf 133055269994707)) (node (lf 9445818464106941382832) (lf 1157560355171254308) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 47830836387863) (lf 3473785) (lf 127557442535506) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 9371909843336049639448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398212635) (lf 9371846809433940754486) (lf 51133398212635) (lf 51133398212635)) (node (lf 2039929) (lf 141303216980076) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 774711499381112872) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 7600842271570151194654) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 9372081009808703979598) (lf 6376054815) (lf 6376054815)) (node (lf 140204310388927) (lf 7453160222693544607756) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 89464347826477860678565896) (lf 6420151563962208682000) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119860593524939) (lf 954865386858905640) (lf 119860593524939) (lf 119860593524939)) (node (lf 132506789404873) (lf 10805690382) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326235) (lf 135249460641806) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1237135) (lf 3309863) (lf 91269531746326) (lf 1237135)) (node (lf 19998818348) (lf 6715389541134645952528) (lf 19998818348) (lf 19998818348)) (node (lf 100949364644900102929465358) (lf 8855401018067335692328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 10805755926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105863934074890) (lf 3375457) (lf 8781559996377811468324) (lf 9961593105863934074890)) (node (lf 102266796671155) (lf 7600833261072361553944) (lf 102266796671155) (lf 102266796671155)) (node (lf 1810645) (lf 7600959373956556062766) (lf 1810645) (lf 1810645)) (node (lf 1675407238955171892) (lf 1157562554328760358) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 84628054252200188107210760) (lf 3506559) (lf 8560235117180634153034) (lf 84628054252200188107210760)) (node (lf 12416622745) (lf 9150341751067296202780) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 1135017069743407176) (lf 122610245066955) (lf 122610245066955)) (node (lf 207816154374234) (lf 8559928836122088685576) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 270365) (lf 918829986596020270) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 7527172388865490616350) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 725156514947497992) (lf 1827033) (lf 1827033)) (node (lf 3219847) (lf 97865930522636) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11342585993) (lf 3506479) (lf 9076743922658138800150) (lf 11342585993)) (node (lf 96768634421388) (lf 1144016569598197776) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965263) (lf 7896026213243641315372) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090799) (lf 747686059164614682) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 26939175854089) (lf 3342697) (lf 137450094542886) (lf 26939175854089)) (node (lf 134702322573477) (lf 7379508360984463310872) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568621101266) (lf 9150548926545760272430) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827109511255) (lf 17248878696) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120407194837147) (lf 711652308504789016) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126003273486450842) (lf 954865386053599260) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1810525) (lf 1144046259230720112) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 747672312182259720) (lf 2072701) (lf 2072701))) (node (node (lf 125905692598437) (lf 139650460008515) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295867593) (lf 7600833269868454576168) (lf 14295867593) (lf 14295867593)) (node (lf 1925349) (lf 1157560353292206088) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 9076743917160580661260) (lf 3260681) (lf 3260681)))) (node (node (node (lf 221195) (lf 3522881) (lf 801725403315453978) (lf 221195)) (node (lf 131404458746023) (lf 6346391613663047041048) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027399313) (lf 8855401020266358947884) (lf 14027399313) (lf 14027399313)) (node (lf 9372022478413690945710) (lf 1157522971775352868) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7674638256168252833928) (lf 3178869) (lf 8781596032871411892274) (lf 7674638256168252833928)) (node (lf 65424633258007) (lf 981886983549435928) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384981) (lf 9150666023434607001652) (lf 14564384981) (lf 14564384981)) (node (lf 140204310421687) (lf 1157552661676752978) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10537361549) (lf 783713201077731358) (lf 10537361549) (lf 10537361549)) (node (lf 12684992669) (lf 9150341752166807830558) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 9150666036628746534988) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609204125884) (lf 5534662810227242549260) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 11745435815) (lf 1117010363385823299) (lf 11745435815) (lf 11745435815)) (node (lf 14564270217) (lf 9150395800859894513704) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 141296640294924) (lf 16040911015) (lf 16040911015)) (node (lf 3227927) (lf 7453286324582622838798) (lf 3227927) (lf 3227927)))) (node (node (node (lf 112710479126669) (lf 3457359) (lf 91270471270436) (lf 112710479126669)) (node (lf 16174686383) (lf 6420223625954293252120) (lf 16174686383) (lf 16174686383)) (node (lf 64327672045651) (lf 7379517380278345973806) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 1157522971909570598) (lf 16443662547) (lf 16443662547))) (node (node (lf 1252047977422454807) (lf 3219847) (lf 135254024044626) (lf 1252047977422454807)) (node (lf 9076653869361651826838) (lf 6198817663272125448220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905947) (lf 9150512902146787754038) (lf 52232909905947) (lf 52232909905947)) (node (lf 66528440295513) (lf 141304022384748) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 52231030431767) (lf 963862685005930536) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325175) (lf 837768497341038622) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 8855419057754612645974) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099734106302) (lf 6567734521552385032204) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128104447402149) (lf 6420169578360718196752) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 1116994973444538408) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 1157540562485264398) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473693) (lf 9002920913168100835342) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1122313) (lf 3506473) (lf 801723204292198422) (lf 1122313)) (node (lf 1417261) (lf 6715398548333900709904) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 9372062974519473537064) (lf 131405666967695) (lf 131405666967695)) (node (lf 1639378441600868396) (lf 1157552657650221078) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 13892722831) (lf 3490145) (lf 9224480012531250675748) (lf 13892722831)) (node (lf 133053390700723) (lf 837765198403452952) (lf 133053390700723) (lf 133053390700723)) (node (lf 65427317907539) (lf 8855337970971087274030) (lf 65427317907539) (lf 65427317907539)) (node (lf 139104933028021) (lf 1157552659529269298) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416393353) (lf 711647910458277904) (lf 9003056054142271029322) (lf 12416393353)) (node (lf 16711622809) (lf 6715398554930970476572) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 1135020368278290510) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105067163835) (lf 82472499068936) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1319069) (lf 1144009971319988270) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 8043681222930297585694) (lf 1548465) (lf 1548465)) (node (lf 1810649) (lf 1157509775756574728) (lf 1810649) (lf 1810649)) (node (lf 3285391) (lf 115458116829196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490266249) (lf 3277107) (lf 7453223280784909303834) (lf 13490266249)) (node (lf 1433647) (lf 7896134284241535614992) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 918836590108311596) (lf 5436448785) (lf 5436448785)) (node (lf 132507191861423) (lf 17248239642) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 82209907429036952849072140) (lf 3342701) (lf 127555295051826) (lf 82209907429036952849072140)) (node (lf 16443187381) (lf 7379517368183718068248) (lf 16443187381) (lf 16443187381)) (node (lf 1108007568621101206) (lf 9371927869829187059758) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1684415537923154006) (lf 17248927854) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 119857371906203) (lf 711654507528044572) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094074909) (lf 1116994972639232028) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 8855365006862502707272) (lf 6241869853) (lf 6241869853)) (node (lf 68727732019261) (lf 7748434226463977652232) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1026919682631073957) (lf 981896874993221699) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125358554317000) (lf 6641611585233067819048) (lf 125358554317000) (lf 125358554317000)) (node (lf 1990891) (lf 1157507577001721868) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 8781325797102559870990) (lf 3244301) (lf 3244301)))) (node (node (node (lf 15944059559941) (lf 3490121) (lf 115459056353306) (lf 15944059559941)) (node (lf 1071961176731410574) (lf 837756402310299672) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12470404365078758056002) (lf 8855419034664868462636) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 111225898279995991998988336) (lf 17248321572) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14295670941) (lf 3228023) (lf 1044932977333436466) (lf 14295670941)) (node (lf 101717107957927) (lf 9371864807339775852568) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 927843790034157622) (lf 14564368585) (lf 14564368585)) (node (lf 140204310192311) (lf 1157560358258262098) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12684861581) (lf 927828389891956766) (lf 12684861581) (lf 12684861581)) (node (lf 4228309039) (lf 837764099294461982) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 9372081008709192351820) (lf 16980353181) (lf 16980353181)) (node (lf 69827243663455) (lf 78074720927756) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 12282355879) (lf 1144034160575987779) (lf 12282355879) (lf 12282355879)) (node (lf 12175202411205714526218) (lf 7822239234749645635624) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66528037642313) (lf 1107974028415385612) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424537) (lf 8781451897892126474254) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112160656195725) (lf 3293523) (lf 7453286336677250744356) (lf 112160656195725)) (node (lf 11879653521) (lf 7379454317788934766616) (lf 11879653521) (lf 11879653521)) (node (lf 14564368595) (lf 8855256906177794457646) (lf 14564368595) (lf 14564368595)) (node (lf 16577880243) (lf 1157536166049300518) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 3342715) (lf 134155988795496) (lf 100615985504407)) (node (lf 3825655833) (lf 837756402578735132) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694811) (lf 9150548930943806783542) (lf 67626072694811) (lf 67626072694811)) (node (lf 113643749955257345633878072) (lf 1157562559160598638) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87421577519247) (lf 783720897659125804) (lf 87421577519247) (lf 87421577519247)) (node (lf 9371806279240076607646) (lf 9150404802561591132190) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967038159) (lf 9372081014206750490710) (lf 14967038159) (lf 14967038159)) (node (lf 2105473) (lf 6125057699778824273932) (lf 2105473) (lf 2105473))) (node (node (lf 128104984289445) (lf 7895909104260166680592) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027432139) (lf 7822320299542938452008) (lf 14027432139) (lf 14027432139)) (node (lf 136904835670185) (lf 1071934784021995534) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490079) (lf 9224317870850037137422) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 141841429250052) (lf 3260709) (lf 6567734527049943171094) (lf 141841429250052)) (node (lf 8560118009301034123428) (lf 7526983229984559317008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432077) (lf 9371846801737359360040) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052579047833768) (lf 1157560353694859278) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 25840603766799) (lf 3424599) (lf 127554355527716) (lf 25840603766799)) (node (lf 168228903354419) (lf 8043537104443686584344) (lf 168228903354419) (lf 168228903354419)) (node (lf 16443416787) (lf 927843789497286702) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 141298385125414) (lf 2007157) (lf 2007157))) (node (node (lf 12282224791) (lf 3473789) (lf 16778215532) (lf 12282224791)) (node (lf 8120639529) (lf 6420223628153316507676) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357895706) (lf 9372062982216054931510) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302006923448) (lf 76974940848136) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7010483411371519295630) (lf 963864884029186092) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 499769) (lf 954865386187816990) (lf 499769) (lf 499769)) (node (lf 17114587295) (lf 9298276037806919712880) (lf 17114587295) (lf 17114587295)) (node (lf 2105599) (lf 9002749775282748817420) (lf 2105599) (lf 2105599)))) (node (node (node (lf 22541666230281) (lf 3260715) (lf 130851950936086) (lf 22541666230281)) (node (lf 7315234829) (lf 8855220860888101011472) (lf 7315234829) (lf 7315234829)) (node (lf 999913480378728590) (lf 7600842279266732589100) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69826572574767) (lf 1098966829831716886) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13892968591) (lf 3228003) (lf 111061815083046) (lf 13892968591)) (node (lf 11363716799950966136882) (lf 7895990173451506008088) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103367511432038939215151126) (lf 7896134300734210031662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040563618513108) (lf 1157562555134066738) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 50029859676187) (lf 918813493921603600) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610995) (lf 837768497206820892) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003407790235) (lf 1080981570796257366) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578660539) (lf 8559982879317617229832) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 29139809902597) (lf 1144014369366499382) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105529) (lf 8043744273325080887326) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 17248092168) (lf 2105561) (lf 2105561)) (node (lf 3416479) (lf 135249326424076) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900812294652559497) (lf 3506487) (lf 9076536759274302636058) (lf 900812294652559497)) (node (lf 4228243471) (lf 6420169582758764707864) (lf 4228243471) (lf 4228243471)) (node (lf 14027448521) (lf 7600977387255553949740) (lf 14027448521) (lf 14027448521)) (node (lf 140203773452463) (lf 141297579819034) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114908697059469) (lf 3375473) (lf 137450899849266) (lf 114908697059469)) (node (lf 31339772796967) (lf 8043600154838469885976) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 9372062977818008420398) (lf 8120901719) (lf 8120901719)) (node (lf 140204444672231) (lf 1157540566511796298) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 33537051025421) (lf 918820090991370268) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107381) (lf 6346436652957855711262) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 9372062992111659581512) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672121417788) (lf 130851011411976) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 30239724216359) (lf 981897974504865859) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 8855220874082240544808) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 747686058225090572) (lf 2007269) (lf 2007269)) (node (lf 3293455) (lf 8781343811501069385742) (lf 3293455) (lf 3293455)))) (node (node (node (lf 42333143932933) (lf 3293515) (lf 135250265948186) (lf 42333143932933)) (node (lf 7583703085) (lf 7895918115857467949080) (lf 7583703085) (lf 7583703085)) (node (lf 133605361361107) (lf 9372026947921477763116) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731804368) (lf 141298250907684) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 116560313417880) (lf 3408249) (lf 134153975529546) (lf 116560313417880)) (node (lf 135801968418967) (lf 9371873814539030609944) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711884953) (lf 1135009372893577270) (lf 16711884953) (lf 16711884953)) (node (lf 9150697582724241866934) (lf 1157560359734657128) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 34636696870935) (lf 1116979577060089886) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341855) (lf 6715398556030482104350) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 9298239990318203011150) (lf 6376087583) (lf 6376087583)) (node (lf 140204578889967) (lf 8781289767206029213708) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727112241161) (lf 1144050653250650179) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314784459) (lf 9371765736944066543656) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621361844068098088) (lf 747686058359308302) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3244315) (lf 9530343438) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1171593) (lf 3211559) (lf 90170020102166) (lf 1171593)) (node (lf 8560118009301034107016) (lf 6715371526736136437776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61028197556239) (lf 9150512894450206359592) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250187) (lf 747686058896179222) (lf 16846250187) (lf 16846250187))) (node (node (lf 43433863667727) (lf 3440987) (lf 135250937036836) (lf 43433863667727)) (node (lf 102816619602099) (lf 9371702677753190219800) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777877) (lf 1135009372356706350) (lf 1777877) (lf 1777877)) (node (lf 68727329169461) (lf 1107976778603741222) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386419859607) (lf 3408255) (lf 135256305746036) (lf 963870386419859607)) (node (lf 12416639129) (lf 7379454319987958022172) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 981894682412531784) (lf 138003542139083) (lf 138003542139083)) (node (lf 1702429936701104218) (lf 78074452492296) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 8191210140627843072142) (lf 1135001672419401772) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 1116994972773449758) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761937) (lf 141302814277665) (lf 761937) (lf 761937)) (node (lf 3162371) (lf 91268860657676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152083120300036) (lf 3440941) (lf 7748542320551616135190) (lf 9740205152083120300036)) (node (lf 103915460010125) (lf 9150404794865009737744) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978770998050958) (lf 9371729710346070769708) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1648379043718479918) (lf 1157562553255018518) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 9346855575561) (lf 3178857) (lf 130853024677926) (lf 9346855575561)) (node (lf 103915996995749) (lf 9297942723055982067736) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653068499) (lf 9371873826633658515502) (lf 135804653068499) (lf 135804653068499)) (node (lf 9298262528114529304756) (lf 14094180434) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1270064574820999178) (lf 1116971880478695440) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 1126004373065261234) (lf 900822190525055004) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9224371956933029609626) (lf 1144034164602814554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9372081034554964132026) (lf 9224110701968642834440) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1315079681179164676) (lf 131953878499395) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 9445588753034933305504) (lf 9372026940224896368670) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9445732885817342951584) (lf 141296371859464) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3547567) (lf 8560235083095773691916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1812062219) (lf 3440961) (lf 97866870046746) (lf 1812062219)) (node (lf 91277957943850287122137102) (lf 7600761203478323494936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948557) (lf 8855364991469339918380) (lf 16174948557) (lf 16174948557)) (node (lf 8855513644349823500462) (lf 1157562553523453978) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7674566190327676371080) (lf 3482023) (lf 9076707909254282559538) (lf 7674566190327676371080)) (node (lf 65425170161715) (lf 900822190256619544) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120901705) (lf 1144016572014116916) (lf 8120901705) (lf 8120901705)) (node (lf 136905775440055) (lf 1157559258209747018) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10478164998020239958042) (lf 1144000075715338268) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685058221) (lf 7379454321087469649950) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 9371900864724097204300) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975676) (lf 7748542312855034740744) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 161631833489447) (lf 1135023662652096579) (lf 161631833489447) (lf 161631833489447)) (node (lf 15638077641) (lf 7600869298665473605672) (lf 15638077641) (lf 15638077641)) (node (lf 16577798375) (lf 909815644810723340) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 738668411462385678) (lf 3490065) (lf 3490065)))) (node (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 1098962979259252762) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 9297870665461944008728) (lf 11879702701) (lf 11879702701)) (node (lf 133055538430163) (lf 7822230230848925761582) (lf 133055538430163) (lf 133055538430163)) (node (lf 1153054011328954544) (lf 1125990077601628196) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 47832447000599) (lf 3506553) (lf 14093746258) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 9372026936926361485336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626206978075) (lf 9371864823832450269238) (lf 67626206978075) (lf 67626206978075)) (node (lf 66528440393833) (lf 141303619682412) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52231030431771) (lf 783718698635870248) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325179) (lf 8855220868584682405918) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 9298239993616737894484) (lf 8523604047) (lf 8523604047)) (node (lf 140204310257855) (lf 7748308127873434304524) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 97318121824421) (lf 6715299469142098378768) (lf 97318121824421) (lf 97318121824421)) (node (lf 128656686547147) (lf 963872586113663016) (lf 128656686547147) (lf 128656686547147)) (node (lf 136904835915977) (lf 17248141326) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375389) (lf 137448483930126) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1368207) (lf 3326247) (lf 97866601611286) (lf 1368207)) (node (lf 163830319906826) (lf 837764098354937872) (lf 163830319906826) (lf 163830319906826)) (node (lf 12322920488879407095822) (lf 9150548923247225389096) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 62129722466349) (lf 17248206870) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961593105864873598986) (lf 3408225) (lf 9224281854147646013476) (lf 9961593105864873598986)) (node (lf 1089973376620331187) (lf 7895981166252251250712) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 2007253) (lf 7822320302841473335342) (lf 2007253) (lf 2007253)) (node (lf 136905641320629) (lf 11946696754) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10330573028833030774792) (lf 3539327) (lf 945866979670638666) (lf 10330573028833030774792)) (node (lf 16711622837) (lf 9371702679952213475356) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 1080976073238118476) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204713140459) (lf 639585921125171208) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 270361) (lf 1080959575597277230) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 7600959365160463040542) (lf 1564833) (lf 1564833)) (node (lf 1827025) (lf 1157502079175065608) (lf 1827025) (lf 1827025)) (node (lf 3227907) (lf 7453286323483111211020) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13490069641) (lf 3162419) (lf 9224317875248083648534) (lf 13490069641)) (node (lf 103365905588364) (lf 7600977371862391160848) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465169) (lf 9150404810258172526636) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735783) (lf 1157516374034399258) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361898505) (lf 3178861) (lf 9224281855247157641254) (lf 44531361898505)) (node (lf 16443154611) (lf 7600869289869380583448) (lf 16443154611) (lf 16443154611)) (node (lf 999917878962176150) (lf 9371909855430677545006) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69827109511223) (lf 1319020) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073885339) (lf 783709902542848024) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126004372998078618) (lf 963872585308356636) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241869909) (lf 1135043458022473848) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084845) (lf 9076545756577952743432) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 125906229469349) (lf 1080973869248479299) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369609417) (lf 8855211866882985787432) (lf 15369609417) (lf 15369609417)) (node (lf 1990885) (lf 1125988426656464904) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 1044912086612508684) (lf 3326217) (lf 3326217)))) (node (node (node (lf 5033385995) (lf 3547567) (lf 9002812833374113513498) (lf 5033385995)) (node (lf 131404458745999) (lf 6420178589958019465240) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948497) (lf 9150548925446248644652) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 11006148641) (lf 1974385) (lf 1974385))) (node (node (lf 12147990681) (lf 3277173) (lf 9002956961756329164850) (lf 12147990681)) (node (lf 65425170161687) (lf 7600959361861928157208) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564384969) (lf 9298239976024551850036) (lf 14564384969) (lf 14564384969)) (node (lf 135805995245751) (lf 141301337915474) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12684861595) (lf 819741998096760862) (lf 12684861595) (lf 12684861595)) (node (lf 16980091053) (lf 9297915704756752678942) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 9372026965513663807564) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 5682236762817187397644) (lf 2089087) (lf 2089087))) (node (node (lf 127005338443943) (lf 1135024762163740739) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012041) (lf 9371756729744811786280) (lf 15638012041) (lf 15638012041)) (node (lf 16577781927) (lf 1071945231396356108) (lf 16577781927) (lf 16577781927)) (node (lf 3277079) (lf 7748434229762512535566) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112711552868493) (lf 3195219) (lf 7453232293481722200100) (lf 112711552868493)) (node (lf 11879686313) (lf 6641584554839210524696) (lf 11879686313) (lf 11879686313)) (node (lf 1531274456747122770) (lf 7527091332868290822190) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 16443662515) (lf 11141390374) (lf 16443662515) (lf 16443662515))) (node (node (lf 1252047979033067543) (lf 3244411) (lf 137453047332946) (lf 1252047979033067543)) (node (lf 9076653868811560468630) (lf 6346391615862070296604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626341195803) (lf 9371873831031705026614) (lf 67626341195803) (lf 67626341195803)) (node (lf 66528440295481) (lf 1157559260625666158) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86441664234464075638292494) (lf 1080956277062393896) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819226783) (lf 7379508364282998194206) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 9150666042126304673878) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099733975230) (lf 84671790792716) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104984289447) (lf 6715317483540607893520) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710733) (lf 1144016571208810536) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803273) (lf 1157552657113350158) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490077) (lf 9224281842053018107918) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 13745036271621) (lf 3522857) (lf 111060741341206) (lf 13745036271621)) (node (lf 7315267629) (lf 7379481334988652527632) (lf 7315267629) (lf 7315267629)) (node (lf 131406606491851) (lf 9372080988917983051816) (lf 131406606491851) (lf 131406606491851)) (node (lf 1639371844329504812) (lf 88520753250326) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 96217938927759) (lf 3514795) (lf 97867675353126) (lf 96217938927759)) (node (lf 1482805) (lf 7379481339386699038744) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 9150485876150976970798) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905641205941) (lf 141299190431794) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14564139161) (lf 756683906732064784) (lf 9224480033421971603530) (lf 14564139161)) (node (lf 103916399648923) (lf 837765198671888412) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003676356763) (lf 1144027567533047886) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067032763) (lf 6051225685288554807304) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319065) (lf 1135006070465912884) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 9150485867354883948574) (lf 1548449) (lf 1548449)) (node (lf 1810641) (lf 747686057956655112) (lf 1810641) (lf 1810641)) (node (lf 3293443) (lf 127552744914956) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92919001391241) (lf 3309875) (lf 7748371185964799000602) (lf 92919001391241)) (node (lf 3288719399) (lf 9372026932528314974224) (lf 3288719399) (lf 3288719399)) (node (lf 7583965257) (lf 981886984891613228) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 1157536165243994138) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 82209907429036952849072136) (lf 3211631) (lf 11946262578) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 7527091320773662916632) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568553951382) (lf 9150666020136072118318) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1684412239320891446) (lf 17248977012) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 981886983952629915) (lf 774704902311346204) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107765) (lf 1135009371148746780) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 9150512912042392404040) (lf 6241820749) (lf 6241820749)) (node (lf 68727731888189) (lf 111059801817096) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 125355869667493) (lf 1080976068271767619) (lf 125355869667493) (lf 125355869667493)) (node (lf 14228750536) (lf 6715398561528040243240) (lf 14228750536) (lf 14228750536)) (node (lf 133056612319460) (lf 725164211797442572) (lf 133056612319460) (lf 133056612319460)) (node (lf 3293453) (lf 6051225688587089690638) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42332338626565) (lf 3539273) (lf 127553684439066) (lf 42332338626565)) (node (lf 8781505959783715618958) (lf 7379409281792660979736) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1522263958689046594) (lf 9298140892434703007788) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 111225898279995991730552880) (lf 909817295487451172) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12080873624) (lf 3252619) (lf 115462277578826) (lf 12080873624)) (node (lf 135802102669491) (lf 7822347312344609701912) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885013) (lf 963872587053187126) (lf 16711885013) (lf 16711885013)) (node (lf 135805189939383) (lf 1157562557281550418) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14832345229) (lf 954849988058832926) (lf 14832345229) (lf 14832345229)) (node (lf 4228309023) (lf 7379472335485979164702) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 9150548944137946316878) (lf 1826911) (lf 1826911)) (node (lf 69827243663423) (lf 7453124193896525578252) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1035927981531660455) (lf 1117024657037197379) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12175256454401242972170) (lf 7896026211044618059816) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 66528037642281) (lf 1157560353560641548) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473689) (lf 9002812826777043746830) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112161729937549) (lf 3342675) (lf 7748434241857140441124) (lf 112161729937549)) (node (lf 16174686377) (lf 7527028270378879615000) (lf 16174686377) (lf 16174686377)) (node (lf 14564368595) (lf 9150404811357684154414) (lf 14564368595) (lf 14564368595)) (node (lf 16846315731) (lf 1157540564095877158) (lf 16846315731) (lf 16846315731))) (node (node (lf 118208171548823) (lf 3375485) (lf 137454523727976) (lf 118208171548823)) (node (lf 8120639543) (lf 7379409283991684235292) (lf 8120639543) (lf 8120639543)) (node (lf 67626072629275) (lf 9298122883533751631926) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775554793) (lf 1157560360539963508) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 122606218076311) (lf 102266124656684) (lf 122606218076311) (lf 122606218076311)) (node (lf 516157) (lf 9371765731446508404766) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 9150666044325327929434) (lf 17114587351) (lf 17114587351)) (node (lf 1056895) (lf 90169349013516) (lf 1056895) (lf 1056895))) (node (node (lf 101716168319113) (lf 6346391609265000529936) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082829) (lf 7896107275837910876200) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 1157555955648282638) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522847) (lf 9076842997451894620174) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p39054 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f412186511bde103421191611d5547161f0917322b946a63d288169943030c30581c50f161e243c38ca10cf2174c39491ad0dc21b8c2748499058a3a648db8eb2a34f059409880970fca45fe47a87c2a27f46a40e84ca18732030c30587890f0e0e8489f8ca0a2cf0b4c8d3919ca27f3a6489f85211d664704761513f8732030c30587890f0e16842cc83a1227e14aa8b1c78d0f1617842f18d00a2af17842f18d76a27f19fc8dc487791ea21da650c32d0e5d264e46f886281871e243c383a10732264c061872f0e521a041964bb7904a06b43cc880490171e9440549a1a27a0852061d1571342030c2748993038a0eac1cc8bb71942096c2df86811d420ecc0e2878b0f0e0e9c1cc86790d023a9417785b1048a22a48e2879d10f645fc2314ca19326030c4d09157176e170c1d98ca1227e3b8a650d1630b960e841d58233038a0e6412d83b31942392402a913d22cd32862e183a7075607142e582070f1a1e2c32c8245197e2f1c89b85e319420edc64e4bb7838a1e341d583a707423b6474d86810b7e172c2e18e61040e08cc76a8ed703ca088c32c8bb6a2af030c8ab8eb2a3ab100c1e251578b42166406191570a5511861d98460a2b7465c4105157876616cc27491571c9201548df83b308e63bb42d883c5114e100c8ad5157876616cc27491630b62229c45487990f3a209443d846108e644bc8ab8215044e0f142018dc0a2c70ecc723913d22c51e3e003878f036133ce315862719e547262dd85b30f161e241d991d508c6118424c84730d4e475c14691c91079475e3c58787058a0b4c3728efea3ab16ec2d9878b0f1221f43d0883f05160a7c3548ebea3a7004410651d187661a2c344828b236a11828e7c89310f947360328dd4a3770ecc34791bea357230c43d49a181860a142cc81c50b4e0e9c1cc91bb0ce619e417791ab1dba0b4c25a89a1235d46ae8d58eff23830ecc8d751aba38207141428399074e0bbc8d551cb848a085a8d5c4e9235647263ce88a9238f0ecc2d851ab87661e2c3c4883d10f60a248d58460a38b0ecc3c58787048a16c46408c7f11521ad43ce887b08c5470e2d8880f11ea22928e0c2d31d8546fe23091bd90f61e748cd51bb850a264c3c4878707420e648dcc32d0e5546de1d98463051a46d643e8893107d269e12681d093431e2c3c383b31346269c4d086b51db9030e4c987890f0e19fc29080c30e5546ce47a8838a36307940e751af85a646262d89189051946b63c58787074e0e6437086e309660bb28d5c68d0d1e34128d4c80f0f2a20e414651a783a246968988838a3470a248d0c8390f2a203c0e7519f85a238aa8cec2d30519466e45485b0a33320dc8cbc8f3100146568c991890b61464e151828a8f7323cc3dc5191891203928bcc3b122f1463e89c8862a31b1e2c3c4848b0d4d462e2d8828b231322a48a7c8c310793b3601b80d2818713a406185b3229e3b348c25187a27a08628c2c48907893b36766918387620fd46d8917aa303173c77c517f8d7245f635d8cc6a2f70ec402c83dea2ef1ae46b5516f8f161e2415a86a8a2c336c41f051378f1a1e248b79136818716fc06185c322c145ce41488679126219a8b0c1c507320eac12d9177048a45844128799114e45ec3c591730bbe45c4765517b8f1a265c2d851799b620f7a8bbc24522c245d64118795101e07328b9c9990b614586122912f0436016471f513fa27e3912061c5bf1d9a0ec402c8e4907420e6419681c50756096c274878b0f0e16ac2cc83ad1dda458437086e309661194162828f031610948b982431bfe030c1ef886110ce1e543d0880f1052073c8b3821903c208740dd40c38b56169c1fa83f71bb2170c1df80ab01860f628b0ceed038a1e2c1d583a707423be42e585c70b8608cc73482071dee3b8c11186ef03ca2ee26d8d14d10c5264e3c487870b7a183c4c9872d1d7245841d884e9038a0e641d5825b0b7a16e42da9177114a229c3ca8799101e2094431805907be45e412291751b6145e68b78216a2ef45c48b04db1838a0e641d5825b0f1a1e2c8b982431bfe073c0f086011dc6079c6d85173a29245ca8bac78b0f0e0b143718ef905a60a74750517380b20ec44118861042e0f7c8b7c78d0f12185c30c8cc0a2c338fc766824522c245ba6d5c00f1b5545be89685b0a2c3229c8a0c799104a457289bcc2d0c2630aa4c9c1c507320eac12d860f0b7a16e43c58787226e1b8c8b091411d9a3b44122912f104a1e6445385b10f161e1c4c9899d0d6e26628a0c3a107320cb48b083b100ae45048b75171876216c28b7c5b51dda16c44538799104a08648b3821d0566070a8b6c2b70d5145ae0d79169800e1e3e40088f30f1d459e897821922cb088c7345163a25e3bb28b0ce3f22ae457e1d89154a26f0b1489b515d80aa086a8adcdd90f32089c8acc8250431455e1228e48a2ab01648a9c5b12276086a8a8c8df1049453e896913f1c7945363cc914b914e16c2636c78b0f1231b4655868b195945263ca880f03a1451e37082e7096d45161228ebca287185c30c8d80a2830ec489fd12f227b16c489dc8252273237c45351379c7a44dc75e4db1801e36c289bc245225e44d60e89133904644c647a880ea25f0154122821aa25b0ec4755512b848a3b8a894c5d70dc5449e76c82451cfd11761d9845ca24b10fc13585e10cbd) (ReplayFast.packedGroup 6 0x210c3d3884d048e0e3a24fc165024603a400f8021010a127c385886d07260e6c923833324812d5e271870690f304c443c87e791be1f9a436c01d003e03a492a8165004600240cc80b70042127c5ab8a5f14a6492c385814501c20e641ca8391092a125c4368751068a29ba925c01d003e49540a280df24ce1c2c091833314b92d5e0a280e924561384272924b01ca2d3c1c8839516ae083c6e1c5c307852d5e385812305660cd45c0449f82ca048c074801f00420214004800b093e370c1c99247028a494c1d383a30736051418a8319063a2d545a480e5046e06ec24a84971f0e1a2c3aa8b56a4cb132c23d486d892a0ed424b8a610a8e054c3fa87ab10da0fec3aa8a6f0c2647d653584531ce317ec3374dc3803a002c0048199016e02d4010801f004647d424f80e924aa370c1cc8391028a05947388a5f24ca037c934814501be0384936926f892e0b0a936ca55058249ae1a08495076a29842a381530fea1eac418822b0c321d54537526985663e2c92e8f7ca4cb007c00e80e924aa0594010800b0012066405b8023093e47d46e18e7114a6051493281b31f163df4070925d092e4462932c01d003e03a492a8165001600240cc80b70042008c24f8dc31ce2051406f525d864e0b84340829c9ce30514074922b0982138427284e709b603945a78b9b17322e7c2a1878324ba2d7c1a08e70a4bb0e541c8925c9b8705940428dc29f0b17f43844dc3828a03a49258a5314be499406f8dc31f0a499e1a38a5c9f0b048c91d4dc381be295407082b3056237146e183af076a09fc5308a6b0c2e3e12932c0df24c709dc1a781b324c337146e183aea4bf09dc1a7925d836608c2925c14501d248ac92584c109c2139427384db16be2e6c5cc8b9f0682150c3c18e7182a61fc43f987a70f52225c441849b08ed39be7378e71075d496e0cf922b0b4e0eba92cc15305521fcc4758844a4af19e42df5255824602140cd81870246491288cc1b3069e0b0a24fc49f02ca048c074801f0042021488c83930736491c1969240a4a7294c928c31301bd49362e885bea23344640a2816501d2008c00f8021015a007403d8123010a4934927c391072a08ca926d2472496037c529834f04ee08ca925c19f2456169c27084e501ca2d3c924c34f04ee0eba88cc145015a446403d52478336061a922c397010a06241b683770b2a1614915924395a2022c54e523b865a48ec0c38a5d245a2e02920cb4d0632297291fc7f7071e1eb4429523d8c16175412a876b0ca948ee0cd819f14b948e62e581c0a233051400e80850042007c01180e90246059424f822f223148de2ac8754a4672a349168c04a463100c03e5119a46244641c983a50572061c06f8319169948c61969227072641dc0d98b4f245a294a912c3690659446683b81b314f648b45f4509d857207c40e0507781be41dc072487796d648b452b449f893e05140b280e9003e002c00e8003223216dc33e86810d06489484e909b094203d423188770fa5489615980df01ca070418c9076a2e71fa488fc8c3104d446624f814502ca446488f808b240d447e0568003000204c43f4879d104e219488f808307ea0f7a88cd119028a02b403e800b0806420a88cc49f02ca007c0009217058a03cc3e987950fca04c285bc2b3053541de270922a893f127c88c808b028a41da84ac2b301bd41de056807b00fa08741fa800300023b4e1ee91730431127e88c823d23ea051407480ad0016007483b868100fa127c2019096893f1a0476985bb0b6e127c14892249da7100c85b449f880642dc76981df056607c406f849f01c941de88c91f5028a059400f80ad0016000403d807d043a48cc918829d069208f420190770466092c13b9095246b17540ef5233828a02b403d821d02ca007c000921724630b1407987d30f2a208c10c522f8d0216fa916c19f09ca0482915c19f024148a61b58332a23f000410e8212a23305140b2801f015a002c000807b00fa087410988230f2a1f4c07a80f3058a12642748403223213ec88f86810d0643da88fc47105320acc8425119a106485c33e86810d06447c2509118a44f066c1b681868f871f0c47a8860a44b07640e052238bae006a910c7372439487e4c98878a43b000409887130fd6224c47d521b868a483a90cc5d30b7d127e27081208937127c24d8590a42f0acc14c52158ece174c37552138c1616fa2b7c77f0ade1d92908c77f0ec9483e3c08549071e054c426920d92061fc2905c7850cbe0e3c46688cf10a14826244846ea40f000c00081310fd21e7443283e0a40b21e4901c8df11ed48062e485bea3ff19f42df4885921a22128fec8c7121a21c245bc8f3116d47ee8b9917a8f231e4445b8620a3f31e4445b861aa3ef0b040e151f58042090c00191f3a38607328f8c8a50b6147be2e986e68faf230c3eb4ca38f1a1e243c38d6d0c4e359a5fac789226e328a5f9c78d0f162fd45f485dd17e546b633d91ac8f2f1e5c00351ed87c247ae8b9821a8f4b205c23187a510fd47a602891e78486086a8f2c2b30381478e89e915ca3c3465c40651df81c2046425e51dd801e08328abc78d0f16455a8ebc21b19431e9441540c38186182c3c4878719421a043948e3d23ae0ecc89685211d65475e30587890f0e1a0402a872909d2475c8a951db9052476600387a18f421e7a8ebc78d0f0e)) (q (ReplayFast.packedGroup 6 0x1ea44268845071e0a941668be706ca2efa3f2cb1101162c1a38dcbbd01162f3a1c3c19b01d248ac26085950b3a169c27084e509ce136c0c4818f06da0e1c09a8d130f06342c6868d0f030f14dc0c34387870e2fa224fd23f02950e1e0728b2f070e052c3f887f30f4e1ea444b88831a16150c23b8d0d1a261e0c24d4387872a0e441c383450682342c6868d131a2a30ec2a184a303661a1c10282c324ba1d421adc5350aa2155c5348a65030f158493f412d833202dc05a8021003e059424f8187010a03a40918393248e0d6c529831b14da0004005831314b20c3452d812d0fca1e543e980f5098e490452183a707360be441882d70d0e1a343458a6514de155c3a8871b05320cb2418c199016e02d4010801f0046059424f8187010a03a40918393248e0d6c529831b14da0c4c52c8a5f14860e6c17c801d00020cec52a812d24761f9453087950fa603d426381f914ca1a3429f84a283f30e8c1c9808509ba0e2c52b808b14c6111c00d81f907b10e2e0ea825886b70e6c17c81230016000418a8319061e0c7457a8b4b16922d5406c8b530d1a132c16b833b168e04b491d87e516a21e5429f87d3094603d216bc7830552210c3d3884d11ce0e3c16b86f8830f481c4188399072a0e440b2801f003a002c0048199016e02d401080230246127c12381871486067452f8a5301ba29949258a5506b629844198343071629bc2ae8160906720cc8fa438b815a0d6c00e800b003e008c0cc80b7016a00840918165093e091c0c38a4314a620c41c88395240e492c03f435b82ca007c00e800b033202dc05a80210046048c24f8247030e290c5298831240e03745328a5f01d202141c5835b14c60e445218123033a156c0b0800114ba04b41b787e514e21e543bf87d324f10d6e1ca835b14be0664045887706e20de40ea8a5b14e208342ed85fb0bfa29ac536862505fe482a1c5c01d0016066405b80b50042007c011812302ca127c12381871486481c4188391033a156c0b080dd14ca297c074808500020e2c52e812d06de0dac3f28a7110ee1e5404587d314c649e607a856b24f215dc534853724fd49e622692678806109a925c0dd02ca297c09181b3041e17d41e2923b833a156c03c8160a40f00740058009033202dc05a8021003e008c0918165093e091c0c38a5f01d220c452c927710ee022c531844707320e541c88a43033a294c9038a55067639c4535924b24ce05842ab855b14ca20cc530520790620e440b2801f003a002c0cc80b7016a00840118123093e091c0c38a43033a48ec532927902c214d42ad920714c149e60b2801f030e00740058199016e02d401080230246127c123923b14ca20c4521807914c214fc903d20724f149fe261845b0b2211dc93ec89724f7240c440527986b6000452e812d06d20dbc3f28a5b14e21e5417d877f0fa60e3c07a8853098615ac44ec7ad113a164293bc36b14b9481e29f883106b6061c00e800b0012066405b80b50042007c011812302ca127c12380e900020e2c52e812d06d20dbc1b587e514b629c443b879501161f4c07a84c30ad61aec2c88895112e1ec43d3890b10d61d841fc84ff240d48ee00e800b033202dc05a8021003e008c0918165093e091c0c38a5f09ba20c452980e9010a000452e812d06d20dbc1b587e514b629c443b879501161f4c53180f5088e006c24c86bb07b2076c2fe81f50dd2423a418c165003e00740058009033202dc05a80210046048c24f8247030e290c4188351033a297c52980e9010a0374532925314aa20bc1d7827f04e229ac43b808b14c648ec4198a610ab649d40b048338a7e185c4195275888e006c0fb83d90806498e2ca8426a477007400f802301d200845298a4306a2002c0048a5f01ba494c52a8123068629bc2ae923b056e1d52417c7890f161e345378a6d14d615041a186890996185423d822b110623ac417525384ee498c0d98079041e241e2fa83c49063059400f801d001600240cc80b7016a00840118123093e091c0c38a5914be294c521883106720e741aa835902ba2954537886f14c20ed41db8a6503861a3c1078f870bfa1ac2437c5450c3220ce11583fb1066227c4374831833202d400f8165093e00740058009016e00840118123048e061c52c92531486067452f8a5301d20ebc13b827f04e22954535887706761e140458a632496499c0b085350aae156c2ae8a6514c229bc347861904561d2441888cf120d499e0ce815f24cd492e3c2833b0002157c2c1857d14e2299c1b28627249649ce17d86bb24e30e3c908926d909649a6486890aa4cf111c2d7925589ba038a929c00b00021df43c387890f1629c45378a6d067e1a2c18182a910861e9c426838f06c2492e09680f30fca491647a87d2a1371df43c387890f1629c45378a6d06ca425e19f830310db1a2c4364187803a007c09180e9010a066c922818697432a7c0458ad6972b1adc35d8aea96ef426c27d909695cf2ac40458ae696bf2a6c0458ac095ff0f64527c1f50035291e523808b149d091e0748085033e48ac26085950b3a169c27084e509ce136c0c48b4f17362e645cf8aff0f06035c5bb868d0606091c251853f0a822e545d08359075e05841ad807916be0cec436c2a9071e210c481884c89471e0c23d88810f4e225c473859109461be2123c27704e22d7c43b833b0552) (q (ReplayFast.packedGroup 6 0x2ff460185430f0620c21bfc0f3029a04b4074801f004202b40428009001600749168a53010e022453a837f150129ee1b583ae86ff03a4916837f152a29ea56bc26f046d2a5607084dd14a603a409e801b03ba15dc53c848901e212dc5424a7b9b7e37047b885cb038206fc15f826f075e0dac53d437f81d248b454a40f3829a008c00f808506fe03cc56b8a5f010e2a7c138813b06d60e2a56bcadb15ae03cc1bf814d01d2008c00f801d16bd2f5e2bb85ae96bf0384042813b027a0dac5af8a6394c61e525d0c4470aee291c5eb85af07c613741e24adb95ae03cc1bf814d0046007c0568085003a038456d8ba1027609c4005800900060d1c1dc825904ba075c93082b31a160cbc32185bf0cf237241d78dcb1a2a377a6e4c0031b92377468ac2d52311342e1a382b303ea0cbc30585bf0e42192c337c78d08a619ba527c271149e30ee0ea8204974303a4531879502760384074808517412fbe2cc859b075d2e8609e8b5f8aee0d1c22384dd084e0f641f485f10bea125c57f85bf05260b0a567c78d0cdd298e045808910ed291e2a5854d07891f4e22685770ec91e56531808715450b26426838e839316c489d821681e70dfc0a68023003e0b240798a5f010e2a7c1b58ace81e72b5c14f82c907320e5c1bf812d003e008405680090016038426e8a47088e2a547b882c1056612542448f851eea16bc7bc85830afa03cc3728b5f1ef503ce162828910721e543e9880f01ee03cc25080871ef607241748f72952b2b6c0704a4786fe038456b82c9072a053409680e9003e02d40428009001600745f78f7103660b045238a4f949e07541064a4787320e440cc8a47152a49ac0438ba097df0384056839507220ed40418b6b836608ca56dc3b500f92b5e1bf80de957b19643174a938b7a1b82546c0f115810b261bf814d025a008c00f80b503320214004800b16d6297c526808702e205cc0448a9f15ae037c1648a93036638cc54642c984e20d040a587ef0fe21ec43d3890b109a096412e81d30c46192455e8adb0efe4844164838e96d70dfc0a6812d003e00240058b6b01bd2f5e223842696d703a405680e116d636fc6e08f71057e0acc1d78f7504e207bc7b982ed05a22e5e52d808715352dae5b58b971c652dae5468b6a974302245514b9783662dae1da8082951b06cc718924886ff03a400e922b09c213941bf83951b860f0c2e5820e8ecb0f8c213471b88d611b433f852e86ff0074074922b09ca13842d385a50b3a067c0a6812d004602b4004800b06fe0394924807b0e3609c424d813d077e0f8c205471ba4561384072871b24b50dfe91584e509c2169c0cf80ad06fd1c6e1a3813a8937126c045808916d5126e5cb808719290dfe072924900f63dc40db83c2829b04b4074801f004202dc042800903360dfc3b28393248e063c2c2814d0266126c53d4505a4da0e3a24dc3a3072602141c59242829b03a4042819b0726063c2c385810af6164c2af83a7073606649288a45151e2a1c542877f0a7a061c0a68a830fde1fc43d887a7111a225c2c8849b098e1414545870b0e1a1c6c546476586fe03a4011801f0042021400e876506e60ddc5d08a7d14ea022c5408585088e10b491a801a97431d941bd837706da0e641ca837f01d2008c00f8085003a2e842c28bd7159d2fb60d9820e97af111c213842d0c1a006c0ed8e710c992f5657f90469743007c1bf8ba10ec92f4e3729223177b1b8c33d84b6961703740aa8b0b1f112e861bb836d24852d7e25082d515892d46213842d15cf1834326476586fe066c074801f00420214923818f0b3216143b2813315cd2c5e91186e08dcb1b942dd86e895cf2b9c53d4b1585da0bd4589c67d05350e1e589838695cf2b9c138924296270a6c33e81d905e92b9e0ab83ae8ecb03a4042819b031e161c2c0857b0b32164c2af837f025a007c01080b7033200243b28ae7148a2a3c5438a850efe14f40c3814d15061fbc3f887b10f4e223444b85910936131c2828a8b0e161c343508a7b151a0d1c3a84ae781d202140cd818f0b0e165c2ca837f0046007c00e8ae70efe2bc45838ada95cf007400480b5003e008c074812d06fe1d945738085248e066c0c7857b02812c2e0db83c4961349a43f74ae7810a066c0c785870b0a16042cc85970b2a157c0cc8347075e09dc1388ba115ce291c5838a950682052c3f787f10f621e9c485884d16122d7c14782f105da0cbc2eb86790dc12c261b08b9524220e3c12582ff15592a56548808b15292c1e2fe83d895e31dfc3c18af090671ebc450476586fe037a38dc69b0ea10e1e0e982ec86ff066c0b1812d01d2008c01080b703320214004801d070e0be41c983a3062a0c64187831d248e063c2af85950b2e15ec2c085850b0e1c6c1bf813301b22fbc5f8818717d90dfe010871b025a008c00f80b5033200241bf8bcd161e0cf43b2814a8e371dfc3c18c1c86ff04b400f8021016a02dc0cc80850012002c00e871b06fe1d940a58b1716262c24585836124e6188c12e476580161fc43f987a70f522134422838f0eca0a9416680f3051a46cc3e9476597ae0d845e5437f86fe20cc58b8b1316162c5435b84c704ba188c1ec87650bb6244437d8a438f5223a2419c33d17a62f545e8853d098e20c60a687e58b221fc448188968e37066438d87e5067a052c3f887f30f4e) (ReplayFast.packedGroup 6 0x2f6460085410a7e0dc46028bf906b20f8c1d7842b048e09bc324825102aa06ec17a82ed1f0e19dc58b40f581e605340748023003e008405a80b7010a002c00e814b01ea297c0438a9f036f075400d40f5803a002c00480b7016a008400f8023029a03cc0a5812d01d2021407a81b706b6135c527808701d2021455380f10c862e5a1adc08902e603a40cc80850faa0d6c3be87890f16037429a856f15c62b9456f85f5899620ba29ac5f50f161e1c3728535158a2bb45ca8a448a6b1e2c3c385ab01d203c45668ac90d6a241c5ea435b84e20d440ce80e9075e0dac4368351033a09c41d7837901d20dac1b8835b15e214d4223822b01ba2b4c0788ac3030e2b1a1adc35b10db15bc56847d582e6021c0748199010a298c24d8aa701ba2a9426187d50efa1e243c58aaf155a20be3448541105b164493e847a8fab111c1158aa9030e1e043c18aaf155a1a747c241b7810a293c0db46978b221d84934889486b709c42fe8f850d2e1c1c10681d70dd506de0cc80ad010a298c1ad85950b3a169c26b84e309ba299c5368a650f06061c534882d0c8629b45338a5b0d721f540db482d86a206741d79249105a04dc52e482d833a058493a807e836f0674372837d026e411c0db8ba08fab111c3ea87d316161db421647d5888e0d440ce8161048e0f8c03f842d03661db4823435b888e126c533835b14da1e0c06e8a65030e29a41158399105e494c52a464383b2006a1adc4470f163e14350822b0d3a29945348a6f0f02061a115c19d10d903d600e800b001202dc05a8021003e008c0a680f3029604b40cc808501ea05c4044822b06b613042d384d709c6137432185350bea09c40ce87d5158a2bac57482fb0d1a0b5c569833914f51f560788ac915861e0c181868d030e128c563853f0fa62afa29acae10bea2a321adc27101d21f5429a835b0ade17d40ce882d158a2bac569834b06d60ebc3c386e515da1adc522482d81e22b2441688770f0e2b3437286b5148b3934483c1551bbd21de0ce83af06d62aea436c55117ad20b6181878306720d641c78acb109a1a2c3d387c590860aa229ac271033a17d456082fb105a14d4571878315a20d2c1d787890f8a2b92416c36b15a11f560748ab70ade190e55c80f1156617d61b888768adf111c2be84b7097a0f64216867b0b9e17d432185be86b7111c583422b810e03a40cc808514c62a6411584c109ae138c26e8aa7155a2a943c183030d1a061c2518aa90a7e1f4c550422b888e021c0b9817101d20664042835b155a1e0c181849b154e03c45cb856f04561e2455787c5867e21b2115c19d045616ba2b7c5510aae2aa40c38aa48457131c18187830b062ac435a8a9d120e09dc13f8a9115560cec1c7884b109a213c3d887a70f52242c41688e9242208ac32c86fa8937111c2be84bd093e0f64213842d0b9e1e1c3c68ae686b7021c0b98171033a0664042878b0bfa3e1424f87070d0e2a9c35985c701e22e845cb8aa90d962ac43bf8187154a1a6c24d8aae81eb00740058009016e02d4010801f00460534079814b025a021452c835b047a09c493b887714b603d453684e30a6903d6079819d029a007c05a819900160004181856f14ba025c1a587c5075e1e643c487d514de03d419f868b098e0b5a43bc27103a609622b7c3030f06067452e834b075e1e1c3c4878d14e229bc53583610d6e0cfc31285050add14d60ce878b0bfa3e141d7820f0b920d540e1435b81d206640428a6306b621da24dc33f0a761c343b087451216243447f435ba4aa0d6a1c3d23b14c10d6e0ce8a5921360e1c5368783088e127c533849b0a6a0d6c2d745358abe160c53886b50a6a2974483c19d06960da41d7453586ca0c0c3c1827704fe2954535833b0c4e49c224fc447033a15f42d783d90aae156c483449b94b2067484d838714da1e0c181844701d2299c263849b14ca1a3425181870a6a2f5c534449b94da296c53386b9088e06742ab85af0b061b945ea815515fe3e221c3c4e31f0a0dfe24b80e2829703a40cc922b245a035c06c84c10b2a16742d284e709b6052c043837f04e2127c24d8371070d127e1a5836b24b5126e66d80f11a190dfe0cc849b192e32646358c9f0d1a0c0c3c184a3030e14fc64d8c9307c6091c0aa840a848f1c6c295414b81d248ac26d84e701b248b40a28b9b1732091c5cf8783030e2e7409b8b8081e705340968023003e008405a8199001203cc17c814b06fe29f45a78b0f062a0c740b88bcd14ae300a1bfc2f906260c6418d8ab514be293454a8ad8829703cc1d1839305f2053409680e9003e008405a8199010a0024005801d06fe052c5298a45010e05c40448a7515022d7c24f833d14ee0c2c18b8a7904ba03c43248a8509ae15f45e984bc96bf111c1d383a30efe1e0c3c28a8f15162a2432482a58bee19b20a5c3a7074a0be40cc80ad010a139418a830f063a052c0b88089054a111c5af813d07b2170c5d04b5f96be48e47b84b5f95ea01f2588c5c503812bd61da80e495b70e6c1c9832d06660b363408298854b2f3c6078a571621052e57a8b4916aa2d2c19e878302961fc43f987a70f522134422838f059a0a9254ac17114af0cf43c1849e9063022c0448a5686ff03cc18c925081e7053409680e90046007c01080b70332002400e80f306fe29f45a78b0f245605cc26084e109ce)))) (q (q (ReplayFast.packedGroup 6 0x8ec0d181b3079a2f9c42f826b03da1ebc40f482f8f0e1e2c683816d159a0c24529878d1a06026c67685dd099e10fc3c48d090efa3bbc37e861311da33bc3d5885b079a1f163c3816d159a026c676801d005220bc518416d949e1e1c3c68d030f16341c04d8ced0bba133c3c48d090efa0eac1d08a5510de036c06c8ccb165a0cfc18186fd02da239c11d87a703461f12437ca4f0f0e1e2c683878910de342252aca53149e1e1c3c68d030f16341c3c48d0918721854777886f8d1629520b6c05b0f0e1e34681878b1a0e026c67685dd099e1e24684877d10de05b43098a3100ee33ba52ac0db1995294e24b8a4f8f0e1e34681878b1a0e026c67685dd0f12342467c868910370f0c6e185c71dc905363c6878b0f12170435385bb0bfd026e3c3878b1a0e1e3468187891a1205346778613013633e43448eef07f7171c1e2409b8f0e1e34681814d19de10ec3c48d090c26151440d801d0f16341c3be85ab0b4e0f642ed809b146209b433088c90f4e21ac1fd8063165a037424b8ccb0d163bba04dc7870f1a340c3c48d09029a33bc309881b003a16ac1d683ab01a6026c04e8c8119ee17d43148eec829b053475c416d8f121e1c68483450a921e34681844304da06643c58d070efa0eb437e88e711d21e9c3d487f10f9622640a880bd0b22048c0b6808501e62dfa0a6c7870f1234240a6878b1a0e1df41da8cf90d12132c2a08a4f0bb61bf447387a7110211ea527c81b003a16ac2d383d890371e1c3c58d070f1a340c3c48d0907560e9c40d85db0bbe2f9c5278daf041e185430985cb187233bc0d983b519961ac43458db2949f1e1c3c68d030f16341c40d85df007a2f9a526c0c1148b1f2c3d487dd022d05d607487890f0e34243be8599075a0e642a483450b2205441c781750246062c5bf481b9d720534522881a829b1e1c3c68d030f12342430a8c390f16341c2d383a7060e0c241818a4f17ce2b34665814d003248aa40dc7870f16341c67c84cb0f123424344878d1a063ae43098cef0c2a30e43be83ab07421bf447487a90f96206c6d6882f1b6628c42e0826d0d621a9c48385bb047606cc300481b8f0e1e2c6838cf909961e2468486890efa1bf447687ab103623a43d487cb0f1a340c75c861319de185461c83ab07422934483823b076e0f5c0d18ee503da1ac40d98be6920f016c03b8a310332241a527c30706122f9c0228acc949b09ac1368be7008628c2522c7870f1a340c3c48d09076a33bc3098daf07ae3b82483c443018121de19f874890df0d142a486fd0e9221b6473883192062402417c5ab075a0eac03b80d4905b1a2426585410dfa1f9623c927b11cd1f8e33a918c8fab47840e747d389d2126423847b38f5e1f8a3cac0152455194e2a481528ca323cc45146439baa088473345f58ca616e432842a58cfe0a9229fc68106560a7229ac5b70539128e735878d0f0e0eac1d382071d1a079460d449f9dda0914743449b8b9219dc8b7438788c6001c43d88c30f350dc62e9864a86770cac09d43398f1a1e2c3c385d31526192a17cc02f101a23cc3d942d7a3860742152c7890f0e1ca429280c283f30b4489f41b787560e6400c801504b1061e4128799114e45c20b9c21d0391053613b81b30409052e58d8343167d04b63f2815281eb16643c38b5081e70e642cc818c8043008c00f8021016a02dc0cc8085001600740a680f301ea0be41d3812d0296294c53e8087011229d45408b5f02e62a0c29a84c109ae138c5428a8b01e2061c53c8a87061629dc34684a30a7e1f4c53f4173888e0e9c0ce80e90aae13742d7857d0c85052e0748085036e0c3409680e9010a20c45cb87950296021c0788a9f154e135c24d414b825a20c43ca830d172e0c6c18983a707360be4074819914be29645368783248207e453284cb0d1a0b5c19d8a550296135c5338187094629a429f8137070d052e223849f0456299c0c38a68825b0e8c1cd82f903320c5418c830f063a052c0b98089054a2f345ec8c0317d203645fe84cb0d1a0b5c19d812d17650a9618e830f06320c541d382f909ca0364152844704560ce41b88bd1182e3044609878309961a3429b882c867303c45f08bcb17ba2f9429b84cb0d1a128a152c3a307360be46078bcf17b6302c265868d05ae2fac19d812d1769052e18e830f06320c541d1839b05f22d245a58b5501b249045a984cb0d1a0b5c19d8b47025b2b6c0aa823681eb03cc0a6812d01d2008c00f8021016a02dc0cc80850012002c00e80f50296294c53e808702e205cc0448a7515020ce4152877d0f121e2c9198a8b01ba17d454142a581d20a9406e853509ae190e54280f114f2077400d433981d229dc19c877d0f121e2c919909715150ce653b8a7d088e0a9419c8a830a6a13042ca84d709c62a14545818706061a3454384a30a7e1d9453f456f8cfa0bb229aca83088e08ac1b88a87030e2a1219cca7d09ba0ce2152c783054a2a2a1b8c447033a15f42d783d90ab60d6e2e183c4854b111c3bf8785151e2a24324827505490ce653e8447033a03a42ab85af0afa2a140788a7906e20ce41d7826f037640ec0aa8f7e867329f419c835506b229cc919886f076a29fa0a5c19d01d20664042922b245a035c06c84c10b2a16742d285a709ce136c5a78bcd17fa300c5ff808701121a343c1830301e2061c5e18bfb0946) (q (ReplayFast.packedGroup 6 0x16c3c687870f12362c3c58d89007200ec53a8033001e306c1338a59175e28fc1838d8f1c3a37dc134817102ca486c722815516892a2e296870b0e892a2618486f9022e2a1e4778a85913e1f82541d12b1d052a068a28e7894ff005c12d4a7d820a48aa531c34502a521de34588768d633a8c74683a7073238a417686b094b31e343c38a590bba298a52cc78d0f0e29646a24a7b87560e9c5f64a798ff2225253bc5ab075a0eac04e80d08f9b1f7447588988f571eac3e64a758b4e16641d683a7073203ec915800f031d1fe648687f894e700ec07d922a94e3081c009820e94df045c330815294db1b0441c88db91ea236a535c78b0f121e1c33886e10dc61aa424c82c5053e117c534d1b50511294e3cd80068f931e343c487870f92294c6c547998f161e243cc4a678b7a1a9a437ce9f1de20e9c1cc886e94cb035451f4a638bc6306a530c5c9038129662ef8c0694af1e2c3c480d901ae05d252ac78b0f121e1c6c686b91af9294e30b8c68949f0b042e480df007207023e4c78d0f0e1f2251dc3ab074e0e841cc80130032496a4e2c78d0f16099c3c38d8915de306c6a285e3005a36b2481cea5233e3a423e4c6130c32319a0a6c5c10f1a1e2c3c4814d0bfe03743e443fb892e0fea153c68b067e0a9c37e88431206239a465c1550a5906e63c387891aba06e43c68d571d7218543038c4c905f0e9c1d0926e8fa30f5c1e047998cee45b2358c2d10135194e3d787d0879b0eac0dc87870f1235743c68d57074208ec62686150c850d761848a4483731e1c3c58d5b0f1235743c68d570ca630242ef81b9189a06fc30a85c51dc106e60dc82c1119506e646581b9043a0a7c3c587871ab61e346ab86531812177c4e287891aba1ac43448d4f06ba3b8439b87431dd61e641e68ca51462182c2df86810cf219fc74e8ee71daa20bc3ce8827042928c61d58399120f096c431c01704b90f363c587871ab61e346ab86531812177c1e6860b1dc6092c1228df7002e3a0a1e6c23d0f161e1c6ad878d1aae194c60485df1b1e232c1358307079a016c3c48d5d0c9a3b8c12480dd241e2d0a3ccc7890f0e16e42dd87290b6213a44538799104a218c10c917b00aa3b2c2938e4486bb1e1c3c58d5b0f12357435886891a9e232c0dc83cd0f1a355c3298c0904d60c1c02d83ab074e0e6443d86010b9a173c12d8ca5093e1d0c15980dd05de2d0c04d819506ba483a358c8cb03721e2c3c38d5b0f1a355c3298c090bbe3b9443d86010b9a1ac2465c78b0f0e356c3c68d570ca630242ef87891aba33440e0868b0b92171477247c98b761aa2329c3cd0f0e1e2c6ad87891aba194c345868919a2353c0d980dd0101194e1e6805b03461e2c3c38d5b0f1235743298a3b0f922d0c0408549068a06cc668830310b7065492c47c9879a1e1c3c48d5d0f1a355c039885a8ca71e1c3c48d5d0f1a355c32981b3189a18541608eee8ca71e343c38d57088609b40cc83cd00b6068c3c58d5b0f1235743be8cd1067e0c0c4658add0552210c42287a70f521f2442687f3017a0e3c48386531685241e042878b0f121e1c1d6815501b203cc0ba8ba502d6392a465c78b0f0e356c26983030f12357419f878d1aae110c1368199079a016c0d1877d0b320eb41cc82a910861e9c3e487db109a02f4089838f010a03a40b8818f17490f361d583a1046e0f3242fc5ab0b4e00f41ec43cd879a1e1c3c68d570f12357442dcc4d0c2a3bbc355c5c923ed0f363c3878b1ab61e346ab885b0bba34ec2ef8c0910be28ec3c48d5d0d161a246688d4f036631341e686aa90bf16ac1d683ab0086035242dc78b0f0e356c3c48d5d0f1a355c42d8cd1120e217c0d988cb189a2d0c30a8eef01ba1a246a7485f90be17141d583a1046e06fa483c78710b60b0466848cb8f0e216c668885f0f1235743c68d570b560eb41d581b30406313406a83cd147521ee2e2878d0f1617440fa860090b7217c2e2878b0f0e356c3c48d5d0f1a0e9c1cc829f0d16216c777849b0d523a7c2dd86710c023bc40fa886f90de3a1a42dc7870f1235743c68d5707560e8442d486f85de0b4c04d485f87420eac3c3878d1aae1e246ae8ee110b7185411b8c4c905f20f443d82890d72117a40fc8a30b611f162d8918f07b91ac677b878707560e6412d8e8d048a3292355c0dd168519863f889030fb518263d588cc8c0f0eac1d08232879b051410e861500c2020c6ea42678c1216cc30341758d6216dc355416d87560e9c8ee409b8f1a1e2c3c487870efa34246818d07013633b421f84cf0bba05b4566819706120f3461c82670c2a198446587a90fba045c0ba805b0f0e05b4566809b19da16ac1d683ab003a00a406a8a3082eb1e1c3c68d03013633b421f878b1a0e17743c48d09079a30e430a877d04ce198446687ab1136214446587a90fba23243d387f114a63bbc3458ccb02da2b341848197149e133c06e811302ea2cb21e6c7870f1a340c3c58d07013633b42ee87891a120eac1d0882f0d16332c1e68cef0c263b84119878d0f1606e40d98608879b1e1c3c58d0702da2b341848197013633b4267878d1a0610fc3e283cd00b601e403b8b2d146209b448387c90f961f343d387a90f561fc43ee8851113605d408a43cd8f8a1e1c3c58d070f123424417868b199605b456683090f1a340c04d8ced0bba133c21f83ab0742) (ReplayFast.packedGroup 6 0xfc3d387f114c6018c1e680fd076a35c20a9c78d0f0e00fc3d380fd1ae224043f887891b160d142a4877d02a61d120bbc0271835054e38587870f1a1e246c583450a9206542d08599029e048c24b84890a5a3b6c27e8d8281fb1e1c3c688810f12362c2a4878b1b1202de344926481671524058c19502a500fe3c3878d032a1e2c6c487db007e2bbc2698309022500fe3c3878d01623364473878b1b120eac1d383a1073202cc92d8a9301b638a46b882c1099600fc1838039183500fe1d38a9300e636f41d583990742496c3c3878b0f1a36243be86fd007e28fc03080b58476319a059c0730f0e1e342d583ad075602cc51f811901a902ce3c3878b0f1a362405a8d79098e225c3fd87891b1615240ca80730efa05dc1c082ff013603f408c8baf0ada16440bd80b70166365a0bbc8e70f0e1e340588cd90f16362405a8d79098e225c3fd87891b1615240ca80730efa0e841cc8a9302321be435c809b01fa2ebc2b685911a6a0a3c196812314de05dc05b8d96816b1e1c3c680b119b2239c42687891b160d140ca80730f1636243be85ab075a0eac07f8105175e026c17f835f071e2a4c08c80db01aa35c451f84cb04d2099437e8c1b18ce176c53d40b1909a1fec3ed87890f0e1e346c58345032a01cc3c58d890efa16ac1d683ab060621ac577885b0b16131c2678d791a8a2a3407f8105175e026c1af838f02f602140688a3f016202d2546c3ab074e0e841cc803b24b502c63c687870b4e0e9c1c182690162306c0bd8045175e03fc91540b58f0e1e343c58d8910b6133c6a284c71af2162c3ed886b15de0c0c42687fb0f12362c1a2819500e61df46de80ff020a2ebc04d835f071e05ec13480b5183601146cb403f807e010452c4a6f912e1fec3c487870f1a362c2a4819500e61e2c6c4877d0b560eb41d586b9013603f45d7856d0b2205dc04280b301a228fa42dc7870f161e346c483030f12362c345877d11ce1bf43ed886b10b62bba474cd790d72026a42dc85b0f121e1c3c68d8b0f163624345829f11d238a4526c49702e923a62ed87870f161e346c4829f028a01cc2d583ad07560e9c08c80d5147e018c1e68af514b20064106485b8bb61e1c3c5878d1b120c0c3c48d8b0d160d142a4807307560e9c6de885b0232068c6cb820f03d2306a435c303032a134c089484f9c8a1bbc72647dd8f161e1c2eb82e50cfa1b8a2c7c19714dd15063c487870f1a362c2a48541168a03746b8454591d61f7221ec84f071d0e2612c8cc286871e343c385ab01ea17d2153c78d0f161e1c1d583a70b9a17fc2da85c5187619320b8c3ab07320e2a096c269004e1e1c3c5878d1b120c2426981970efa16ac2d387dd103223a408a80e907b2176c0f586fb038a1acc54e40738f0e1e2c3c68d89025a2bbc18484d300b61e246c583a102e20e241a2833f06862d1466c8c6702aa037491d8073037228fc21e882d0052009c6a28c1b06b6217a0b8c7870f161e346c4812d15de0c24269805b0f12362c3be83ad054e163c2a485410a8a2d146b881b902aa037403c807519b2319c51f868b04ca05340798baf02e21bf42ed882d0052009c6a2885f183520b60cb8a4c87f31f7447587ca82e3065c47488ef0f521eb43e5884f0fc202f41c78171022505363c487870f1a362c3c58d8901ba33643458aef001e005c1da8a9f1a8a05340148db2854f1e1c3c5878d1b1204b4577830909a61df41fc886b001e005c54f85db054e1bec37e86b30d0e2a7454642a78f0e1e2c3c68d89025a2bbc18484d3032e016c3c48d8b0efa169c2cc83ad074e0e6447388ef0f4e1eb43f887e114c6044c5a2815503162ebc07680eb1af2026c25b82ed08b20a1441682a7154335c406e8cd8953f16ac2d383ab074e08341ec89c4953b1e343c385a70b320e9c1cc84bd05ea2a666bc80ef013521ae1fc87870f1a04b457785a70b320eb41cc818f175e21ac54c80ed1af212dc25e867b153a122409687890f0e1e346c5878b1b1235c4070868902aa392c0b28e02953b171c8c64a998f0e1e2c3c68d89025a2bbc18484d3032e016c3c48d8b0efa16842cc8e1902262a343ed86870f4e1fc44808a630e8a2d1438581550a5e383427f8d8290d70fe420187870f1a16641cc83ad031e2ebc0968aef07f62a340768d79153221ac1f64a998b561664435842d152b18341f84a8d8f0e1e2c3c68d89025a2bbc18484d3032e016c3c48d8b1c52044c344868b0fb635c466c87a701ba1fc45318b4490d71e1c3c6859907320eb40c78baf0f12362c3c58d890b4e12dc23285231ae21a247258e0302ca38a21fcc7870f161e346c4812d15de0c24269819700b61e246c5877d0b5616641d680e90022005408987db0fba1e9c3d487f110d622645318b4502aa03cc5d78a8d0b22159c2b88d831ad2109c1f183db07f206e2546c7870f1a16ac1d583ad01a628fc2cc8437087a35a493381b8825b016c3c487870f1a362c3c58d890efa16ac1d683ab151a29d40088101020600545478baf01361b946bc80d3168a064c17f835f098e15b435c8a3f0a920d1490d812d017636d2549c7890f0e1e346c5878b1b121a243458d7101b63362548c24b1d152a3e3c487870f1a362c3c58d8901b2295c6b88689151d2a361d583a707420e64546925a951f1e1c3c5878d1b120404081809b0dca35e435c8efe951b))) (q (ReplayFast.packedGroup 6 0x375205ac5ab00e602d42d0840a81731e243c3878d1b160d142a4878b1b1200740928d71025a053c57784d30171053e09680b50f121e1c3c68d8b068a15240ca80730f1636243be85ab0b420eac1d08a9301b633640a787f30fee1ea43d6884512120aa43a481a304760c0a096c0b5007e03a43c687870b4216641d683990246062c5d781271b0612242954125816a00fc07487890f0e1e346c583450a921e2c6c4877d0b4216641d683990d12132c092812303162ebc0938d830a5e14ac38584590e8a24143d48176824b1e1c3c5878d1b12132c23c40b9832a0c2408b8661029d02d63c3878b0f1a362405c8d7109961e246c58689024a02d409183450a9206540a2877d029e03843f8803900761e9c60d8a5911ce0c1c37e40b9824a02d43c687870172360c291803f01d21e343c385a70b320eb41cc800f031e12dc5d78d7901da2bbc54984971d7d049601f812d0f1a1e1c05a8123094635c41e6878d0f0e02d409184a31ae204943c58d8907560e641d083a7007e03a492d8aef0612134c2d583ad00e6035451f80b91b06148c29387891b160d142a481950efa169c2cc8027029e306c3f887a711ce217c2ed86fd0df61a1c34586b319b21a1425c82911531128e3c3878b0f1a36241d5839907420e9c01f80e924b62bbc26984798f12362c1a28549032a1a240a787f30f52220c23d41258f0e1e341d5839907420e9c01f80e924b62bbc2d583ad00e6035451f80b50172360c29185a70b3204b41e680271836217c2f884b7024a35e40768bae879b1e1c3c685ab07560eb403980d5147e365c03183b5079904b63c3878d07560e641d083a701d2496c57785ab075a01cc06a8a3f1a8a00a46d340b9807e03a43c3878d0b320eb41cc80b90ac6159c6b48baf014a063a05cc4e9016a051409e812307b600fc3c487870f1a362c1a28549032a053c3f787b1111a140c22c80b90b7216f4092c59901d20e641d6818f0f1a1e2c3c385a714ea005c57784b70dc22a7205cc599007e03a41cc83ad016a051409e818f014a0fca05bc3a707320bb42eb82f0816b0f6c01f80e900e61e343c38599075a0e640c58baf016a360c09385671b8202dc57787870f161e346c4830909a61e246c583450a920654039877d0b560eb41d5814f0fe21e9c3ed8897022e164400e80b914c902de3c3878d0732166401f80e9075a062c5d78567024e1e246c583450a9206541d08a93029e392c3f787b1111a141c3858d350662171c3cc40b58f121e1c3c68d8b068a15240ca80b5016e2bbc549814f1c961fdc3d68909094502de05a87870f1a0e642cc803f01d20eb40c58baf0f12362c3c58d890b4e168407680eb1af2026c05b81251ae2119429684b90c1e1b5c39541258612134c1a28549032a1e2c3c4877d074e0e6423986891c96053c0ba82b70fe2049417840b7807e1e1c3c683990b3203a41d6818b175e03ac076878b1b12134c05a84e90f12362c1a28549032a02dc0968d710d12392c0a78175056e1fcc71c87a9236e05de4418478816b1e1c3c68d35016e02d2096c7870f1a0e642cc803f01d20eb40c58baf0f12362c3c58d890efa169c2d084d3061203b40758d790136119425c852d0d661b7c36b870b0b7e04b43458cd90b960a3c417412d868a15243a2886d0df104963d386b311ce1be205bc3a10732183c19940b58f0e1e341cc8599007e03a41d6818b175e059403983ab074e0e8405b80b503720fbc53b8a3f00c636ec007801724b6365c102817715dd02d61ed878d0f0e0f8c05a8d68816f00fc0b280e9028a169c1d380b7024a48ac5498a4f1c0504963c6878713c600fc09285ab07560eb403980d1147e05946dd805d000e1e6c3ce883d028a2bbc06f80eb053e0acc1438dea816f03a43c6878707560e9c1d08399001e005c92d8aef153e03b40758a9d0b8a35e404d85cf0dae16fa05ac7870f1a0e642cc803f01d20eb40c58baf1a6a05a40b280730b560eac1d383a1016a23fc48287b10f5221c405b800f002e035492d8205147e2bbc60d812d138902de3c3878d00e616ac1d683ab01a228fc21b8412816b1e1c3c683990b3200fc07483ad03162ebc03987891b161e2c6c483ab074202d411d8c67094602dc66c868b1cd608a46ed44a3868a15243be85a10b321a1c2e387e3151502de07487870f1a169c1d383a105860a3c04d80eb15de48ac06d8a93007628ec6e184a3103502d601f87890f0e1e346c583450a921e2c6c4877d074e0e8443b874919b21a1c161828f1526026c0758aee807f1e1c3c6807307560e8405b80b50f121e1c3c68d8b0a92065401f87a70fe2298c03985ab075a0eac0308a3f01fb034400780d4816f03f401f87a711021e243c3878d1b1615243c58d890b160ed405b8d708b171e1c3c687891b1600fc3d381b90fe215240ca807307560e84531806b046e319a07ec0fd098f172c1e1430388161f240dc40fd81fa068c01f87a710861fc43c487870f1a362c1a28549032a01cc3c58d890b560eb41d58a63055233641818a3f001e0342181c78d0f0e02b403084c718cd0aa634583030551131e0d9815381b6011a07ec03f0f4e1fc43c487870f1a362c2a4819500e61e2c6c485ab075a0eac06a8a3f01fa35c40a9868b19b2298c0308c670366131c06d89c4898f01cc3c3878d0b560eac1d680d5147e1e246c58549032a) (q (ReplayFast.packedGroup 6 0x1e1c2fa840d225a1f7c2e68059120127162d585a711fd24167438ef105a63a7a480c5b30b56169c6d883dd07ea0f0447fc00f07b121ae3ac886a91d344b446691e31c7d23368969154911b0fd48bd48818b660f0243bc7370dde34da3e2c0590f8921c602a9186830f01640c3821890db0164769486b8f0e324242fc625144e02245b7485d98561894613485b987a2c6c0318a16905f1e1c4178c52909b090c0e4482f8b560f6c2d0840b0f1a311c6278c270c4e20ba422c5ab0b321f7c21548439bb2089c776482f9bb20fdc77647ffa3f60862315c62b0c5200fa3fbc3b11b611fce5108a37011e281a3f8c2b301c91fbe6a98d510c2a31223f0c1b90f1a1e246a58625188e18546a647df8b7216ac2cc84270fa11f6e1d891c48fa31e343c383ab073217d432585d504b11f3e0ca8305022d1f36014826500c220b234cc6990d4616fa3e4c27901a11ec62bc877a8f5f31fc8be8cb48f5b44cc10a47a9823a038a090c03902411e9e22b828101a51e761ac87528ecb11143b2479b889a15342d747498f0a197a3a3c2630cb91b5e13c82368b1719f42384541868a1d1a265c5c30fa1128e2c98597081510fe26b857d088e16ba21dc59114f205ea1e5c675091611ba1aec30909a616443e68112836f19e4395414f875a0e9c0a780150b4e003c0908017036e170c3c6878b0b320eac1cc835d07960bd42e7867d0c02150410284b70566122407143cb8f0e1e241d683a7029e00542d3800f02422bcc0db878b1a12128c3c587870b4e166425b84bd0d06173c371435d8f0e1e241d683a7029e00542d3800f02422bcc00b81b70bb61e2c6c6859907320bb4684835d01de35f425b84bd0b9e46b21aec4d30612065c3be81131c2638443f082d3113e23bc37d41b7829e02143c487870f16363401f85ab0b4e0f2c6b984cb087617742ef8d49183e0f640218045003a06dc5208af30332110c1ae80be8877053c3c48787075a16ac2d383ab074e003c00b80151b5a0f6410681211a92307c0168af287973ad40a780850f121e1c3c58d8d007e16ac2d385dd0bbe352460f83d9076a010c00e81b7008a35745208af30876066418484d3148a02fa1c5c40b077d0a9e7018df70dde381a135c5cd0c0106de01f87890f0e09ac1368c1f008629020b8c5230969053e3c487870f16363401f814f1a92177475a87890f0e16641cc81710026007401f878b1b1a053c6a485dd087e1df42d583ab006e290413682a70cbe188c216825f036d0a9e3c487870f163634267803f0bba10fc468889f10ba0f2a0b8c03f0f121e1c3c58d8d029e35242ee8eb50f0e1e242d583ab075a034c520814f0f1a1e2c2cc839904ce05c421681b703aa097a0dbc7890f0e35b401f8cc90c521b5a0b8c78d0f160a9c133414f8f1a16ac2d3814f0be206dc1ec85cd02e203d20dbc14f0be2188c01f87870f121984520844304da06643c58d8d0efa0eb42d3859907320074008803d0076063c60f8af31762177c18384d30cbe233446788ed0fbe1bec08a86b30b1505c63c6878b0b56169c1d5839907b2170c1c58600829f1e1c3c48661148235b40a78171036e1b5e3c487871ada1e3466485f5011637fa0b8c7890f0e35b436b814f0cc229043c683ad0b4e16641d383990242063c5798bb10112366c6ff80270bea05c460f46d7829e00fc21a87870f121984520826d03321e2c6c6877d075a16641cc801d002200f40c78c1f1762177c044865f017e2344358c89f0f9d19861d685ab07563b320a7c7890f0e00fc3c585a70b320eac1cc86230c52332412f8a3b03ba00640098af31a122f4c0a745f18b56166421640378f1a1e2c1d685ab0756034c01b803504cd02f61368443017903f61d685ab075603f22c5c0ed097a35f22a0c78b0f0e173c37045078ce21b820a7c4bd029d140e24b83c289471b940a744798ce217042e785be879b088c732438984463982181c5c70fc5053e3c4878714aa053c6be42a9832e0c242698113150e1bf2148c89f0fed05de33885be829f03bc715414d8b8e16fa096cb411726049c69741259c92196472240b98f5e1ffa05ac03f0f161e1c69c85df17ed01ce0e38e82807f1e1c3c5878d1b1200fc5a280b900e6295c5778197016a00743be84d315121acc2d38599074e0e64009801105ea12f44744073816a02e403983ad0f0e1e342d5859907560e64007801300220344701818f147e2ebc0438388816b02e40398125016a376a092c7890f1629343c68787007e2d1406e8d710a821e2c6c48a5715de0c2426980b90efa16ac2d385c708f60f0c44083d90f4e176c47386fc816b1e1c3c685ab07560eb403980d5147e02e46d980af1c061e1c3c685ab07560eb403980d5147e02e46d9803f168a04945778027183602d41d38017029a005435882050566038a092c7870f1a00fc5a285a7074e049205ac7870f1a16ac1d583ad00e6035451f80b9007e2d142d383a707f636cc05a8c1b004e2bbc092ca8f245502e63c3878d007e2d143c48d8b0f163624344868b154102d63c3878d0b560eac1d6807301aa28fc05a87891b161e2c6c4925f19b21a2c1fd8ebe816b06e4039878d0f0e319c3e491cc807f01cc3c487870f1a362c3c58d890b560eb41d583a707420e6401f80e90172035492d8a3f15de02d40dc80631b2e009c60d83fb1bb61a2c66c925f0f92) (ReplayFast.packedGroup 6 0x181e1218a9080e705b42d38599096a16ec2e6860700e60b1454580511cf2090c0e8880f11ea208c54690b70b660a3c109821d03792a360b680511d72085c52ac2231cb923363c588cd158101ce54985cd07560e640b6808504b21ebc5468ac5153229540394ac584863a0a303c5a70b3212d41d3839905ea289c2dd829905660eac2e6878d0f161e241d382070c0e293461a8cfb19fe33f45ef86150bbe3b82561c40f1d55293673c82d91c2d23363c588cd22ae293252ac78b0dbe1adc35d8a5480e71e2c3c38ac30dbe01cc6034ac38d6e1aec6a14ac1919a350c2ef8bfe8ca316c43288800957f13f46974abb8e6e19644f048918a021d84448889f12292ae639b85b10e26480c4534ab791be230255ac8f3100206b2559c4e9155f1c548a688f6816f1e2c3c385a70b3202da482c78d0f162412556c1d10f43001c3d08814953f177c6894a838b62001c3d088aa938b289c76141719ad632ac3138d6482db05c40b68a830bae1e1c2dd85b90f1227143954a83873205b43c385bb0b721e240b8872b0e521e2c2d3859907420cb42928def002a02de05b84b70dc929d667886b71abd29663c6878b1aee1adc67d4a55a2ae305a513ceb30942385a466c78d144d05b646681711bde16e43c385bb0f121cac394816d1d7a27141d5839904b61e342d58599074e0e84177832d0a4e109400a8903013633cc52a8ec282db1e1c2dd85b90f121cac0b689c58656030c73c416d8b9a0e9c1cc82ef138a05b475a8a99002a240e54f8e1112060b5473a4a378f1a1e2c5f98d310bc63442513cc1522ae35020b8c171119b005c6f746df8f161e1c01f8a5914ea17846a344158e2a48142314171944e28dc20a88cd02e237bc54182c50dbe21ac5408aa79cf23acc1d982d6950716ec2dc878b0f0e169c2cc86e50532005425b852307e62a0c2374aa58bbe178464f4a83814a037409e4905997e2f1c2f18c9c82e30e641d3817105ea00546f7417187560e64513825b146e23342d3859902e2005425e8a8112031ebc761486b8b76148c23841718b7216ac2d385991bfe37a4703842d048a1ebc0b883f2886b005425e4415944e0e841cc832f082a2ab42eb84351202005c1d5839904ba21ac7034901944e0e841cc832f082a10d400b85ab0b3210b45374435802e37fa20ac3a107320cbc513878d0f0e16ac2cc83ab04b63af420a80b7002a37a421682451922322c3128c86882b23345138a3707420e6419783ab04b63af476284150b9e10d43c6878b0f0e16ac2cc89011922323464585df0c4a2f04643816d085924063c3878b082a1b944668a27146e0e841cc832f0756096c75e8ec50b9e10d43c687890b4e16641228de9154a189c699870d1a52148c00a84b6886b1e2c3c487871d3a3a0c5418c91191e32343868c890a463b548e891c8882b233451383a107320cbc1d5825b1d8a3af41d385d905de176c20a865f086910561cc83a705de0eac513825b07420cbc51b88cd07b6240412287591bd239d4482809b05aa105470883e302fa050a51bca27146e2a9c5578ebd0bae3b0c3ac803f1563196475c4aaf954e2ab600b8e0a95571e343c585a70b3234c435b86b519c6349c17184bc954f28dc2ed83a107320ccc513878d0f160eac1d3825b154e323464585df0bba2f046418aa9807a0832553ca2715012a9601f8659093d29be315878d0f0e346c3138d1e946f2a9400b8a3691fb0b148c4482b90561c5442488fc946f28dc2e78eb4946f0e6455283a1066628dc5374a9d8b760a72537c3ab0732289c12d83a1066623341ed8a6f082a2a0432f4905807e053c0dc8613093d197e1cc83a705de1e343c487871922323c6458c730e1a32241f18c850c26241220ac399074e0bbc3c384351202105474587590c56347a21ac78d0f161e1c6438c91191a322c63986b70c4a3be220ac399074e0bbc3c6877d1202091411f8ea105a6026c6718cdd0eb610d432f91fd082929be74a8a6f15392a961d083990666289c3c383ab1c1637fc12e8df70ba2173c6f48e07048a1d646484a278baa174c2e68def144e39e2550d1bd08c5289e4e2816d1d6a3b0c51382d9002a385a513c3a70732289c54cc78d0f162a648b18ce90bbe33aa54fc90305a60b647094a9d9e06459c7534a998f1a1e2c5f18be50bba2f62549c5cd151f16ac2d3801107b12a362ea85cd15170eac1d391d294f7470c0e74a7999f62f7c2ef8cfc919b23347554a558b4e16641d38399002a12f417a87ae919b23342dd805914aa173c2eb8def14f229ec75a8e790436208c47a880f03a2073416281e505320acc72e4a898c4a322a543c05907621e243c38caf195a1c348f64a7b8bae005473c8e1703f23a6253cc5d7150129de6068c0f0bba2fea53ac78b0f0e296460e4a6f9dfa091474a4a559bde005c52a4a658eb218c23d7c78b0f0e1eba52bc78d0f1632ac65485dd192929564668def0f161e1c2d3859907560e9c1cc825b002a12f417a8a811d861ebe3d78a550d6e1ad463d4a558f0e1e2c3d7809b0d7232da51dd1db043522fe47a88be92033be41228e90919b17342ea87df225a240411e88cd147639f2526c5dd182d28ee51d91f2919b240411e88cc948b3bfc1818edc946f16ec1d38399146d290645685b0920324047554a3f8d761c5251dcecb03ce36aa51bc29d144f005417a49018f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ca40bc0f30c561eba36fc6df1d151f7e24c8aa08fb701cc3c5878711fa1b8a0b6c0730f161e1c2d3859902d903ce079878b0f0e29d23e8c0dd02751f1e3ac8aae836f1e243c381b68dd31cdc77246df9d420b4c77c46618f121e1c29386790e51197e039878b0f0e169c2cc83a707320bb425b86e8875b1a3c6bd42a5854606aa0edc8930f8d05b633e91470dc502d646686de811b0ecc7594073816a076c15280b503c201cc0b680850b7216ac2cc83ab07420e6412c87df065e0eb42168607190e22b473c8ad9011a07321d6c2a50fbe19842ed83ad07420e6419785d30552197a1d6ca8b01690aa61cc83a705de1e2c2d38599120612f404d8cdf0d6a3392152c0b503b60eb4039816d010a16e42d58599085a0a944568e7915a22b644828a9d058a205a152c16d075a181c2cc85ab010a10b41cc83ab04be01cc05a85b9074e0a9456c87d10552176c5548a568fa316ec2dc87890f0e0cac39542a582da0eb430385990b56021421683990756097c1d082a50666321a152c07302da16ec2dc87890f0e1ca41528ad10fb50eb605a85bb07560e9c1cc85cd0baa174c545820705ea485a079c78b0f0e03cc8bb809a81e71ad435d8cf4816b05b404283ab073202d42e885d504ba03cc56f8aa681e70e841cc80f30fbe0cbc05a85990b5605b404285d5085a29bc75e40f3816a16642d5816d010a175421685d115be03cc56888ad14ee3ad2079c0b515be0eac1cc816d010a175412e85d1154e02d42ea85d102da03cc1258ee281e702d40398adf0b3216ac0b680850baa10b42eb85b9075a0e841cc86df14ee22b4047862b15b23be4079833315562fcc2f08b80816b02d43e886610fbf01cc2dd85b90f121e1c1d083990e561ca4292832c8cc305b433086070b3216ac042842d07560e6412c80730b720e8419787df15b222b464347df87420e64197816d0cc2181c2cc85ab010a10b41d582590f1a1e2c3c38c87191632346488eb5102e189435b8adc8fa302d4039816d010a16ec2dc87890f0e16ac2cc87d1085a1f7c56c82a90a4a1ca2154c5990b5605b4042842d07560e6412c8607115a3ad42e782a91da22a1c78142a98b3216ac0b68085085a1e2c655877d074e0e643598ad3158e0bd46438ca701d20a3c0828c6d05522a8a3efc16d0fa2181c2cc85ab010a10b41d5839904b216ec1d087df15a20ccc14e82c5190e205e0b686071cf20744046c80f11ea208c1d0839906660eb404280f30c0e0eac1cc808504b22da4046821a8fb713a471b8e7d00a21f6a3efc16d0fa2181c47447d1816a19862e68eb4816b0eac1cc816d010a096405a87d10cbe181c40b85db00e616e42d58599085a2b244568ad115b2198232fc3ab073205b404282590f1a1e1c2e985f50fbe3a4454f8ad10486197c78147d180e60eac1cc816d010a09642dc85ab0b321f44422842d0c0e2b6c5644845816a176c1d5839902da021412c80730b4e16642e987df1d2221ac12184bd151e205a3e8c5db07560e640b6808504b216ac2cc87d1085a181c42f8ac915a222b23e8c16d010a174c3ef8ad1142102d60b680850bb61acc2ec87df0fa22a7c1cc83a705de1e2c05a8845151e2a645f986b7146e17846894845816a1acc1cc83a705de1e2c2d38599120612f467286b514f11f4635985db02da02142dc88450fa21762422c16d010a211456886b3142201cc29185bb241128462ed83ab073205b404282590b760eb42d583a7074203cc199829d05ea2a3c508801101a5284640b878b146e2a442ee85e114212a465488a3695632ac475e4adf8ba216ac2d38ac295971bbc35f4a778f1a29dc56585e30bbe34f2565c78d0f1635942f08d3e919b2b2c466485f954e19862cc85ab02da021421683ad01e62a3c330885f15922db472281651c39217e0398303075a05b404280f30f1a1e1c56f885f1c7a385c0b28b7295bf0eb404280f30f123bf47248e251dee3bb40b2873716e12b762e6918095b722b456cc52307e52b4e63c878b0f0e32bc35b8caa95a301cc2dd85b9159b1e243c385210e51238646188e091f3230c47c4acb8d762a62508cb55010e2842564c78d0f162f1465585df19512b1e3c58787195e1ad46554ac58a4e030a039c0730bae2b1400c89c4958b01cc2cc85a70bae12d40ed85ab0ba23ad42d388cd1587004c1ec4ac19df23a8416a8e2494eb29d46b04aa58116023c50440b78c4e3be2039c16d154a174c303808507320eac12f8073016e173c5478a8b154f3ad440bc78b102d29de3c6878b14ed2a96039816d010a169c2cc83ab074e0e6425a82ef154a097c3038900954b01cc1cc816d010a16ec2dc87890f0e0eac12c87df0fa22a7c3958ec51cf2090c32f4a798f1a1e2c53c4a9f8b7616e43c4878707420e64197832d1527149c3944a918f162a7c5f9407382da169c2cc80730ba6173c3038a91093212dc5458a931cf216e42cc85ab02da021421688ad07e613a475a8eb307661e940e681e70022369a549c16d0c0e02141cc83ab04be16642d5842d0f1a1e2c6548cab178a177c75a4a9182da01cc2e986070f161e1c37282c5154d24161d0839901860cca456cac31d7901ce0398ec2902f24145528bc90bba2f0a039c5a70b3212d40b6808507560e6412c80730c0e1ebc1628ebd1cf2269c40b8849115a471c7594a8d8f1a1e2465486151959) (ReplayFast.packedGroup 6 0x44d410b487587622c3a419c0591065105e20b8875112d237e798909f2162002c15181b091ab170c6e183c109aa154c2d7484d89b21c123cfc5c30b7d13c6151828885af182c22c83db11be1e7c4268059076216c48a591cf22a22c2c46a88f309e20b5c162853f20750b5e16b8243201e00547e544f18762452c8a885b1239e47c446d92450c461c2c16c80f901ee13c416b48d5965a00540088fcb1e5a090c0f391f2909b21343408059076247c42d8914b11b6473c8a888f31616235482044f18d821afc231819306ce0c2411f877f09e1213602c83b115e6421c00a8223109a3f925cbc1e323e52e5627483de96ff088c0d84b718486085a5b7d1cf10ce2db627d917b154e11825abc5cb043a2d5c5afc1e1037d2d5e1fa861707820f1c2f44a6b94d616c25aac32105352d4e1918b5285770aec0f88a6096a70ca41d74b5189ce038a473c8e710621d125a7c89b106d2d262e58b4788120f125a1c373031d2bd6057806e843f0ecc10f801321f6207c8cb8f47211629e61118b06919f11cc14f86ac843f01641d98af52296454400c821f118708f410d421f9186087c4678b2d0766452c8a885d500b229e45a3821a94f30ecc8f88b2d0b62219c46d88a10c16175416281df03c22d0c53c4b478766452c8a885b110ce47c446d860b00b21c2c36086bf0eae1dfc1b286f70caa10341f08e5709e12d1602c821896871bbc0a6908c965b12848074a798d7a179c3ab86570c2e29e43254b1b8eae195258bc27f159d2c3e8a5915100b22c2e1118218960f07a457fc00b03592bd6467908695e712848114af189f623cc90f917a95df0a7c40281b095db21f43cb4aeb8f7e20a2419c21707ba187c11e883295d30d5c3aa4a6994d2117a573c23d0cae193a572c0af00121e5c3de806e95c70a8c1448ae1a33206c2171c2e30a7d2b7e00681ac829b19cc0a64add8dde2a7e8f888db0d7d237e46f8a9f151d2b6e1a48236951f0ecc2d891cf10ce016482584fb0b962a3a568c11901c12b2644e8914958f0a2c10c829f043a070a555c2d505192a9e2398aa6955305540404aa787ea2a8e2e583c4953f2a7c84f82b314e92a7e1d9919b229e452c8a88059153b0a2c10c829f043a2a662e581c29523089c1fb8620951f0f7c2308a8b87ea2a1e23983c491bf237c83a4a79881a0f7253ac68106560a6a535d1cf08bd298e1e38a5987ea0f0252bc68f051528fe339920091ab0cac29f82c511a928de2f0861e94230adc14d490d80223cc247ac681053523ce27d846291d7219c1f048df919e42b246bc15501c9235636084630eae13a439948cf8446230e02c83b3230d22e600890148f4b0ecc3d247cd86c249ca20ac3b308290d7622087cc832f065c1ae48b1876629aa0cac195241d03d603980f48cbf229432f47cf899a1f3a3a3c7850e8d048618c812090db0ec4436489f94b200fa2a0c7810a81224e0ca8a6291131e2c7c246fd8f061bf237dc7830df505460ca81508ec31dfc3b047638efe1d8a37cc7830df103060cc80c0822f065c08b4113832e044a08ac19702291d163c0874487bb0ec41ee43df87620f7a1f0c3b107c119763c2865c9093227c44447fd913e1ff2003c849000d210642488408fdb21243f647d990921f623dbc8490f6d1fae44987ea8f7f224c3df4875919e21d2443c8eb110d220e475888290b323ac42c48af9186235a3f4c8c30fd122ae46f88b88f7b237c3de48a191ea22c244dc8f311a9226647988ae8b6322ac2d845919142164244bc89b0b21225644c859090a7225c2c84851912a16421c7c853071d1e8e428838e800f1e8c00347938f26001a485c78d00e61e1c32548918f021594386853b1121117e1d9845e88c70ecc2314179832605e205fc199017d05ee0c9817a8cc3183c33047658aee1d923d8c7870f6124163c58b568f3b1e243ce47c983421f2247bc34915ad02f60cc80bc868701cc1a148e98f1248da466c313223123063158ca281ab068406a40cf8342033a066c1a10199034e0d080d281a306840684161833a0582452c0732359063e0cd818e8317066c0c5466d8f1a19b2335c78d0cd519a63c686688ccf1e3433348a38f0a44923aac7890ea91c263c587088ef71e1c3bd47078f161c1a382c78b0e091c0e3c587028e031e2c3804189833606220c6c19b03191de63c387788eef1e1c3bb47758f0e1dd23b9c7870ee51d4e3c487528ea31e243a8474f8f121d3a3a6c7890e991e9e0d087a690d70d5491d481991d6206242ac28d107a0862419c657081a193a407c38f0b2220cc42a480182aa05023cfc79f10d64324865907d219a0ecc0f282230b62229445188f511e6203c40091b1035a0b64005901900223cea406cab5101921ae16990832382445c88a822303ca21ac00188a98faa06b23cfc3b10f3e22a486e908103ca47cc1d885b1114a23d440782431fb6073c16c80152039209646f882504350b5e1d882d6915301641d8907b114f088c8c3487d91be4562278c05909e21d8c4858219121a0894425c84b071d215e1c7885710a921ae16981e514f5217e146821b107b447c41e479f876246ba0d3c059076216c445288ab115223d444988c3101e1e7c41e81cf0512069c00348458b62462445588a71126237c43e88f7147e118a217c5b122722302214c42f0b2e10a2079c5990b5610b477c8dff115a)) (q (ReplayFast.packedGroup 6 0x3284461c9931185321e23983b10606290440f914b113632844c986911dee230e3c6878700b2321c20688c30be92fae5f586209a83328410c40c39d1a030c7804d3fa3d6321a69dc1e5039934d60ee86e29a4f029c21343dd80b20f7268fc1cd116b46a445a48e1858a0a7c14c472f83c223821eec72f07b9346e1d983b11d8e0c0c7674d158766452a330c0730f1a1e1c1d5839904b60964211864a836f0e841cc81b70cc20cb2689c6ef0d792b3633f8acc905720ac10d4d1191f2209a686c24d039931be3c5878918dd342e12281cc91d701644754c539062214a475c21b0e1a23ac414417198a61e343c5878702e1342612281d09a0f13e42314cb3876213e45504cb18c4a33023e2c3b10f89321e02c83dc9513321c3c687871512324257ac04915e92b960248ae498df32c4659868b18dd231e76e87591dbd1d1e77587591dcd1cfe026885484c7098c3a388c711a2234c9348857113a1cfc3b14d03a3e222842f54cfd849609146f4485d8f1a1e1c42e41c9848a072267dc05907c1331e3778ec298a718ac3c6878b0f0e32fc3128cc690bb313c42e8c2e989f18ac3c68787189e189c6294cf9809a085a67bc2211482202c56f4cf599ea36b40f28da099eb078c0f48e82912f0eac1d38a70871b0c4438341998332225c44a87ab0a8a02fc1c6811699e705841a880e299e3152c2974cef86aa08da676c2750cd533ae32c8beb0c3d0bde207824b05ed33a633f852508dd339637785e685ef01641d8914b22a2264c55b82f699bf09cc06a4cdd8b2a0f6266dc5830849336670e8e1b075d334612291f29997128422f4cc9956e264c8a88059081e092c17bc2f7042d05ce121817295d72bac0384cc38bfa1ab265bc2d3039d32d616c81ce995f034c03f4b5f843a2d7a655c277046d329e18d8904994b0d3c13783ae99471ccc395854f18cd327e6e98dd1075d32767218e41075d326e8ed821699330b4c1444c978dde1a4a649c217043a06fc0f081cc82e7324c0b94c95889e2b3a649c1e1076247ca0b9c059076205cc0df4b558d020abc5aa4c8b84f619aa470c29f03811fde16981cf03c21fda409c8e110251fde3fb81c0990b1d0c29d880e9907087410c4c8194ea14fc15582f498ff14143b14c7b856a0a62623c5cb0cde09fc13d81be8f9311443e44b9f80b22dbc414883f158d2e56113806e8e3b1c74357421f843e2e5402c83b1229647c48a88993156e44c446f821705ee103c7e58017002a41d45ce900e91bf09141258fcb002e41d2397c72f10d10bde1ee86170c5d087e5ca821f00b20ec435982232296207c8a889931156465c10b82450496237c1fa8c6d05ee006462342f7973e39e473b848905ed31b68548c15802e3f8a606c48908d92fde1eb8dc2972b305460680590d6600641d8914b1326122433f846f172a2fda446d14f14a50bde2e1867f05ee2232635d169035931a63998729069a1d52633c3530ea9313618887049823304403e4c4789122fde33f846f08da0efc28b8bf6987719fc2364b9587ea2e5260acc0d043e421460a90f0985720cc4044c1598561a0460a90bb05460ec48c54c3980263d02615c5d50c161e7c1d890ed103e004c8cb8c2794f23d0260fc87d1009307610c8c1b907a0a2a60ac60b0baa053487942f788de11b426b83cf17e50bce17b839305e5303e0f091f2981b303c606887521160ec48f891312296454460d85cd1829306e305867f076247c4898914b22a21e7c60ad087182a0b648078015182f47a47e54c15839e07440f382431e5a003c7e5488d88de0ef4274888c98230d541194c0f90ea087c8424c0d90ea41d2605c487078530260f381ce980f12142374c058b8e121c1e24c0389d24822600c4891b852ffe16a8ae297fb19fc30585cd0b7d2fee33f921297f30f0c5fbc4d709792fce28585170b5d2fb630e8beb916e207a5f4c489077d2f9e8cb8afe97cb121c2364be38cfe11c25f0c0c500f52f7e02c8bb587622a0a3fbc29f05110b5e3fb83dc843f21d416b8bb5043d2f5e195880097ab11243354bb58762016400b801900263f2c8078bb51e592f3e14f817495e3487c230421f90ea422c16b80130032005c5e786b310ea087c5ea8227043a174422c860b17322f5c5788bd91efe40ec5eec15517b7020403d840701a52f662e88395074609440fb82f103bd2f5e10e85c30d660fd430b83c5078213741e784bb0d663dfc83d900f00fe0b543d380d319f60e541d182f097ab0b5c00c821f0ba221d402c908b201e182c5cc907b17a70b5442a4bd18c1605325e7c2d710ea00645964bcd8cb217a25e5c13d033a056c2d74bc98ce617042df4bc783b620a25e2c7050c012f0e16a84f0978300648134bb388e6118216bc2d717662f04122915e8e5f328410b472d8e5e16f43964bc190ea422a57fc1e315fd2ece16b8bb320e92ed6207824b23e216c48bf91d9004202525d9c0590762088c2d8914b22a2085c857824b1fa2003c4198f30973f3f440078b9e976300547e84baf8496085a5d2c24b03912e7e8558a791e61237e1ee86290c3d20ce00591d885af0b5c2e6860b173220cc43a88de973b0b640e848df876246bc83d483385ae41d42e6860b029a2e6411185cd076216c48a5881f10ce4544455919710660fd426588de90bf0b4c42f4b9b8ffa0e3a5ccc6810f3d2c3e12181d095e7) (q (ReplayFast.packedGroup 6 0x2dc8ae824b002e37d2058c85b016217042e483b3103e452c8cb9151016a015452a8218816b391471b8e3314f2004c6ce40b18766188c2e191f1233622848d580b11c8a0494725884f19ca17940f083c70f121e2c3c68d8708c646ec24c8cd5051e02d2058c3b3229645448cd91ab0fd20154231915d08c20864098812f0942127412582490a860894113817b0ff64834058485b8766393402a885b1dfe170c02a83b31dce466c8a586590fd246ac8a8803f026204bc230821906ce15cc23a8225044e1d8458480b090b717244538e6c908702dc2db85b50f121e1c2d0859907420e640b191b90a59058e0b18ec4854f13a405b85b700e61e2c3c386e109320a9c76f86bd87662a82153c78b00e61e1c2db86e1016e169c2cc84b70b6e16d415381b6882b0ecc3c587890eb247c4520919b029e236c42091ab0d7a117c34484731dde2f3c14542a780e61e2c3c382e70dc5058e2db85b50f121e1c54940fd8eb2105207ac4a1154102de75c85b50b6e2d9407a82a701fa16d456683a107320ccc76280b70c4e188c2cc85ab085a058c2e38ebe82c71e2439b80a7191d02de2da8acd054e3b141cc83a1066602dc0b180fd0f0e0eac0a786130c2a1cdc0dc8c4507c608cc11b80790b9204b472542a781fa16d456683a107322f1c19982a707c61e343c483ab074234cc68b861910ee3102153c5b708de16d41dd83f0816f03f405b85990732210c153885b0b6a2b343c68789175a240c2918bab0e1a3b12481c78d07420e641998b8c854f0a9c07a86230b6a2b343c483ab0742240c5e38e4f024a17042e28e4b046638cc39b822316c52f1e2da85b716cb148c5e38c3c920703f405b85990732216a421c2a701ea188c07e80b70b320e6401f814f0c2606e41f1884310b702940c74843807e053c30981b90c2a1e1c1d583a116ca08cc11b80790b8a04f409242a7816e16d456687870b320e841cc812303160ccc5c985b5159a0e641d08123066602dc2cc818b01ea1e345c683990742048c19985990316189c4ac91e281eb16d4039878d0f0e03d43268ebc81eb210c07e85b518460eac1d0866119c603d411982a710b503d607e80f5054f108c75e40f58b8a17242da8acd0732308c61e83a1066603d43c587891bf6382c70182a70e6e34da07ac84301fa16d461183ab0742021407a866110b621de2e5823290b716ac1d5807f0026034a07ac0850f1a16ac07a41db83b62022421c0fd18e613a42da8c23187a103405b8acd07420e6443b80850666210c1a1823d07560e8411b85ab010a03442d081611a6a240c723885b1b8134d61d583a1046e38846de885b844e216a481c04f234d210e1d583a1046e0e64199859903163894724884302ca2d7243bc5b5184630f407e8acd120621dc2118dee90ef0eac1d0823707320ccc77e8e4910863be44bf887692070eac1d082370b6a2b341cc8c23187a0ccc039878d0f121e1c69a86610c9a3bb442189029a6b1e2c03987870b6e1b8c16285b5184630f43c687dd19c6193472488431d42015442a4ce38f1601cc3c385b71a6931ce2da8c2307e130f629183f0984703f42db83e3178f0eec2374a17978e025a077cb8916f203bc52e40fd8b6a2b341d0839915b20ccc05b839907420eac1d385a10b6a2b6429a81610b96242c11d86430912038492d85990316004c07e800f0cc2285a43bcc231dda1e2c3c485c90b8a3bdc43b8ee298473bb47348871844621c205bc5b5159a0eac1d08399016e242c56c8333002a097475e8a8994de2a2250bcb5d10ba308c50b80871bfd240e6208c430c2630f229ac40307dd02de29a84b3016d14d62db80730f161e1c37080b78b6a1e342d580b70032198407a42a9846601ea05bc5b5159a16dc039878d0f0e169c2cc83a707420e6400b80150cc20bd425e864d08e2148c199853512060aa404d8ce3016e31ca68dc24b151932a612583dc956301641fa82d691871d0c40741719d723aac0b8912d23e2061c450822316ae39720b8c1711d5644b48a59151118505c62d58599084a3aac0b885db0b4e32a41ec878d15623af468d8d3c99531e341d5839915623af40078def04ba103c6544d1b8c56457a283c6831819117645091f082e301cc3c687870b56166422e81710c161934693864a82e30eac1cc85070b5616642128ebd120e05c2663c22318c5181e3038dfe953f0b5454f4c8787560e9c1d083991dea088c73746438c86088c1138dc48fc71f8c25b450788ba1e1c643867900e61e2c37086e30b4e1664283810d096d141e643845d0cf2300c2834ca9849632a222ec45d1d89321e22e8ec5190e19cc6638ebe990f1e2489685dd007e1e2c76186ef0d6e3ae475f8eab0d52087c14f8a41093621041438e9894b30fd48bc4507878e29646a58eaa88bb0f1c3858c87007e3ae46a1870d0e6e298c6a48d1b078635342d8886708ba45ec767445d9a3616c4433919b235611cc1818507093211748bd8ec68a0f00fc039878d0f161e1c6ba86b50a0e11845224d4d8e1616842cc852906063b3c6a5c05922f135263c6878b0b4216646bf852909120f0a6a3c7591ded350e3c4878d190e27841e38eb9103e22dc52c861a990f3aac6438d431d713516341832e9a8718540c34c879d560ec42ee870b078e1e2c3c485a10b32061c75c86590c2e0f0c64385291b0a13e4520914b1db2) (ReplayFast.packedGroup 6 0x1e1c37182eb0162169c2cc87e2909f02c403985bf07420eac119878b0f12098c46388cb15120a3c354884f1cd5232e01b860d22c9231e01b80b100e616fc306878b0f12217476c8ef70d4e1aa4232828f187d098e01b83e507d2098a456c5e916be187a44fc4030995206e0d980e2902f1a0c23847db8f1a1e2c3ed47f5844e33e234bc57306ce1a5a3f7c3670ec5197e3c6878b0f1234046828615186d19468f888a11799181e58280eb14a115be57d80ed14910e26292813c8687119429543398112021c1ee415182a202f43d587f4854f196476c41b9854e06e2131c78d0f12098c6248c5f0c263172131c21d0f1a1e248a187ee8327079c0e64171a406454410c86190e2503ce305890a81470b441444037806e08740c38eaa806f02c42d58599006e028c0c98171084e03cc0df887b03aa37dc7708343115a346c77140f38162064c0b88019014600dc039878d0f161e1c2d38599071218040ec81d501e62ef425e40f3868616ac2cc84270f161e1c37280b7102e03ca0c9c0a307560e6412c80370b561664213834303263ae46f788ad1519064e67e8606814700dc05885a70b32005c00a800f02e2064c0e180a304c6197c25e42638ade3b0c1d383990ade0bd444f87891d72293430a8cfe832702c4039878d0f160eac1d38389040a1802051c3a70732005c00a84990ade0bd40c989011502064c3c68073002a005c24c856f138a1e1c051864c8327005400b84990ade27141cc83ab04b6029c48580a38b7a303201bc0b107560e6432881c3006e005c00a800f0326096c05380a3121616f440d84990672098a40dc5a7074e48ac039878b0f0e166440d86e3097a2d8462d8c57152e30d407586b71c55206e1d3839905660bb20c9c037001e169c058878d00e619440df83a7002a48ac0b8801703c2070c3c3881b1502188c32685f50b7a182c052809d0326197e159865e8327169c2cc83a7073212f417a819304c730344e241938f1a1e2c3c487870efa2d8450d8c5b18b2315c62a8a97186a064c1b38573088609b42698309241603ac131873d1c5d206e75580590b56166410b88232262206c212885d039a3a2a40dc787185e1e2461680730f1a19342fa860b081a0f7447591371de919463288037016201cc3c6878b07560e9c00b800f02e208143008e648ca33aac1d880b100e61e343c587890b56169c1d583a7006e005c0078171040a18041ec8cf51b5a2eec5dc800b0ca2206c24b8ee4905f30ac57f4037816201cc3c6878b07560e640b88037068609640ea842b8c023ad201bc5ab0b32109c05881711d560eac1cc842b04ba37fc77188ad006e20bc558807e8adf01cc3c58787074e0e64372856f0dc1229e3c68789007e33043868cb881371e341698ad30136189463e489780a2454a42dd17f01291f6e42d8d54816316d43c6878700e61f6c326864b016216ac2cc8d2690ef13fc8bc47ef8f1a1e243f7442b8b5616641d583990856097442e47db8b861f6a328c68b0ca206ba3edc5cb0fb5216e3c587891ab21854625445d88ba179a427c2231ddd1f6e44b87da908713ec23047e180ae0f823efca4311291f6e75c85cb01623af489687db0c56397411189a08fb7172c1d083ab046602c42d58599084a3ae475e878d0f121f6c6288d670cb2170c1c447db8b960e841d58233016216ac2cc84251d723af43ed86190fc20edc2e18a7707111f6e2e583a1075608cc05885ab0b32109475e8a3110b91ba63c68789029e1894632442f885e299224fc24b093e005c6fd461ba33617968a78288879b01643ff40b5876216c2058c0b50b6a1e343c3807301623af4326864b084637bc028823d1d720ecc8a59151042e088c2e58e5c87130f34770416d80a2025205bc6e91de102d605b8eb2816302dc75c80b1016a05b41c487370bca3b6a1c4c16d016a3ae405b861b0cb23b542e283888c3702c40b680b70e16053c46387df016a087475c85b50b4216641d583a707420e6430d83f5044e327c1f888cb010117962e4838882db02c475c85b5076605b432c85e5229622ac901861b07ea0fc427487128bcb02c475c816d0cb200fc3ac80b50e6e179477f85c90dd3088c73645e58cb200fc38686e882db170c0b64249829e1e343c48cb1195905b605883b31d7202dc2db82490d0e058c3ac8ee70fb605b474e4249816a3ae477285c9079902d60588eb90bca092405880b71d72179401f8659029e1cdc42183b30b6e02d42e087db02da3a8a421ced50b823b6a2f2c0b71d7202c42f280b50fbe170c76a86590c3a1cdc2e38eda8ff70a7c46b47df816e22f4420878b00e61e1c2db86e3058a0a340b68e9a8bcb02d40588eb90bca1ba4386862111563452374c5b700e61e1c3c586e109321af22f2c5b507ea0fc427483b30b6e01cc3c3878b016a1f7c37040b581623ae405b870b016a0a9c46383b30eb2171c77f87370b861276773865917d90a9e01f8613029d02d605a87590b8609262e38162816b3b741d980b482c700fc0a786590dd102d640f8ceb116e3b9c31085c10e6e3bfa058c5b70f0e1e242da80b10e5202dc76f8eb907e20fd42e58c87076633ac2e18eea8163058c42182a709d23ae405b85b70b6a1e343c487870b4216641d583a707420e64296872b158a02c473f8c9d016a45448a585cb0b8608cc7308ed50446049632c898a816b)))) (q (q (ReplayFast.packedGroup 6 0x3b8c136844323121f4437a86f7059e13cc40740799d8a0a9c1d9824902c619dc054814f007e0b6c8a5920305fe1cec39e861503720e841cc832f0f0e0eac6228715046e01dc03c84fd0496016c51a815116810b6e12481630ce20a9c1d98ef11482210416d42ff8492058c33882a70766452c520915110820bfc16d8ef085ff02a40a7803f0c2a085216dc3a1073209240b18677065e02a41538ec50f161e1c74f8415051a1ae469c41638152053c15383b31d8a09242de803707420e6416d8163065e19f475f87371de2127c3e3842f09d210341f941639d8a02a40a7816305b71f8c77641638152053c01f8ec50f0e0eac1d0839905b63bbc30a8163188a08cc43d825b1d1a091464842db8f161e1c0548d39029e0a9c22c83b31d8a1cdc344868b0b42348c66780dd15660502054c2a704921e2c3c483a107320c0c338867d065e02a474f8eef093a02a47628249060619f474f82a70ce23bbc31583a107320cbc3c6878b07561c348e88d310c4e241c64640a9854e0ecc8de82a704920c0c33e86711d8a02a439b8ea30e1a0ecc3c5878708c6126447e86e481533b14315875f0eba0e841cc8249060619f419782a708b202c4039878d0f161e241d58d330c4e189432c8c8f1a3a096c12e81c5010a02a45c882db03a610aa16dc7890f1634dc35987870b4e16643728ce7096e0bfc07482db02f61ff4423462b87420e6412483030cfa0cbc33882a71d8a1e2c3c48eed1dee3a8439b849d9a6e0ecc3c587872312290416288410dca0a2c24c868d14d50c0e75e8ec50eb20c0c175c24504960bac74843039d8a1d641818eff093a087435580b6893b0a9c1d989a08607092415384590d0e1a1476287591de21cdc3c6878907560e6418182931a66189c315825b191d0c0e1538ec50eb2116412483b31de21cdc3438685060612743c5878907560e6436f86270c56096c6388c6f0d1a331236fc78d0f161e246c38cd70d1a35ba24ec0b10f1a01cc3c585ff1de20ecc12485bd1d8a00dc1da83f109d22ae2181cec50eb23bc412480b10f1a1e2436f849d1a66087405b829303850a9e1248ec5054e3acc33a867b0e8e0c0c77687591de11d1e6a38efe86070a9c1248eb30cf63b1434183a107320cbc3c6878b0f121cdc69b8d3306061b7c77c86ef1dc51b7e32c874686070e841cc82491d661a0c197867b054e1e343c483ab074e34cc181887b04b60bbc6478ce70c4e1b7a181c3a1073209247598683065e0a9c33d8ec50f120eac1198c43044602dc3ac8e68854f0924762814f054e19c433d8edb0e6e3b5a153c14f007e3b14124878707560e841cc82a706063b5c30a87371db619dc19789b5188a29041198ca110f6449c10a4303829e09243c58787074e0e841cc86750d060cbc1818eef10de21ec69c82c30d16333a181c3a107320924341832f029e00fc01b8787075606e430a830318890a9e1248ec50fba0a9c7708ee31daa19d40b142a787420e64197803f04923b143c58787054e19d44228eef1de21bbc69c4845829e00fc32c87e38e6e3bda153c2a71dad1f761248ec50d0619dc76b81631db11f461d98ef9108a3a823d2c127167d1e6602491d88dd318342df45a19c8e3b143c385a10b323b5c2968abe89372d7c10a4263991e32443868c8884933ae41248037016201cc2df860d1d79092605880730b7e3b1413180370f0e0e841cc82490e1a00fc0dc861507ca126c1978a6f136a268224dcec504c60924386803f0c2a00dc0dc83e50dd21e1c1d583a10f4a126c3cc47a59d8a1e1c1d583a102c621ec3ccc2331322313c4d046e98372188c01b83ab07420e6412d885d0607100c11b42498c4600dc3c483ab07320c0c374825b0492266c1f28bf5043a2682374c3031d8a098c274862307560e6437480b100e61e343c587890f0e0e841cc86e30fba0b141978c8f1a6626cc0e986590c02462474e46e98c56218c453462b9d8a053c3ac878907560e8432c874710f608cc05b8215131e44f2181cec5029e1d643c6878907420e641228627049634cc1978e790fba0bae00b8e0684c7188c7628037016201cc3c6878907560e6417585bf060618ac3ee825b04c6126c374824907d232ec3138d808493230412446e99d8a1cdc75f42638c460eac1cc82eb0c561f7412d878b00e61e1c37182c50dc2126476280b10b7e0e84119826310ba088c729824503a2092439b87a5109d18ae76282eb016201cc2df83030eb20eac1d0862b046602dc13186e90e6e1e6477f46e98f121ba4628462b9d8a0c0c3ac8623006e1e343c483ab0732126c77f87370c5636041f488c1120e0922315c623006e1e241d583990cb2189c312874710f6096c65683e919750c0e31180370f0e0eac1d08399007e053c0dc861507ca0f9c6b18c610c5608cc65e849b04b621ec0b142eb9d8a0bac1d08399065e1cdc3c489b315710bae1d08399065e3b1405880730f161e243c382eb0dc21f44354829f06063a943f1918a86071d640dc8037016201cc3c385bf07ce34ba175c2eb0fa2169c2cc830309691f8e3c383b3136a1d6452247d187420e641978ec50f0e3bfc3ac89b50f8d0bae75f878b00e61e1c37183a107320cbc31180b10f1216842cc83ab074e1a9c354847305d6096c45282ed02161f8c3e8852d19111f8e4528623016201cc1229127116239d2175c78b00e6) (q (ReplayFast.packedGroup 6 0x23ae186827103a6083246ac3090df106362c3818e82171a0c085829d244e0db40c684b111a9042e34183730216063446ac57b08e1232e27e84609103100c44048c78aa214b2460c22d045e01ca1bac3750afe1b743bd48b58bae495a458c60d08460fba453c4d90e01229623980e09113055409d487b8892199a437d0c1081e42e2431c37b0b0e063242ec54f0ea5213e0fa85c5062e0702050c27301420342423c5790e4e1dda422c4e309be131a3fec72d0e6619cc3aa47e386ea1dda3eec64b0fb7195413a8ace8fa315d403c84d709aa131a3e1c0a90afa131c26a80788f5f172c55183f1078213742bb854b088e01e236fc5750dbd1e6e32c861e8f1b314c3a2478b89f211823c4c1c3062606fa0ffc2b903fe0702336c4530cd91e1e2a980788efb06fc1a781c08ebf1b8c375875d89b21c223a3c5830ef11bde25784708deb15dc2be84708dbf135c0584661861a190a085c3730216197e2c0818e812f103c1f087c3012d190e13b834900e518d60fa85d10c0918ae0fa81be8be306740cf90948bdb014400345af865e04ea2d5c19d033e03822d3c68308d91686224863d04ea19b22ccc4530ccd127e2c08188893b135422ec57d00f110fe2e987670dc110be1d891608857136438344158c1617345e443af896619ec23643ab863622221d3c57f06ea1b743bb43a186ae1d4a1ccc28101a90cde0f385eb116a073a19ac6350cd50c0e567866b0ea617b430582ff97921d52175c15d01bd0b6e2738708859f17140de42a787a61812152c52107e1092633c9218845715342a9846e842b020403e827901a506e62ce815f036f12140b1c0e501c20c549154037806e32920a8c03711a903ce01b8bca818700dc5f940b7806e2d4a058c0370f3502a601b843e813700dc5d0408d806e08aa03cc0370b5d01ce01b83ae807f0cd41c88336806f1e2c3c68073016201e4054867302a20ecc75c80b7006e39ac111881f007e465c77286010bfe07840d6800b07ae36ca01bc079015219cc04680b71d4600dc30781b71dfe03cc77b809b007e3b9443d8e8d048a459a01fc079015219cc07980b71dee3ae40a883b3006e183c67583f507e205441d9808d006e01e430781b71d7216c48e780a90ce603cc05b8ef70cb200fc7518eff09d2118c35d91888137054403c80a90ce6023405b8ea3006e183c0db8eff01e63bdc75c83b3016208740e1829f02c6026c7728659233600fc8a786b70511026e1d3808d00f202a433980b71d72089c6ed80370c1e06dc77f8ea301e63bdc385839910f6198474682ef01862b14122809b02aa17c4052813c82c702c410e8079015219cc05b8eb9037e078401b860f011a06dc77f8ea3074e0e640b18ee510f63a3417782d30cbd058e03c80a90ce603cc05b8ef71d7205441d9865908b902de75c80f3006e1e343c5878907560e840b18233016e06e437782151cd219646318d870c86186420187da842b085405b81b90dde0e9c0468079015219cc1d0816305860eac1198eb90f16088c1518c32842b02dc0dc86ef07420eac0b182331d7203cc046878d0f163a8472a8659198d06e60b181510766023475c881f232e02c4039878d0f1606e472a8e9d044618042ff81e1035a002c1eb8da2837306e475c81510766207c8cb878b0f1a01cc058860103c2053c0b18e5c837305440b183b32336453c8c98e64816f0e9c0468079015219cc1d0816305860eac1198151076600dc30781b71d72207c8cb80f3016201cc3c6878b1df23a9405b8e6d054a0a8c0f08c310c0219647734163874e023401b80790c1e06dc1cc816305de006417841639d7203cc3c6878b02c606e410a86ef049219645188cbe849303cc75e4215811a00dc03c860f036e3b0a0dcc0f3006e01e4307808d036e06e41758ef8837308f40a883b3011a3ae401b80790c1e2b340db91f111b622840798073042a077c0f0801919ca289c32c8ac11595058e0dc8163042b39e4079914482c706e40a883b3006e01e4307808d036e02c4039878d0f16058c7488ee7181e18020dcc87b1d69058e01b80790c1e2b3404681b70b4e166433084b50f5d03ce03c80f3006e108c6f78051006e01e43c3860f0f1a01cc326823d02a20ecc8a94151806e01e43078acd1d65053e11182a48153023401b80790c1e1e243c383a107321ca439585270659023601b80790c1e02c4039922e80f302a404682490b7a1e343c3807300f2193411e80371216108c8a59151043601446f7408d84921e341d08399011a35144d740a981523ae412485bd0f1a1e1c03980790c9a08f401b890b0846053c8a59151042a086c11180511bc9053e1d083ab046609241cc808d1cba1a0c111832f12fd02a675c80a9043a00dc12485bd0f1a1e1c03980790c9a198405881d5037d02a612485bd006e02c43c483ab07420e640a7815109d20fc420182370152310a0a7c14f1d8a1c340a8c037049216f43c6878700e601e4326866110f602c42d585a702a22b0c1e04151806e01e412485bd1216108c05883ab07420e643b28403046e02a461f414f806e09243c380b107560e841cc814f037218542018237188a02a60e18293065d01e61248ec50f161e1c3be83ab07420e6415383b3015200fc0a781630ce219dc19780791dda364477c8ea10372185439e873b235e34e46228e8b046608dc03b887b146a) (ReplayFast.packedGroup 6 0x9a41368bf10f5634a239cc5a90b360e941cb86c90d971c1c5f187048cbb1a743aa463b8b52166c1d283970d961c1c5f18c4c8b17166c1d283970eee0bbc340873089df0ea41cb825a840f074c2cd83a5073e168c1d483970ea61d5438b84a709de081c3bd86db147d15b62d683a90c7619aa27bc029022d039e34e869b01cd13be1d283a90c8e074c51f8206894f166c1cb871708f22f8a1c0c1690225098e33e829d0dba162a0ccc00f002238240b28e2c81df011c0138db68177166c1cb870b03321ddc13186cb0d9202ec0cd819f021e168c1cf870b0ea606840c8819d0b5a0ea45c58a331a5a2ce456a8d2519c21e042a4834501e213242b682fd06be387c39b8e270dfe2b3c694826d0886203a05dc70b0b360e5c3bb86b30ef2168c1cf8753033606440cf84ef09fa13dc1c287830f0202ec093865d01de2e242648115912a221c25340bb8f02066c0cf810f034206440ce8afd13f22ca459b80eb05fa0d7c26484a71c3e222c442873d0f66212c42880bb0229098e0cc82630e16166c1cb87770d661de40d0819d0f460e0439c865d024e27e42218437167618e45994739870a134c18485a3073e1c2c3a987830f0213dc27781a1032206742d683a904ca22742ed88ef159e1be439c880f0df6049c4fc826d16751bee0d0819b140609b45c643818b460e7c38587530f060e142cd83970ef2188c3bb86b30df60e023d1c19b033a2e3c0938b3c8f07066c0ce87a48df706840ce865d024e0d8c4fc8b1f088618ec59d465d8342066c5018443086e2e3431c8b84870b066c0ce819f1496049c52e438187060e041c284f709de066c0c8819d0b5a0ea42698265113a176c47788d1159e1be439b865d171a049c59d42638e16166c1cb81990ef2188c3bb86b30b460e7c3a981a1033606442d683a9033e098c5678783171628cc6968ad51a5634a43c083450612134c13684430df61ecc42b816702251e0e0ce8b388df723c446986f90e6e1972131c70b0b360e5c0cc87770d661de42d1839f0ea6176c13142658f060c2426987df0df5098e31181a1033606440ce819f171628cc6968b3915aa34ac3c085490612134c37d88ed11de182425f8d290c7234642b88437113906662d1839f0e161d4c0d0819b033a16b41d4819f025a1dfc6168b8b146634b459c8ad50ae615243d18ac904ca09b41348261187e34a45f8826319162b3c2fc85fb0c7a34ac6878d1909a600a4220808903312b260ce8b390b460e7c38587531a5a15241a2819b171615cc1b3819f15aa0684519877f032216b41d48ac910ae245c47892110d662e6c6948acf0bb630bc69585f71a1e1104268880e985f168c1cf870b0ea634b40cf8ad509a61bf439b8eb69737064442b88d3033e2b540d08a330b520e9422184bf101e176c26987071a552b260cd8b8b0ae60d9c0cf8ad5034228cc3bf85a9074a064418282fd06120c045f88ce11a5633343d58d2908862e6c3838bcf0d661b4469092111a4a130c5644b9b8bb617f43a48d0f11a2134444e47ab8b5a0ea42fc8ace8f47168c1cf870b0ea6066c0ce812d185a2ce46968345171615cc1b381a114661dfc2d683a90c4619ac694862704da110c131819f15aa0684519819b171606441d4839704b609740428b9b19c2074c5f88027060a02fc3d587a2973703ac17e8b9b02f530b60cd819d0e1a1e963d28b90936b0b9433e82990cfa0b943058767136a17543719215062e30c46168729064e30cc617869f0b7d30ce2ba831709b217540ef801904a212dc03984650b5530c62ea860b0ece0b9433e8c2d064e26d4371869d185e077c12880730b46319a617c5d505ca19f43b386e3242a1364384860b0be616fa616c2e5184719f414e49b5864226d41a9829690bf091442f425f86f2191c12f85d70ef5303e18f829a97eb08840d64b7180a22dc25f9c575096d2fb609a855102c12f8e3bb84150ef52f3e18b86a10e112f2e13c80d489271234249807894a3088c5288218977b08645ddd15b0361285e50b821a90f3242c27e887897730fc422283f2975b15342054bab809a2e8611383f70ffd2d96450880296c7172c8c24b618b0e1dda5a9c54d098e11343e84b4195b2148c584c5bd08e12c1620183ec95c3183c6344adf87d20f8c3d7466186d2070c3308a60893b111433f822b0cfe2f8c24e846e95a711f46e14acd88fe12b42354ac58c1a0fca561c461240a1c4a560c5cf0f3d2afe2ac874c9567452c55b8abc95270ecc8df4a35952628d2558c22915bd03f625080fc95432a84024804f1b7d2a866dc804b1bc12a4e0d0819d24622a4a54bc76706e12a4e0268dcc94ff06840cd83a9072e29fc0554a8d896a043a544c1a1033a48c2540c19d03360e7c1cb85ae94ef06840ce807a94df01640288df094a300045284a558342067403e4a5195c20a2a354c6ff0d5129362e9867b0b7d292602c804d1b9d291639b8bea946b016475445458226151421e41798ae60d9c0bc4a31868a1d12513c67705312826446828c93e306840cf81e1004e011c6ca49c5853e039a4dac68106421caa050c44b014126861598b108687152c2ba8342921713f42314239941203ac4f84235846a0e7411c490787460e6c1858237037512fe13684430e910fe618484d3022a0fe405f44bb897e165425d49038b4a12d2480c4d7096923f6043836302f5))) (q (ReplayFast.packedGroup 6 0x2bf41a2812b00b602ca095c39f075208ec2e281b3076a180a077c19b0342280c0ce8afd073e0ea4347889316ea016c11d81a303662d34013830503d9039e0cd819d15fa0e7c2d18a3117221d5434d847b170d02fe05e819d073e168c0cf814b0eaa02fc07387a2817f168c1cf814b0ea602fc3fe860f0b6a16e43aa86870342067405e812713f203bc59d8443033604b43bf8567070a0c24269816f02f617745978167033a02f409380ef1676159c0cd80bf025a1dfc0d089f908860e142698945025602ec0c8889d122a29040b48ca10c4e086a0bdc1911d921bf427687de82df1bb40d0819d13f22cec22181910bb617fc37e88ef113a059e29c853716620ed459a414b829606840ce80bd024e27e40778b3b088609b40cd80bf025a1dfc0b38567070a02ec0c887830e5a14ec7798efb0cb23ba40b787a30612134c407889d0e8623bc37e416f834206744fc81991b6e00a40138b2f0bfa2c320a5c1a1033a02f409389f901de2cec221826d033602fc096877f02ce159c1c280bb0b520e940c8839f0b46188c3b18913122a18243a485db02de1d4c3c1853b113a134c3d1814b0e1105be1cf85a30c161ff20a5c687121e20c448a8191033a14ec3a2889d067e133459386a1166903be0cd819d017e04b43bf8167034202f409389f90ace0e1405d85ad0752067c3358acf0c46176c08987630f061cb44888915122e14ec7798a4302961e8c3d585f701de2c320a5c1a1033a27e40c8830909a61bf444e8743086e215c59982610c7a2c7a05fc1670342067405e812713f2159c05d85a9074a066c0c885ad075202fc59d866b159e15b431b86390c66044c58f8b330156072c3c18261010e10dc6fc8e090f021d9c20a8e050e0a38043d186f10de6230a05fc167033a02f40938385017616a42cd83a503360e5c0cf816f029602fc3d1863b0e722ca408780eb1c5a1d9c36540bf8c4606840ce812713f22c7c043844304da1e144a2812b0ace0e140c884d302f622744288591106a23443fc8653049e1d2447e80bf0bbe03ac0e7801f0f4105ee0ce81a103360e7c2d1853b0a6e13ac59f8b350ea61d5438b81cb0c8a02ac2438df2829702f4093819d02de2c7c0b381a113f2159c1c2859b073e168c1cb877b0ef2081c35987a309a6052c29d8b3f0eaa1c5c34381cb11aa1b6436d88e5166e2ca43fc80f111f905be0b380bd0ace049c1c2859b033a0e7c2d183a9072e05bc3bd87790d66081c3d184d3029614ec59f87550e2e1a1c0e588d50db2097c36d88e5166e021459487f901e205ea0a5c0bd070a134c18481a1033a049c4fc844304da1e140b3856703220e7c2d183a904ca203c44e85df11de2c3437c86870eaa1e0c0a5833f16d62c9a103c59b072e1dec0d0819d024e27e4221826d0f0a159c1c283a5033606441cf85a30752067c31d87391652043c59b80eb05fa387c2648e230cb2336437f87551c4e32143c1416f8342067409389f908861e142b383850322188c32086470c922ccc04481cb02de1e8c31d873916522cdc07584c9087505be269816e839706741cf85a30a7614dc59f8b35032f1a643aa416f834206744fc844304da1e142d481910b5a22742c888d10ca61d2405f85db0bba00741ec8b2e82cf06840ce80bd024e27e44a2812b070a02ec0cd838306ce05ac0b3836306be04b458f8b290ada18ec59d87a308860fe4013801f23b22c3440a820703a6072c2778e930c821d9c2c540bd833606745c580bd1a5205bc1b38363025a15b4644416f833a2ce40cd8b8b0b5a0ea405e8d290cd62b3c0898d2d068a1524311819f15aa09a469584d306120b240d08a33017606440b7812d0ae61d8c48a8917113a215c21b82611a3218f4644416f8b5a0ea433581a11466066c5c581910ada18e46448d1904c215c421b880e82d315cc3f7414791ce1bf2089c39f0b461d4c20a8754817b067c56a82691a56134c18482c9033a2ce40d08a3303362e2c0c8839f0b460ea4136844302de34b43a98755022602f419e8341028e333461f882d004e2dac5f84113833e2b540d08a3303362e2c0ce836702d6059c1b1835f025a0fe46448ce1094e007401388eb17e102f60b4844304da203c1c781490d622a1405e8165022505a6136816882df09b42698309068a065c0b4c16f02d215120cbc3450a92110c13684d30612203c0b3819684d30b240cf8ad5033a2ce40d08a3303362e2c05d85a9074a06441cf85a30cba09a418282fd06022fc46708ccd0f5618ec694812d088615cc17f87550e0a0eac69686b31a1e1524268869685ff067c56a819d1672064434386a10d3a34846968543099a1e32164c19b017606741cf85ad0b460ea43c2877f0f02364c694812d1a5a1c5c3358acf0c6e0bfa134c8850cba09a40cf8ad5033a2ce40d08a33017616a41d28191073e168c1d4838f059210f43588a85109620c440c8d0f07022fc401387cf1a421e943aa87091a5a176c2fb85490a8207b469481a3088618540608c3f00b608ea1c0c8850cba09a40d08a3301761eac1c084431a5122160cd8b8b033a0d9c1af812d0c76338232ec19d16720e7c2d1833d068a333432e8d2c8703067c56a819d16720684519819b171616a40c8838f05922a14418884b1a1e0eac3d28d210a8613341c0880e90972a1426884f68f4b1a1c34d8d2d0a921d12134c1a11466) (q (ReplayFast.packedGroup 6 0x1fa4098484b8dde128454f484789420e0241ec243227d20d6122913e9063088c3f7482d84522b92299c0570a652076188870890330db40c546098b6e16d43044813801e3f02406c1e518d5059e32c81668cdf0bfc37e86650cdd201e2ca818e8ffb088c3fcc7ef107a464a304c609244e063439947ef80aa08623f2c22704311e3e006804d04421e3a3f0c5c31f5d1f7e3b387328fb701247df47d583ca203469d47cf89fa2ae23e6c27b159d1e3605191a50f191f2e09887eb107d1ece10681ba8f5f19640f38d1f0bd11eae29383f28f4b0b443d1c1e30f431f540d7474380161d0a3cec82916e11e360f282d1039d044608880f68f0b013c54147838b6a16cc3ee463b8c76187a3b1c48f0e930f541df41678c5e059c69d474583ca07a47994743a2d229e239cc2e50dcd1bf62da85b30ece1f6c17f46fb848a326a37cc5930b3a12da379c07317de16a425b46f189f62bc48bd46db83ca078c78a46d382aa0382365c27b050201fa358c34f04651a8e161835101c11a760aa852e8d370c5c3844699862a136c9154697828a04ba343c25103bd19861a381988c670d441a78633073a0d441a780d300f519761f785770a59194e17281de8c8f1cdc389463f8362188431dc8ab100918de8da845e8c6b169425e46338102114403d462b86d201ca1ccc3ff073111761f98bb908b9189e3b387288c1315ec0c445f786ee063a242c48502be03922c8c19f033a037a2c6c27301a5162e11e81de8ae712ac03c4571835e1794403456d86f21de22a4c54f0e99151609d852e8a87109c2bb857d102d15062be842c8a77004c7874539969e1a52299c4fb07bd14c618d87088a070b9414c44f7848a2e7227ac2451a7513be1f98bb90b0610b2276c2c51a1113ae2a5855307e113360f284cc89a713ec3f044cd85b2073c4098aca89930a8c64c44bf8222038a253c10301c511ee290846e88f310641ff83ee88831484148849d07e510fe8cb88372325028e15180a2887b22bc403443b89f22a4a21bc055111a464a202c223177629421fcc2c504d10eae206823d0ca90e662028078871f14b401343858a9e2ba21c1c055158d0e061d98a6a86cb1dfc3e6436380a2285a1afc05510bd0d762e48660868b1ebc1f7433f809a2e5219ec4d106b90cd633a8be4860b00345fa4303861a241a180c00915e909263058248854f170c153420b8b8e140a104c20b0746082217fc60b152d0bf61e98ad285b709bc19a42c98b8a18aa152c5c50c690a4630782a484d319e490a42658cf210fa130c683216d04860cf8120822f0dbc08b425f89be2f3a127c37b16c106361bd818c840f138c1d541ed863a0b6a0f5c4570731072e1b78846836b15641d041998d060a720cbc5cb07810656341829a832315743ce417b86ae05be2aa875282d314cc2c9853082cf2adc408414b8cfa0b9c14c41478cee1ab209fc54f0ea104ae1378258825316e42d983fd0782111c1f741178e4e15e43bc41138b9a1e7a077c4231589039e33b8a10818319d423740bfa3b633e205ec203037d009e0cd819d027e009c71d40bb881e32a2059c2d30c35009e05e80bb0342066c0c8819d073e16b42d183a9070a02fc57e8a030182009c3d1830901661634221843708822e345c28b810cd6039c31e83030c4604b45b4878306ca09841a28c7e8167066c0d080bf140602f41c2819d15fa009c3d1830909a6030429e8191016604b42b2859101de007c0948959150502ce0cd80bf018202f41c280270f46134c0ce8afd0a7a06440598591061204a40d08a0312b203bc00f8a8281df1ecc08b40b3817a009c3d1819b033a02fc57e853d070a02ec2cd839f0b460ea41cb856109ea158c5c48b8501ce2e3405980ef0c7e191408987531de61ddc77487830c2a1b4c2ef8b5d0b7e2d340da823282271d9c2d4859b073e168c25a867f0e62065c23740ef89a6066c2cd839f0b460e5c3bd87790d661b6436980ef0c1e1cc42df87550d0e1a8c46a87e5170d03be2cd85ad084902ce05f819b017a158c5c280e70ac22e242cd839f0b5a168c1cb80b30ef61de43698cdb0c1e11e43aa87308167176c05f819b171a02f41c280270f46134c184819d15fa14f40d08a030176188c2e68113097e1e0c46888c9068a0a4441881470a821a2434586130c2a2e1c5ba8b8301662d72073c5ad075218e433540278182066c05f80bd033a04ac01380e70ac215945c48739025903060cd80bf017606741cf85ad0b460ea43c2877f0f02364c5c6812d17222b3c2538754804f066c05f819d15fa02f41c285a9074a133426484d1170e2e245c08739025a03bc37d814b004e1c1c3848bcf0da21a6c5ba8b790f060cfc18083610329009e07786fb03362e3409581a114060ea41cb85db0bfa2d34013830501821f2c358881911a207ac3a481c50c46189c12d8b688297066c0d08a03033a2bf403183b5170503be2d683a901dd04ae0cd81a1140616b41d4844308822e345c080ef8bee2b3a073c0bd0336067405f8afd0a7a06845018385032216b41d4889d10a61644484881d241a49ec3d980e7171a2b3c3d585f7169a2e0418284f681cf02f40cd819d017e2bf429e81a114060e1405d85a9074a0e7c2d1865704da039c34387550e121c143c185db0b9e1504309861517062d740778b8701662dd418084f7076a2e02059c19b033a) (ReplayFast.packedGroup 6 0x2be6294813c94df32740798019043a29bc74b8ec117a6385252ac1f50ba2077a19bc6ef066d288e1fa83cc906b2dc41c4d133161d03ce07980151d52016453f821d106a383c64e8e730a8a182c1c48e35065a1fbc33f88271462453c2e98aab1d1d0e267078e73074a0e5c176839f07520e24379826917a63a3a41ace151d520164646821d0be220d474b40f39d52166c2d68427072e04ac5378c9b191a03cc6f64a01873e0e5c64743dd8336067409e40f3843a06840cd819d07ba39dc5b882431052219c0798a0113ea288c8bd84e9024e04f471d4a23843a0fd452a8dcd00ce1e72079cb711052219c121819b033a022457c80f316460f7a079c4e90f3a01740798dcc87bb08745118b6718f20f725b3cb0316470fd452a8b669607066c0ce8b23010e2c0a511c1a1144631e61218e7696cf018c6e64a7f873e0ea411b81a1033a01f41fa859b0b5a109453f821d1d7632247544a1d8b360e7c2d18397193d16be63c8a1d01122d9a196c59b073e168c1cb832c8713066c0ce839f072e0e242d74c9f866614bc0134c9d8be23232518cc8d0b9616fa2a2c59b033606741cf85a3072e0cbc2a280268fab090c3ea432d865a28c264dc3b11d51326614f85908c4f19e43134c9383d2079c7284c918b3616b42e6842c991f17c419640f38be203ca646c39f075208ca079c5a90b36066c1cf85ad072e009c079832c991302ec6f64c8784863a22642c11b0922038263fc00115e531f6247849500f131ee33e829886370c6c639c277041931c61b7833298df19dc63d4c6b83e20aac630cc61038131962cf83d898c70acc5c48c630e05051e24b85c7028d318e16e909d18c316dc14c4bcf8d060db45e74c5f85662eea330c2e50cc22cfa62ec579102d194e2eb8652837b0acc0de4c5b8032077c17284bc8e9f1d3c3aa850b0aaa2fd262cc1d903751d76341842b167e097c15a875d0b4d10ae383842b09be11b2459c8af116503063a7885d01821d4a62bc4db09c211b262ac67d22522fbc629c4d90d35314633e8502989f15741ac8754989709f406a4c498152171c52340bd8b8a02f23a8c3530ea123d619088f494d7311482d8a6b21bd311662190f709fe4172621c4fb09f241a2620c2730be92e3e2e581be80eb01d45c74c3f83f606fa61bc27719dd120e1478bf501ba0502060c483018129f61878a7c8c570c2c3154c1b98361fba61ac3b323b130ce8ce805511190b7e16f82ad0531155e06f80e30aae0582618c5c3079e180a617c54b0af201e20fbc25103ee077a098c04f02612dde5bb9049207e13e481e4b7796ee13fc27e9092985b2cb48474bf58d0611ba5c0c4eb170118f6224863d19d9052e1d784b305ce052c06d810e97df19f417285d70dd52f964308a65917e29925f1c13b179f0dcc14e4bcd8b3a12f25ddc68305312e6e2ae8160972b19f43408774971f156c0b04b8d8cee0ad414c835d05352e2e33a846d0b8e2d825c4c1f516210b6e0fa85d105920b6c0ef4b8789c61c025c2c07d0896027410a4b8384ca092413483110b861c225c0c4d508b9189e305862696f3152c26a857500f12d865b083c296a32d443564b7586da0cba5b5c4f90e1d2da6197836d02792d9636f840101520fca5b0c3c50dbe11ba3c3c3c3078213543c34b5d88060f025a9c203134129861608a6090bf02940a147cf80a6217a2b5c3b30f9d0d962b58364922f111c48b4b4f876229021c3c3b3070d11063078440969b2d4c55146a98b821aa254bc5c1152d2cfe33d850288f3183423c4b3da2622c3a59dc315058503de07b84bf05112ce60aa80de947f070c51f81be966f004c79f4b35801e3cb2599c27706ae08da598c1e511512cbe2298c8a897f0a7c25f4b278ba22c9a594c0131e952c9e3078bc8963f48ac2ce8160961b051414f80e495fb080c5884af580263d32354c6710d512bc61698b0e8fef46a43fb48578c1e215a3d5c60f0f552b56168918895a7173c92b4ac9a2a2453c56347ad848a126e3d6829f051620e441d913122a2126c0e647ad8382070c0f0821d0f5a07323c0c1c1038607c4460477f8efe1e04388456d8afe15b255bc27f0cd52ab630681778ba605da54bc6710dfe1a9a469d14f11f20a2c4698712950b18343354a6b89fa43aa52ec16510f1294613e80d2949715fc3b94a438eb220aa51fc29f03c2468a519c2d3134d20f6169883c946314ac0134a17809a3d7a41ac2d110a904c60b281308c77092c10d438f85a220d2198c3970b460e7c198838e835b18ec0d64a118afe1de24acc04f02ca25645294a0989fa280e027816510a2294a27bd1f1226213da4fcc8b70c3925663eb80f8928b183c1f949178b3e165c226852d07d918de2508637155522b632c88ac921f19c448749138c1e495a487c6ff0d59056e0ad821492130b0435581c1043a188439a86af02ea19c42fe8ca6920f091464948fd8d02484a478c39900f214441f648ef8c1e48ba475d1c311d523b61b7877a91d70b4430d872f039d239e35788e58d4e0c5c21548d5a29629048a888410705234e39a829f0d5d23461688aac8e8f0de432487469193218411e914891870b44504489d82ca0d8e1258362842f088c10b489584462bfa3a5c74b0e51224e5b28bcc8f971f2c1464885848634ea42fc40f085d215e29383f08f3b01448ec879c90a7088c1258c9a90a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e00f809a80f3007c03c4073803e01ca0cec053000d066e00f867b07e62ee4238841f0ae5021e1738c2280bf01dc5e5402788be45ea00fc01f09d2009a00fca35003e017c003887f033a067c50c88a51d5d019e003886905f20f82013c3dd004d017e1d98a191d5d017633f8468804f286471d8eaf00aa0ecc00f8a82804b174c012402389f20f7a00fc19d03421d7400f80871b9a008c0048da4804706840cf83d70406011a00fc087003e373411880270b52166c1d281a1033606741cb819f143217c401182f109720172011c5f11432172c11880270b52166c1d281a1033606741cb819f00460cb42eb82ed00bd008e00482390045017e25b805d80be019c076856f00ba27ba11cc5f1004e0e941cb82ed00263692011c19f033a037c070825f0be228642e58023049227d2033c1a1033a2cac02e8a2c80bf08c40d0819b033a067c078860700ba08e2011c19d1432009c1d2819b073e0ea41cb813d0276045c37986e4803f021c02f801f00463692012c60d23fd008e0cf81a1008e004c2f880670b21007e0cd819f004a007c0118a5e80bf373450e805e80cf06cc2e582311cee0d0474b405f8342066c0ce806713e6017c58040678342066c033805d140d0e1e404830486830b4451f433d83c20ce6121917516e10c2627f8a02860f12841c342f9811e28ea177c24b147508c60138e14804b06840cd819f140a00944f5410d85f2073a079c04f1869021e6e6800d1cb100b620784d2804f009c08680f314ee3732013c015021a016c5248027005a0ec400880871b32378c004822115d9021e1d48027002200641cb8259005a043402d8a4901e639640d0819b033a088410c88290f7e021c6cf824314262d6458c80630671021e110859b0342066c2d680af010e0c044ff808f084e140a016c027021a03cc0d083a9072e37c472f801904b239ec1218087002236a2013c02d0336067409e802d1402009a102c5cd11f9043617785f1002a37b4177802d004e0e5c1cf819b033a04f419986810c1e16b400a859b07e610b411886450e52168c6468a770b52004410283d90b660f0c57086a505320b145508019021908c6177802d004e0e5c1cf819b033a04f419986810c1e0fc42df83bb0b550816648879e821b0ea41cf8231074a08140d0810d1d0a367c7288e811b8e088c64980af141504366d2810d039e20448a891e6821b078c0f38e62805b005429582ef00320e7c1cb802d0d06148c2908333053a0b145188dec805b006473b819f033600b424c810f058a14ac0868a891bda067c0cd84990022043c16283b3161e37346d2881500121e62086ca351be6090c58788251021021e0578221142500b600c8e770022369417780190a56067c2d4859b0336021c1628a8d00220ea41cb8259151237b433e81a1073e16b46e68243015e00b450f83d90b9e150c5608a2107d208dc2a2402d83420ea41cb8259033e27b433e83a5078e00b450d820d1419021e17780190a56043417380111bda0ea41cb8259151219f42d4839f0b5a021c1ec85cf1582150c30683e9046e0c1c3f9824b1bad021e1d4839704b22a2433e83a51436083404383c107ce0f8c2e983070496321a183c1a1033616ba043c9fd0b520e940ce839f0752067c2e382370e1203841dd8307010e2c7454d8bbf18ee308403589f0860f06840ce819f142a28ac4fb89ef145e283c03583410a8e00b426883090b1d021e0cd819d033e021c57d8b4b16b6296c5be830706790f9e8ff83e70781286e2e785c30a860f024fec1a1033628a463a808716f5150e1f3879e821b14ac0d0819d24620ea4177839f021a17c4118410d833e16a42cd819b151a0ea41cb801904b214ac0d0819d0a86379c6e38a2507c600440868d9f015e27f450d806b1471289600c81a1033600440868d9f144a02bc5528a3c8a87067c2d4859b0336150c54647f38342066c0ce85450fe62a04612806116412a06043808b1745150e1d483970032096408685431bd928960d0819d164a28940308c288a8706840ce8243164a289461480611b9914ae177859b033606742d185430a560cec29445439d52005417780f3003216b41d483970a8609646f68e7709d206840ce8a7f22f60fd42a280831b9929fe4348a6f994247a2518ce7707130e248f44a1d833a067c1da80e085df0bbc74b475da46203cc53b42ef803239dc17780151bda1d7459e88388ebb39dc50e82ef85de066c0cf82c505a61d740874a1d99320a2250cc19d033e122407049fb89120eba4d3c5d10f3d22368c9800b1119229645284608663012c61a432d8662244c196445f89d204f2177c19d033e038424b8eaf050a0e940cd819d073e0e5c0cf80e10b2211cc14f82c30b96006400a8e771bda117c24c810f058a0bbc1448839107e44c48e789a708c23aec2748249027a0cc222fc45f10fe210414549f595020cc62cd83308ebb12cc7604641848647ca2a2c1a103361514320875d00d627fc0478a128ebb06840cd819d13ea023c4f9464183360674032808900c62bda2a2c50300c62c0a281c1a1033a286403589fa81e729fc0798a6f0bae32342d4859b074a2c8c51882490a8a287433e82e50eba47fc28186e70dc606cc3208c5a946303cc53785d70b6a16dc5184b2394de32342e28a7f049217c42a24a6f81e6005c5374a1d8b36066c0ce85a3143a) (ReplayFast.packedGroup 6 0x1eaa624c223220931067a38fa3015e3fa2617c44d041530a61118f82984b28c483b4c239fda30867f3821f1fc1302e80a90b3094242a25f2d03505a6406a57ec05511db0ecc61a85b090c715fc476403786d600da3a8c751002a218a29cc54d0aea01e207ac3b301e9080e29c828a82a70f5c5fb8afd0406054a5dfcbbb0d06205c2d38b210dd6173c12f4bb98ece31c25dbc575097a16742974ba382ae0c7c09d4a1f943e11b25cacf59044e3f3a5c6cf771f4a3e547d087fd1efd2e2e2278c8a94cb18ec1258a651045194632c83c70b3225dc3284b81903e19648fc45ab8b561fba5bec3c50782111c24947b980e60d140fd81ba867f1ee419f4b598b2e18345ac4b7b8a3a2c125bcc5cb11d52d9e0aa807a96cb01446869133175d2d86685913314912d6e02882168cbf0ddc32f4a1984160efc2ac8c67143223a25acc41f0fb92d367d582231f0121762ac87528e3f1c7c42e428188ae0a0456785cd0cd52d2e1968575080e127259ec5970b4a12da595c3fd00f12c965c3870108fa0f0a1aec60f0a6a2d748ea844706b92c8e0f287a09643066437386e50ba6045a356c3b3103d09361268ab286370b043558a6106361ab2508c6e70dc60dbc5084b1d8b86120a58cc2b111e91f7e12887de9627120403c4b0f8b960acc11c8298960714841e54b019546131c226840a8be319d438f85f095f70b9429f4af78cfe2bce2e3848295bf16cc2dd86ac94af0e4c1cd82ad065d118639a91ab229e189c2748a5708c12b2e20d83ee8faf170c3eb4a278d06120a471c67f090523362e38c0a8fb3475420187b18b6a0fba3bcc3c30eeb16dc236476d856e289a3afc2b316250e26162838881f3059456580f90fb2238a39cc76d05d21d7a398c2b718a114ae46681de874b18cc1614111907214ac922811086f30acc628425ba13a096a1abc16517210c862ba852e852f0da41b9813a84e31f7c1bb813a84b70e9415f807283af0d1462c41d3800230720dec1bd03a60de4556825100e60d243ef81d5037506f614b825b0b66075c0de425b852e0de45ca8aad04b61de450887750b2a0b9439c82c918de1c2212dc37903a6096c13881dd1511074e1bc81d3172a42da0e9c379155a094403982af05360de4556825100e60abc2db832103a60a52190caad04a201cc15781c0852f0de4556826f00e60d5c1a288f7006e2e5414b82e503a61ec43ba877d0b6a1cc212dc32100e6096c556c2dd18d52a962d2926287bb0d1c1ee4aa18aee111403c4a9b8ee615e42bf846a951b138c3824a89856631823ebc57d093903de3eb914f01ed2a062e2924c84730da40e181c1061a08e21aec60f06ba0ed428d83f08c77014431d4a778cf611bc2368509095601e2482c489241216f42db83f1120a0f0a534c5810b0a2d02482c3b508de11ac2de83a88d9f0c44367890494cf19dc2e386ad0416038c14c831d020223c2482c5ef1209297e523807894b71bbc6814a49848a33e2332c27d01990bfe3b3860b05fe1f743328c9491671bbc64b88b30bd5083618c820c9223221c4884a3d87820f0c22284928d471a8c071463f845218fa4f6c13d13da050251cc15511ae004c50f4a3585a60cda518c39d07460b0a517c3f510ad28b684282a321e510f621e81b09457031c03e4a29891233a2512c4b3203d288667980e0943f1a640704a1d82aa2e1250dc5770eca0efc1e284470b6e109c4f5c46d0a1202a20cdc81708d22fd20a5c60d07e219ec115819a810f021c085814a87ef0ec41fb8a448ea30dec4f5413f827e1d4450cc35901c916b630785ac942b01fc0b04a13820e2d0a507c4d70f0109761c8839d04b9034613980d0941b0de43bb4a0b89020f142db8c06940f16dc2374a0589ae01e2500c369047119b613f85fb0cd927fe1408c4093fb0f4c6e149f7802206324fac779155a1dda4f9c911110e129208ac45b0ac204524f8c5b514cd27be18e84e7245527b61b6818e93d7161c0c548f1807648b2460c553114b113403c405f88a2017a415c4e7063a1c12412c7f32112089c7bf47f3844608847d046f78cf61bda3efc34706d601ca3edc4f922f11f468a791ab11f20a2c230868f0e251f0e23e80788f0f47541f38b048f03111c1ec475d87de1ca604d83f08de7183436fc403033d1abe02c8af28d4b11f42728c570b6e0f0a321c48708bd18ae02587da8c0f138c22380788be3119435745af89260f0a05fc221001a02fa2d6c50f07e116ae41487eb025d16a61108f908907122425c41398a4a14fc2418a74810f052c25980870272205a2d1c13d06960cba2cdc40f17ca0f822c8c759048a20aa2c7c14d0ea915ce33c860b0fbd15be2228547879e0f022a2cbb7043105462e183c1080e05422a1c4d5096914ae06f80e1053e11cc53444b9897211b2281c44708a60bfa268c4790a1e01e200fc01f171912e600f8b60893b007c3c34493803e31f2234c01f1701117600f845c88bf007c5c54441803e31221f4c01f185d0f9e00f8b7887bb007c31543a9803e2d921d2c01f0f010e7e00f88f08733007c2204397803e0e621aec01f09250d1600f88c08683007c56f432d803e1b7a17cc01f16990bb600f835c85cf007c24e4239803e190a118c01f0fa1068600f87c2833f007c1a24037803e00da0a8c01f02a1030e00f80c2816f007c05b40b1803e02c2054c01f0151)) (q (ReplayFast.packedGroup 6 0x29f459881518026429a082c3b10766437c08284010b5904161d983b121be041484285cb0c1e43bc0a885750a4e0be4118834109aa150c6448acb068614d433c8ac1049222d47f183d11f3a43b487890a91e82089c0f38b6482a30ecc1d890df020a42141af81cb15c219e40a8857d120606820a8c3b30762251486f4105876643bc0828803100a44c48a881511f3a08a436cc00504311a9e1e2832d078512d61e8807882a30ec41d990df0c1e14d4201857d07e216b405483bf02a21354635801121da134400a8f4121e200647f18c91215104161d883b321be183c87781050a6a100c2be83f10b5a02a41df815118d6004461390ec820b068c1d981cb21de0ec486f835f00063e7411481b1053e1b243408a7511ea0a642ab84db020a2fcc37c8ae086bf072c1d883b309321d5c2bf835f0d4e437c877854321e643d425a8901098e136484283c30b8643b43778d131372237446c88ab232e0efc1fa84031f3a08a451b8ab08d4f19fc1af875703960ec400184990732438c87390e911c6170c2e590e1114e420c3778d1311b2465c2449209139a1c644f2868f16fd0d7e36c835f1226172c33c86dd06be1a9c14f829903960e64364c3b3145a42ea353c6d906be244c2e586d906be183c3b386790766000c35390ef21e24214111879f036243b440188052262454427a8baf18d91a9e1cc835f87620ecc86f848906bd0ea6002800306eb088c5de435f8762072c87386c90db21b741ba871706bd0dd61d883b321be33a482d81cb21ce438c33c85bf0f3e172c2379083101e1ff485c435f8e4a0d764d589b30d1226c20e5c3a90d4e121c0e587170c1627c4364837483970d7c1ae83b10d4e121c2e383a90eae12640a686d921d20dd42ea90a703961c8c85c41cb8ce62fd438c81cb11ca0a6a391c2d314da46721bac35d07620d7c87090e3075215fc872877b10c619641ca8669135d0d7e1ae83b10d4e121c674905b0b8e0ea43398bfd21ca0dd43918ac1134e43a443190a703320d7c85c47238e460f2a353cadf06bb171c30783a90afe19cc1d985bf0db22c0c1ae8f9d0d4e12d21d4caf707512b7e1d8874b8766437a220c5c706b90ea61d883b321be183c10583a904160ec41d990df0c1e0fbc33980a908821d2a353c3b30b8e43bc00184d709b213541de86a715be131c1fa8735053e18fc842494788022caa49fc16512a910e68ae917302610f2621c83c881ab19fc2858c0680cb035462581eb07462f12030c06500c2018c4c14065928e019449f4d038aea15f41f5491f815e247a680c5cb11c533fe2e584828fc719ec24146d58daa1f8a108d1f3103e084455a4cfd88e603da34dc67d053a0a645dc869b0dc52b9e14e8347053117a62bc8b588327064c57385e8991f14546474cf98fba28343bb864f072a32522f4c1e70bd133d630683ee99e707bc0f8807293d70f3c4acc5c3078106a60d4918a83a706fc0e0821d053e074a212c5b70b6a1bd4212895913d611ba37ac5b70de9256627584dd00f11f4e2db89590fa6280a188c48b062106ae11181aa99df137c2d3480f8b6e16cc14e82990e4e314c371475b8eb6203a676c29f058a2eea320c1e50c81339e20687c499c70ec402991d8981f090c0c945c18322215c5cd43118b6e11bc2e0829b0e3e0c42533c2b714cd1b461588c0e88570a8c64e43118d0611b45dd817506221b442154ce1880e0efa66dc4db0a711f2603b87c899b300cc187922a917719642ed83f507fa1e6c33388bb1316476266bc4d7096d33562e59084999f16dc18783150531333600987a6944701ec03e8819843a288a099c0ab002a2064099807c98d316dc2da8c68998f171c2e186fd0b4a2e0a134c76704d2092434f86e2998b13ac26e8cc1884201e265fc60f029932f60f38d0a81f3128407c4cbb80aa01347bb4cb9880622c2658c41f00f102d61d88833016906760ce8b4e995b09140b34ca98ffa412a328c1e90ca1329e20483be994b19648764c9f8806215a64ec22303a6101264cc2d31931326e27480ee985730ac5a84c99a34213c2378c3f50de1325e02c821a9927172c06d82b9245a0f0a648c1e71a19287e50f80e4991f142403c4c8d85462d423d1c00b0f4509ae331826a87d313741f44c8987fa14e2643c54d094614ba213c57d084d31f67b082211f99080e39b820298f30a6c11c8c7a94031714159875f134231ec50081c28f530af43d44b5183d2002c0d7469f8d3e314a09fc54f027d09c61ca8270817f013405f4115898604522c7c5b50b1d12462488b5090970ecc42545ab80aa16aa590c67b16410bfe2e982fe90ef015c43b44ef802e13ba04bc053012d166e029859a98ef01542c8430987620c2262ac2e518a930b60748c2c94130ecc50447d78ade1f5a10bc059042d299e24b8a6689a3146c2684c7580b234fa5f1c32517c5318e1bc8c629823148c482447b8cfe11ea5d7c051175d15be2e1856e85db0b041764147856e051a0fbc5d103ed28061868a008e3f0d3438f4aa18a9a2a82460c4dd118124262e48908921f1bfc33885c10d4e0d4c4874a518dce15fc3714953846a09dc608404388aa010c52840d1930a254c044808f124203444be4c6f80e60d140fe8b8e98d72cf41f34b95972a08841118f6498c315f42bf86548a6f135c22a807886870d0c1fe83c0822b14dc08a4c598846) (q (ReplayFast.packedGroup 6 0x100c1fa8029054e178e1d980031f3a43b411485430cae1f340d689810bc62632153c4d9005204141d982a704ce173c2e68b8b21ee3e7487a90f1149608a43ac89908e970ecc87746a787621d2c234c57d08d2239411544698afa01e425584690fae0f0c2e3868888d315f41f188f4805300a402186a70afa11a446c88dd08020f8c05488f588de23962db8a3c91bb010c353857d08d2236401483bf09ae02a46478a0a91b3135458944698d4e111c22283bf0d4e111422380290086119423487b18b6a0f02353c1050052010c3d885a50b2a135c26a88b50d4e171c2a485b50a6a170c2d984c709560fbc67c8ab7046a20942b6c98f130a262c2b688a48d4f010c01487b109aa1a9c45ac46f0b7a0fca3d8c0430f62218e2da88628c4b27a431289c88f6300a43d883fd0a720fca452c8a5221922ce3868625138d229688087372211224e2d985bb09051ec601480430f620fbc431c5bd090508ee312823a903708d441289851242262c2b68c408f631ec401448118c26262a314c6291f62088484c4629844e30a22b6c1050c4a18a44c8856d12f91e1e0b280af12390d7e1d9898b132226244c2870d0c4a18848904043808600a40f080050766000c37c90ef167a0d7c2e581a104621e1c7ce822707da2b148788ab716c242a40fa81ef21da22ec32c8237069226ba407c27715b50d7e1d990ef03c20d7c84243398df2100c29a83f1015231ac1df4043802a0ecc7f1804306721ed600c90a886730ecc7ce90ef03c2089c19c479f9f3a43bc0f0908504520ce23bdc01900220822021c0290766006400890a90086170c2e582088087100c1d98fe303c22d74021807f043a0ce238cc96b129e049c4ee435f800a000c1af402f805e073238bc2f30a631cdc4d2423b8c522672103c70d135900be8a0881080532b7c01484ab09aa135c4fe871880532b7c01784810b3e164c3bd87170a6204141d890eb21c63cfc25e83430cf6312c3f185c70b8611bc873820707b2152439b8028805f1dec38b853115be0ec4346901f047600bc2e584c705f22a8c5fa840721720d0c1ec84af21d207d416a90a7103628fa017c02f15be1c5c34685310f3e038c18980170d4608243d0c5c3144d1e7e2e386a7079508ee1d8877b15be1a3480f90e30a6204147cd8b01210608a43cf84bd0cbe0ec47cd90e31602420c11490eb0e9a439c39b898f04ee08ec1a780e28f3f0ec400184af0aea43a45fa83cb21722ffc873477b802a00ba392c5cb0fc51c5e007802e8a6300bc00a831909b600bc007922a805324ec01489ba88bf171c33a88e70a9e0f2a017c53115be078408283b121d21a340178bf721c2199422f90e70d120f1c02286dd116606444e246658762438c08290eb0e6a1cdc87385c70cea239a017c68d076200bc7cd8fe121c604148758adf1e7e1994057871712621cdc391c64321cd1c5e56f81050c86081c3a685b70ab20f12387c0af12611b761d890e721d20f5c5c387b48d1b122456f453195be12241d8802f15be3e6c871810521d612ac33d86dd17ee197c87385310e6e1f8c2e5846f2106152411489e5139e263c346827704760d3c4cf46dd876200bc56f8f9b1fc219ec0828f3f0cca02bc103865f8b8e1f8a103c3b121c643ac873873712621524237402f95be04141d8802f095e12cc25590eb21c63f8438b90e70e6e1c3c24483430b3e1d34103434380f21b7439285c307b1081e4e78ce1079e283c0218207139224c41a1808b0cbe266a387cadf020a12bc25584890762438c875871721ce1cdc33d81e100062fdc29887230b66172c237908309d215244e789e50d1a06bc40292030e1e1d5c37182c50f420542391c6dd096a0f0a38bc5c7090e301436e88a5078500be56f802f0e461c5c25884ad0c860ec487490e3020a43ac87387370f3e01e424087250ef62fdc5c3854f0f6b03dc870479f880e0f4426586888ef7120450386dc8e2f0ec487490e3020a43ac56f877b09ae0f5c25e90e10b2615d41e58b870e2d1dee56f88cd15be3004344472387623cfa017c02f0e451c962408ca68e47007456f8105076243ac87190e921c21c6426b83d90b3e101c60288a70e2f439c3a687168e331c6456f46898762438487490e3020a43ac453868921cd1c661d890e121d2438c08290eb0912082c50c88a721ce1c5e39b80f78dde2792017cadf03c20ec487485c30dba30041d882fd1fc2041424c83c7079e109c03c85750b0212c480f84890762438c875800317ea42e416a83cb01ee1d3487387b50e6e00bc4e4808912d11b762408b468d131cdc37789e50e9a15542ac83be8a8b088c19c45438a86277c4dc85e112f1150e2a189710bba25da2a1c5e30bbe26da1afc2230a890d0e1a18089125e1a24498434392ce1a244b441ed82ca257448e808b12a9072e4c5898d0bbe25b2082c1cb01aa04120e5c10506be072c0f68c6911c50d0634b80e483db0ec4082852108ca0be484190e30446041429083b10cfe11940e582f90972170c870908321ce438c0f690e9114e1bbc4e6898d15d2279434783a883db041429083b103da3e6c33f846505f212e42e190e12106438c25580c319c20f1c05483d10cde3cfc8728b0703d2224a0f6c1050a420ec433f84650396149417c84b90b8643842d9908321c615d41af800300b608a45108c5703da040c25e86e3058a) (ReplayFast.packedGroup 6 0x27420a4c1570292258409389d08293055c35983b30d6a1aec0a48c6911c643bc0498011204205941ae896681270ecc7ce8f41019e024c05781271255052638583b3066a125c5338f9d21e242ec0a4828d06e220e48109131003228cc85441578d66252420886bb12860e346268bc90bde082a086c3b3095224443b040b987c6111409683f50766100c4a3847721de3e74086811521da02e40ab9085035a3d040078947076604b422283e3080611dc1fa90ef1f3a0454876810d0172055c84281ad1e820f541148fe3002642a40f2879f08d225b427387c9008d055e23b84c10b96211427783b321de029418040b9825a11141f18403128e11dc1d9811521da04347ce90ef09820fd41d881571e8206b484288450602021407790f110f619644ec89d313c625944ef856506ce1ad42528891111621244f080b9122a05e43b081270e1606444a5430187663d047ce840d085a3f8c0678623015e024c4958929126624bc2b383670d6a27cc90841ad8766000c11481e9160e06b440486590f7e43c418084231fc5055e09683e30806251c23b83b3022a43b41ea80132152004400790211fc603c42e58a3c81e30ecc7ce90ef000642143cf82290bfe22a44a880f112e904560c689468127001400180af01260cfc3e0410d928e0634096844507c6100c4a384770766045408690211f3a43bc1f283f5000a000c87685e306f6150c0ab9085045206b45588659101243c43df842300de3f8c05784ef1e81055e09683e3128e11dc1d990ed06f6055c277c3d51479055e22285e3025a0f8c201894708ee0ecc8768115021a40843ab90ef081a3d040ab90a9003603bc878865913a6259431680f1118a46a46044157876604b422283e30806251c23b8f41108a43b41bd85e3022a04348108f9d07ca005c2778fe30c4a033c32280af20ba16fc2b08143027a1c8446084e502ae038c159836f065d150e1d981e10bfe4214422854307aa3d040f390a9002e13bc31286450c9241742df81df02861c8436a45ff876617fa1bdc12d07c6100c4a38477022a04341d98f9d21de0fd42e583bb0b8e4214879837b0bff07940f48c3921510dee11483b32042001400181ad15621964404880521e21efc455842300e218847f181450e821cdc4f6837120b904361d98f9d088a0634876810d147a172c8428015002200643bd8fe3019e3d043a2891e821b0ecc00183c707aa13947a0810f002a00641628fe3215202bc0f3810c831b170c1e98a3c822b0ecc096844507c6251c23b80a5085a18e4322811521da170c1e985ff09be0f0a08ac0a5031a03a4222842d0c8a18e41d9812d07c6100c200894708ee3f8c3a8837b1f3a43bc1f286650eee1acc35081150b8e27d208ac3b321ee3ac475690ef21e61d3439b89db13ae27842df865b077604544e746a18d660ecc87b8eb11d5a43bc361867121e61d3439b89db13ae27944f0865b0bba04544dd88c1139d19961fa80050766000c3b390f5044e19942df88fd0e4242ec0a0814500e21eec8988af10f6919961d980030b9642143ea87b48c4b0ecc7a08f9d019e1e1c7f145e38c72199a2bfc55308d5158649689250bba24ba26ac9e713aa1aec4d1447788fa11aa208c949129e1ad44a6437187620ecc0b2896312c2257c2b084c30a0211dc441888e86bb31344ab4207876225ec4e489bb082247f445141ed8c4a27820e5c73712d103ae49d80eb134904b60148403025a08745c78824825b0ff4153832d09ae251c0e584b1095e0ed45fa8403020a04b48898fa9218e40b416a873e825b072c608800503da0ff415384d7128e072c25884af076a0cb45fa85810afe04141fa803f040e0d74096886b12fd0d760029025220a2f4c85f412d8c421cdc0969064840f0ff415381cb065a0f2a096c2070259072e1fe82a709ae251c2bf832d080202a41da8403005204141fa83b321de43dc26a81cb0c421cdc87983f50c3e195c562835f121208d20e5c00503d9034615383b5076e135c1fa8029000a0ecc2f184030802251c05480d109aa072c0f6cd411179072e1d990ef020a43dc876857f0c42187c3cd87350e6e195c87890f30c1a2d641b885bb11cd03462f182a7065a100405484d7128e16042bf840307b20ed41db8029020a2fd425784b107962c943a684830b7616f45ac8ad9001e199c0f68235104a072c0688fe483db00fc3be81bf15ae1b5c1ae902920ca07b47f545e3854e135c1ec83b707620ecc86f87e307620ed419683b321be041433283cb157e1b7226ac21d171e18a2153c2a709aa154c03c85e30d42100c1d883b321be233425786888d430a9c24482a70776154c20585e309aa01e41fa80290d9a1a9c35046cd876643b423485430f9a06fa353c3b321de3e7411390ed0afe00a4002800304be1b3491c8b59046a22ec87846a18416229a2f1c2a707620ecc2f184030912437a2f1c2a70aa6135403c857f07760f9c08283b3091243dc8778f9d044e178c11a898913221c344c7897f069a1d4a2f1c0290efa06fc0e08237074609ec30182670b9e1a8442642a79b860a9c1d883b321be0f0c2db85c708de1a242558538854f0a9c20184010bc622d42918cdb1441178e6e184010806131c1fa85e30a7211742da83c288d30ecc23445e380520ecc26c8469a1de178c84242a7898e0ecc23486a7210a15f44a384d90e96)))) (q (q (ReplayFast.packedGroup 6 0x2a8c841806f078e135c1e984e3066a169c87090e7217207a464682a3100615c445082c50bd6022637790e90cf647ba037c3b10766437c23e802b077a16dc2e385c308da12ac344405d821a11c2015c3b1076601bc86f806f076200ac1e590e700ba0414014816b21c643ac39b808921721a0c5fa822b076a1d3415389bb13b625ec4e48431089e158c4f085e1040e438431181ed1862099c3638a4a811301bc1d8805d020a43ac871802900560f2c87380890e6e01bc1fa83b10856420c1458b8f106e08743c8408980de0ec414f82a32472420a02ec127005701bc1d8805d1fc203442a687650a321494875808f217203b4873802b0316101c22890e30a923e6c39b89c9126202bc04580891e7e266c4b480110bed00ae1d8806f01da439c068852521d61534014832d08ca438c2a482a70e6e113c22889bb13c225ec01585e11e7e2fdc87040ed80de0ec404790b90d062bca047c06f07621c8c03783b101a2149487583f50006023c196846521c60a9c2638737080e420c7cd82a30c7d023e047806f07621224236867b21d20b5417d901e811f03b4047867b181903b603783b100060cb423290e3054e131c20390831f3608a4571820b21cd023e03783b121d20344292808f049e064406883b100de0cd4873851900ba02c417e84e321c21bbc50984d4811f0ec403780d1066a439c28c805d0eca3f840d6819101620bf427183d509ca438404786ef01d906b61d8806f203e0ec403780d1066a439c28c819100220f1c0588f3f07a6438419b826c81a3017403783b11fc2416c06881ad076e0ed42d390b9024e0cd447187e309d2439c87590e90476407c17d828d1076480c32390e285f70ec4169826d8032429a11dc00502ca0b543e541ad81a20646244877881a301bc1d8805d1fc204140b590e321d60344153859f0b2e114429783cb0e9a439c01587371e7e24c44e480890022127c4b440d180de0ec408290eb21c6416c02e8fe1089a135c19680d107ae3cfc1e590e70e6e064420485591f36033c38741918762041487590e321ce1cdc03c874d0b0212c44b48165203d05ae02e806f088a109a0abc127091215342bb824681db03b44ea408f80ba24e449a816b011e24640ab893681db03b44b3405d80de0ec41d990df091206b43bc806f076206b4226823b07a601748758015203e064485c90e3024e005c321846d214e439c2a4867b05a21c5a02ec0c300b908ee03783b1035a08ec19a90e6847701bc1d890e1078e064485c81ad0762003c00b846d1e7e429c33d8a3521d1072e2a6857e835b00540d6819100de0ec485c41ad8322041403783b121c643ac24481cb054e06b400b86430b2612bc85382f321ce1d3487482d30a61072e617806f0762167c2268451005606d60078f3e835b0cb426b846f0cf612f20c8c507076206b40c8806f001e3cfc22681b50d0608ac617802b87620414875802921c6439c3a6873700550646341822b0322062a0d6c1ad0396041428341cb8b2e1a0c115806f0a5e4822015c931137600ac4bd41b588a206b62838191854e12241968bf48317205c2d385190f8505e60558015179e062a0b5c935011224e20abc4510b19052642c8872825b19644cb410d88fa323a078c1b50ea60d4c54c40b99ffa1cdc7fd4093869e08da037c12d012601bc5a0840107fa100c0938489191e1a94510406f88060ecc8778f9d044e02e41d990ef07fa024c1fa80f121761b6441088b70c4201bc879873721ee146c3d5894720ba306c364868f0d16211424989cc80df100c1d98f9d0172125c2e380f1217613a47588ead21de0fd40028003021a4174293851d21ee251c39d873f0e7a130410c88291042209c3df88b7229e23e4469806f0c3e0a2c38a8671088609b417d83610eb643d2086c00500061fbc60d8829053e1efc038814501c903c61d983f508060ff487780b907663e740028003043220a441087bf116e01c4310814514ce43cc39b90f70a36124c072829f05660ea484240b988060ecc7ce90ef01260fd40028227017203c482e87ab158a0fcc87b90f10b6a16f408690bb17c604f40a08219104222dc310861f0e6e195c45990f302920d7c4e588f7047505262c389f4821b024c1d980f120ba2b1487887ab21ee43bc2018f9d044e0fd400282191042209c45b914f0c421e6c14587350e6e43b414f90f30d5243d48ce8aab2152006481040f1876643bc2018f9d044e0fd409180f121ee1fbc41088b70c421cdc879849714ce082c01f8909046a25fa078c093128902e61d98f9d044e0014001814500e21efc4148218812704b41fa80050766000c1f180b9083e16142108403024e43bc7ce90f11fc6024c82e813d028a089c575863a8127100c05c85930246024c435816106a20d2c54c882512fd024e1d980b9084204b41f181271fc643bc20185850b26111420683f5021a43dc049801101e2408424b81650e9a072c87940f182460ecc5fb90ed14420044009803b204242a426380f081270ecc7f18f9d1e82033c04980af1235049e244846a821b0f8c05c85830b0a1c6421083b3021a3f8c37a88e2821b1c2c20180b9084216142c1841f0b2a157c2c983e507c61114206812d07ea0524093893d129205940b5810c824f0ec41d9812712c6258429e8501111e221c25284c50986256c1da895e824f05940b58127021a) (q (ReplayFast.packedGroup 6 0x144403c812d21e61cdc067874d077e1f648ea89fd0c0e135c3a385b30b6e43b44f286e10dde43d2096c5c7091a4752067c13f076643bc87b804321e61d3439b899a811704fc1d9802b07e2183487890ef160a10340218005011643b455e91d71189022e582802b09962872017c13f0766010c015905d005e2c141f8840d21de16d4306860f23aa43c487b915d104622fc317816f0cae022c067808913360d24914402f827e0ecc015802f116218343798535210a43bc2bb812d0136171c2e190ed0bfe06242d081ed12e625dc309861712f60e144b641ed807a07541044189827e0ecc7f1905d008625bc3bd9021031224fa096c02f0c1a14d42bb828c805f04fc1d98043005643c401783c121de16d42e1853521da199c2bb842d014e04b2017c13f076643c482e802f027e0ecc7f184e9008600ac002843922ba408441480110fd61a5c10a402f89d204fc1d98043002e003c00a90a91e8240840f685950a360f6487b802f071e31dc0f190bb21ea280484241ed878e04fc1d9804321de1ebc87685c307a6297a09fc203005633d401584891546080c3ec8825046a0fb40f6806b06b630141df813f0b3215b2101c02b031601720d6c67b14ee1454237417b961230f20b7c043005618bc31886130e1a26f20b5c60d07d6034620c8cb0819f0d340b7408b805626a430b861312fe05ec4d940898056033c04486150c3226fa044c02b1386185c4f0405d80d6122405483be80870344044808b00ba010c311802b02d6062c1df83c50b6a16dc236846f0152135c6818537191e14d41e88acb103505261df83c5088e1092068c16b0762034479f81490112420c04580430c4600ac1ad806b077e4384014865082d7122404541498762438a044c0890115043620d8cc0819f00ac4c788111305022e1d9808b0086092c60a408b8766033c021406b89121dd41e2406180c2249c48d806b124102260158b6280bb00ac021862300ba19b413f89590cd1017602186230056022401580430c460524346802b0086188c0a4845300ba022c2cc8b2f0cd6132c5c786cb02d6043423885bd07e105ae1d990a921de3e747a090850452078c4b640cf848a42a2045c3e707da15f421688d9002a335a02ec0430c4600ac02e808b08a605241f380170d1a15041f6408b8086188c0158089877e05ac346405d8056010c311808b011205ac0a483b908a6005c009875d199a2cbc2de8b8f00fe0174067416b878216d42e1887b07dd022601580890056010c311868d02930f142e185988117010c31183b1076619b4045819121bd022e0218623005609fc0458bd507dd022e01580430c4619b40cb827f076216d45428b5d17aa19a42188457104a08d42ed85f9131a24844c18987130a2604267808b0ad2104c0a483c880df137426b85a6808700ac037816b04da010c11e81ad031618341df83c50b6616dc237846d0a2a135c054807908a6193a0d6c043076643bc0158aa3210a088c7a0860d11620fbc20c80cf23aa170c8768b07100a454436c40cf876643bc84282231e823f8c7ce8235019e02bc4904043892e00ac1d98043035a215c0f6905d21de43cc85d83b3005622c430687fd210a33543ae8196835b0ecc0d6848921e506b6244804308e60ecc87790bb21ee1cdc2158203210a335414f86f3247212543a689b3101e070a021c02b116208f41d98489091e12540d68fe31e8243bc879829121ee1d3439b823b091e1224306802b1162010c07bc5c30eba0f02021c0f70cfa314432982e504be010c37340f7876643b487990f50e0203da148c3b321e61834015810516322e0c5cc88fd0b1e43d438090ed0b961bbc84289c113ca29e40f4861310062284672426d82d601bc1d990f109123d1c1d990f10c86440401583b321e2062c551908b03da4424452874d04da10ac860426d80562a8c845826d076643c42d38bf50052135c4bd8c8f03d20f3c87d426d80560efc1d9848921e107b6015829082d701bc01583b303da43c45f4802b076643c40b583d1191e0fb401583b321e2323c50580a9024d07b60f6806f00561834136816b054e0f4464783eb141632c2153c02b17d109b6306802b04da0fc401583bf035a183426585e907de1064249428d8056124c1df426d835a00ac1d984cb07aa0f4413685c721de43cc14685e900f2153c28790f70e6e00f44bd428d80562a52136c3d1035a00ac458860d047a0f1413683eb083e2df2136c3e9013619520d6c02b11620ecc2ea81ac8477090c8544207991e0fc20f6c02b099601bc1d9801303da43c487d90af02d60794845819715460f442408c8f00f2090c7f4842107d907b6009802b076622c407681ada152090c7f140ed82d603b20c5c509141505ae23e874881db18341f783f10832323a037c3b10766437c037848901a30ec41d990df0056301487384cb21c22a8c1df83c521060f541e885b721c611bc23680c3005243ac2a480130e6e429c0f2897a80df00ac03780898d1a0efa037c02b00de1a341ad406f8762439479f806f00560f64870859f08a60224082802921c61a34551908303d225dc4b986130c2e25ec1d0896c81130ec48728f3f21c20f1c3468088811f16ec2de864e81130ec401583b321be0cd487380031546169c84190b903d2323415188030ae2228416285eb0dda0222037c3b10766437c015800308fa) (ReplayFast.packedGroup 6 0xc8f843b180064762003c003000d0ea60018ae48743000c8d7438d8dda1a421bdc00315050c8600181e519a105be829906d201a05bc79342fb80b20a3611184f52266472a13ac22304862d6c8ad8afe806300c4825422b892e0d6a018c03120cd02ce059827480630edc81d8031064208ac146800320b62904420837b06be0bec79584c91e410dee82c84c920e508ae82d822b20d2000c10583c720be079452086ad233646a444c91ab039e17ac35c8d06845741a417d822a86430edc018845902d240ec82d832104ea0dec791838d000629048d48cb507610e360f2905e86f7000c00e81e3041241a427c820307422aba1aec7db151610ea13ac6770b8e125c13a8147056e12443d48706864300c481d83b720b60d74190435f87522fda1aed0690406000c8cd91ab09f22abc35d8d06864341a4115c43b08e62fdc79140b384160f5c13a4031a07600c4059822b05190bee1bd8202845740ec1db803120ba06be34184892412169c5db84ad096214bc2cf822b0aa20efc56883d881670edc81d803106424172018c00306be0bec018906b01664142018c03118020f5c79140318006078c0058c0109120f1c52087b7101600c425f81ae85f70d74828835905f63c921afc7a120b90c8624383350796117c190435d8cea2c72146c35d06be0e340f28c9900220a321c6c0030166414a1afd06d06be415a1aec00323e244c41ae8f2105a60e321aec00b06b90ef61d98f268773453c09243b7a0ce0d8482d43b38006290440581e30016080c47081ae8763004480443a988e610ea1d0c6b70d7630644538c12871b46c47934385800646521bdc2d3209d0dc614f8b2286cf3f0c0078f2286bb417c832835d209d02ce15180b286c3087c830428da0a6401c0f2828c86bf0b4c0f2821a86bb0b4c15181e50ae10d660f1835385a6086a1a8c29f0f450d36160820b245a0dfa19fc5d70dce294400c8b3d19ae127219bc2c1041601141bf432d8006291439b83f5150e1a52180c67d161e1d7a17dc3d704150bbe00181e31482086c40582c516a20a7c63d42a780062b520b7c2a302dd0a460018a40851b0b6410d427f858a086a13ac1470eda0adc24b80e3020227ba139c1e1043509b6001821b0e5e186a11dc39b20ed086e0018a7a8407000c0f18a7a83f317140b341ed902e169c0cc8bbf0af2045c3b38cf083d7000c30d41cd94aa00dc16441c98aa214ba0b3c2b302cd062600188ea82df002c3d24167977608e40ca413f80060722092c003233504161ea84b481d7174c3b3826509be018a067c24b0006225a066c221001a1f52050c2d305a240c204fc5751409022e2d1814281130e541ce832e80db0d1c1974061800647ca021cf3905a23c72017c4f909fe4142015c00305dd00a62f9869e800b000c3e8919a80070184244802f00560ec4551908321c60ea40218005053e086c030800317ea169c341829b0e3e2eec162802f0762438c274849900da43ac01490e91046209c46d88f90d7e191c376817521cd01b603081051875000e01783b121c642e40158aa3210601b401783b121ce0a8c001840480db190c030402980c200bc02183b100da289404490a7005207e485c402994ce00bc1d88089214e01b408290eb21c600a403090e70e6e022c4bd809f0912018204fc02f00560ec455183c52106170c0f290e081171d342a4848117e9022601783b100da041487590e300c212ac51284af096600a42eb8089167e198462d82e50c86004c00b874f21ce1a642fb873701d625a2044c0610cf62bcc01783b12172438c030802b21ce2d8c215908280db0184015806a80c71b8440e86ea80c32b7c017c06300c209bc09f83b3005e3e7402190ef046a024c3fa92391046078489881cd03aa42a2030c13f076600bc7ce802b00da0184044808b0aba0d6442b8752811304fc1d98063005643bc044863d04ea0fbc3068a8513d619a2030c02b00c1022e1ac8b9a80db04fc1d9802b00c600bc05082731f3a0fbc30690ef21e2089c03684cb21da19a4092406d800602b4002813f076600bc7ce802b00c60284877822700861fd441487bf00da05141f7860f07da09cc66f81eb019a167c2cb8089013e14b438f813a80c704fc1d9802f1f3a010c031897d044e43ba031c02b0116132c021802f019e248c015813f076600bc04580431f3a2654031894106aa27ac2658f41015e3f8c45890ef1916265c30985c11335033e5e58455032e08d2045c13f076643bc09f83b3005e3e74021802b0116265c0679085045208d44be40cf988e065a045c13f076643b40158043132a00bc30b861312fa266c599823512de48e455185df04be2662017c13f0766010c017847921e243bc04581670a6a16d45ae83cf08a6033a0b3c08b027e0ecc01790ef08f243c402184490ade033e6528996811704fc1d9802f21de11e487880430056022c3078535033e103431e856f210a43b40b385ff0cb242a40ea8976811704fc1d9802f21de11e487880cf16ba0f3c48b845308aa43b404592310cb204dc4d740cf876604fc87b802f21de11e4878859f0b6a171c2e1853521e61d3487685a1157500be09f83b3005600bc42b90f701161474288807921de04b4879874d019e1cdc0b784dd09be0f044dd89e50b6a170c29a90ed0b4217744f0416f827e0ecc017808b0a3a43bc015885721ee))) (q (ReplayFast.packedGroup 6 0x18e612184de8c63015410844239162108c17f42698ba609a2317cfaf0cfe18bc7d74371858a0dc2317c521241118b61d8882923d106960d2813e8c4b31f42988f128bdb0a7c2f6461b834a0d4a1b0c24316b5032e2f5800b001a00040658361001e32e413fcf4504fe3d1a1b0c00f1e0d032e2f5800b06c2186c0658f0f0a8b3d0c0f285451e89032e1b0860f019503660f285448197100c1f885ad0a3604141df80d90196124a06cc403077e48c403f80d912a6011a30dc60f01351866111835286c317ac006836102463d7430c853d1f3d186665f860f17322e3221fc43f0361184e88182230c25026e201853507e2170c04d83c08c2f42fc111850e8c2712a47f545f785462ef2287c4a91fa50d861b0850f0bee00340058f070c263e7c007853d1eb9185612280608c27173c5fb8fa708e6211c0088f6a8bff003c7a145f78a1e17dc0918cba8bef23b41b045f3848602fa2f7c223156a0f9a2f6c2c505990a367a2828d1e8517862ef85e08bd701541bd45e18b66220420187290a69177e2d9888123aa14d40948cc48ac343447cc80cd1fad0d861cc85df1f3a012c1b090ed044203342b08fe286c30e642ef83610b9e173487890f51f3a088452485e110422f9c7a045e184422924122882322622e7400890208bbf0d84287c5b30c1e100c1f883ef0a362df2240c2450a1d104e290860f03350d861cc841306c109d686982751e790d861b0839921da09142408fe3001e143c7a0436186c20e64209c4131fc6015487782230ac3003c2988f408827170c48988ef21ea20f485d436186c20e6420990f0890307942a290ee882714f47f1836719723e721b3c1e50a8105ae1dd848102d50d861cc90ec86a715845b84203800a0c841db903b20be14f41b085bb04060d9c16983b3209d0c8682d80b50bb60014190835320d2311420945918bb641721b0d0670ba6418a1a9c5df20cd02d600283610bd20d842f08005016a40ec0f2904f20c6174c1a99066840714f4101836686c30c8482d80052096175c1b09066864340ec19085e0816b00142c880b50bd3412c2ea9062816b00142c885df000a40ec1db8623016a17622c8c3b7000a164481d45e383c632d22f0c3b720bd177e2eb904a8b23417c2dd853d07660d9a1dbc0050ba2416c2ed83b72096173c83385cd20d2311483180590b210ede00285cf076d17761d888288bb7224c00245c18442101219fc5c30ce20cfa107c20f03bd16c63828c4d062e0a6219fc6ff067d02d682d805900263c8c05a905a8a1719e4244846d241212bc255850b0186041467045a388be417a2d0c7272411166600582108b1f12846834005800a416c81d805900260dec0058f228b1b00247b8457f801a0dea2b8c4f901e906a6148837b194206a410c456f876220fa2b6c24b09bd15960098f2289e310c41484311856e0c4221dc23d09bd0e1610c8d110c8d05de27c87db15260fd4239835a829f088c02c8404800b001482540a38b8e05da018c00b06f500162b78031000a40ec0f283e7232e413c832814f20c100162b78031000a4104836838520a500c6051856f20b600c4002867109e211640b485c720be40ec09285650ada41a427c843b08e6234a2b6c53d102515960f2803f041241a427c8bf089e32f442b6435f91420f221a8c66f077d0bbe2e38497056e1c74073427f844604fa051c0a320b907261a8905e82df19ec2449209075e11b450f84af0391028e177827f000a05bc81d80a300220d42051d06d20a604948a78011014640320b7c03105de09fc002903b13f605bc1a8d04f20ca1e3480442ef8cbe00c213fd03b14ce4174002803105de417c0f2905b06a20d7c13f83bd8cfa07b457384ab0d350d7e29e800f1f8d0d4617d906080c715e403142ef8062001433e83bd03ca0bbc1f39197043633b40d542ef85de3ca20e3c2c506a1001600285650ade416c01885710afe01641f3812505220f948cb914f1942071c27c835f0fb613c41c2817120dd13c682a88951e41071e838905920e6053c10b81c709e115fe2b8855d8456125c487885d152d00162b2856f20b600c42b8845916ee40e42b890490aba0014822455da072170c338855d07ea08aa2b8c5c3049215b681d82911942418c2b690608adf00c481d867d05220ecc65091e906cd15b612282168acb159401845678cfa284414e45658b861f8c82e45638b861f8a2b0cca10521157e16882028abb45ec43291ab1766234a2a4c2230a8721f41f2421184461012001c003042115060018cf68a7b000c3204531800620ba0d4c003035114b600187d28a4b000c8b5424d80060932287c003172d141e0018c2a833b000c0ce450180062b7227bc003174913d60018b8089df000c5bc44e780062ae2271c00314b5137e0019152817f000c05f40678006019a26ec00314751356001888c899f000c3cc44c9800630ca262c0031405130600188d0897f000c46144b580062352259c00309ed12a6001879c894b000c438449d80061e12246c0031059121e001880c88ef000c429446980061e3a21bc003086d117e001874288af000c37d444980062912223c00317d5110e0018ab28863000c2f6442780062a7a212c00319d5104e00187c68823000c419440580062bb21f6c0030f250fae001879687d3000c52943e78006207a1f2c00322950f8e00185b08793) (q (ReplayFast.packedGroup 6 0x407a21fc889038f02645b340cb805a003c065800b1e72170c102800f034b002c00081a51e8d032e5ef8071019600b400781c708363cea0e3cbdf038e3cfa20dc41b06f510de00a901e8837078c00142e78a3e060c09e41c988e61fea065c1c9019600b4173827f8016003c7a041c980e202d40e4827e85a717743f7427f80e202d402a821121c5032e20d814d01950996151843e8197116403880b5005a032c20d800b05a60992065c41b001601c405a802d036a002c02a85c3040a032c13f41a5834a185220dc07115fa02d21f9c211220109960078f3a805b00b40a6826487a708f403043b991c63d021d5cf4b04923d1a1b0c24306c10bfe36d85411e09099603882ff04c90e2658e90f086232c7487742ff80a218b2132cbdf1fc1093623986d2805b0c447e98071005a02d417f831100160e241d58265048601c479c84cb17ee0fd420384970926147c400832318ea23a4437862704990eae0068f9486230bfc038802d016a0c4429f832b075600347ae43ab97ae222428f8a12871b222428f8b4285ff2f7c17f4311805a01c418880b48713186486642ff80e20bfc7f04311871214fa17fc071005a02d485c8a75053e014417dcbbd05df088c87142d39e72032c85d40d985fe0efa016c0d900e200b47f08057006100b606c82d31e1e036401682e7001a19fc7f28f5d0912120c285846d0b8e3fb424c8feb002213347dc42b787960cd418880e7056e17c2169c0d900e207247f0420985a607aa06cc20901b200b4173800b0a890366016807105ce036424480d50cfe482428b8105077e0fd42748a7f22f50b9e33f8b1c8413013c316402d841200b47f1414d800206a2016c209005a002c1738f0e828f1a040a382ef0eda082c367814c85cf0824016838d09f6032c7f281e51fce087c17d8fed1fd2182c2e9876705cd032e26580cb17ed0e3610480711fc10d8630d8060860b182c12480a317062a9466342e7800210bc1d5806085071d9c33c860b0ae609d6395854f0ea9099629e90bc849b431410f90be846b3eb43c68f6c81b3438406c90e2841300b400086388227182c08941cf871a0992016c49d005a3f8a053c3b1102a029a0e4c05706f500b65ef8071005a3f8208ac05911d900b6016804f00e22ed40278c35105220541b08885223500b6038804f000e21a461a8115005a170c0278c35105207242e68bd1040a184c21b861683930d84880411590520d8487140a783ca029a066cca30535032e23986f0814f073c2f6852480e30e64038409d8b860f4c5ae407180e2033484240718196327c06585270f56215c17381c9081a3164066811500e23ecc7d78cad1f6101c606680cb0a4e1eac42b82e7022a072462c841b0cce08d431481c5001e0824026800d0f56108442b89470a4e0fd420d8493014e029404e8283028604f405b8145023e01c407187bd15dd045606587ab10ae0724210811481970e6406580cd20b907261cc80cd0196072464f905c839303340e487ab10ae149c173824d04ea0c1400882a71f750c167b0804d0c4909d606681c9049a149c3d5885705ce183c12185f31f622d6c41191311a762bc431787e115a63ed2126c5270f56215c17381070c1e15847eb8f990b862b4c11090d904ea20d400882d917c9072606580cd07323f142f98f78825b078c005800306f503360668c9f07720334096860f0bc2053420183f10a3614d412683f3001e123c00a8b7d1e460d6c0e485b707650936307840307e2146c2f0814d0a6a10342d6809b20be3f0c832906103ca0934831847909a2124c1df83c709ae181c13284e320cd0336066812d060a40ec7bf8c59082a0134845907b002a0914807845b09810c160668f7f019a3f2c066844308ae090c182845b904a19241688c7e88af041c83d4443819a0ee6096903a860b0134316418d87720a2a066c30510ae03343d58421128e103462c81db1f463e841228443031a3e7a20ac5270f560cac42f41c794ea071c29f4305825a076c7bb421380223d520edc04d0afd041e29387ab0c1e041c18240cd819a076c006882506a63d720edc1db104a12a47ae41db904a084c008804d03b63ee41688457090e2b8c7f48fe5082a3faa109c04d03b614c478741db809a088426782431052084a066c60f019a1eac29381db060a3e54412800d0a1d076e3d5840d020e00440ed40cd825a183c7bb8fc3209e01243408221019a417c089813f20c5108e024837a860b1a0419583050b061cca182c53f06562d0c0a141db9e723f4c7ca81e3015e090c18281db02d9041e293853f0656041c0a1402b80a200aa096c63d08460fcc2ca85a50b3a137414281230c1e100c29a812d0926003c5c2809d077e057422d8a1488471374065842300021924168882510a9108e26e80550c7a032c3078c35099220a4847912f0cf22b04211908a8c7b032c31e80010c723f2a31ec0cb0c7919267bf900f00120044796463d9f96013c61a882923cd012e025804f1eb11376065907b0c92032c26e863d210e32e4845800f0c7e3cb231ec0cb1efe012c0078f2d0bbf00241bd44dd8196183c31e908b1732177c7bf800f00963cb4004824509b9192606586459f96190653782908c7f079c30a463d8c1e17345cc907a87e7183c31e83ef07e6146c1cb463d884204341cb85ac88b7139411983a30d450d06239845b0681) (ReplayFast.packedGroup 6 0x13c40058f451e8e08ac11180ba82b33cfc005833921ca056487142a380260fe413282fb0b86006423d8623049218ac24682a300163d1410f83aa85470a8c0288ce3107e2f0c6248bbc891b440c10f910e88f7014423d800b091911ee0288ce3105218ec884910105460dd217dc05121ce3cfc151800b05f5110610f8f4487f309941fc805108820ce423d800b002612367a48f450546088c60e447b8672014400983b1101220a458590f9220632347a24441833a002c00985a287f34384871805104460534872833921ce0a8c2838b3681770fd405d43398baa2f42132c3391f9609947f581db08823d721c3cca109a109961328f5d00263c3c00584031fce215c3188fc284cb0034110826486730e1c19c8441164e421c65f85c70baa422c24b85ed07890ce623d8399210a4234028860f0136100c29a8019210e215c1f8840d201e0ce481d84e902ca227442587cb21160fe4847447b9efe004c796848d08f640ea246cf7f0012127223dc8570bba13520b5c6450a4205ac23d4387870e004c24645f791ae138459c45a39e8e19447a2448d964e014465f84410baa168c110848d082220244148b07175e43ea2d1c05100623c1a246c4dd1e8d0e1e009848d070d13561fa83a8891b0144307809b0c5e1fcc26a85f720ca28bc24644d58cb60994881438780a2135432d83870806215c2d18f22870f088c028862f0bee0e1a32dc0510ffa20c47a48411105113560288f4509aa440a1c3c05121fa3d247d281e908220e1a328c223029912367d28f49091a440a024c40f0091192629387ab027a16144f646458baa2fea31ec2fd068518e6006800b1e1118be006800b1e0d18b63ab86c111b60f22315d01f2056087c81246258446307c0d5462184461882223c223088d186e1108fb6821b146c086461780ae0dc230ac05906b90d2e1a5907685a701541694613864200142ea90428c0f0cbc1a3823a89a3013426845ff89fa015452145c1809a170223bc4770c0517ce4a383ee81fb13f407e44578496115a2f8d08f043e42222f6c3f52112209421245e985ee42222eec857080620922eccb1d02de06ba2a3c4070a8d012e025862b1ee10e5e2e78602815f16742ca852880930124057417b89d21f3a084c52302aa2b3409e8a6902120e5c0bd45ad99c620a431d43ed80ae176a1d2c6430912235c3698315074902be00480af10b60fb22cdc04d0b0600242ee410d821a25122c1c04d0fc915fe02682270a8515be02685de8abf0f9c39b89f88843300417e83cf031601e464784b1024d0e7e63d856f0acd02762e18403113e02745ae82d9143a0f3c1cf842116f50b662018155143a48c410a853508aa1ec2059c55f210641d43068071212202cc09288f905b2028c8468647211115be14f86ed0d250b661f2915109d203bc60b40b3a0ea41ec059908f210a41ec84382d914ce423216cc56f201e2cb416c456f852246a400a80111f96303c79640b38c1a1a0c83a8071212202cc051856e816702cc341907500e242442b7d08d241213a427390888abf41d42af90868ac30fd4224455fa116156631f8f2d001e19122a7c52309122fd20a4c403091205243ec45458bb216fa0adc40902b514c620384928a1f41dc1d18bdc89ef001419085e8877b0b041de44dd84420532268c2210431115e27c859a80d3103c0a680690f890b461688456899f21043fb44cd844e0fda264c4ff17551306113844883cf079c03044bf8b9612d2254c05900aa416a243ca4b18ba1dca23bca8d0c01116e028856f15550b6616c850088af215410e8a3e8887110c005800d1e09110e78580091eb110de7c580091e5d106e40a8829120d10560e08c7303850ef607283b9838230dc0e143b385722c4204bc24b012d0c0e2448a1e85eb0c0c17a40eb8cf603ac2364337907e20a454e420788fa081a066c59d019905ae23e816a81d719e4075431b8cfa31e20dac5d7036909c61c9827084d3000413440f18ab203c216fcb21102d0af619b8a6082f7148c0bd418b8802062a15bc10119b10a362328c6a850713945394107882a041a13fc67d05bd00b60d1802c80cf014c03341b78b920c6a0dac3930e7105660288476829b014427b4115881e2992066c159036d032e3278a0d0c9502d634080cc814f0af4478402d805a0534053402d805a01c405a8bdf086d02d615380a7814e0ecc01680712172110c02c845f217d029e1d9827f014e01c401680cb00160adc58c81b5027202d402a8681022a003c1dc84890b6611b47a2828d043e3d1c7a58283077a12ac1478a7d01c509fe1d98115005a09fc05343b3819642f4065802d0d02003c1d98f42836b002c0da437189f606965498a8b22f1045608a814d17be0694476826983ca000a0d2c0cb005a01c420d8456822b00b41b881150016110a08ac371022a116c0f286810016032c016800f034a086c16282d9059a09a47a5445b819600b400585fe88af003c7a8437180e20dc45ef90b886e3032c03880a721c2016410880a7019643e2104c4fb0d79029e03880a700aa02d453a83710a7d045608a800b08ad045608a820888af00b400a800f1e39110e0078f38841301c480f80150059069e104902a819700b403880cb002a003c2e1844300b2069c0f1800b0762205465b8d0b097e40ac1249026834f0a1402181a6888700540078f3f0abe))))) (q (q (q (ReplayFast.packedGroup 6 0x5642ed804f0a92438a0acc0190c1a06a40ac8051042241820acc0190c1a05640d4c013091a18ba0acc60d098a13a40cd40bf82720e642ed804f017e19142ea81a90d66004c00581588353013c1d888290a5a0b145dd829f0a4a0d0464b40bf87321a0c08990e321c2117c59b409781ea019c04b80bf019e409c043910a817f025c5e08097035202fc00c81152059025e0d4806701ea1a0c04b80cf0442442a04bc1a9017e03d40338097040a082400580131e8d082607484890b4e170451c8fa2840b045426a8af4812f03d40d480670d6602fc1ed868308b2176c04b8389035d025e0b28c03012d06a603380f5017e06a45e080bf00a615b20d4c3db0272176c0298165002606a47a3800b07e506a62078362817f02fc0d480f50292006481384dd1ed502fe03380f50d06081405f820921d2088659f85d705ca159c2448b1d09061a7c2d3420980ce03d4177820900260524317420980a2088410442ef8a9e019a12ec0dd13d908268338b3f053e0dd483040bf80ce03d410280bf021713c40058b36817f30443598487021602fc006800b0aca0594177820904961d645b98b9304ba48a2177c1491f5102fe11090630292092c05f8f76844301441d8882905de08843f742ef805608260a48fa2840b104c87282ef029907de0098f10836b128410441a98032407a0bbc1f700e5053e3f78fc4823f3fcc7888a791fe103f633b85c7022103d608f800b000203d4009862f1e82004c07e81c900ce170c1028f4d002605dc79f41318942297207ec01300ce3c3c2e185d11e8e03f417287311e9218ec41488210fd6226c0988f4d073e1cdc7a2413180323c742e88afb12260edc79f84fb026103f60098f0f0b86019c7a5814f1e9a03f422b8f3e81fb0b6400c8f2301fa3c720a7c5d111de056207ac00b00ce03d461c814f002619f44da82e5001600043178f4d1e8a1cc414e822315ce06d47a48333070a0b6427c8f3e81eb002c61c800b01ea06a40098f4b1e7e3d341f191cf0032163c78e41a9802605667a584411e7d03d60a7860d0026002c3178f4b080600641f88f1d09d203d20a7c0130016168c787411f80ce13c40ac811f1fce06a40a78fe083530b9433e89b5004a171c2e1801318f60a7457381b5053e0ccc23482d91eb9056608f806703523fbc17285d702b23f9419f8feb1fce31ec39b8223053e10f41cf41598522202c0ac8fe683532bec0d4411f9fc63fb4287811f1fde14842b88fe08a43004c78785211fca170c423837b08e601348ea8f5c8a4307a42f78fe68a1f3fb46108067020e17ac7e14507a0023ffc22f8f1a89ef15ec0c7449f8c1a100c23c83f1026e0852166cba9058a1c0c15682cc891b100c29a81b900b9116e20f88c682f71d9c33f817b08dd04be0978b0d0515111e5108489120a286c35285150be50fe61918572875308845a6436d982218e21b2c3f50e6e111a1a0c1e10b150c7616c8f6084832f1c088422584fa2d9a0bdc6270aaa31a20a5c4ff070904462ea86e8817716e42f040678026019c7e580bb21220714796805102220064807814b00123dfc0aa83a505b2029c8429083075612345ee88291905052e033907b003204447e5805107d210148a7821d05160a7c0a581550a1d052e02888250809044603380bb212241ec7968fcb207600fc00c900f02ca04440048f7f0296421432181b9211a1d348448737243a2e44274849f024d052e0b280511cae13f443c843902621f2c46f82410fce1fa43f5883b104e23ec844828b0fde1c541128364822341ec848802b0612116c50484c52116420c847908509d2052a07bc36d0c0d019e0bd831d00ce004c1d24067822203dc85c8fd30176431c82784ff00263ce40058066863b04440ed8f9485a71b4c59d88d682f702ec08890bb1fa6431c07b90b902f613e4028800b19c610c4404887f10d21e2c1ef847307ea0d6c85e8a79217d019e033904e81ef04440098f391fa60144208882910120b4c7ca84dd0442430458383a90c1a42f41fa80f685a73f4c85f822314f22ebc85e90c10393183404d4067809e0fa403388508223004c1a0811103b63d741d28f0f001606a67e182d304463f9a088c0130221047e00c8fb882230d047f181db03523d740aa80191f720c7408f8fed0222072431b411f8032175c08f431d868206a40ed83f91eb9047e0aa86711fce327414f8b3920ee0c3c18e811f14a212dc37341a99f8601540d440a7892e082c46b80a70da5135600585ac893b122490485b70789123627c80530fd6219c8e7813107be1e2c27b83f508e6235c36983bf062a23c2144c23317b9044616a84a102220a2223dc5230212055409e8a6913d90fe60aa801907562f7411dc2330d6208ea1d5c3a318490d0602881a8860b13941ec42fb80b2285a132c341121502ee05d907b01763f4c1f180131e720144208417b80263ce205dc265017605ec19c82fb1f9505ee05d83ab210a3f2c132908302f602ec13290830be2422418284ab095e19fc06a9209091201e42748503175633847bf417b8cfe422c0bd9208875702ec1328459210617c41d587670c1619e42eb811300320c142df86f9167a31a437e8aa517e50eae05d8fcb04ca0bee84185e921150a8e00c900e84570a44405815994f214ea05dc26501763f8402c837b001614ea05dc01305460fe413281590672) (q (ReplayFast.packedGroup 6 0x16aa0ecc1cf03b2079c102420990ce473c8bd8aa70f15079e0f38207a17213bc80f4205839e07640fd4201877241da0fdc5cb03ef40b40c490c683b303a42e582b316a6070c83b821d077205541f2915103b1073e0e780151fc507b630a8fe0839f073c00a8fe103cf172c30a41d9895208620e7c0151fdd07262e584b50312402a0cec4ef1f7900be86b90c9005e191a051c4b520b500960518025005600541ed81c5033a171c24b91d517ee3dfc2cd8f2c804b00ac051801507b607148428025033b02cc0cdc2a7201d05d61fa84c0804b028c01580152122170c846900f0e6e0f9c1f183c91136473c8988175004a0a9c83d41758056423c61684b308c6326c84540258b9e009484584ed073d028e01581752122066c00a8a670146404c153907e814700ac00a81c5014602cc1539010833742442ae908521060fec1fa84f90056423c8bd88652356163c0bbc015201d05d60bb9091210a420c27c81750b6a16cc015800f09f20f949018993079244c4843908d1e5a33ec39b81e7197a10345b5823d1636422a0bbd091210642142e1861482eb01640d2416d82d600f45ae416b83f60acc0e183b9101e08dc06f82950722046417a41658d56298407a82770419056e2e582b3038648e420a8277061a0c641c9839b046e0a5459c833282b305640cb83c5092a04120acc40107fa04142d741578b960acc4d081c303c2087410d8449058a0fd414c81970b7a1d720a4c085029200aa0a9c1c1037e0a7c10e832c817b132c05e87c902a503c624b820b14c20fec16085fd01e205d20a4c5cb027f090c1a98b5f00c104c62e58b9e823f172c0e19239043a0cf208bc15700d5042e2cf815a81fb32e40e440f980a20bea07ac2c106fd03a610083b2816b005c01040038002000a015c02b1f95028e2e38614812f182c05185f081230cac29f838d17ad021e2179179152610341fa847306a1019e412813e80a704941c088af08c212640e7404f87fa1004025c49313fa01e2015c0210c8241d2014c165243a1312010c04f00a600a40098f2d0032403c8458051049618ec0158823004200248bf809102da3dfc0b2840f20760b6484140298052012c033808700a600a402580670cfa26d41728013053a2b9c192908521124244796859b1efe127c84184f904fe05540398a2304a209f4329402980a6019c3418029211612249048b1d0c860064843908d2112196480784e90496025c21c903a812f4224341846d027228e484888250abd00a600c8053201e019c04b802900a200643418053211240ec0b280b502d603f4848908d0e6e0dec601921c816b423c841821f210640ec0b29091022e0c2427f92212119025e03380530d060904841908900a20064244920908da13a451c8ba11efd021e172867d15ce0a744da80190bae31c419986e317de0e4c1ca825509b2194c25b8a710afa17e42fa404b8096013e0298fca8097012c02990848097014c847808700a6019c0258097009e0a8c61690911966420a04bc04b0026025a027c2e30a7e0cac3058339165a02d2025c0530546021c2ea806701d2170c47e80530096184c02780f48097021c2ea806701d2170c47e80530392012c07a40e981d2014c15140e9802603a207ad03b02624242074c0f501d212ec0298c2d010e175403380f90c262ddc0b48165174e491c1c9839505c2076207cc0f5010e014c30680f9080614d45c2845b07e103e6025837b086e04c42c68f1e81eb03a425d80870baa019c47e833900ce014c0748609185a40ec843908d02ca03e437782cc816b0b1431680b4810f014c0438fca812f014c79682d91efe0024278408780a601442b6908a80a7019c07a8053167e19841728199012e042c192817700a603d40338b3f010e042c25782e50332004c341819c8217019c029809701ea00a601482e5167e175c33081ec812f019c07a8053012e0b940cc8b3f0bae1a0c08f810b1421047e03380f500a6025c03380f500a60b940cc8b3f0d06042c2d0912880a7019c07a81490d060564120805300ce03d434183e7232e066c02c8013163a047a0cdc06701ea0f948a884d10032014c341819b0422004c1028442833708247b2415983ee019c07a815900ce03d40a480530c1a083c23c85350806066c1038a1a83ef019c07a81490d06014c09c83990226004c25481f70a0e087c1f184111e2d05260a4806701ea1a0c1108611134e014c7f3822b1fc908860298149184507de7f98211001607da0a4c05301ea0524608820f972a0f948a884d10fde3d5a0cec19d051a04dc50f41ed83321a0c5dc81ed02161b8a0ecc255041d05de2d382df062e05dc12f419d84ba2fd208bc3cb176e0cd2085c643163a314a04bc2e50332205c08b8bee80a700640298051204a004c2cc8f1c80530b940cc89b50cc22cfc341824102220ccc5dc825517de44a4014865280a7025c03380f500a2014c009810b033a002c7a2410b85ca066459f829f0baa18940f081df04fe1f7a029c05300a2042c0058b288217084488240bf8b2e12f2029c10b07b6019c07a8097017e1acc00c868300a607642ed819d001a08820cec19d021508867d08209802608160aa830283b30f6c341845902460c440d740538216014c2a441a985c20b740ec826b00e505663418b1d035d042e03380f5012e1a0c0ac82410215056603380f5012e) (ReplayFast.packedGroup 6 0x3f6302882b008d02e680c8f3b0bc6433a04ec2351f2d026e87390b90f1a407a01cd0c721fe44443c6902c804f298c2244025804e068c012809a805f0a446508619007213447b14027804e00bc04e819d017103be87c853d1fcd02e6017802702da02760ba809c8007000c0f28fe4813b088c148880b15fe000c0f28f42804f02e4013889f013a003c07740b9813a009c07e802e813b0274017861901720f5c105800f025902e6111829110162bfc05c855d02d50276013802f013a0524007889f01dd052604e80fd87ce465c7a2816501fa1204880409d94ce170c04e83d709962fdc1fa848f04460f9c45b861f0006195c0f083970c06099c2dd85b0813b088c1f38291232e328457f82230fde3c8c04e81db1e0d009e0178027029205d40ced0f90a7a003c7f341758c32000c0f2800f1fc905260138149005d000e0018548829305240b6c3e321f23d1413484108293088c1f3919715fe21d47a8803984d21522013c039001e00e41eb820b004d04b67f5842b1fa502e67a4842b1e7100e60178039025a15740b680b92246434c1ac8f52817300bc01c812d0aba02e40b683e7232e05240b2416d87ce465c1118aff02d73ce41d08f4a81f342fc7f3883d220902e605c83e7232e088c30c8aff1e1a0e8478d40b98c823f9a01cca67025a003c09680278996009c1fa802f007218a41f38353116e02e47fc403981f2132c1fa8549052200e46508ff307522dc2096c027005e04b41f3919702cb209457f8f44825b088c148880b15fe3cfc1118f071e920fdc7a640ef904a0d4c7f34027805e009c00784cb07ea0f9c45b80ef21de02e630c80b90c4103be26583f501de438c01cc3e310ce00e488340ef87ce22dc30c862110ea3fd439b8ff6804f03bc0b283e705220f8c8cb8ca110ce009c111812d1ea5009e57f8f4f004e1fbc1db416582b643ba077c0ef0293059487183e310ce0a4465085c30292009e02c8155043208745548b6707ea0264013416587ce465c1118aff030e3cfa0a4c617076d03be0ad80ef02923f9a0adc3e7232e088c30c8aff1e1d055e0ab815b0db615047b2415b86a614f430d415787ce465c111861915fe0bfa0a4c36106f5051609f8fd4823f028c85c40e9827e3f8206ec13f1fa5026e06e809b0b9640940c490be81bb00542e5813f1fcd013e027819715460f3c24940d78276050c06e80d705f2043a04dc1c5023e05ac0ad80e9013600540b2409b838a047c0b5815b01e216f415992390b96070c04d880f052a0b141399238823f0acc0e2814502b6003c08f414596a603a415985cb038608740a49077028a0ee40aa910721de438c27c85ab20c1053e2de85bb04ae1dc43264149802a0acc08fc11f1fcd03c6159815681df01640288ff2807313e48bd402fa11200960e28149004a00e401780f1029e003c0e2803902b600540fd816d01de172c1e481892262408c78e8cbd204d03be07784e909ce079a0b6c3c9226205b485e8f39197a43020b6c1752185053e0e28039005e053c0b685cb0392004437987ad0339072627782911942160c109416d838a3f4c0b5c5cb06020acc0b69238829f03c40e28039005e172c0ad8fef029e3f5c25a857f063a3f120a7c5cb02d60a44650814f039209b416582c70522133c09288f9229e1cdc273849b05161dfc38884f3048a08fc15092111bfa14120e4c6f30b063d720a7c14f1fb23c3431f8fdc81e303a40e28039005e03c400a800f02ca073c10680e9002a003c0b281d909de0a440e48ca1013a160c7b741d9a1ae0a4465081d91f32089c2248a4907ea22c486a41d981fa027486a912f20a1073e0748015001e05940e28039039e076486181e7a0523d241c7859b221232e47d241d9852232840748015001e05940ec856b09de402404e85831ed507660ba90c1225e091482787f5013a3e520baccb9116205d47ca41cf8b9603a40fb81658b960acc83b83b90806067c2de8157961e0a6a078c1c5007200bc0788ffd1ff6172c1f2812502ae45448a78fd70b060e0c7b0809d1f8903c605e81c5007200bc078816502d7172c78c8fdf0f5a166c80186f31ed105960e28039005e03c47f785cb07ca45440b2856b02d6073c3d68fc6839f0f948a885cb013a160c3d68f6682d7071401c802f09ce13a4306819f158a107c0274165829e3f74122912f0fea3f0404e8f5a829f1bcc3068f5b044e11241fa819e81e302f407481c5007200bc2e58301056626840e181e1043a3fbc0ab9005029e400c37980f10401053e1228b610bfe3da404e8fc881e3172c15981c313421bcc1dc880f01be040414a4039857a03c40b2402f839e079c0ec8039041a00bc0ec81e700720f9445581cf041a172c107818921ae432439b821b15220ae47cc923906322ce201cc5cb038a0c04159815b038648e41f2821d02d645440078039029d079e0e781ed03ce07ea0f6c1d90b9607140ad800f03da3fba01cc039167107660e781d9040a0834110802f839200bc47c81248443073c0ec8205041a03a4107822109de4322110c5cb00b20b4410dcfd721ae003c39b812507ce22bc45b8a911f32055483b829f1926093434a420fa05e40cc02c873707ce139c1f288b709d2454454882191ede08740aa8801153204f41a38b74841b436c2779036840b03a42e582b316a6070c83b821d028a0ee40aa905d14d6))) (q (ReplayFast.packedGroup 6 0x29841608cc28077172c0ac402f8cf2164c28d876915c1009634080f0800700942448003005e00ec00a800f007e01063698c9311ad00fe01780250076003c244800316922d8c20184c7089a00fc47f84d700c100fe00185cb004a2d8c244802f0076003c00a80391926038443581bf03c20afc15c8167007e1f8c0e282f30906131c226863d18de17ec0c2814f15360f4c1be403b804a000c5b1802f0b961224263844d02ce010401d80dd096a04fc7e1403b89121b4c01d815a80830094001848917ee131c5b1844d005e18f40e281d90962049c28c84e90806172c1fa81671a96416c25a814480732d8c2e581c310d64642017c0250006172c24484c716c611341fa81670fc60104017803900aa0f640ad84d701c6049c14f801509d2352c09290b9229e02841434055804a000c5b18489098e172c3f1844d008200bc17e84830b76190c032805501ca072c2c984bd0ab6038407f803909520fd4035843b19ce02aa035c5cb02ce047a02ac489098e2d8c22685cb02ce0054066804b03061464045814308d60dac0d080aa8083000c2e580250912131c0178b63089a01041ec81c502ce056c07184d7024e167451080e1026e0afc5f6801b01ae00e416284e9053e0fd46a581250bca42e2020c003004a12245b184c7089a00bc01c81c50816156c07c81d90206038201cc48903163044510803902b61084916402f804a000c2e58489098e2d8c22687e3005e12240d680f8805f00940018489098e0f545b1844d10c6062c647845d03c9000e0128489005e2fd434185a70aea01040018055002a003c0dc869d143d01560018025005e289c02085c30b6612242d3868317ea218c02a809f0da2005450f813717da066414d82c5074e0a7c5fa850d0b4e15d42748285038a01ac059805900ea0f1c03780a907b214dc0558453047a192c8458f2d210e1ebc844406b8f4601ac02c8075015214dc055823d104a1aba03ac3bf07160fd4228844507be2324055406b86da2c8c7a84055801e000e0158025005e289c2e18641000603ba020c025091200bc2d38bf50aea1a0c431818b1822010c510804118ae05d464740438316218c02a4041804a30440c5848910c6111a017c0250c8612240178083011a010400a81cf03720e6c169816f008601845db846f093a16dc20383c309ae0f62030c489032201ac38d840719b9010e0128643011a00bc0418489008200540e7839b05a605bc0dc8c0105fa0d6c1e7807902c60fd403a804300c21604254809a80c30094046802f010612243218041002a073c1cd82d303720d6c17e816300ea30041e78079024e045c2bd80ab047a12a426f404398020f3c17e8079013a02a42c080ab047a0f24030913103c6010c0e8409d8106049c08b857b015608f41e4816b2262027405c4041805e0054020819b20f5027e07c848902de027c0e484b1095a16dc9048c870a5e31941df409f81f212245db846f093a16dc2518bf88137137c11e80ab081a1f148414041811a02c4012802f0106122407c809f002a0334020809b09ae02fc1ec409b877e0e2c251863480830094017809f011a00540e7839b0cf648242448a1f17da033404180f9095612bc03c8041077e115402e80ab047a02c4321809b07ca0f9c8a89197042e0592020c025005e005433d920909d2020c05883f5004a190c020409f804a190c046809e81f30644035844d01f103962448a210072005491640b1804a170c3f18c01079e12241ad82fd005e020c251843501f1027e1f283e722a2465c5c6858302c9027605081d0811b003c017408390c612240c580151822003c0e7803900ab100c02e853480730e6c5108161062a0392017c02b004a0524017803900aa167c2cb8157074a101c297849c80ab00e40178025029200ac24481c502b603840ab83a502be006c0e485b708da4824258852e807300bc0128643029200ac244803907a20f0c1df8ce10b6e0fd4904801109d201066a5804106ce0272020d11d219610ac88d4039804a05240178055011a01040418039093a00445db4039804a00bc046808307ea004401c40838c86122436982d311ae0554019839d0d6201ea01cc02f004a052401585db004a190c0ce88770071010632184890cf612ac25792090a7201e41df8551090a038451886b10082020a02ac02b032201ac093801107aa0fd405884e90a32176c02a917903390236244808d01f204b40d6849d077e143404f41ad8946102c2ce855b23bd04b607c8011176e12742518bcd081503e60358bad024d0236244867b08da482425584af175a01e41df8551025900be01281490056218c0e2818b011a03e40d683fd00ba14d401741ad9822062c321848902b61a8c0718a2107461ac42018cae82b71224182819107860efc2db81e681f312241d7801a811b00940a4802b0912056c0d6802f0912056c43184030a6a023424e402f805e03e20f3ccdb24110796244815b0322049c1ea8c8e82b70f441fe83be829300ac01284890b861f8c5fb815b029107662448bf70035073e32184890d461a9491541c989120f141e1844d07b216742ca8acd0236135c20586d3048d0676321809a82eb251c565409b813643820b6cc61097905ae244835b07ea30041e781cb024e012c274851907da45e20a4d0bf00563d141ac9104811b15dc3b18493011a0efc096c03b01c1) (q (ReplayFast.packedGroup 6 0x56e17b8fd082b31a0c2ec4157844616a20a9c4f11fa1020e0aa82b30106070459c81c306320d141928297052904ee0a084f70275053e12590ae8293429c20790ae828b0abc15a867d028a31540a4829c827f169438282a4804f009c7f780210566006453a813e804f008400f8feb0b963f9c09288af029e07840fa8fe505660c6c0e18fed043a009c271414f8b96054a0a2caad05ca19f463d81cd0539050e1af8ce48153015c054412d828a053c096802103ea050a0a7c12d028a1a0c0108aad029e17440fa8a810b8a11dc0ab82a508a62e2416d8b8f055e06a46454157909a33bc382414580063f440a78feb0d0605147f78fe502ae0b141728fed0a02126423884e909ce3f9a0abcc5f0041053e096801f0041022e0268009011505260de836f19e6194a0a3c06700d105160968d010041050e55682e5167e194c00f8199037a073462a413f96aa49740098064825f182c0bd8a4c825b000c7e8412983de06fa08bc03d11f903fe18a8319038101966798aad15120acc0eb80648177068c05a40058bb600f4002409d83e6479201ec003022e1754856803d01763e3c114800d01fe173485583e30522202c5838f31013a0cc4825409d8b66027208fc00d08450276094810d0926027201ec5d50b9a174c07f803d022e42ac85690a7023e40545a7880b14f2243208fd0b307c6473c2c7821f2169045e01e85d520e9043620f851d1589041e5748c67153100f62ea8117214e1bcc01e8f8f009a177c798403d8baa16ec08685d50b6600f425a904a807b03fc2ea85d3022e429c2e690ab0b7616e42d98011033e0fd4856803d171e087409690b5020e047c84f412d8892047c858801f213d00f62ea80ff0022174c60585b3070211cc01e83c2824f016419b84f90411047e1f191cf2166405460582d5084e212c66581eb0dda233c8584117822e16cc03841178baa16ec086c0f1213d03fe2ea8003215103e610e854281df172c03840ed885642c2074c291194203965d790ae81c319741f840dd880e01e206cc05900a23f8206bc155155201f406480cc81ab100c07640cd84661ac41a4829a810b016404240c39fb23f742128fda806b00d403d4097812e430a05fc5cb017d00b6340802c817f2a6491c8415073632aa05cc5cd0b8a07f41358663151a180a016c3270c1600b2059cb15052902c6523852880c7018c37b40a987ca13fc0b88876814318442a2409f80e60d1461f409d878a0f0c1ea89468137419c1249062812f42fc7ca84cd218d02362e4808d09160b04530867509220484071408d89160b04253833480cb01942ab40638b2a15d4031408b87d22b241f54087873a0e6c15f822f0f6502160268f9a81070acc2db829905360da40aa86d11672040466787b920ed01c602c81250522453c6508ac680d305545b4880080cf0afc11781c280cb2c7c83b402d8ed600b2030c073016e01560c0888880a70acc18d402f868a06fa016c2750e65001e25580c3083a140c06c4003800600b400388e30b9619fc904851709d20e6451482030b66122458e80d510c6071401780b300ae0a441e4842f22f246a4450840d07ea0efc1e38105210e3cb40328193211500be00180070732238c2e58a29040619fc90484e9091212a414887ed108204ba003c02f000600b40039085000600b484380712106396c72b802b010a014c83d8147211a0f9414883e3132646a48e78055040614cc26988f3108610cc261856908ea019420b4055805a00ac29f800f058a30247964053800601c4016908300b2421c14280550b8e0a44844908d2352087c847806521160184043857f00a6080c2748f7f08e60fe41694065805632f459a4055800601c40169083210e00ac02a908b0492025c847908d109605da02ac003005a1564843402f800600b40039085000601c401690830b8600bc84582490be100be2e1800300e200b484180590056019c04183710405001e001802500aa01d40178f950c1e0134032819f08020a4404580070076002479c4065800600942e580dc80ab01540178003004a172c85d90b9217e185c2bf904f00de3e5202ac02f000600942e590b902e63f4a01fccfd199500be02a80030b96019402a800f00aa00bc00185cb007e183c00a819f08020ff404580790926131c27280e3053e06240d34065802a01bc0c484b5201100fe01785cb052200fc02c84cf000e3d2c0048fa680ab00bc2e58291027e133c7f6403f899e43a2017c1c5000600fc03485cb1226183c5698249005e015400a819f02520fd424984c7078e0f241f28189114222ac8119027115a409202ac0690006071401f802f0076172c124805500ca32ec04d40698006172c12480690006172c0468189013e0054037809d2041027e1488ca1079244c402c8173120e3fa204ec5cb0312185c8044069811a000c2e58249013a000c2e5824900b206240b98f5d1fd23ee4008841b076200240348f0e813b016400785cb01370f24148913119420dec4838fa300123d1a046c08d0006009400a8206811b172c074408b8b2a0432041c00f02aa0b9c0358493168e1b4c1e1804b060901d630786de80df00540aa82e700d6003c249804080d7101c5154061849219e43058ac109f6021a01fc673007e0182032c85707fa00bc21687aa80c3125c15e81b6807f172c01f40558176244a01fc4970416) (ReplayFast.packedGroup 6 0x964189831700d23254140860480d302448534067808200dc5548b6711ae2ce42fb855302ba01e40c1817f01a60e8c91540618da60c54040405f82aa04f402081c680ab003c3ca4041806a493c02381550082017c09d8349065e1924030807707ea010400d8035016a011c0aa805f02760d2419780031fa204ac10e90a7079a13a409e89ed0b0a0aa413d805501590186020803502aa017c09d834902dd017e020801100be0184319806680c300d40308035002201a402f817f0082011c0aa82c300e632140b0810b01b901a602f806781f62ce202fc889069200d402f8061874608ca02fc035016a011c4448349065e000c0aa813d0a4e429c274807304f2288a020c01500810156305803c8083003c020403d807a193a020c035008e05540538086806b011c0aa8033001e00d4400813d030205f40378606806b00d40198003008e13a4020851f00aa2aa435583f50b96070c14f8017214e42c402f917a80ab01042bd88890a3e13a401a8033001e000c0238155043a08bc1978393002e00548539077053e0b048588b4500aa209a020c033001e0554020859d0a9600540b1405f90ca01568a788f900d1010602f8aa900660104062807b006a006c29480790bee0ae405b80550689017e0198041018a00d4007801b0a9a172c02f852900ce1e2403040418066003c0aa807d0a9a010203dc03302aa01aa01ac03302aa00d428e807b07fe28aa03dc07b006b00cc00b804702aa04f401a80a50f5501ee0198017008e000c27485270a2201e42fb829f058242c41f2829124062104034c28b012900ce0aa85cb00ce00cc034810b0082165428f8801027a0ca40bf80ff16720ae41a28073044a00ba020c15500f6124c03c86d30236010203dc40700fa11540cb40698b96019c0ff809f06522004289851f020a0f0c29883c08067172c033804700d200cc16c851d007500ce02385cb00ce01a400d8155028e02bc058832f0b2e15d42bb857907260e5414b836b0066004c05e8a4f159e1c242fa86e50d0a0282019c0470b96019c00d8147065e0e5403480b10b2e13a4001815501a600cc0208019013100ce02385cb00ce006c0a3832f072a2f7410e815500d202c42cb821507ea034c1b58297072613a40018497013200640198a5520ee0a7c0c6807b0185026651190a6812b428432390a48037011c0aa801b0732148c23d8109100204f400780f6810f0eac11d408390020d1c034401b8912006a01bcb6708a22aa2019c0210baa011c0aa822f01060e4c14b82550a5641da00dc8d7053e1b4c18a8ce9008e055400d8aa902ba02041fa8889027a01b4274839517b6000c00b90a722f621948a7828b213d006e10e801b002e000c0c390a6803700cc46b86d3062a055400d8021003206cc1a28a1f052e09c42dd81de803700cc674804711ae0d3c034850d0a3213a410e86d3062a055400d80fb0236222403c832f006e0dbc00190a71fa2014451182190f4e112c41485f510ce05241f0403399d2011c46b834f00d213a410e86d302aa004c007803300fa0fd400190a71fa201443ff4083865e04ea023c087008e0e441cd82b117460c7c17580fb0165020607d815516ce057404c8bdb24560e54403407b80a2150a023c047010e020c0aa8003214e100c0404047810605541ed804714ea2ce403d8095028e0c7c1928073023a0aa406484e9027a026414440c9810601ec1ed8095008e29d40a3831f0466460c554409580f6011c59c81550d062eec3688be3061e01ca03dc3a3008e055403d800f002a41da03dc3db008e29d403d88d702c2101c24983b5010e000c33b8b390cfa16dc2de85bb07ea0e8c27081551fa2014404a84e9027a093c07d858520ee04840ae803301fa08743ee80ad829221b204aca5902c101ee023829902c20fd41d188d7167213840aa82b7020201ec83b821d04de09ec511886d09d2103409e800f0006021c7e883db00a20fd44fb80918bea02b2023c3db02aa0ab41588091012a2f8c039804702c102563408293028d011e1ca8091008e0f6c0aa80950b2a046c06b818f01922f8206bc5950b3a0cec57c40c98006020c0439075053e0a44405821d0362000407c4095810e000c156804701b602540aa813d07ea0f6c2048407050601e41e18dc30b0a161c0c187831fa20144056c14905ad02561fa804702aa13a455080c90af202540198a22812b011c06d8087000605540b180151fa201441ef886122fe288c7e883db00a202b44ff8149029e0252064c54d01b9024602380db05620ab40aa86830b4e2fd45f1810309d201cc50f816110320572023c04709121b4a023c6d305620ab41ed808302aa0594087800f002202440a38293064a035c03980c9076a01ec13b804682cb0ac4041855302de2aa2087c6d307b6043c15882ad02aa123c035807905ce060c0a3813d064a15dc03980c517c209bc055410f8562020c0aa816502d6043c040c08102df0584119410f8da605541dd840700f205fc444813d051e2d2c087416b810e006a0b2c48f0da505860aa807d04f22aa20a3c155100222242bd85290b3a152c2a686d300fa03ec0198162810f020c05a4035828e01a42e28035010d05760198b66806b05741cd8391068a0afc01a81ba82330b4c0aa88d70da60e441a38633023204ea0afc5cb05660ee43f840ff81fe48aa024c24b0091)))) (q (q (ReplayFast.packedGroup 6 0x8401c821f0062001c2bf8f9280bb008401881570c8642c422c803907b600cc2c887f9006e3e3426490b50cfe087c0898007214500ce01880330042190c8588139216a1cdc7c78a91070e22f201cc08b0071011601090ac8073172c47180210c8642c42e58031216a122425c8aa30d060fd47c684c1214100c6019868319fe00840019075008a008400190a7001e0164018800300420114853800f007201641088021214e002c00d8159043e3cda022ccb9006d00e633d8cff006e174c33d8643006600e458e806280730114007803906850116255847d0b4d00e633d8037083a031c035840700fe0334129827b015605e409985f5026a098a003c643006e04bc00380ea80670114010c01700421c9401c803700ba02d403281f5002e17145fe808d00ee00643be805f0066405c0608a55218e430c85f808704b6006c041873706e60d5c827403980ca017405a8037003200e2032c0b5006e175403285cb17f50196009801900ba02d4046803300ca431c86290c3217e42f4377873707ce226c3498691053e11cc237846b01c616dc26d80fe80cb017405a808d00ca005c00c80330126025c80b8087218e430c85f8737014201ea032c065016a119417c406580ca16dc23685090a2a00dc2ea807108fe0342038c0370c1a0fbc67c844f0195019628a80370c1a005c05a811108ce019484e8071072a286c0478c9507dd01c601b860d003201742ea877705e2195432681df08322c5a032c1d500bf00dc1288255016a06fc3be825b15ad017601b85d50d06028c00c80a705ba017405a801303ba029401b82610566059c06f80e30b6a04dc23f816d102d017605a80a705ba0b8400c82b3032a004c1a5806480b7005c01085d519e61a1c03940438086017201bc03700b6017c038805f00b602d416480170032087401990c1029a021a03dc01b209d00de02d856300be016c05a81f514c202d40fa85c50ba200dc09482cf061611dc03e807b0cd501f623b807d0c0901c60cc8bbb016a0aac0e6405f815e000c05690ad214e017c01a803305ee2ec202fc071216602b4853809100b6017c85a90ad03f2087a02fd0b3022a3f4402f81f920e902b60388399000642b485a90b30eb2190c8588737024a23e43884091800642b42bf8f8e80e319ec58e805b80b61a0c078800300e202d48554071800602b4058807100b6000c14280b50122088c0f48f31029a003c04340b1800602c2038c00300e202c605a90ac80e3016c0018071015b02d485740718006190c03880b5216101c632c83e71132179c45b9197028601c404880a3211d01c611181ab0d16187202dc05b00e2000c856407180b642fc05a85cb096a4184608807121c5016e02d90c1015e071405640af800642ba02dc05b006a00cc05780030b9612d48258c11002a056c85340af80b600d4321800301da024202dc0af00b642f2057c05b0cb2190c86180b51a02431c1f387370abe22645ab84f4815b00cc00c90ae814f2eec15980b4814b315c91540a385ca2cfc0a280b4812700cc85c4045808a00d2045c0150065016e00c8032809b33cc017403983ea1c94164923917b2024a019c045002600cc60880330072016a019c04d00b600cc0778f9a8067016c019808b00e1028627f80288067011402d80170b9600cc051409f8036416a04cc0370591022e02285cb0169016e05a8044809b013402d805c809b013402280ef016901360269083008a172c009808b1e7d013605d804580060264021809918223e3c0ed9075009a0024798818b0b96122451081d3008a131a026c04d080a089c85640998006429c04c80ef20e902660018099001a3e3c321801b216232a485640998006429c02c83b1107e464c32190b08073062c24480390086324c5104095a14e0e6485a4091800641d2044c01b1f29021e0968fd281070f7411c4081854a2cbc300407d88a619aa01bc0370b8a07d42e88477165e04fc645407b8b4a1c1201bc5c5006e213c59782a4800b0c84002904c80f301447c7403783e2174401b403180623cd202ec18b120a218c2448c110a2a2884352894700ba0fba03bc3a3017100b61c8802c80df318c073876d05da02d2036d1d5080613ac0704069896a4172033c2bd069901861d1839b046e1e22000c0010e6e13f43238ac311f61fac8e7826480af015c858808d21522dbc41486ab043a2d1202bc05709fe191c47d8867239e0f7c1fa8b6316da42a202fc00f1e620156005801b0bd6412a028c01b2095011e05a9074807f0b5425091ab007d01062ef8f9a800f11940034037909e180201ac003213d006e023804116ce00dc028801b006a2ce4033815d11120224069805f0726015202fc03500822ce40ae8b6702aa019c01b804700a2222404480d3002a181a01ac01b00a2010401b8aa916ce011c02f854d00f215ec4448a5700da0e5401a815d00aa034a01ac051008e017c020803700362aa42a680790af6222401a8a57068e0b0c24b86d2803701440208aa9003617dc02f8403015d017e02880470105014602f80510a3e010401b8035008e0054249843f014e0c8c169405f808200dc55480510a9a147c03c8035008e124c36981190236029a028c155027a019c400832906460104001805f00c200d405a8fd100822aa4201805100ce0fd401b8b67008e124c24b83bb076a161c2c28a310586) (q (ReplayFast.packedGroup 5 0x15bc7bb86f3019e418a027c02d0b9604948a783db001e427400d8201053e0a2a016c03b07b6003c0018f312096006c016404b80960f6c007804f00b60acc00d80be80b72ab402583db001e172c00c82b320ee006c1dc404f80961714159801b1342013c0e183b90a3a203c0a0404b800e00ec001904b0072419c556906507b6003c159806f003241dc5c490090976313c82f84a10dde0e041d68cd2807700ec2e4804b00b60aec00c80668097007c01dc00707b6003c0258f4921e617ac004803b1f49016e25a80348097001c001804b2152005c7f18007000642a42e58123052212d465090bb001618ec878404b87b6003c09291ab0076012c02d85cb096a015a02dc5cb00c2000c01282b302be08042398019119642d202bc3db001e15bc79c404b80760f8c2e580031f423e3c25a80171f2a3d7401282b301e600047d4403b800e04948d585cb024601d48ea806d08e616f446580f1096a431a016c56f1f1d003e00181510026001c01d9075005a412c25f8035003e42c4854800f1fa20a441f28ca1240642b402590b50e6e13f4389404b800e172c03a81171f1e089c0724045804a42d201dc02d20961294856402d801e42b47e8801b1f1e089c08f90750076043407440118086000c0228fd11e62427c02b83e507c6473c025801f215a33245b790af209600440168c8080af0f8c8e7804b043e42b2025d0b50b1e22e2022c003001e005c7984043800642ca011c78b154e008a01ec099016900e61bc80b4806f0b84019c0b514aa095402d40318b96125c1de402b9f363e740938fa880531dc491e85770e5900860fa85930b960ba43b78a55039a09541bb80810852008433c872d04621baa010c0070c2205a454086c50b1100362a3804b09262d1a005c007016a172c0098aad003203c415985bd171248e40e1907706aa21ac6798aa3032e09542478c470f0200f2003c0030042190c85880070b8600ac856842b144e00d2003c02b0062002c00681a3004200dc8568f8f1e62190c00d80d52162412c85387fd006a001c859821f035d001e2448021005642b432190b10036412c3fe803517ea13a40038fd10022142c80a90b50e6e00a2018c021000e054a015c003004200ac02190a680570084003802b0006340485a8b6307ea023485890ad00ae130403c4007800601140108039006200dc019805d00be42d433f821f0226001c83c405f80423df432184cd216101760188039004200cc7be82270c8642c401b90a7012a158445840338042190c85880370066429c04a8365116100ce010803102ae190c858803908b20f6c02c80330b2201740a590b480bb017434180370226) (ReplayFast.packedGroup 4 0x401690df0b96009c87780a921ed0006006802d0016007c00b90e301b2172c00d802320b6439c25a837b21720094159800121d5002e005802f003600a485f402f803e00e400c800b0036418488281b5204900a60989060804f2ab492e8b550099002e00f85cb005200bc00b80270036002c17b861720c500be30b807a8053007c00b85cb001a00a40938131003641947e1906920be0bdc04d801910964022014c00d004703d41fd820b057a139420383d8804321a4011401f800e000c854802d214e006c547400d800e000c00690a903ea0b2400f9239043a0a7c00390bb0036306c82e400d805a000c00690a703ea0b2400f9239043a42e414f8c1b013d00362e28003001a008401a861500890086001800d02620142006c01f059208b42e281f50efa48e400b85d100b2151c0168a61213a006c006825b0b26041c010803d006648940148c430349007e2e281f50efa007c5568039013200dc017402d805a00ec1ed800f000600c48258f230d560a4400b821d19423f0c5d7856f20c61bcc7bb4031803600c4016c00707b6003c0168f410076417400d856f1f3900b601d83db001e00b48308f45003615bc7d0402d805a0064025803b009e413c02b8088809f0a44650803b07b6003c0278f230036160c783404f805a005c01d804f1f86))) (q (ReplayFast.packedGroup 3 0x42bc08b90b48027003400c8301006900460068019006a172c00e8053000e000c854802d0022429a006c00b0026009400085cb013a007c016800c803f002400385cb005a00040428f4d06ba3d02009c02d001e004c79f4019850a002a00bc43110fe0082009c009005a0004006c08506f5002e00580011f42000c856802d010a004c2ef8f44801700b400080850016003c0208f3e8017002c006857f000e172c00080031f3a3e3c00b8f5d05ee3e8c1248fa7024a006401f8f6a801b001c0058001005a15fc015400b800215fc7ca4001800e00040d1800b2176335400d80688017001c000800b00364172005c007003e) (q (ReplayFast.packedGroup 2 0x12004c003000202d40078f3100aa011a003c0031f1d00060058007001200040128fa90b963e740168f9b010a0d72004c007003200b400080850006003485390a9006a004479880090026010c01290b509f20c1c80a8015000e000c00680111e6200242e58019006a42a401690a7000202147e88049002e) (ReplayFast.packedGroup 1 0x2000c02380b5000a076c00340058006000405a8009215a011c1ed801b094a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39054 : (runProg 6 (evenMask 217) (s39054,get4 s39054 0) p39054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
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
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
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
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h35 h50 h51 h53 h57 h67 h74 h85 h98 h99 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s39054 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R Z7165 u118 118),(R u1 Z4 1)⟩,⟨Z1030,Z4770,Z1030,Z1030⟩,⟨(R u98 Z1955 98),Z5377,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2676,Z6158,Z2676,Z2676⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3708,(R Z7517 u118 118),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1247 96),Z4944,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2167 98),Z5531,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u113 Z2937 113),Z6426,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u67 Z546 67),Z3874,(R (R (R Z7787 u35 35) u99 99) u118 118),(R u67 Z546 67)⟩,⟨(R u32 Z1425 32),Z5064,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2316,Z5702,Z2316,Z2316⟩,⟨Z3099,Z6708,Z3099,Z3099⟩⟩,⟨⟨Z764,Z4331,Z764,Z764⟩,⟨(R u32 Z1628 32),(R Z5258 u29 29),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),Z5864,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6951,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z153,Z3517,(R (R Z7363 u35 35) u99 99),Z153⟩,⟨(R u21 Z1101 21),Z4817,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2018,Z5419,Z2018,Z2018⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6276 u118 118),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z336,Z3764,(R Z7583 u118 118),Z336⟩,⟨Z1314,Z4970,Z1314,Z1314⟩,⟨Z2205,Z5555,Z2205,Z2205⟩,⟨Z2988,Z6520,Z2988,Z2988⟩⟩,⟨⟨Z616,Z3991,(R Z7823 u118 118),Z616⟩,⟨Z1499,Z5106,Z1499,Z1499⟩,⟨Z2338,(R Z5733 u29 29),Z2338,Z2338⟩,⟨Z3144,Z6782,Z3144,Z3144⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4491,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5275,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2479 112),Z5980,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3326,(R (R (R Z7004 u35 35) u99 99) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z185,Z3561,Z7405,Z185⟩,⟨(R u21 Z1151 21),Z4903,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2048 48),(R Z5460 u29 29),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2828,Z6322,Z2828,Z2828⟩⟩,⟨⟨Z379,Z3821,(R (R Z7701 u35 35) u99 99),Z379⟩,⟨(R u74 Z1353 74),Z4994,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2242,Z5582,Z2242,Z2242⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6594 u35 35) u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4135,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),(R Z5147 u29 29),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),Z5775,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3175,(R (R Z6849 u35 35) u99 99),Z3175,Z3175⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4611,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R Z5329 u29 29),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u113 Z2550 113),Z6044,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,Z7071,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z261,Z3663,(R (R (R Z7456 u35 35) u99 99) u118 118),Z261⟩,⟨(R u32 Z1209 32),Z4928,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5502,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2866,Z6376,Z2866,Z2866⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3855,(R (R Z7770 u35 35) u99 99),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1397,Z5030,Z1397,Z1397⟩,⟨(R u112 Z2281 112),(R Z5658 u29 29),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3046,(R Z6656 u118 118),Z3046,Z3046⟩⟩,⟨⟨Z721,Z4231,Z721,Z721⟩,⟨(R u32 Z1579 32),Z5216,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),Z5827,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3234,Z6894,Z3234,Z3234⟩⟩,⟨⟨Z989,Z4715,Z989,Z989⟩,⟨(R Z1897 u53 53),Z5358,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2647,Z6110,Z2647,Z2647⟩,⟨Z3437,(R (R Z7137 u35 35) u99 99),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3495,(R (R Z7298 u35 35) u99 99),(R u1 Z36 1)⟩,⟨Z1038,Z4778,Z1038,Z1038⟩,⟨(R u98 Z1968 98),Z5389,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2680,Z6166,Z2680,Z2680⟩⟩,⟨⟨Z309,Z3722,(R (R (R Z7534 u35 35) u99 99) u118 118),Z309⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4948,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R Z5537 u29 29),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z2958,Z6434,Z2958,Z2958⟩⟩,⟨⟨(R u67 Z556 67),Z3878,(R (R Z7791 u35 35) u99 99),(R u67 Z556 67)⟩,⟨(R u32 Z1432 32),Z5075,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2326,Z5707,Z2326,Z2326⟩,⟨Z3104,Z6723,Z3104,Z3104⟩⟩,⟨⟨Z772,Z4351,Z772,Z772⟩,⟨(R u32 Z1633 32),(R Z5262 u29 29),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2453,Z5870,Z2453,Z2453⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6957,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3524,(R (R Z7367 u35 35) u99 99),Z159⟩,⟨Z1114,Z4839,Z1114,Z1114⟩,⟨(R Z2026 u99 99),Z5425,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2797,Z6284,Z2797,Z2797⟩⟩,⟨⟨Z346,Z3771,(R (R Z7598 u35 35) u99 99),Z346⟩,⟨(R Z1333 u10 10),Z4974,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2215 u35 35),Z5562,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2994,(R (R Z6570 u35 35) u99 99),Z2994,Z2994⟩⟩,⟨⟨Z627,Z4027,Z627,Z627⟩,⟨Z1508,(R Z5127 u29 29),Z1508,Z1508⟩,⟨Z2342,(R Z5743 u29 29),Z2342,Z2342⟩,⟨Z3152,(R Z6788 u118 118),Z3152,Z3152⟩⟩,⟨⟨Z900,(R Z4519 u29 29),Z900,Z900⟩,⟨(R u96 Z1655 96),Z5300,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2483 112),Z5998,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3333,(R (R Z7008 u35 35) u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3613,Z7410,(R u1 Z195 1)⟩,⟨(R u21 Z1163 21),Z4909,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2064 112),Z5476,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2833,Z6336,Z2833,Z2833⟩⟩,⟨⟨Z391,Z3827,Z7705,Z391⟩,⟨Z1370,Z4999,Z1370,Z1370⟩,⟨(R u48 Z2249 48),Z5586,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3031,Z6606,Z3031,Z3031⟩⟩,⟨⟨Z680,Z4167,Z680,Z680⟩,⟨(R u96 Z1547 96),Z5195,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),Z5788,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3184,(R (R Z6853 u35 35) u99 99),Z3184,Z3184⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4643,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1839 u34 34) u35 35),Z5337,(R (R Z1839 u34 34) u35 35),(R (R Z1839 u34 34) u35 35)⟩,⟨(R u113 Z2557 113),Z6058,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3393,Z7079,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z266,Z3670,(R (R Z7460 u35 35) u99 99),Z266⟩,⟨(R u32 Z1218 32),Z4932,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2130 u97 97),Z5508,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2888 u118 118),Z6388,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z512,Z3860,(R (R Z7774 u35 35) u99 99),Z512⟩,⟨Z1404,Z5036,Z1404,Z1404⟩,⟨Z2295,Z5668,Z2295,Z2295⟩,⟨Z3050,Z6670,Z3050,Z3050⟩⟩,⟨⟨Z737,Z4247,Z737,Z737⟩,⟨(R u96 Z1599 96),(R Z5224 u29 29),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),Z5834,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3249,Z6898,Z3249,Z3249⟩⟩,⟨⟨Z1005,Z4731,Z1005,Z1005⟩,⟨Z1911,(R Z5363 u29 29),Z1911,Z1911⟩,⟨(R (R Z2651 u50 50) u51 51),Z6120,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3446,(R (R Z7141 u35 35) u99 99),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3501,Z7312,(R u67 (R u65 Z116 65) 67)⟩,⟨(R u21 Z1045 21),Z4796,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R Z1998 u35 35),Z5397,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R (R Z2731 u85 85) u118 118),Z6244,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨(R Z321 u3 3),Z3739,(R (R Z7538 u35 35) u99 99),(R Z321 u3 3)⟩,⟨Z1284,Z4952,Z1284,Z1284⟩,⟨(R u74 Z2178 74),(R Z5541 u29 29),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6444,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z3883,(R (R Z7795 u35 35) u99 99),Z565⟩,⟨(R u96 Z1446 96),Z5080,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2330,(R Z5713 u29 29),Z2330,Z2330⟩,⟨(R (R (R Z3127 u29 29) u53 53) u57 57),Z6740,(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R (R Z3127 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z777,Z4367,Z777,Z777⟩,⟨(R u96 Z1643 96),(R Z5266 u29 29),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),Z5938,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3318,(R Z6966 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3531,Z7375,(R Z165 u3 3)⟩,⟨(R Z1142 u85 85),Z4848,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2030,Z5439,Z2030,Z2030⟩,⟨(R (R Z2813 u51 51) u53 53),Z6294,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z356,Z3794,(R (R Z7602 u35 35) u99 99),Z356⟩,⟨(R u74 Z1339 74),Z4978,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2228,Z5569,Z2228,Z2228⟩,⟨Z2998,(R (R Z6575 u35 35) u99 99),Z2998,Z2998⟩⟩,⟨⟨(R (R Z644 u9 9) u29 29),Z4043,(R (R Z644 u9 9) u29 29),(R (R Z644 u9 9) u29 29)⟩,⟨Z1515,(R Z5139 u29 29),Z1515,Z1515⟩,⟨Z2346,(R Z5747 u29 29),Z2346,Z2346⟩,⟨Z3156,(R (R Z6809 u35 35) u99 99),Z3156,Z3156⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z4543 u29 29),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5312,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6016,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3341,(R Z7017 u118 118),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3617,Z7437,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1181,Z4915,Z1181,Z1181⟩,⟨(R u112 Z2071 112),Z5486,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2837,Z6350,Z2837,Z2837⟩⟩,⟨⟨Z403,Z3831,Z7712,Z403⟩,⟨Z1374,(R Z5004 u29 29),Z1374,Z1374⟩,⟨(R u48 Z2260 48),Z5624,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3035,Z6624,Z3035,Z3035⟩⟩,⟨⟨Z695,Z4191,Z695,Z695⟩,⟨(R u96 Z1557 96),Z5199,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),Z5807,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3207,Z6857,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4675,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1857 98),Z5346,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2605 113),Z6074,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3399,(R (R Z7098 u35 35) u99 99),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z272,Z3680,(R Z7482 u118 118),Z272⟩,⟨(R u96 Z1232 96),Z4936,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5519,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2921 113),Z6400,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z3864,(R (R Z7778 u35 35) u99 99),Z531⟩,⟨Z1409,Z5055,Z1409,Z1409⟩,⟨Z2306,Z5681,Z2306,Z2306⟩,⟨Z3055,(R Z6684 u118 118),Z3055,Z3055⟩⟩,⟨⟨Z741,Z4275,Z741,Z741⟩,⟨(R u96 Z1603 96),Z5233,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),Z5849,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3257,Z6932,Z3257,Z3257⟩⟩,⟨⟨Z1017,Z4745,Z1017,Z1017⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z5368 u29 29),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2664,Z6138,Z2664,Z2664⟩,⟨Z3452,Z7146,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3510,Z7345,(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),Z4805,(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53)⟩,⟨Z2006,Z5409,Z2006,Z2006⟩,⟨Z2754,Z6264,Z2754,Z2754⟩⟩,⟨⟨(R u67 Z331 67),Z3760,(R Z7547 u118 118),(R u67 Z331 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z4966,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2189,Z5545,Z2189,Z2189⟩,⟨Z2978,(R (R Z6500 u35 35) u99 99),Z2978,Z2978⟩⟩,⟨⟨(R u74 Z593 74),Z3975,Z7802,(R u74 Z593 74)⟩,⟨(R u96 Z1456 96),Z5088,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2334,(R Z5727 u29 29),Z2334,Z2334⟩,⟨Z3134,Z6745,Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4411,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5270,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2475 112),Z5958,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3322,Z6985,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3555,Z7400,(R u67 Z175 67)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4870,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2041 48),Z5453,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2821,Z6308,Z2821,Z2821⟩⟩,⟨⟨Z366,Z3813,(R (R Z7697 u35 35) u99 99),Z366⟩,⟨(R u74 Z1347 74),Z4985,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2238,Z5577,Z2238,Z2238⟩,⟨Z3009,(R (R (R Z6584 u35 35) u99 99) u118 118),Z3009,Z3009⟩⟩,⟨⟨Z660,Z4091,Z660,Z660⟩,⟨Z1519,(R Z5143 u29 29),Z1519,Z1519⟩,⟨(R u48 Z2350 48),(R Z5751 u29 29),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3165,(R (R Z6830 u35 35) u99 99),Z3165,Z3165⟩⟩,⟨⟨Z927,Z4579,Z927,Z927⟩,⟨(R u98 Z1752 98),Z5324,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2511 113),Z6030,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,(R (R Z7059 u35 35) u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3654,Z7443,(R u21 (R u1 Z213 1) 21)⟩,⟨(R Z1195 u85 85),Z4924,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2083,Z5497,Z2083,Z2083⟩,⟨Z2841,(R (R Z6366 u35 35) u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z498 74),Z3850,Z7716,(R u74 Z498 74)⟩,⟨Z1380,Z5018,Z1380,Z1380⟩,⟨(R u112 Z2274 112),Z5649,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3042,Z6640,Z3042,Z3042⟩⟩,⟨⟨(R u74 Z704 74),(R Z4211 u29 29),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1561 96),Z5208,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2388 112),Z5814,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3222,Z6887,Z3222,Z3222⟩⟩,⟨⟨(R u67 Z970 67),Z4695,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R Z1869 u99 99),Z5353,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R Z2626 u99 99),Z6088,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3430,Z7122,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z293,Z3701,Z7499,Z293⟩,⟨(R u96 Z1241 96),Z4940,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2159 u10 10),Z5524,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2930 113),(R (R Z6416 u35 35) u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3870,(R (R (R Z7782 u35 35) u99 99) u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨Z1413,Z5059,Z1413,Z1413⟩,⟨Z2312,Z5692,Z2312,Z2312⟩,⟨Z3075,Z6696,Z3075,Z3075⟩⟩,⟨⟨Z748,Z4303,Z748,Z748⟩,⟨(R u96 Z1607 96),(R Z5247 u29 29),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),Z5859,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3261,Z6939,Z3261,Z3261⟩⟩,⟨⟨Z1024,(R Z4757 u29 29),Z1024,Z1024⟩,⟨(R Z1946 u34 34),Z5373,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2672,(R Z6150 u118 118),Z2672,Z2672⟩,⟨Z3460,(R Z7153 u118 118),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,Z7167,(R u1 Z7 1)⟩,⟨Z1031,(R Z4773 u29 29),Z1031,Z1031⟩,⟨(R u98 Z1957 98),Z5379,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2677,Z6160,Z2677,Z2677⟩⟩,⟨⟨(R Z299 u66 66),Z3710,(R (R Z7531 u35 35) u99 99),(R Z299 u66 66)⟩,⟨Z1250,Z4945,Z1250,Z1250⟩,⟨Z2168,(R Z5532 u29 29),Z2168,Z2168⟩,⟨(R u113 Z2939 113),Z6428,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u67 Z547 67),Z3875,(R (R (R Z7788 u35 35) u99 99) u118 118),(R u67 Z547 67)⟩,⟨(R u32 Z1426 32),Z5065,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2317,Z5704,Z2317,Z2317⟩,⟨Z3100,Z6712,Z3100,Z3100⟩⟩,⟨⟨Z765,Z4335,Z765,Z765⟩,⟨(R u32 Z1629 32),(R Z5259 u29 29),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),Z5865,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6952,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z154,Z3519,(R (R Z7364 u35 35) u99 99),Z154⟩,⟨(R u21 Z1102 21),Z4818,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2019,(R Z5420 u29 29),Z2019,Z2019⟩,⟨Z2787,Z6278,Z2787,Z2787⟩⟩,⟨⟨(R u67 Z343 67),Z3765,Z7586,(R u67 Z343 67)⟩,⟨Z1316,Z4971,Z1316,Z1316⟩,⟨Z2208,Z5557,Z2208,Z2208⟩,⟨Z2989,Z6524,Z2989,Z2989⟩⟩,⟨⟨Z618,Z3995,(R Z7825 u118 118),Z618⟩,⟨Z1502,Z5107,Z1502,Z1502⟩,⟨Z2339,(R Z5737 u29 29),Z2339,Z2339⟩,⟨Z3145,(R (R Z6784 u35 35) u99 99),Z3145,Z3145⟩⟩,⟨⟨Z883,Z4503,Z883,Z883⟩,⟨(R u96 Z1652 96),Z5277,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2480 112),Z5988,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3327,(R (R Z7005 u35 35) u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z186,Z3564,Z7407,Z186⟩,⟨(R u21 Z1160 21),Z4904,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2050 48),(R Z5462 u29 29),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2829,Z6324,Z2829,Z2829⟩⟩,⟨⟨Z380,Z3823,(R (R Z7702 u35 35) u99 99),Z380⟩,⟨Z1355,Z4995,Z1355,Z1355⟩,⟨(R u48 Z2243 48),Z5583,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3026,(R (R Z6596 u35 35) u99 99),Z3026,Z3026⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4143,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z5164,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),Z5776,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3176,(R (R Z6850 u35 35) u99 99),Z3176,Z3176⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4615,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5330,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6046,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3384,(R (R Z7073 u35 35) u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z262,Z3665,(R (R Z7457 u35 35) u99 99),Z262⟩,⟨(R u32 Z1210 32),Z4929,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5503,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2873,Z6378,Z2873,Z2873⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3857,(R (R (R Z7771 u35 35) u99 99) u118 118),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1400,Z5033,Z1400,Z1400⟩,⟨(R u112 Z2285 112),(R Z5659 u29 29),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3047,Z6660,Z3047,Z3047⟩⟩,⟨⟨Z724,Z4235,Z724,Z724⟩,⟨(R u32 Z1580 32),Z5220,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),Z5831,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3235,Z6895,Z3235,Z3235⟩⟩,⟨⟨Z992,Z4719,Z992,Z992⟩,⟨Z1899,Z5359,Z1899,Z1899⟩,⟨Z2648,Z6114,Z2648,Z2648⟩,⟨Z3439,(R (R Z7138 u35 35) u99 99),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3496,Z7300,(R u1 Z38 1)⟩,⟨Z1039,Z4784,Z1039,Z1039⟩,⟨(R Z1974 u118 118),Z5390,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2718 113),Z6168,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z310,Z3724,(R (R Z7535 u35 35) u99 99),Z310⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z4949,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R u74 Z2172 74),(R Z5538 u29 29),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2959,Z6436,Z2959,Z2959⟩⟩,⟨⟨Z557,Z3880,(R (R Z7792 u35 35) u99 99),Z557⟩,⟨(R u96 Z1440 96),Z5076,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2327,(R Z5710 u29 29),Z2327,Z2327⟩,⟨Z3105,Z6734,Z3105,Z3105⟩⟩,⟨⟨Z773,Z4355,Z773,Z773⟩,⟨(R u32 Z1635 32),(R Z5263 u29 29),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2457 48),Z5871,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6958,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3525,(R (R Z7368 u35 35) u99 99),Z160⟩,⟨Z1121,Z4840,Z1121,Z1121⟩,⟨Z2027,Z5427,Z2027,Z2027⟩,⟨Z2807,Z6288,Z2807,Z2807⟩⟩,⟨⟨(R Z350 u69 69),Z3773,(R (R Z7599 u35 35) u99 99),(R Z350 u69 69)⟩,⟨Z1335,Z4975,Z1335,Z1335⟩,⟨Z2218,Z5563,Z2218,Z2218⟩,⟨Z2995,(R (R Z6572 u35 35) u99 99),Z2995,Z2995⟩⟩,⟨⟨Z633,Z4031,Z633,Z633⟩,⟨Z1511,Z5132,Z1511,Z1511⟩,⟨Z2343,(R Z5744 u29 29),Z2343,Z2343⟩,⟨Z3153,Z6790,Z3153,Z3153⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z4527 u29 29),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5303,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),Z6000,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3335,(R Z7011 u118 118),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3614,(R (R Z7414 u35 35) u99 99),(R u1 Z199 1)⟩,⟨(R u21 Z1164 21),(R Z4910 u29 29),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2065 112),Z5478,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2834,Z6340,Z2834,Z2834⟩⟩,⟨⟨Z392,Z3828,Z7706,Z392⟩,⟨Z1371,Z5000,Z1371,Z1371⟩,⟨(R u48 Z2254 48),Z5597,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3032,Z6608,Z3032,Z3032⟩⟩,⟨⟨(R Z692 u10 10),Z4175,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1548 96),Z5196,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),Z5792,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3190,(R (R Z6854 u35 35) u99 99),Z3190,Z3190⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4647,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1843 u35 35),Z5340,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6060,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3394,(R (R Z7086 u35 35) u99 99),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z267,Z3672,Z7471,Z267⟩,⟨(R u32 Z1219 32),Z4933,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5511,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2890 u118 118),Z6392,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z518,Z3861,(R (R Z7775 u35 35) u99 99),Z518⟩,⟨Z1406,Z5044,Z1406,Z1406⟩,⟨Z2302,Z5669,Z2302,Z2302⟩,⟨Z3051,Z6672,Z3051,Z3051⟩⟩,⟨⟨Z738,Z4251,Z738,Z738⟩,⟨(R u96 Z1600 96),Z5225,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),Z5836,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3252,(R (R Z6923 u35 35) u99 99),Z3252,Z3252⟩⟩,⟨⟨Z1014,Z4734,Z1014,Z1014⟩,⟨(R Z1918 u97 97),(R Z5365 u29 29),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6128,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3447,(R (R Z7142 u35 35) u99 99),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3503,Z7313,(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R u21 (R Z1063 u17 17) 21) u29 29),Z4799,(R (R u21 (R Z1063 u17 17) 21) u29 29),(R (R u21 (R Z1063 u17 17) 21) u29 29)⟩,⟨(R Z1999 u35 35),Z5403,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2748,Z6252,Z2748,Z2748⟩⟩,⟨⟨(R Z322 u3 3),Z3756,Z7539,(R Z322 u3 3)⟩,⟨Z1287,Z4956,Z1287,Z1287⟩,⟨(R u98 Z2179 98),Z5542,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6446,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z3884,(R (R Z7796 u35 35) u99 99),(R Z588 u10 10)⟩,⟨(R u96 Z1450 96),Z5082,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2331,(R Z5714 u29 29),Z2331,Z2331⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),Z6741,(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4375,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),(R Z5267 u29 29),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2472 112),Z5951,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3319,Z6969,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3533,Z7380,(R u67 Z172 67)⟩,⟨(R (R Z1143 u85 85) u118 118),(R Z4854 u29 29),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2032 48),Z5440,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2815,Z6296,Z2815,Z2815⟩⟩,⟨⟨Z357,Z3797,(R (R Z7603 u35 35) u99 99),Z357⟩,⟨(R u74 Z1341 74),Z4979,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2231,Z5570,Z2231,Z2231⟩,⟨Z2999,(R (R Z6576 u35 35) u99 99),Z2999,Z2999⟩⟩,⟨⟨Z647,Z4047,Z647,Z647⟩,⟨(R Z1516 u85 85),(R Z5140 u29 29),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2347,(R Z5748 u29 29),Z2347,Z2347⟩,⟨Z3157,Z6811,Z3157,Z3157⟩⟩,⟨⟨Z920,(R Z4547 u29 29),Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5317,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6020,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,Z7018,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3618,Z7438,(R u1 Z207 1)⟩,⟨Z1184,Z4921,Z1184,Z1184⟩,⟨(R u112 Z2073 112),Z5487,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2838,Z6352,Z2838,Z2838⟩⟩,⟨⟨Z404,Z3832,(R Z7713 u118 118),Z404⟩,⟨Z1375,(R Z5006 u29 29),Z1375,Z1375⟩,⟨(R u48 Z2261 48),Z5640,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3037,Z6626,Z3037,Z3037⟩⟩,⟨⟨(R Z697 u10 10),Z4195,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1558 96),Z5201,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),Z5809,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3208 u118 118),(R Z6864 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z967,Z4679,Z967,Z967⟩,⟨(R u98 Z1858 98),Z5347,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2612 113),Z6076,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3424,(R (R Z7119 u35 35) u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z287,Z3683,Z7487,Z287⟩,⟨(R u96 Z1235 96),Z4937,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,(R Z5521 u29 29),Z2136,Z2136⟩,⟨(R u113 Z2924 113),Z6406,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3866,(R (R Z7779 u35 35) u99 99),(R (R Z533 u3 3) u9 9)⟩,⟨Z1410,Z5056,Z1410,Z1410⟩,⟨Z2307,Z5683,Z2307,Z2307⟩,⟨Z3056,(R Z6686 u118 118),Z3056,Z3056⟩⟩,⟨⟨Z742,Z4279,Z742,Z742⟩,⟨(R u96 Z1604 96),Z5234,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),Z5852,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3258,Z6933,Z3258,Z3258⟩⟩,⟨⟨Z1018,Z4751,Z1018,Z1018⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z5369 u29 29),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2669,Z6142,Z2669,Z2669⟩,⟨Z3454,(R Z7147 u118 118),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3512,Z7346,(R (R u67 Z139 67) u99 99)⟩,⟨(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),Z4807,(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53)⟩,⟨Z2007,Z5414,Z2007,Z2007⟩,⟨(R (R Z2755 u50 50) u53 53),Z6270,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u67 Z332 67),Z3761,Z7551,(R u67 Z332 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z4967,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2193,Z5546,Z2193,Z2193⟩,⟨Z2984,Z6508,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z595 74),Z3979,(R Z7803 u118 118),(R u74 Z595 74)⟩,⟨(R u96 Z1457 96),(R Z5091 u29 29),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2335,(R Z5728 u29 29),Z2335,Z2335⟩,⟨Z3138,Z6746,Z3138,Z3138⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4415,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5271,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2476 112),Z5960,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3323,(R (R Z7001 u35 35) u99 99),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3557,(R (R Z7402 u35 35) u99 99),(R u67 Z176 67)⟩,⟨(R Z1147 u118 118),Z4875,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2044 48),(R Z5454 u29 29),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2822,(R (R Z6314 u35 35) u99 99),Z2822,Z2822⟩⟩,⟨⟨Z372,Z3816,(R (R Z7698 u35 35) u99 99),Z372⟩,⟨Z1348,(R Z4991 u29 29),Z1348,Z1348⟩,⟨(R Z2239 u99 99),Z5579,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3018,(R (R Z6586 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4115,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),(R Z5144 u29 29),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2351 48),Z5760,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3166,Z6831,Z3166,Z3166⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4583,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u98 Z1755 98),Z5325,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2512 113),Z6032,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,Z7061,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z247,Z3656,(R (R Z7453 u35 35) u99 99),Z247⟩,⟨(R Z1196 u85 85),Z4925,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2084,Z5498,Z2084,Z2084⟩,⟨Z2852,(R (R Z6367 u35 35) u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u74 Z501 74),Z3852,Z7717,(R u74 Z501 74)⟩,⟨Z1385,Z5020,Z1385,Z1385⟩,⟨(R u112 Z2275 112),(R Z5653 u29 29),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3043,Z6644,Z3043,Z3043⟩⟩,⟨⟨Z706,Z4215,Z706,Z706⟩,⟨Z1572,Z5210,Z1572,Z1572⟩,⟨(R u112 Z2389 112),Z5815,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3223,Z6890,Z3223,Z3223⟩⟩,⟨⟨(R u67 Z972 67),Z4703,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1871,Z5355,Z1871,Z1871⟩,⟨Z2628,Z6092,Z2628,Z2628⟩,⟨Z3433,(R Z7123 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3703,(R (R Z7513 u35 35) u99 99),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1242 96),(R Z4941 u29 29),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5526,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R u113 Z2933 113),Z6418,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u67 Z543 67),Z3871,(R (R Z7783 u35 35) u99 99),(R u67 Z543 67)⟩,⟨(R u32 Z1414 32),Z5061,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2313,Z5694,Z2313,Z2313⟩,⟨Z3077,Z6698,Z3077,Z3077⟩⟩,⟨⟨Z749,Z4307,Z749,Z749⟩,⟨(R u96 Z1608 96),Z5248,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),Z5860,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3262,Z6944,Z3262,Z3262⟩⟩,⟨⟨Z1027,Z4760,Z1027,Z1027⟩,⟨(R Z1950 u34 34),Z5374,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2673,(R Z6152 u118 118),Z2673,Z2673⟩,⟨Z3462,Z7155,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3491,Z7170,(R u1 Z14 1)⟩,⟨Z1036,Z4774,Z1036,Z1036⟩,⟨Z1959,Z5380,Z1959,Z1959⟩,⟨Z2678,Z6162,Z2678,Z2678⟩⟩,⟨⟨Z300,Z3716,(R (R Z7532 u35 35) u99 99),Z300⟩,⟨Z1254,Z4946,Z1254,Z1254⟩,⟨(R u74 Z2169 74),(R Z5533 u29 29),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2942,(R Z6430 u118 118),Z2942,Z2942⟩⟩,⟨⟨Z548,Z3876,(R (R (R Z7789 u35 35) u99 99) u118 118),Z548⟩,⟨(R u32 Z1430 32),Z5067,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2318,Z5705,Z2318,Z2318⟩,⟨Z3101,Z6713,Z3101,Z3101⟩⟩,⟨⟨Z770,Z4339,Z770,Z770⟩,⟨(R u32 Z1631 32),(R Z5260 u29 29),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2436 112),Z5866,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6954 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z156,Z3521,(R (R (R Z7365 u35 35) u99 99) u118 118),Z156⟩,⟨(R u21 Z1104 21),Z4820,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2024 u99 99),Z5422,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2795,Z6280,Z2795,Z2795⟩⟩,⟨⟨(R u67 Z344 67),Z3767,Z7587,(R u67 Z344 67)⟩,⟨(R Z1328 u10 10),Z4972,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2210 u35 35),Z5558,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2991,Z6528,Z2991,Z2991⟩⟩,⟨⟨Z620,Z4011,Z620,Z620⟩,⟨Z1504,Z5109,Z1504,Z1504⟩,⟨Z2340,(R Z5738 u29 29),Z2340,Z2340⟩,⟨Z3146,Z6786,Z3146,Z3146⟩⟩,⟨⟨Z895,Z4507,Z895,Z895⟩,⟨(R u96 Z1653 96),Z5284,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2481 112),(R (R Z5994 u35 35) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3328,(R (R Z7006 u35 35) u99 99),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z187,Z3566,Z7408,Z187⟩,⟨(R u21 Z1161 21),Z4905,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2058 112),(R Z5463 u29 29),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2830,Z6328,Z2830,Z2830⟩⟩,⟨⟨Z382,Z3825,(R (R Z7703 u35 35) u99 99),Z382⟩,⟨Z1360,Z4996,Z1360,Z1360⟩,⟨(R u48 Z2247 48),Z5584,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3028,(R (R Z6600 u35 35) u99 99),Z3028,Z3028⟩⟩,⟨⟨Z671,(R Z4147 u29 29),Z671,Z671⟩,⟨(R u32 Z1535 32),Z5189,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),Z5785,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3181,(R (R (R Z6851 u35 35) u99 99) u118 118),Z3181,Z3181⟩⟩,⟨⟨Z936,Z4619,Z936,Z936⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5332,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u113 Z2552 113),Z6048,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,Z7075,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z263,Z3666,(R (R Z7458 u35 35) u99 99),Z263⟩,⟨(R u32 Z1215 32),Z4930,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,Z5504,Z2110,Z2110⟩,⟨Z2876,Z6380,Z2876,Z2876⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3858,(R (R Z7772 u35 35) u99 99),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1401,Z5034,Z1401,Z1401⟩,⟨(R u112 Z2286 112),(R Z5660 u29 29),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3048,Z6664,Z3048,Z3048⟩⟩,⟨⟨Z735,Z4239,Z735,Z735⟩,⟨(R u32 Z1581 32),Z5221,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),Z5832,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3236,(R Z6896 u118 118),Z3236,Z3236⟩⟩,⟨⟨Z993,Z4723,Z993,Z993⟩,⟨Z1900,Z5360,Z1900,Z1900⟩,⟨(R (R Z2649 u50 50) u51 51),Z6116,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3443,(R (R Z7139 u35 35) u99 99),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3498,Z7301,(R u1 Z41 1)⟩,⟨Z1040,Z4785,Z1040,Z1040⟩,⟨Z1977,Z5393,Z1977,Z1977⟩,⟨(R u113 Z2719 113),Z6236,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z315,Z3733,(R (R Z7536 u35 35) u99 99),Z315⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z4950,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R u98 Z2176 98),(R Z5539 u29 29),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2962,Z6440,Z2962,Z2962⟩⟩,⟨⟨(R u67 Z558 67),Z3881,(R (R Z7793 u35 35) u99 99),(R u67 Z558 67)⟩,⟨(R u96 Z1444 96),(R Z5077 u29 29),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2328,(R Z5711 u29 29),Z2328,Z2328⟩,⟨Z3108,Z6737,Z3108,Z3108⟩⟩,⟨⟨Z774,Z4359,Z774,Z774⟩,⟨(R u32 Z1636 32),(R Z5264 u29 29),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),Z5872,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6960,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3528,(R (R Z7369 u35 35) u99 99),Z161⟩,⟨Z1133,Z4843,Z1133,Z1133⟩,⟨(R Z2028 u99 99),Z5429,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6290,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z353,Z3774,(R (R (R Z7600 u35 35) u99 99) u118 118),Z353⟩,⟨(R u74 Z1336 74),Z4976,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2219,Z5564,Z2219,Z2219⟩,⟨Z2996,(R (R Z6573 u35 35) u99 99),Z2996,Z2996⟩⟩,⟨⟨(R (R Z639 u9 9) u29 29),Z4035,(R (R Z639 u9 9) u29 29),(R (R Z639 u9 9) u29 29)⟩,⟨(R Z1513 u85 85),Z5137,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2344,(R Z5745 u29 29),Z2344,Z2344⟩,⟨Z3154,(R (R Z6797 u35 35) u99 99),Z3154,Z3154⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z4535 u29 29),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5308,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2485 112),Z6008,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3337,Z7013,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3615,Z7419,(R u21 (R u1 Z200 1) 21)⟩,⟨Z1167,Z4911,Z1167,Z1167⟩,⟨(R u112 Z2067 112),Z5480,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2835,Z6344,Z2835,Z2835⟩⟩,⟨⟨Z400,Z3829,(R Z7707 u118 118),Z400⟩,⟨Z1372,Z5001,Z1372,Z1372⟩,⟨(R u48 Z2255 48),(R Z5603 u29 29),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3033,Z6616,Z3033,Z3033⟩⟩,⟨⟨(R Z693 u10 10),Z4179,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1549 96),(R Z5197 u29 29),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),Z5794,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3205 u118 118),(R (R Z6855 u35 35) u99 99),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4663,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1844 u34 34),Z5342,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2602 113),(R (R Z6066 u35 35) u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,Z7088,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z268,Z3675,Z7476,Z268⟩,⟨(R u32 Z1221 32),Z4934,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5513,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2891,Z6396,Z2891,Z2891⟩⟩,⟨⟨Z519,Z3862,(R (R Z7776 u35 35) u99 99),Z519⟩,⟨Z1407,Z5046,Z1407,Z1407⟩,⟨Z2304,Z5671,Z2304,Z2304⟩,⟨Z3052,(R Z6676 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z739,Z4255,Z739,Z739⟩,⟨(R u96 Z1601 96),Z5227,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),Z5837,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3255,Z6924,Z3255,Z3255⟩⟩,⟨⟨Z1015,Z4737,Z1015,Z1015⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5366 u29 29),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2660,(R (R Z6134 u35 35) u99 99),Z2660,Z2660⟩,⟨Z3449,(R (R Z7143 u35 35) u99 99),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3505,(R (R Z7323 u35 35) u99 99),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),Z4801,(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,⟨Z2001,Z5404,Z2001,Z2001⟩,⟨Z2749,(R (R Z6258 u35 35) u99 99),Z2749,Z2749⟩⟩,⟨⟨(R Z323 u3 3),Z3758,Z7542,(R Z323 u3 3)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4958,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z5543,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6448,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z590,Z3885,Z7797,Z590⟩,⟨(R u96 Z1451 96),Z5085,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2332,(R Z5715 u29 29),Z2332,Z2332⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),Z6742,(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4387,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5268,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),Z5954,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3320,(R (R Z6983 u35 35) u99 99),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3542,Z7381,(R u67 Z173 67)⟩,⟨(R (R Z1144 u85 85) u118 118),(R Z4858 u29 29),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2038 48),Z5448,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2817,Z6298,Z2817,Z2817⟩⟩,⟨⟨Z359,Z3800,(R (R Z7604 u35 35) u99 99),Z359⟩,⟨Z1342,Z4981,Z1342,Z1342⟩,⟨(R Z2236 u99 99),Z5574,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3005,(R (R Z6580 u35 35) u99 99),Z3005,Z3005⟩⟩,⟨⟨Z648,Z4055,Z648,Z648⟩,⟨(R Z1517 u85 85),(R Z5141 u29 29),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2348,(R Z5749 u29 29),Z2348,Z2348⟩,⟨Z3158,(R Z6813 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z922,(R Z4551 u29 29),Z922,Z922⟩,⟨(R u98 Z1749 98),Z5319,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2507 113),Z6024,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3355,Z7020,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3619,(R Z7439 u118 118),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1192,Z4922,Z1192,Z1192⟩,⟨(R u112 Z2074 112),Z5495,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2839,Z6360,Z2839,Z2839⟩⟩,⟨⟨Z405,Z3842,Z7714,Z405⟩,⟨Z1376,(R Z5007 u29 29),Z1376,Z1376⟩,⟨(R u112 Z2269 112),Z5647,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3038,Z6632,Z3038,Z3038⟩⟩,⟨⟨(R u74 Z702 74),Z4199,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1559 96),Z5205,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),Z5811,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3210 u118 118),Z6885,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u67 Z968 67),Z4683,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u98 Z1859 98),Z5349,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2614 113),(R Z6084 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3425,Z7120,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z288,Z3684,(R (R Z7492 u35 35) u99 99),Z288⟩,⟨(R u96 Z1236 96),Z4938,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2142,Z5522,Z2142,Z2142⟩,⟨(R u113 Z2927 113),Z6408,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3868,(R (R Z7780 u35 35) u99 99),(R (R Z534 u3 3) u9 9)⟩,⟨Z1411,Z5057,Z1411,Z1411⟩,⟨Z2308,Z5684,Z2308,Z2308⟩,⟨Z3060,(R Z6688 u118 118),Z3060,Z3060⟩⟩,⟨⟨Z743,Z4291,Z743,Z743⟩,⟨(R u96 Z1605 96),(R Z5236 u29 29),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),Z5853,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3259,Z6935,Z3259,Z3259⟩⟩,⟨⟨Z1019,Z4754,Z1019,Z1019⟩,⟨Z1924,(R Z5370 u29 29),Z1924,Z1924⟩,⟨Z2670,Z6144,Z2670,Z2670⟩,⟨Z3455,Z7149,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3514,(R Z7348 u118 118),Z141⟩,⟨Z1095,Z4814,Z1095,Z1095⟩,⟨Z2013,Z5416,Z2013,Z2013⟩,⟨(R (R Z2756 u50 50) u53 53),Z6272,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u67 Z333 67),Z3762,Z7566,(R u67 Z333 67)⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z4968 u29 29),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2201,Z5547,Z2201,Z2201⟩,⟨Z2985,Z6512,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z605 74),Z3983,Z7805,(R u74 Z605 74)⟩,⟨(R u96 Z1458 96),Z5103,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2336,(R Z5730 u29 29),Z2336,Z2336⟩,⟨Z3140,(R (R Z6770 u35 35) u99 99),Z3140,Z3140⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4419,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5272,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2477 112),Z5972,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3324,(R (R Z7002 u35 35) u99 99),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3559,Z7403,(R u67 Z177 67)⟩,⟨Z1148,Z4877,Z1148,Z1148⟩,⟨(R u48 Z2045 48),(R Z5455 u29 29),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2823,(R (R Z6316 u35 35) u99 99),Z2823,Z2823⟩⟩,⟨⟨Z377,Z3817,(R (R Z7699 u35 35) u99 99),Z377⟩,⟨(R u74 Z1349 74),Z4992,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2240 u99 99),Z5580,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6588 u35 35) u99 99),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4123,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1531 32),(R Z5145 u29 29),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),Z5764,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3167,Z6832,Z3167,Z3167⟩⟩,⟨⟨(R Z931 u81 81),Z4603,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5327,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2515 113),Z6040,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,Z7064,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z258,Z3658,(R (R Z7454 u35 35) u99 99),Z258⟩,⟨(R Z1198 u85 85),(R Z4926 u29 29),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2105 u9 9),Z5499,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2864,(R (R Z6368 u35 35) u99 99),Z2864,Z2864⟩⟩,⟨⟨(R u74 Z504 74),Z3853,(R Z7718 u118 118),(R u74 Z504 74)⟩,⟨Z1388,Z5028,Z1388,Z1388⟩,⟨(R u112 Z2279 112),(R Z5655 u29 29),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3044,Z6648,Z3044,Z3044⟩⟩,⟨⟨(R u74 Z714 74),Z4223,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1577 32),(R Z5211 u29 29),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),Z5816,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3225,(R (R Z6892 u35 35) u99 99),Z3225,Z3225⟩⟩,⟨⟨(R u67 Z979 67),Z4707,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R Z1894 u53 53),Z5356,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2645,Z6094,Z2645,Z2645⟩,⟨Z3434,Z7124,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3704,Z7514,(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1244 96),Z4942,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2164 98),Z5528,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u113 Z2934 113),Z6420,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,Z3872,(R (R Z7784 u35 35) u99 99),Z544⟩,⟨(R u32 Z1419 32),(R Z5062 u29 29),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2314,Z5695,Z2314,Z2314⟩,⟨Z3078,Z6700,Z3078,Z3078⟩⟩,⟨⟨Z761,Z4315,Z761,Z761⟩,⟨Z1624,Z5255,Z1624,Z1624⟩,⟨(R u112 Z2432 112),Z5862,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3264,Z6946,Z3264,Z3264⟩⟩,⟨⟨Z1028,Z4762,Z1028,Z1028⟩,⟨(R u98 Z1951 98),Z5375,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2674,Z6153,Z2674,Z2674⟩,⟨Z3465,Z7157,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3493,Z7296,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1037,Z4775,Z1037,Z1037⟩,⟨(R u98 Z1963 98),Z5381,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2679,Z6164,Z2679,Z2679⟩⟩,⟨⟨Z308,Z3719,(R (R Z7533 u35 35) u99 99),Z308⟩,⟨(R (R (R Z1275 u9 9) u17 17) u29 29),Z4947,(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨(R u98 Z2170 98),(R Z5534 u29 29),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2946,(R Z6432 u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u67 Z555 67),Z3877,(R (R (R Z7790 u35 35) u99 99) u118 118),(R u67 Z555 67)⟩,⟨(R u32 Z1431 32),Z5074,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2319,Z5706,Z2319,Z2319⟩,⟨Z3103,(R (R Z6722 u35 35) u99 99),Z3103,Z3103⟩⟩,⟨⟨Z771,Z4347,Z771,Z771⟩,⟨(R u32 Z1632 32),(R Z5261 u29 29),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2437 112),Z5869,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6956,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3522,(R (R Z7366 u35 35) u99 99),Z158⟩,⟨(R u21 Z1105 21),Z4822,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2025 u99 99),Z5423,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2796,Z6282,Z2796,Z2796⟩⟩,⟨⟨(R u67 Z345 67),Z3769,(R (R Z7597 u35 35) u99 99),(R u67 Z345 67)⟩,⟨(R Z1330 u10 10),Z4973,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2212,Z5560,Z2212,Z2212⟩,⟨Z2993,Z6532,Z2993,Z2993⟩⟩,⟨⟨Z622,Z4015,Z622,Z622⟩,⟨Z1505,(R Z5116 u29 29),Z1505,Z1505⟩,⟨Z2341,(R Z5739 u29 29),Z2341,Z2341⟩,⟨Z3147,Z6787,Z3147,Z3147⟩⟩,⟨⟨Z897,Z4511,Z897,Z897⟩,⟨(R u96 Z1654 96),Z5298,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),(R (R Z5996 u35 35) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3331,(R (R Z7007 u35 35) u99 99),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3578,Z7409,(R Z193 u66 66)⟩,⟨(R u21 Z1162 21),Z4907,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2061 112),Z5473,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2831,(R Z6332 u118 118),Z2831,Z2831⟩⟩,⟨⟨Z383,Z3826,(R (R Z7704 u35 35) u99 99),Z383⟩,⟨Z1362,Z4997,Z1362,Z1362⟩,⟨(R u48 Z2248 48),Z5585,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3030,Z6604,Z3030,Z3030⟩⟩,⟨⟨Z679,Z4155,Z679,Z679⟩,⟨(R u96 Z1546 96),Z5193,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2363 48),Z5787,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3182,(R (R Z6852 u35 35) u99 99),Z3182,Z3182⟩⟩,⟨⟨Z941,Z4631,Z941,Z941⟩,⟨Z1818,Z5336,Z1818,Z1818⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6050,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3388,Z7078,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z265,Z3668,(R (R Z7459 u35 35) u99 99),Z265⟩,⟨(R u32 Z1216 32),Z4931,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2115,Z5505,Z2115,Z2115⟩,⟨(R Z2887 u118 118),(R Z6384 u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3859,(R (R Z7773 u35 35) u99 99),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1402,Z5035,Z1402,Z1402⟩,⟨(R u112 Z2287 112),(R Z5661 u29 29),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3049,Z6668,Z3049,Z3049⟩⟩,⟨⟨Z736,Z4243,Z736,Z736⟩,⟨(R u32 Z1582 32),Z5223,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),Z5833,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3248,Z6897,Z3248,Z3248⟩⟩,⟨⟨Z999,Z4727,Z999,Z999⟩,⟨Z1905,Z5362,Z1905,Z1905⟩,⟨(R (R Z2650 u50 50) u51 51),Z6118,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3445,(R (R (R Z7140 u35 35) u99 99) u118 118),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3500,(R (R Z7311 u35 35) u99 99),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1041,Z4787,Z1041,Z1041⟩,⟨Z1993,Z5394,Z1993,Z1993⟩,⟨(R u113 Z2724 113),Z6242,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z320,Z3737,(R (R Z7537 u35 35) u99 99),Z320⟩,⟨Z1281,Z4951,Z1281,Z1281⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z5540 u29 29),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z2965,Z6442,Z2965,Z2965⟩⟩,⟨⟨(R Z561 u73 73),Z3882,(R (R Z7794 u35 35) u99 99),(R Z561 u73 73)⟩,⟨(R u96 Z1445 96),Z5078,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2329,(R Z5712 u29 29),Z2329,Z2329⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6739 u35 35) u99 99),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z775,Z4363,Z775,Z775⟩,⟨(R u32 Z1642 32),(R Z5265 u29 29),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2462 48),Z5930,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3317,(R (R Z6962 u35 35) u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3530,Z7370,(R Z164 u3 3)⟩,⟨Z1138,Z4846,Z1138,Z1138⟩,⟨(R Z2029 u99 99),Z5430,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6292,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z354,Z3793,(R (R Z7601 u35 35) u99 99),Z354⟩,⟨Z1338,Z4977,Z1338,Z1338⟩,⟨Z2227,Z5565,Z2227,Z2227⟩,⟨Z2997,(R (R Z6574 u35 35) u99 99),Z2997,Z2997⟩⟩,⟨⟨(R (R Z643 u9 9) u29 29),Z4039,(R (R Z643 u9 9) u29 29),(R (R Z643 u9 9) u29 29)⟩,⟨(R Z1514 u85 85),(R Z5138 u29 29),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2345,(R Z5746 u29 29),Z2345,Z2345⟩,⟨Z3155,Z6805,Z3155,Z3155⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z4539 u29 29),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5309,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2487 112),(R Z6012 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3339,Z7016,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3616,(R (R Z7435 u35 35) u99 99),(R u1 Z205 1)⟩,⟨Z1173,Z4913,Z1173,Z1173⟩,⟨(R u112 Z2070 112),Z5484,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2836,Z6348,Z2836,Z2836⟩⟩,⟨⟨Z401,Z3830,Z7710,Z401⟩,⟨Z1373,(R Z5002 u29 29),Z1373,Z1373⟩,⟨(R u48 Z2259 48),(R Z5607 u29 29),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3034,Z6620,Z3034,Z3034⟩⟩,⟨⟨(R Z694 u10 10),Z4187,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1556 96),Z5198,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),Z5801,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3206 u118 118),Z6856,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4667,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1856 98),Z5344,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2603 113),Z6070,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3397,(R Z7090 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z270,Z3677,(R Z7480 u118 118),Z270⟩,⟨(R u96 Z1229 96),Z4935,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5514,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z2892 u118 118),Z6398,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z522,Z3863,(R (R (R Z7777 u35 35) u99 99) u118 118),Z522⟩,⟨Z1408,Z5053,Z1408,Z1408⟩,⟨Z2305,Z5679,Z2305,Z2305⟩,⟨Z3054,(R Z6680 u118 118),Z3054,Z3054⟩⟩,⟨⟨Z740,Z4259,Z740,Z740⟩,⟨(R u96 Z1602 96),Z5231,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),Z5848,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3256,Z6925,Z3256,Z3256⟩⟩,⟨⟨Z1016,Z4739,Z1016,Z1016⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z5367 u29 29),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2662,(R (R Z6136 u35 35) u99 99),Z2662,Z2662⟩,⟨Z3451,(R (R Z7144 u35 35) u99 99),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3506,(R (R Z7344 u35 35) u99 99),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z4802 u29 29),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z2002 u35 35),Z5405,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2750,(R (R Z6260 u35 35) u99 99),Z2750,Z2750⟩⟩,⟨⟨(R Z326 u3 3),Z3759,Z7545,(R Z326 u3 3)⟩,⟨(R Z1302 u81 81),Z4960,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z5544,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z2976,(R (R Z6498 u35 35) u99 99),Z2976,Z2976⟩⟩,⟨⟨(R Z591 u10 10),Z3886,(R Z7798 u118 118),(R Z591 u10 10)⟩,⟨(R u96 Z1452 96),Z5087,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,(R Z5721 u29 29),Z2333,Z2333⟩,⟨Z3133,(R Z6743 u118 118),Z3133,Z3133⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4407,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5269,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2474 112),Z5956,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3321,Z6984,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3553,Z7382,(R u67 Z174 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4868,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2039 48),Z5451,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2818,Z6300,Z2818,Z2818⟩⟩,⟨⟨Z360,Z3810,Z7611,Z360⟩,⟨(R u74 Z1343 74),Z4983,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2237 u99 99),Z5576,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3006,(R (R (R Z6582 u35 35) u99 99) u118 118),Z3006,Z3006⟩⟩,⟨⟨Z654,Z4067,Z654,Z654⟩,⟨(R Z1518 u85 85),(R Z5142 u29 29),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2349 48),(R Z5750 u29 29),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3163,Z6816,Z3163,Z3163⟩⟩,⟨⟨Z924,Z4575,Z924,Z924⟩,⟨(R u98 Z1750 98),Z5323,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2508 113),Z6026,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,(R Z7022 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3620,Z7441,(R u1 Z212 1)⟩,⟨Z1194,Z4923,Z1194,Z1194⟩,⟨(R u112 Z2076 112),Z5496,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,(R (R Z6365 u35 35) u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z497 74),Z3847,Z7715,(R u74 Z497 74)⟩,⟨Z1379,Z5013,Z1379,Z1379⟩,⟨(R u112 Z2273 112),Z5648,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3041,(R Z6636 u118 118),Z3041,Z3041⟩⟩,⟨⟨(R u74 Z703 74),Z4207,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1560 96),Z5206,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),Z5813,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3211,Z6886,Z3211,Z3211⟩⟩,⟨⟨Z969,Z4687,Z969,Z969⟩,⟨(R u98 Z1860 98),Z5351,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2616 113),Z6086,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3427,Z7121,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z289,Z3699,Z7493,Z289⟩,⟨(R u96 Z1238 96),Z4939,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2158 u10 10) u34 34),Z5523,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R u113 Z2928 113),(R (R Z6414 u35 35) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3869,(R (R Z7781 u35 35) u99 99),(R (R Z536 u3 3) u9 9)⟩,⟨Z1412,Z5058,Z1412,Z1412⟩,⟨Z2311,Z5686,Z2311,Z2311⟩,⟨Z3061,Z6692,Z3061,Z3061⟩⟩,⟨⟨Z746,Z4299,Z746,Z746⟩,⟨(R u96 Z1606 96),Z5237,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),Z5857,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3260,(R (R Z6937 u35 35) u99 99),Z3260,Z3260⟩⟩,⟨⟨Z1022,Z4756,Z1022,Z1022⟩,⟨Z1934,(R Z5372 u29 29),Z1934,Z1934⟩,⟨Z2671,Z6148,Z2671,Z2671⟩,⟨Z3456,Z7151,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3515,(R (R Z7362 u35 35) u99 99),Z152⟩,⟨(R u21 Z1099 21),Z4816,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2017,Z5417,Z2017,Z2017⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6274 u118 118),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z334,Z3763,(R (R Z7579 u35 35) u99 99),Z334⟩,⟨Z1307,Z4969,Z1307,Z1307⟩,⟨Z2202,Z5548,Z2202,Z2202⟩,⟨Z2987,(R Z6516 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u74 Z607 74),Z3987,Z7817,(R u74 Z607 74)⟩,⟨Z1498,(R Z5104 u29 29),Z1498,Z1498⟩,⟨Z2337,(R Z5731 u29 29),Z2337,Z2337⟩,⟨Z3141,Z6779,Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4463,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5274,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2478 112),Z5978,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3325,(R (R Z7003 u35 35) u99 99),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z184,Z3560,Z7404,Z184⟩,⟨(R u21 Z1149 21),Z4900,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2047 48),(R Z5459 u29 29),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2827,Z6320,Z2827,Z2827⟩⟩,⟨⟨Z378,Z3820,(R (R (R Z7700 u35 35) u99 99) u118 118),Z378⟩,⟨(R u74 Z1350 74),Z4993,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2241 u99 99),Z5581,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6592 u35 35) u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4131,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1532 32),(R Z5146 u29 29),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2359 48),Z5765,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3168,(R (R Z6848 u35 35) u99 99),Z3168,Z3168⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4607,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5328,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6042,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3378,Z7068,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z260,Z3660,(R (R Z7455 u35 35) u99 99),Z260⟩,⟨Z1199,Z4927,Z1199,Z1199⟩,⟨(R (R Z2107 u9 9) u57 57),Z5501,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2865,Z6370,Z2865,Z2865⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3854,(R (R Z7769 u35 35) u99 99),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1390,Z5029,Z1390,Z1390⟩,⟨(R u112 Z2280 112),(R Z5657 u29 29),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3045,Z6652,Z3045,Z3045⟩⟩,⟨⟨(R u74 Z715 74),Z4227,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1578 32),Z5212,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2401,Z5825,Z2401,Z2401⟩,⟨Z3226,Z6893,Z3226,Z3226⟩⟩,⟨⟨(R Z984 u81 81),Z4711,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1896 u53 53),Z5357,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2646,Z6096,Z2646,Z2646⟩,⟨Z3436,Z7125,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3706,Z7515,(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1245 96),Z4943,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2166 74),Z5529,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 Z2936 113),Z6424,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z545,Z3873,(R (R Z7786 u35 35) u99 99),Z545⟩,⟨(R u32 Z1420 32),Z5063,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2315,Z5696,Z2315,Z2315⟩,⟨Z3080,Z6704,Z3080,Z3080⟩⟩,⟨⟨Z763,(R Z4327 u29 29),Z763,Z763⟩,⟨(R u32 Z1627 32),Z5257,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2433 112),Z5863,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6950 u35 35) u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1029,Z4769,Z1029,Z1029⟩,⟨Z1954,Z5376,Z1954,Z1954⟩,⟨Z2675,Z6156,Z2675,Z2675⟩,⟨Z3467,Z7161,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39054 ok39054)
