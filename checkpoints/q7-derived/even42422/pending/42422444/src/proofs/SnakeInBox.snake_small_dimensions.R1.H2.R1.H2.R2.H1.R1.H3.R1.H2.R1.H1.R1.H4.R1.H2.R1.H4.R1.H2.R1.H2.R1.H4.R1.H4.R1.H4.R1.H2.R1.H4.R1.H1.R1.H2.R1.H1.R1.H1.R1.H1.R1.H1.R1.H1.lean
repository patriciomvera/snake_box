import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s19751 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7379454313390888255504) (lf 2113540) (lf 2113540)) (lf 8120639543) (lf 6241869853) (lf 3539297)) (node (node (lf 1216014783430770703) (lf 8855392005370522796062) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 17114325175) (lf 16846282987) (lf 878296495538143256)) (node (node (lf 1270064576834289691) (lf 111060070252556) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 43435743043599) (lf 16712114393) (lf 1080956280485314600)) (node (node (lf 1417261) (lf 9224281854147646013476) (lf 1417261) (lf 1417261)) (lf 134155184283858) (lf 3211543) (lf 1135009371618508858))) (node (node (node (lf 2483134469) (lf 8855193843688383250456) (lf 2483134469) (lf 2483134469)) (lf 9150418326558640242840) (lf 16980353181) (lf 3277175)) (node (node (lf 79724190736521) (lf 9371873823335123632168) (lf 79724190736521) (lf 79724190736521)) (lf 1728707) (lf 1648386740367253550) (lf 1135014318682636312)) (node (node (lf 120956816408716) (lf 111060204470286) (lf 120956816408716) (lf 120956816408716)) (lf 936862535504150670) (lf 140204578660539) (lf 819750800632234030)) (node (node (lf 909359) (lf 137452510462026) (lf 909359) (lf 909359)) (lf 118211594469526) (lf 3211559) (lf 1080976071694614604))) (node (node (node (lf 900812294652502148) (lf 7822131141761518780444) (lf 900812294652502148) (lf 900812294652502148)) (lf 4094124061) (lf 1810641) (lf 3539325)) (node (node (lf 5704687641) (lf 9298113886230101524552) (lf 5704687641) (lf 5704687641)) (lf 13490512009) (lf 1974511) (lf 1080953531236483100)) (node (node (lf 104464276177038) (lf 108861718052886) (lf 104464276177038) (lf 104464276177038)) (lf 16174948559) (lf 16980549853) (lf 927840490224205876)) (node (lf 7583703081) (lf 14564368585) (lf 3506497) (lf 1135023665269669972))) (node (node (node (lf 112710479126669) (lf 7822347314543632957468) (lf 112710479126669) (lf 112710479126669)) (lf 16980091037) (lf 1892551) (lf 900809545336029200)) (node (node (lf 963857191877664914) (lf 130851011411976) (lf 963857191877664914) (lf 963857191877664914)) (lf 51132458688525) (lf 139104933028021) (lf 1116982328389730334)) (node (node (lf 19730448430) (lf 134150754304026) (lf 19730448430) (lf 19730448430)) (lf 120410953375891) (lf 3293443) (lf 1116992774085738550)) (node (lf 134153036562613) (lf 138003542139091) (lf 3359055) (lf 1144046257687216240)))) (node (node (node (node (lf 1597573) (lf 8855220860888101011472) (lf 1597573) (lf 1597573)) (lf 3825541145) (lf 8389369933) (lf 3211631)) (node (node (lf 113811198713999) (lf 7379517376979811090472) (lf 113811198713999) (lf 113811198713999)) (lf 9371806279240076607646) (lf 16980517037) (lf 819744752580083736)) (node (node (lf 120407060603019) (lf 7305586271203111387150) (lf 120407060603019) (lf 120407060603019)) (lf 100949364644900102929432590) (lf 136905573990584) (lf 783720904101576748)) (node (node (lf 3020201997) (lf 1720402) (lf 3020201997) (lf 3020201997)) (lf 47834326425623) (lf 3424537) (lf 954873083104755784))) (node (node (node (lf 11074117765) (lf 9297942723055982067736) (lf 11074117765) (lf 11074117765)) (lf 8254906427) (lf 6376087583) (lf 3449251)) (node (node (lf 114910844559503) (lf 9371900844932887904296) (lf 114910844559503) (lf 114910844559503)) (lf 179226167279687) (lf 140203907735727) (lf 783715955829489692)) (node (node (lf 1302559) (lf 115458251046926) (lf 1302559) (lf 1302559)) (lf 1712209) (lf 9372081034554964132026) (lf 954858789453594670)) (node (node (lf 104465417232526) (lf 137455329034356) (lf 104465417232526) (lf 104465417232526)) (lf 8120901719) (lf 3326247) (lf 954876381639639118))) (node (node (node (lf 10403045515) (lf 7600815248872875294748) (lf 10403045515) (lf 10403045515)) (lf 4094009373) (lf 1990887) (lf 734170311808974864)) (node (node (lf 30238650343447) (lf 76974940848136) (lf 30238650343447) (lf 30238650343447)) (lf 1663051) (lf 1974481) (lf 878294296917508126)) (node (node (lf 3020234789) (lf 137449020801046) (lf 3020234789) (lf 3020234789)) (lf 14027432081) (lf 2089087) (lf 1080962877555081268)) (node (lf 11879702673) (lf 14564270233) (lf 3227975) (lf 1117010366271782998))) (node (node (node (lf 7526974222789667537028) (lf 9372080982320913285148) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 4228341807) (lf 16711999657) (lf 954870333050617872)) (node (node (lf 10330573028832560988168) (lf 8781289767206029213708) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 14027432139) (lf 1117027414004367540) (lf 783718705078321192)) (node (node (lf 2751766537) (lf 115459056353306) (lf 2751766537) (lf 2751766537)) (lf 8929206034056095482002) (lf 3449251) (lf 900822190994817082)) (node (lf 466999) (lf 138003407855819) (lf 3277139) (lf 1144052856904466556)))) (node (node (node (node (lf 1335443) (lf 5829873772398985314328) (lf 1335443) (lf 1335443)) (lf 12416639129) (lf 14832853197) (lf 3342703)) (node (node (lf 927837190414786698) (lf 7600959370658021179432) (lf 927837190414786698) (lf 927837190414786698)) (lf 1564857) (lf 138554573144236) (lf 900827138058944536)) (node (node (lf 8043492070650799079562) (lf 84671925010446) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 131405666967751) (lf 68727731871803) (lf 918828892922937388)) (node (node (lf 12684992677) (lf 111063962566726) (lf 12684992677) (lf 12684992677)) (lf 119311441748167) (lf 3473693) (lf 1080973872671359048))) (node (node (node (lf 40134926016521) (lf 9297978751853001097240) (lf 40134926016521) (lf 40134926016521)) (lf 138001528610971) (lf 8523604047) (lf 3309947)) (node (node (lf 936845489248256140) (lf 9372026945722454507560) (lf 936845489248256140) (lf 936845489248256140)) (lf 1035945575462789314) (lf 9372026984762366017710) (lf 878304192388087836)) (node (node (lf 10551960982613777399822) (lf 84672461881366) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 5436465169) (lf 14020088513050675216444) (lf 1080959579020197934)) (node (node (lf 1450033) (lf 130855440597066) (lf 1450033) (lf 1450033)) (lf 5973385241) (lf 3244331) (lf 1117005968225271886))) (node (node (node (lf 1155085) (lf 7822203199355556839452) (lf 1155085) (lf 1155085)) (lf 12685107373) (lf 1925315) (lf 734173610343907344)) (node (node (lf 1252047979033067543) (lf 7305586267904576503816) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 181425459019851) (lf 16846315731) (lf 837759151492251678)) (node (node (lf 99517413531813) (lf 90170288537626) (lf 99517413531813) (lf 99517413531813)) (lf 8855378520966094717072) (lf 17114808558) (lf 837769597188259894)) (node (lf 16174686381) (lf 67626341195859) (lf 3195211) (lf 1144031966183538774))) (node (node (node (lf 7527046286980976582788) (lf 7822176178857304195102) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 4228243487) (lf 16711753897) (lf 981891930814890000)) (node (node (lf 972878684850667656) (lf 7748308127873434304524) (lf 972878684850667656) (lf 972878684850667656)) (lf 13758980237) (lf 8523817015) (lf 837761900606865448)) (node (node (lf 11342749833) (lf 1343524) (lf 11342749833) (lf 11342749833)) (lf 7852433491) (lf 3211535) (lf 927843788759089210)) (node (lf 12752191671) (lf 1126020867820241098) (lf 3391835) (lf 6715299469142098378768)))) (node (node (node (node (lf 872488965) (lf 6420178589958019465240) (lf 872488965) (lf 872488965)) (lf 16711622837) (lf 16980353237) (lf 3482023)) (node (node (lf 10035389073414974177288) (lf 7822347321140702724136) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1515697) (lf 69826572574799) (lf 981874339165716504)) (node (node (lf 10478164998020038606860) (lf 90169483231246) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 113813078204559) (lf 140204713140443) (lf 1080958479508570156)) (node (node (lf 1433647) (lf 137452242026566) (lf 1433647) (lf 1433647)) (lf 118761685926086) (lf 3440927) (lf 954875282128011340))) (node (node (node (lf 110512261243017) (lf 9298122867041077215256) (lf 110512261243017) (lf 110512261243017)) (lf 137451705688218) (lf 761937) (lf 3416479)) (node (node (lf 14161207443) (lf 9298113871936450363438) (lf 14161207443) (lf 14161207443)) (lf 1477229061658451976) (lf 202317723713616) (lf 954852741669879836)) (node (node (lf 105014032031887) (lf 111060741341206) (lf 105014032031887) (lf 105014032031887)) (lf 5436416017) (lf 139105067245789) (lf 819754099167117364)) (node (node (lf 3288703017) (lf 137453047332946) (lf 3288703017) (lf 3288703017)) (lf 14564384981) (lf 3350935) (lf 963886881576763476))) (node (node (node (lf 42334217805837) (lf 8855256896282189807644) (lf 42334217805837) (lf 42334217805837)) (lf 12685058205) (lf 1089999768120737954) (lf 783715955024183312)) (node (node (lf 118208171548823) (lf 130851011411976) (lf 118208171548823) (lf 118208171548823)) (lf 8634058123378647646346) (lf 66528305913909) (lf 963859941058854942)) (node (node (lf 810742502000967812) (lf 1261594) (lf 810742502000967812) (lf 810742502000967812)) (lf 185823505580115) (lf 3195139) (lf 963870386754863158)) (node (lf 1482805) (lf 67626072694811) (lf 3391821) (lf 1135026963804553306))) (node (node (node (lf 43433863553039) (lf 6715398556030482104350) (lf 43433863553039) (lf 43433863553039)) (lf 12819325087) (lf 136354878521512) (lf 734172511369134104)) (node (node (lf 50029859676187) (lf 1146892) (lf 50029859676187) (lf 50029859676187)) (lf 1695823) (lf 205617131094070) (lf 927833893154439208)) (node (node (lf 3959808045) (lf 115459727441956) (lf 3959808045) (lf 3959808045)) (lf 1098999269854716114) (lf 3457297) (lf 963877535123947578)) (node (lf 1515577) (lf 1810525) (lf 3440993) (lf 7895891089861657165840))))) (node (node (node (node (node (lf 1138821) (lf 7600815242275805528080) (lf 1138821) (lf 1138821)) (lf 3825639465) (lf 6241820749) (lf 3424613)) (node (node (lf 113809185431691) (lf 7379481348182792060968) (lf 113809185431691) (lf 113809185431691)) (lf 12819226783) (lf 16040943819) (lf 783715955561054232)) (node (node (lf 102815008792731) (lf 115458116829196) (lf 102815008792731) (lf 102815008792731)) (lf 61028197556239) (lf 16712114361) (lf 1116985077504344104)) (node (node (lf 3288703013) (lf 9224317882944665042980) (lf 3288703013) (lf 3288703013)) (lf 134155184308437) (lf 3277079) (lf 1135014320964337722))) (node (node (node (lf 303109) (lf 9297915701458217795608) (lf 303109) (lf 303109)) (lf 1531963) (lf 6376087639) (lf 3342711)) (node (node (lf 97316511015053) (lf 7896161319033439420456) (lf 97316511015053) (lf 97316511015053)) (lf 1630279) (lf 1648379043718479918) (lf 1144003925751349272)) (node (node (lf 120958896808090) (lf 115458251046926) (lf 120958896808090) (lf 120958896808090)) (lf 1071971074416656526) (lf 138005018534075) (lf 837765199141748782)) (node (node (lf 7449468943) (lf 130855977467986) (lf 7449468943) (lf 7449468943)) (lf 1777753) (lf 3227943) (lf 1117004868713644108))) (node (node (node (lf 9597722763) (lf 7895918118056491204636) (lf 9597722763) (lf 9597722763)) (lf 8389107771) (lf 1777873) (lf 3359103)) (node (node (lf 5704687645) (lf 9298113888429124780108) (lf 5704687645) (lf 5704687645)) (lf 14027399305) (lf 16175194321) (lf 1116982328255512604)) (node (node (lf 1351843) (lf 115458787917846) (lf 1351843) (lf 1351843)) (lf 14027448465) (lf 16980549821) (lf 954862087988478004)) (node (lf 7583703057) (lf 16711885013) (lf 3522881) (lf 1144030864524427348))) (node (node (node (lf 112710479093893) (lf 8855364982673246896156) (lf 112710479093893) (lf 112710479093893)) (lf 9298010295745849426076) (lf 16040911047) (lf 918823943845543952)) (node (node (lf 963870386017198226) (lf 134149546344456) (lf 963870386017198226) (lf 963870386017198226)) (lf 1495245659191222346) (lf 136905641074869) (lf 1134996726899245086)) (node (node (lf 1384489) (lf 137449289236506) (lf 1384489) (lf 1384489)) (lf 8043744303020015894674) (lf 3318163) (lf 1135007172595253302)) (node (lf 134152768102564) (lf 138003542139083) (lf 3457359) (lf 1135043456478969976)))) (node (node (node (node (lf 1204363) (lf 7822320286348798918672) (lf 1204363) (lf 1204363)) (lf 8120639513) (lf 6241755165) (lf 3244399)) (node (node (lf 113811198828687) (lf 7822239234749645635624) (lf 113811198828687) (lf 113811198828687)) (lf 466993) (lf 16174915757) (lf 837759151089598488)) (node (node (lf 120409073885339) (lf 7453160223793056235534) (lf 120409073885339) (lf 120409073885339)) (lf 114912858300615) (lf 2056315) (lf 810742501865848876)) (node (node (lf 4094009357) (lf 1949806) (lf 4094009357) (lf 4094009357)) (lf 5839151127) (lf 3244315) (lf 954873085252239432))) (node (node (node (lf 1122313) (lf 7379517368183718068248) (lf 1122313) (lf 1122313)) (lf 8254873627) (lf 6376054863) (lf 3539321)) (node (node (lf 114908697043081) (lf 9298122875837170237480) (lf 114908697043081) (lf 114908697043081)) (lf 179226167328839) (lf 132507191861423) (lf 810737553593761820)) (node (node (lf 17044242358287) (lf 130851414065166) (lf 17044242358287) (lf 17044242358287)) (lf 5436465229) (lf 9298289549712696230074) (lf 963865988708352046)) (node (node (lf 130854635831471) (lf 115462009143366) (lf 130854635831471) (lf 130854635831471)) (lf 5973401625) (lf 3457321) (lf 963883580894396494))) (node (node (node (lf 13624270987) (lf 7822176177757792567324) (lf 13624270987) (lf 13624270987)) (lf 8389107757) (lf 1892547) (lf 878285499884830736)) (node (node (lf 47830836387863) (lf 5534662808028219293704) (lf 47830836387863) (lf 47830836387863)) (lf 50033081294923) (lf 1974449) (lf 783715955963707422)) (node (node (lf 2751766533) (lf 7748524306153106620438) (lf 2751766533) (lf 2751766533)) (lf 16174948553) (lf 8523833455) (lf 1116991674574110772)) (node (lf 16174686383) (lf 16711884953) (lf 3293511) (lf 1135024764781297750))) (node (node (node (lf 7527046280383705464964) (lf 6420223629252828135454) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4228341791) (lf 16712081609) (lf 963859940119330832)) (node (node (lf 119307280507017) (lf 9002650696090946486284) (lf 119307280507017) (lf 119307280507017)) (lf 114912724082829) (lf 1135041812513849524) (lf 878297596123529256)) (node (node (lf 3288670217) (lf 130852219371546) (lf 3288670217) (lf 3288670217)) (lf 1744981) (lf 3482023) (lf 900827140340645946)) (node (lf 4228309015) (lf 120410684874907) (lf 3293523) (lf 5756068777307456864272)))) (node (node (node (node (lf 1597587) (lf 6715317487938654404632) (lf 1597587) (lf 1597587)) (lf 16711622839) (lf 16980353243) (lf 3375473)) (node (node (lf 927837191354318991) (lf 7896107275837910876200) (lf 927837191354318991) (lf 927837191354318991)) (lf 1564849) (lf 131957100478636) (lf 954852741401444376)) (node (node (lf 8043618171440365453450) (lf 84671925010446) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 114912858267791) (lf 69827243499579) (lf 954857689941966892)) (node (node (lf 11611185293) (lf 115462009143366) (lf 11611185293) (lf 11611185293)) (lf 119311441748119) (lf 3490077) (lf 1117002669690388552))) (node (node (node (lf 40134926082057) (lf 7822320290746845429784) (lf 40134926082057) (lf 40134926082057)) (lf 104466222637210) (lf 6375989279) (lf 3342715)) (node (node (lf 936845489248256136) (lf 9372080988917983051816) (lf 936845489248256136) (lf 936845489248256136)) (lf 1035945575865442498) (lf 8855513644349823500462) (lf 900809546141335580)) (node (node (lf 10551960982613777367054) (lf 90170020102166) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 5436448841) (lf 1711436586065559612) (lf 1116988376039227438)) (node (node (lf 3288719401) (lf 134153975529546) (lf 3288719401) (lf 3288719401)) (lf 8120901705) (lf 3309867) (lf 1135020366734786638))) (node (node (node (lf 24740957921293) (lf 8855220867485170778140) (lf 24740957921293) (lf 24740957921293)) (lf 12685107357) (lf 1925283) (lf 756694357259911184)) (node (node (lf 1252047979033116695) (lf 90169080578056) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 120410416455883) (lf 2007157) (lf 878304192522305566)) (node (node (lf 99517413499013) (lf 7453223280784909303834) (lf 99517413499013) (lf 99517413499013)) (lf 50033618231379) (lf 140204511707326) (lf 900819991971561526)) (node (lf 11879653521) (lf 52232909840411) (lf 3244363) (lf 1080983768276009050))) (node (node (node (lf 1171471) (lf 7895963155152276619294) (lf 1171471) (lf 1171471)) (lf 8523341855) (lf 136355549855944) (lf 1080953530431176720)) (node (node (lf 118759605084296) (lf 84671790792716) (lf 118759605084296) (lf 118759605084296)) (lf 14027432077) (lf 8120885303) (lf 900812295390167080)) (node (node (lf 11879653513) (lf 108862657576996) (lf 11879653513) (lf 11879653513)) (lf 12544308438262711230546) (lf 3244303) (lf 927848738104918074)) (node (lf 104465954168982) (lf 990912328639266970) (lf 3318163) (lf 7379382255796850196496)))) (node (node (node (node (lf 73733) (lf 7379409281792660979736) (lf 73733) (lf 73733)) (lf 12416524441) (lf 14832803997) (lf 3506545)) (node (node (lf 10035389090457605750796) (lf 7896134297435675148328) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 104466222612656) (lf 69826572574767) (lf 1080953530968047640)) (node (node (lf 103914386186381) (lf 8781388847497343172622) (lf 103914386186381) (lf 103914386186381)) (lf 131405532717199) (lf 140204713140411) (lf 1116987276527599660)) (node (node (lf 3288719375) (lf 115462277578826) (lf 3288719375) (lf 3288719375)) (lf 972895731106496662) (lf 3473695) (lf 963882481382768716))) (node (node (node (lf 756688309946753156) (lf 9298239960631389061144) (lf 756688309946753156) (lf 756688309946753156)) (lf 1548349) (lf 729169) (lf 3441021)) (node (node (lf 14161240211) (lf 9298086854736732602422) (lf 14161240211) (lf 14161240211)) (lf 14027399367) (lf 202317723713584) (lf 963859940924637212)) (node (node (lf 87421510402190) (lf 115458787917846) (lf 87421510402190) (lf 87421510402190)) (lf 7583965201) (lf 139105067245757) (lf 837768497676632116)) (node (node (lf 3288702993) (lf 134156391448686) (lf 3288702993) (lf 3288702993)) (lf 14564384969) (lf 3375425) (lf 981901277938794580))) (node (node (node (lf 95117487743115) (lf 9297978754052024352796) (lf 95117487743115) (lf 95117487743115)) (lf 16980091061) (lf 958501) (lf 810737552788455440)) (node (node (lf 118209782161559) (lf 134149546344456) (lf 118209782161559) (lf 118209782161559)) (lf 8634058124478159274122) (lf 8389566517) (lf 963877533244899358)) (node (node (lf 3691372585) (lf 108861986488346) (lf 3691372585) (lf 3691372585)) (lf 185823505596499) (lf 3219847) (lf 963877534855512118)) (node (lf 7852171301) (lf 67626072629275) (lf 3440973) (lf 1144034163059310682))) (node (node (node (lf 43433863667727) (lf 7379517371482252951582) (lf 43433863667727) (lf 43433863667727)) (lf 17114325179) (lf 1958123) (lf 734173610880778264)) (node (node (lf 50031738724379) (lf 134149814779916) (lf 50031738724379) (lf 50031738724379)) (lf 44535523139655) (lf 205617130815542) (lf 954855490918711336)) (node (node (lf 19998818348) (lf 134151425392676) (lf 19998818348) (lf 19998818348)) (lf 120960776315090) (lf 3490065) (lf 981886984287633466)) (node (lf 3825655861) (lf 6241869909) (lf 3473761) (lf 9297843639466133225488))))) (node (node (node (node (node (lf 1204357) (lf 8855193839290336739344) (lf 1204357) (lf 1204357)) (lf 3825639449) (lf 8389369941) (lf 3457381)) (node (node (lf 96217938927759) (lf 7822203205952626606120) (lf 96217938927759) (lf 96217938927759)) (lf 17114325167) (lf 16846250187) (lf 878297595049787416)) (node (node (lf 120407194837147) (lf 134149814779916) (lf 120407194837147) (lf 120407194837147)) (lf 61028197523471) (lf 136905641107641) (lf 1134999476013858856)) (node (node (lf 3288702989) (lf 1622086) (lf 3288702989) (lf 3288702989)) (lf 1761367) (lf 3375385) (lf 1144016570873266234))) (node (node (node (lf 9463472261) (lf 7600842268271616311320) (lf 9463472261) (lf 9463472261)) (lf 8254890043) (lf 6376087631) (lf 3408249)) (node (node (lf 114908697059469) (lf 8855392010868080934952) (lf 114908697059469) (lf 114908697059469)) (lf 47834058006599) (lf 1648386740299874350) (lf 756694358065217564)) (node (node (lf 990895282651873420) (lf 130851414065166) (lf 990895282651873420) (lf 990895282651873420)) (lf 1071971074416623758) (lf 9372081034555501134042) (lf 900815593925050414)) (node (node (lf 7449468943) (lf 134154512400466) (lf 7449468943) (lf 7449468943)) (lf 5973401685) (lf 3260711) (lf 1135019267223158860))) (node (node (node (lf 10403029131) (lf 8855148809891132719132) (lf 10403029131) (lf 10403029131)) (lf 4094074909) (lf 14765719760) (lf 3383707)) (node (node (lf 1243039680132481028) (lf 8855392031758801862734) (lf 1243039680132481028) (lf 1243039680132481028)) (lf 14564270217) (lf 16175194289) (lf 1134996726765027356)) (node (node (lf 1351717) (lf 130851950936086) (lf 1351717) (lf 1351717)) (lf 14027432137) (lf 16980353213) (lf 963869287243235380)) (node (lf 11879702701) (lf 14564368537) (lf 3547567) (lf 981902377450422358))) (node (node (node (lf 112711552966797) (lf 8855392004271011168284) (lf 112711552966797) (lf 112711552966797)) (lf 1564735) (lf 16712081639) (lf 927831143100301328)) (node (node (lf 963870386419851410) (lf 6051171644292049518604) (lf 963870386419851410) (lf 963870386419851410)) (lf 12249052440094493458444) (lf 1135043461982863572) (lf 1144003926154002462)) (node (node (lf 3288670245) (lf 108861986488346) (lf 3288670245) (lf 3288670245)) (lf 8929188018558074372242) (lf 3326211) (lf 1135014320695902262)) (node (lf 134153036538020) (lf 121510733373595) (lf 3195219) (lf 1144050655733727352)))) (node (node (node (node (lf 1335435) (lf 9298059812248247402512) (lf 1335435) (lf 1335435)) (lf 12416639157) (lf 8389369885) (lf 3285391)) (node (node (lf 783713206245908618) (lf 8855256902879259574312) (lf 783713206245908618) (lf 783713206245908618)) (lf 1441185969646010416) (lf 16980222125) (lf 878304192119652376)) (node (node (lf 120409073901723) (lf 7748308128972945932302) (lf 120409073901723) (lf 120409073901723)) (lf 131405666967755) (lf 69827377979483) (lf 819749701120606252)) (node (node (lf 11879686309) (lf 1998964) (lf 11879686309) (lf 11879686309)) (lf 6376054855) (lf 3375389) (lf 963880282359513160))) (node (node (node (lf 22541666230281) (lf 7600878297068635340824) (lf 22541666230281) (lf 22541666230281)) (lf 11585104751533025091610) (lf 8523604055) (lf 3219847)) (node (node (lf 114910844559497) (lf 9371909852132142661672) (lf 114910844559497) (lf 114910844559497)) (lf 963883583378350274) (lf 140203773255855) (lf 819744752848519196)) (node (node (lf 10551816850382935736334) (lf 9003083042754686468110) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 5436465225) (lf 9372076526007534436538) (lf 963877534318641198)) (node (node (lf 130853696299150) (lf 130855172161606) (lf 130853696299150) (lf 130853696299150)) (lf 5973385289) (lf 3522857) (lf 963883583041880142))) (node (node (node (lf 13624369291) (lf 9297915703657241051164) (lf 13624369291) (lf 13624369291)) (lf 8389107741) (lf 1892515) (lf 734172510832263184)) (node (node (lf 47832447000599) (lf 8781289765007005958152) (lf 47832447000599) (lf 47832447000599)) (lf 181424653697099) (lf 16846332147) (lf 810737553727979550)) (node (node (lf 29140078338053) (lf 9003083047152732979222) (lf 29140078338053) (lf 29140078338053)) (lf 14027399313) (lf 14093884496544365527102) (lf 1135006073083625524)) (node (lf 11879686313) (lf 9150562459341049888920) (lf 3342663) (lf 1135024766928781398))) (node (node (node (lf 7527046286980976582794) (lf 7379454321087469649950) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 4228309023) (lf 16712081577) (lf 963877532305375248)) (node (node (lf 119309428007063) (lf 82472767504396) (lf 119309428007063) (lf 119309428007063)) (lf 14832738507) (lf 1135043461982617780) (lf 810740302842593320)) (node (node (lf 3825541129) (lf 134150754304026) (lf 3825541129) (lf 3825541129)) (lf 5973385299) (lf 3514795) (lf 918836589504331834)) (node (lf 450583) (lf 138003407855771) (lf 3342675) (lf 5829855753602429288464)))) (node (node (node (node (lf 873787397950750852) (lf 7822122132363240767512) (lf 873787397950750852) (lf 873787397950750852)) (lf 12416622761) (lf 14832853149) (lf 3408241)) (node (node (lf 927837191354310794) (lf 8855337967672552390696) (lf 927837191354310794) (lf 927837191354310794)) (lf 1548473) (lf 138554170245292) (lf 963859940656201752)) (node (node (lf 8043618172539877081226) (lf 8781343811501069385742) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 131405666967695) (lf 1702429936633724986) (lf 963864889196724268)) (node (node (lf 12684992653) (lf 130855172161606) (lf 12684992653) (lf 12684992653)) (lf 119311441649815) (lf 3359007) (lf 1135017070347386952))) (node (node (node (lf 110510650499205) (lf 8855337958876459368472) (lf 110510650499205) (lf 110510650499205)) (lf 137451705696443) (lf 8523603999) (lf 3375485)) (node (node (lf 936845489248239752) (lf 9298086850338686091310) (lf 936845489248239752) (lf 936845489248239752)) (lf 1646665) (lf 9372022478413690945710) (lf 900827138327379996)) (node (node (lf 87421577519247) (lf 1228822) (lf 87421577519247) (lf 87421577519247)) (lf 7583965261) (lf 1711436585662906428) (lf 1135014320159031342)) (node (node (lf 3288719377) (lf 137452510462026) (lf 3288719377) (lf 3288719377)) (lf 5973286937) (lf 3326251) (lf 1144027565989544014))) (node (node (node (lf 42333143965709) (lf 9297942725255005323292) (lf 42333143965709) (lf 42333143965709)) (lf 16980091067) (lf 1990819) (lf 878294295977984016)) (node (node (lf 118207768879251) (lf 1114120) (lf 118207768879251) (lf 118207768879251)) (lf 8043708269824413548682) (lf 68727597867093) (lf 927831144039825438)) (node (node (lf 774711505958748292) (lf 7748371185964799000602) (lf 774711505958748292) (lf 774711505958748292)) (lf 1522266157846528083) (lf 17114808510) (lf 927841589735833654)) (node (lf 16174686377) (lf 67626072694859) (lf 3293515) (lf 1080983770423492698))) (node (node (node (lf 25840603766799) (lf 8855193846986918133790) (lf 25840603766799) (lf 25840603766799)) (lf 12819325111) (lf 136355549855912) (lf 1116982327450206224)) (node (node (lf 1269787) (lf 84671790792716) (lf 1269787) (lf 1269787)) (lf 14832738445) (lf 8523538487) (lf 900827139132686376)) (node (node (lf 12416524425) (lf 115459727441956) (lf 12416524425) (lf 12416524425)) (lf 134704738771155) (lf 3408145) (lf 954865386523361338)) (node (lf 12349530262) (lf 1126020867820241050) (lf 3375457) (lf 7600743184681767469072)))) (node (node (node (node (lf 2483101701) (lf 7600770210677578252312) (lf 2483101701) (lf 2483101701)) (lf 16711622825) (lf 16980353229) (lf 3539313)) (node (node (lf 10035389090457605750792) (lf 8855364989270316662824) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1630403) (lf 62129856700463) (lf 1116982327987077144)) (node (node (lf 121506572230797) (lf 1163278) (lf 121506572230797) (lf 121506572230797)) (lf 131405532684431) (lf 139105067229403) (lf 1135001675037114412)) (node (node (lf 516143) (lf 130855440597066) (lf 516143) (lf 516143)) (lf 118761685926038) (lf 3490079) (lf 963882483530252364))) (node (node (node (lf 900803498022609028) (lf 9372080980121890029592) (lf 900803498022609028) (lf 900803498022609028)) (lf 4094124085) (lf 1585318752055656528) (lf 3473789)) (node (node (lf 3557007385) (lf 8855392018564662329398) (lf 3557007385) (lf 3557007385)) (lf 14564270279) (lf 1657386792661942320) (lf 963877533110681628)) (node (node (lf 104464276209814) (lf 130851950936086) (lf 104464276209814) (lf 104464276209814)) (lf 14027448525) (lf 16980599005) (lf 900818892459933748)) (node (node (lf 7583703085) (lf 137454926381166) (lf 7583703085) (lf 7583703085)) (lf 16711885015) (lf 3408193) (lf 1080980469741125716))) (node (node (node (lf 86321394720901) (lf 7822338307344378200092) (lf 86321394720901) (lf 86321394720901)) (lf 12684992669) (lf 23891705892) (lf 819744752043212816)) (node (node (lf 118209782210711) (lf 137448081276936) (lf 118209782210711) (lf 118209782210711)) (lf 1679437) (lf 68727329169461) (lf 981874339568369694)) (node (node (lf 19730382888) (lf 111061009776666) (lf 19730382888) (lf 19730382888)) (lf 120410953392339) (lf 3227907) (lf 981884785264377910)) (node (lf 103366442524836) (lf 104576584825608357357895706) (lf 3457357) (lf 1117024659922944112))) (node (node (node (lf 1215997190170869775) (lf 7600878300367170224158) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 12819292335) (lf 2056427) (lf 756694357796782104)) (node (node (lf 50031738740763) (lf 137448349712396) (lf 50031738740763) (lf 50031738740763)) (lf 52232104534087) (lf 2039929) (lf 963862690173468712)) (node (node (lf 19998916652) (lf 7453376408669798318116) (lf 19998916652) (lf 19998916652)) (lf 1098999269854716114) (lf 3522833) (lf 1080966176089964602)) (node (lf 3825655849) (lf 6241869901) (lf 3490145) (lf 7822122127965194256400))))) (node (node (node (node (node (lf 1335429) (lf 7822203192758487072784) (lf 1335429) (lf 1335429)) (lf 8120639541) (lf 6241820701) (lf 3539301)) (node (node (lf 113810124972175) (lf 9297942731852075089960) (lf 113810124972175) (lf 113810124972175)) (lf 17114325151) (lf 16980517069) (lf 810737553325326360)) (node (node (lf 120407060603027) (lf 82472901722126) (lf 120407060603027) (lf 120407060603027)) (lf 100949364644900102929465358) (lf 16711884985) (lf 1144006675268616232)) (node (node (lf 4094009381) (lf 1654858) (lf 4094009381) (lf 4094009381)) (lf 5839151175) (lf 3408153) (lf 918844286085726280))) (node (node (node (lf 11074084997) (lf 8855220865286147522584) (lf 11074084997) (lf 11074084997)) (lf 4228341787) (lf 8523604059) (lf 3424633)) (node (node (lf 114908697059465) (lf 9298113868637915480104) (lf 114908697059465) (lf 114908697059465)) (lf 179225630408775) (lf 140203907735759) (lf 774708756574732316)) (node (node (lf 120958896808076) (lf 134149948997646) (lf 120958896808076) (lf 120958896808076)) (lf 1071970524325265550) (lf 9372081034555501134010) (lf 927837191689322542)) (node (node (lf 131403519221903) (lf 137453047332946) (lf 131403519221903) (lf 131403519221903)) (lf 5973401673) (lf 3309863) (lf 1135019269370642508))) (node (node (node (lf 13624254603) (lf 6715371533333206204444) (lf 13624254603) (lf 13624254603)) (lf 8389107765) (lf 1925351) (lf 3506559)) (node (node (lf 1237015) (lf 76974940848136) (lf 1237015) (lf 1237015)) (lf 972891882211819656) (lf 16175194321) (lf 1135014318951071772)) (node (node (lf 29140078370853) (lf 134150485868566) (lf 29140078370853) (lf 29140078370853)) (lf 16174948557) (lf 1139548161054572732) (lf 981883685752750132)) (node (lf 11879702697) (lf 16711885001) (lf 3211591) (lf 1080981569252753494))) (node (node (node (lf 6346382602072256233604) (lf 9298113862040845713436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4228341815) (lf 16711999689) (lf 954852740864573456)) (node (node (lf 1677910025) (lf 78074720927756) (lf 1677910025) (lf 1677910025)) (lf 1495245659191222284) (lf 1135043461982863540) (lf 774711505823563816)) (node (node (lf 3825541157) (lf 111061009776666) (lf 3825541157) (lf 3825541157)) (lf 8929206032956583854226) (lf 3350935) (lf 1144014371850010678)) (node (lf 1499191) (lf 138003542139035) (lf 3227987) (lf 1144052854756982908)))) (node (node (node (node (lf 1597579) (lf 8855391997673941401616) (lf 1597579) (lf 1597579)) (lf 12416639145) (lf 14832853205) (lf 3309935)) (node (node (lf 927828394321764490) (lf 9297978760649094119464) (lf 927828394321764490) (lf 927828394321764490)) (lf 1564861) (lf 138554573144268) (lf 900809545872900120)) (node (node (lf 6862900449933387776138) (lf 8781325797102559870990) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 114912858300559) (lf 69827377979451) (lf 837764099630121004)) (node (node (lf 11879686285) (lf 2048122) (lf 11879686285) (lf 11879686285)) (lf 5839052823) (lf 3391773) (lf 963880284506996808))) (node (node (node (lf 40133852274697) (lf 8855256894083166552088) (lf 40133852274697) (lf 40133852274697)) (lf 138001394393243) (lf 6376054815) (lf 3244411)) (node (node (lf 936828446616682632) (lf 9298239969427482083368) (lf 936828446616682632) (lf 936828446616682632)) (lf 1035941177416278210) (lf 9372026984762366017742) (lf 837759151358033948)) (node (node (lf 10551960982613777399830) (lf 84672461881366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 7583965263) (lf 1711436586065756252) (lf 981880387217866798)) (node (node (lf 130854635823246) (lf 115462277578826) (lf 130854635823246) (lf 130854635823246)) (lf 8120901717) (lf 3195179) (lf 1080977171206242382))) (node (node (node (lf 909811796654784651) (lf 9371702679952213475356) (lf 909811796654784651) (lf 909811796654784651)) (lf 12685107381) (lf 1990891) (lf 878287698908119056)) (node (node (lf 47832447049751) (lf 82472499068936) (lf 47832447049751) (lf 47832447049751)) (lf 181425459003467) (lf 16443662547) (lf 819744752982736926)) (node (node (lf 3020201989) (lf 90170288537626) (lf 3020201989) (lf 3020201989)) (lf 16174948497) (lf 140204578824383) (lf 1144013272338382900)) (node (lf 11879686289) (lf 1794139) (lf 3424585) (lf 1144031964036055126))) (node (node (node (lf 7527046286980775231620) (lf 7600815249972386922526) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 8523341879) (lf 16174882985) (lf 981874338628845584)) (node (node (lf 118759605084310) (lf 7305586270103599759372) (lf 118759605084310) (lf 118759605084310)) (lf 121509793849485) (lf 8523817047) (lf 819747502097350696)) (node (node (lf 10920724719606218129416) (lf 137449289236506) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 6241820755) (lf 3547567) (lf 918841538850160698)) (node (lf 104465954168982) (lf 138003407790235) (lf 3424597) (lf 6420151563962208682000)))) (node (node (node (node (lf 1089541) (lf 7895909108658213191704) (lf 1089541) (lf 1089541)) (lf 12416622745) (lf 14832804045) (lf 3457393)) (node (node (lf 9346855575561) (lf 9298059825442386935848) (lf 9346855575561) (lf 9346855575561)) (lf 1548465) (lf 1957999) (lf 963877532842246168)) (node (node (lf 1946378253) (lf 9002704740385986658318) (lf 1946378253) (lf 1946378253)) (lf 131405532717255) (lf 140204713140467) (lf 981879287706239020)) (node (node (lf 846773498580074636) (lf 134153707094086) (lf 846773498580074636) (lf 846773498580074636)) (lf 118211661586583) (lf 3408159) (lf 1144024267454660680))) (node (node (node (lf 92919001391241) (lf 9298059816646293913624) (lf 92919001391241) (lf 92919001391241)) (lf 137451571470490) (lf 778333) (lf 3391869)) (node (node (lf 10403111059) (lf 8855392014166615818286) (lf 10403111059) (lf 10403111059)) (lf 1477229061188665352) (lf 1974385) (lf 918823944650850332)) (node (node (lf 105014032031895) (lf 108861718052886) (lf 105014032031895) (lf 105014032031895)) (lf 5436448785) (lf 16980599029) (lf 1144009973803499566)) (node (node (lf 7583703087) (lf 134154512400466) (lf 7583703087) (lf 7583703087)) (lf 8120901657) (lf 3506491) (lf 963886879429279828))) (node (node (node (lf 42334217707533) (lf 7896026204447548293148) (lf 42334217707533) (lf 42334217707533)) (lf 12685058221) (lf 1597603) (lf 774708755769425936)) (node (node (lf 100615985504407) (lf 108860778528776) (lf 100615985504407) (lf 100615985504407)) (lf 8634004080183119200394) (lf 68727597867061) (lf 927848736225869854)) (node (node (lf 810740302977712260) (lf 9224110711864247484442) (lf 810740302977712260) (lf 810740302977712260)) (lf 185823237144659) (lf 17114710206) (lf 954863187500105782)) (node (lf 16174686353) (lf 50033349713947) (lf 3342667) (lf 1117012565295038554))) (node (node (node (lf 43432789811215) (lf 9297915704756752678942) (lf 43432789811215) (lf 43432789811215)) (lf 12819325103) (lf 131956832010408) (lf 1134996725959720976)) (node (node (lf 32437673631771) (lf 9224065668171392303116) (lf 32437673631771) (lf 32437673631771)) (lf 990906280989769868) (lf 205617131094102) (lf 918826693899681832)) (node (node (lf 828759099802157192) (lf 137449960325156) (lf 828759099802157192) (lf 828759099802157192)) (lf 134705007206611) (lf 3440913) (lf 963872585778118714)) (node (lf 12752183446) (lf 1126020867820175514) (lf 3408225) (lf 7822104113566684741648)))) (node (node (node (node (lf 106501) (lf 9297870665461944008728) (lf 106501) (lf 106501)) (lf 16711622809) (lf 14832738461) (lf 3252619)) (node (node (lf 10035389090457605734408) (lf 9298086847040151207976) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1663171) (lf 69826438094895) (lf 1134996726496591896)) (node (node (lf 103364630364300) (lf 108861181181966) (lf 103364630364300) (lf 103364630364300)) (lf 1071971074416656582) (lf 140204578857179) (lf 810743601377476654)) (node (node (lf 385039) (lf 134153975529546) (lf 385039) (lf 385039)) (lf 118761685827734) (lf 3522847) (lf 981896879892283468))) (node (node (node (lf 900812294115631236) (lf 6715326497336932417564) (lf 900812294115631236) (lf 900812294115631236)) (lf 4094124077) (lf 1810649) (lf 3506557)) (node (node (lf 5704491033) (lf 9298113876334496874550) (lf 5704491033) (lf 5704491033)) (lf 119310502125705) (lf 202317723467824) (lf 981874339434151964)) (node (node (lf 104464276209806) (lf 134150485868566) (lf 104464276209806) (lf 104464276209806)) (lf 14027448521) (lf 16980598973) (lf 918833290969448500)) (node (node (lf 3288670225) (lf 9002920943954426413126) (lf 3288670225) (lf 3288670225)) (lf 14564384921) (lf 3473729) (lf 1117009266760155220))) (node (node (node (lf 95118293082253) (lf 9298077833243826683932) (lf 95118293082253) (lf 95118293082253)) (lf 16980091053) (lf 1958119) (lf 837759150552727568)) (node (node (lf 819742003801809042) (lf 111059801817096) (lf 819742003801809042) (lf 819742003801809042)) (lf 44535388921869) (lf 139104933028053) (lf 1080953531370700830)) (node (node (lf 19730448424) (lf 115459056353306) (lf 19730448424) (lf 19730448424)) (lf 133605361377491) (lf 3260675) (lf 1080963977066709046)) (node (lf 1098981675520925860) (lf 121510733439179) (lf 3490125) (lf 1135039058432458864))) (node (node (node (lf 1216014783430656015) (lf 9297978755151535980574) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12819292319) (lf 1925323) (lf 774708756306296856)) (node (node (lf 1270064576834273307) (lf 108861046964236) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 61028197556295) (lf 1693419988130136120) (lf 981877088682983464)) (node (node (lf 19998916654) (lf 7748542328248197529636) (lf 19998916654) (lf 19998916654)) (lf 134154915848402) (lf 3277077) (lf 1116994973108994106)) (node (lf 3825655833) (lf 8389369947) (lf 3514795) (lf 8855139796094808195088))))))
set_option maxRecDepth 524288 in
private def p19751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2742b5859a958f11ec22c4ac586322ae22dac5b502fd2b0e39b84990e6100d601a80b4958318dc2df4abf943a28cc5184abd8092043c02e808c93a327442d94abb85a60fc2303c47d0c0d2ae623f804705e20b5a55bc4ad0aad2ad6141813e807300e410d80f2956702e41b24ab189a20fb405d8366955f0ad423b4aad84fa08440f84aab8c6e16f2554c56302f92a9e13c8232954b12044f04aa387da02ec53c4aa18286116254fc1ed120d28ee0c08a3a953b093c1194a0d8542283254dc3ed0a592a6612b81c505352a5e23182ae952b158c0bd45c9878a03ba2d2c5c90b4915a62b484fe85530e1c1544a93871628e60f68a38952312cc0eb8090951f05c41608476951b11841574071872e283c158833f056229e415e83e080db01c4001806c951713441b3836507220f82544c527150f0a042ab4a85804a0102541c2130a112a061888a7f85760aba0fbc75903eb07dc14881f494fb0f3c1c28a7894f711dc239821d0a110f861f0844494f313441b440a38146019a53bc01b0abd29d61b8835694e717a41ab45c38416170a538c9f30bad29be0f6816094db0be4094809494d7067c0b045e38bc617da534c3bd0a11299e0f8821101c129960cf817a9477058c0aa4a3981ce006c06885830abd27de00085d7059927ce00d8000904b08bc118829a9033108413081268c4b189431b85308c730b441c2862985f20aca302c3d713e6181230fc19902f5186626685390a55183602480b70029181e0a18a0289ef152427b460587ae0d6a301c81910491806026861e8bff100c51d45b9842a27da2cec5ff0b3900062dc80008bf718642fd45e38c32178a2eec6190bb917e631485f88bdf18a42f745cf8c52173a2f8c6390be1176631c85d88aff18342bf445d8c0e11722fdc60508b917e6301845c887b180421e45f78bf610f22e0c5f9087916fe2fb843c851b170414645658b7e0a32000c565000115662ac8000946f0a7c51b4a09848e28e2503c21514110b5e14f82d686cb0a841b2436385420d8a158c29d05610ab614e82ac855f0a74157436785420d9a1b4c2a106d10b6e14f82da85ab0a7c16a42d9853e0b620aac14302a9272605c89c882b3050c0ac4627882a281a2fec25d0bf9170e146843d0c4e170a2ddc5bb0519171614685c50b85298e09a808e93ab118c18e82b28c6302dc09a8a168c2f01244ea41af85a218c41ad41ad835a0a4c0d745f3867610f42fd86190c2e28722eac4d108b1145628a85f30ba9157e2af800094c3025c03f462187b20d6a2aec55d0001187e1f582da8b93183431044a5894a1722305c61f0c15297e1ea89d793ae0b4252ec3db05a1296e2a584a58c3e182c2524a598ac2169a52bc00102fe16c42ae462f8a2a18bc1ad4633816e04d4072462d871e171a2dac5b50a2a16e431945c7855600042e3862d0ab129562a584a493ab04d404a46098c5a18222b9c9e502c10206040800113aa15ca529c1cf016129461a781d70165280619e8a00949f0d14526c4110889292e06c814094930d340584a478832151a522c24d0a6516162ca858494870a1c2ab40db81b6084451a4a41877628fe19f8444947b11ac236803e94770ccc1734579887a15e40994a39880a137429a4a37808e0b5251ac3bf01dd28ce30d857b8bfe15ea518c1c30676026a517c63f0b2717fc2c9459f853a118422c456f8ade167a516c9e9097d28ae115817c8a5311f429445ab8c3216aa2c4c6290b1128a623d84ae944f117c23a458f8b1e046250dc1b7097d17d626b8a1a8af316542fa456b8ad615e2322c6130b2b19142ca4a2588be12c2511c44d08e5016e02d801482af050c0ab457d8ade15f2510c56b0c2d16b62b785ac943f013400a4a1d83860cec25f4a1b848e14d231bc6390c6d28660e084be942f012408a4a1586b617a600085e90c1a157a509c4630565284609a8110941f0e5c1594a0d8176012400a4a0b87aa0d62504c1cd02a205da159c29d05650b1e1a282c6808b01140354a0784b2041c09149ff93fe0fca502c299052206a240cc07900ee2062501c4cd08b128061698320904b207403a88248b7b16f414649ff86c60d9426883f693fb050c0bb46278ade18022b4c5690c4d163e21e858f0c7217da2fec41f00ca04922b6c56d0bfa10f22efc5ff0bbd190e322864293070b4c1f945818c5a16024c0c98307ae26022c5c61f0b1527ee23e849493f3073412b8151032d27de12b81cd053527d623e845893e3164c146856d0b81179624089f08b4317942d049f3859e18c62e985e68be717cc31849f188c611624f7c61f0ae527b631c858e93d712f44f4c28d0c2e18642df462f8bce187c31749e78c26178632285e08ab7067c2ad817a8b0718342c149d387b2277a2e5c5f30b9503fe00f80ff000227542c545638b66158600085630ac116a616889d302fd159e2b385a893cb16a415585670b9915c6316857093c7174416849e188be11624efc38705560d6c2e385e58c5a17922e9c61f0ba503fe08b80fe8bd717cc2f549dd834205ea4edc1a502c1276616e848e93af00042e989d58c3e15724e8c9d105a1274e2d989d18be617524e7c2d10556272c2e8455b8b5e156c2d0815c88a300942298451139b010c00a49cb8c5a171a2d8c61f0b612726228844f072e0da24e3c5af138b18b42d049c385fe0aaa4e0c1a102c1) (ReplayFast.packedGroup 6 0x2c3a5dcc58502610f9602683e4957b001455e45d5853e175206ac46101a9176e5dc85da95f7121457d4b71865e2dc25e0c04d17812ec60268bb0971711845c54add89062b721c0c46107012f6e14f804b17b52e365718b8c97c30e2c50a49cd853a27325efc25104652f7629b852497b7160c226801497b3050c4fa415782e2009c0ab458380960c642c14aaf86320aca251c4a3054d27ee29b89fa939713042394627800a002c31342a7939627141538aaf02b914e62668538978312145e04bb1890a2ec25ebc53709cd29ae0f68a6a97ab18dc29a4bd382e205525e4c537091d189e5ae82f10326189c0ac43e588fe0f925c3c19915a918a63148a54955f058c55744b7841e07c2251c4b709452d1e23e8a0293b70604249487994b2276a31cc53717922d1a29cc53709d504ae09581a510f1035629c838102e203545d1417f834605fa1f2c30b088a0bb41f282d88abf000450a85d70c71034e069855e8b070abc5c382b281a7160c0694bcf834215842d385b3179d2e1e18c8b8716352f460d08bcf82f628ec0ae453982e20b045e78ba286f713a4273853906f52f3e5748478979b0c645964bcb83da057a5e4c525178f09ec2ab42eb890a0baa509c4831425175624285d4895b0a14256855285eb0bcc17a4bc5862611125e1c3ef16b9187e0c0861e97830fbc16c4a658ac229925d2c0a100d10bae17583e317490bae17582d8977f24d405c898886b30dc41ac4bbd84f204f25ddc935016e25624e7c301139d2ee605d80b71285176e4b480b912610ae615c85cf0bb52ede0cc8a6c96f7074c5bd4bb5804625425d9c02312e12ec61f782da94cb16cc5324baf8142019a5d6c5cd0bda0d6a5becb7d007d2eae220831e9753068454a4ba787720dea17ac2f508892e9602382eb088a0c2c16b4ba3800a0b040204ba1849e077a313c62700dd2e7e161803e85df09d414d42eb85d60bba5cec25302452e6e5a48444973313142574b9186ca2e441b44b97850605025cac1c901652e4e0ed89269723103c1c14b8f850a154a2b7c56f0c552e362aa84ae832b06540c7829a94270c5c16d8a1305ad2e2e15e839505612e26207841705b12b76023830d05d60b5a1adc2ab15ba0d6a57dc3e915f62d0c16d438185820ac21bfc381087e0dfa177c2ef08892e1e58182da970b0fa45ae4b83839606a2572c47b15c901c623080708acb099c2b24b7988be2de25b0c1c316c12dc60db8b708a67092c2994ad7804a2b5a59bc40d166d2c862158b2095a302e45684ae188f62b82571c47b15c52bee2428afa951f11845474a8188c62a02522c40d14892d4612e8b50965b11845964b81850e15525bfc28702812a0e1de8a8295db0d3c5764ae9843e2ba2589c27b162500e61e4803896fb086c0774b7b868602c25bcc4c108e92dde149829903dd2d8619d809b14662d825bac4130a8d2dce0e281a882ab00a40c981548acb08f40fd856496e3127425e4b6f85320a5c0ee4b6d93ea151a21ec58901d1045e0178339022e10f25b5c40d0a6928b60e1833b14592da61ff852e8b5706fc01682090aca16ac0b74b67808e0b62512c47b098228925b2c4c109612d0618d8b4096c713c42b94b61838612f25afca2f0231278623d89e08b870edc2e14b5d88fe011c17882d88afb05c40aa41178afa045a41fc435107d189631284fe96b7134c27f4117822e027a5acc19108892d5e208861896ab1054091497b86e225ea57bc41515ed2d4e0d184a2950b02c454280b296a301945874a1394262c0c54b4b4f85620cfc1594b4d84ae07725a5c25f038a065a5a4c2d9067a0b6a5a3c47d099a14dc2954a11800a000c5084601853e02ec30083eb168b113c1b44b43867a134456f84d114f22bf41b34b4189060b6a59fc02513992cf60d5808c9677058c23c4b39886a09cc0984b37849a14c259ac44f04ae096c24a41598052064c0ac4adb881e2b6a599c049026a18c405b8b31821e2cbe20a8126965b0b041574b2b808200ec594c3bb069a1112593c1c3067612f2592c29d053e129c1a0831e96470a0c2548556964310cc21886db050e1f4258fc07504e204ca58ec279027d06461e083b9056106360c8818d05352c6e025831905ad2c6629b8526933b120c18d82d6924324844ce8303060a26424cec99d0602265258bc287027d2c5626b893e9243249448f82ff12412c4e2908554956f0a1455b4b1188c612ca587c41f024d2c3620d81269617055412b815696130f541ad4b07867a0c8a0d7c3d5035d2c161f48a7896070eec5274b0184a6042c0914aff839a094414d4afd8772111257dc3e905b12be613c810d02792bde12e812295eb12bc04484b095e7120422f8a028a67103402c8119145e14ca578c2810aa92bbe1e5821f01e52bb60eb80b495d70eec1e480e295d30f2c0774ae7889a11d2572c45f098211cc270849095c7130422f8ae1050a12ba570c45f098212ca56fc411082e0d9a11cc06f00d2073c05942378982124a0f2c237051e08e20f1c1e5052a078a56ec3cf05f20b6a421c31905b520fe139854c902f210c0648816902720fc065881295b70d741f94ad988a61154292810d0a4d2b5e050803c8b230464518856b0b212b56115817e95a712f4519809c94c701245314ad1872e0da2567c04d07d60b62566c24d0b1f01542c74acb824e043a564c1b50262)) (q (ReplayFast.packedGroup 6 0xddc4af4513801a00442078113082e09241fc8513049a14cc39d87470b1b03ec28889628a67059c0b281db0a6a18d431e86410bc228842e2819d044e1dec3b68723098a2dcc0e2849700e612ec3be8c390ee21094165c32b05960c1a113c2270452258a289c00d0022103c08984531712092435586af0d7e076c28889a112c626a41eb8377134d143612483f904ca0a3c3d980510a1a144c355824703b62aac29a451384920fe412685bd0c6e27b429a8a450232076c115873a8a1b09241fc874d0d8a1e043ec824501f627c408c43d188b60f42262c1c503550f46124839d88aa13ac4c6435384921cfc3a6824d07f2142c1178533148a1c2c31f87b30b26014408c424b84a21252124c45508a6050c30c8c371882139410c8c470e2e092c1a9822b04910dce26284b28493311c2088c45049200340088c4902261c3c0a1818912a10d4e6228c4708221c3c6248249001a0044089845515be1dec17681430312254a125c70f0492050c0c48976849300340088c45188e104462481130e1e115456f8c370c3210fc1fc824b0d8a1f043c087d9049203ec08c895f06e616341e883530a2616543e587e7073a15545c080c704ca04bc371424b988a311c2088c490c32143412587750f7603ec28883728a1b00340088c45188e10446248113087e1abc17a88f286e700340088c45188e10446248113087e0bd447b424b988e104422a8c370c32310427282190286092c0ee828f06e6144428787da86e7050c22a8c370c3231042728219049607741478c45188e1044624877b0a1a15543c2424b8e1e092c0068011188a311c2088c490226115461b86191882139410c84d3135e10fc1fc8143166e18ec31f85ef0b26046405f81dd051e0dcc3bd869901ee03cc36e813f11e6001c0068bae86e70044003800d01f603e434586d115d203643bb8353074a0dca387cc470822311461b89af0e3a2f9c3874a2f945e2cda624c011001a31225f3cc37188e115430c8c4109ca086422981430e2f2f9c5ab470f8022003438b870f1893093c5f447178e2e1a9c008800d044603ec288811312c5311e61b89af11fb114c24a48f391fa08ac4794c4588aa30dc30c8c4109ca0864621c143137130ee07d8960986f050c2a081e296d3014c02a8710935f31042a082570c3211540a184e5043207724abc44d08ed1ece22981430f6518662298143082e106430c8051186e095c3d9c48f03a2065a30cc40f135e106c20c841708a600345c480070286310424a848f09a6138c5a6825703a20a440fc8215042e08340cb80690c321afc36286790d8630ec1db8c0116d11866269844107f21154008800d08a6310c62287a50fb21f8c1db8619046608d407a81110a161ecc29246198ec61c143ec83f90022003422981430c32044c3c0895712a60904133811902ca27c2622c4d307f2114c12685350c7e164c08c80f5046618644ab875d0fae13c43edc5550fb5310e0088007001a1a6434f824d0a6a18fc2c9811901ea03ec119868a9883050c0f147b3987a1ecc61fc087094e0c8a61ec42507bb0cac1ee4c3b8a16144411a86ae987312ac0d549af8022050c4d781e2986f114c20c841709292dbe0a18b6e953b09e454e4c35838602722f2c00f001a1792619c13501c130c60888253046916d62a5822b034216d24fac42104c2048a46dc8d303b6236a2bec2a113e9016e14e8025028615f40b880d500b60b06160803e985f12142c14add93ca05721f1cadd07c611125a0c04b168130b609a863301c2084407948578002175c61682d0902f205c42b42cf87aa0b3a2bec0270af9045e1da8116933b012c4ce4c2d80f6295a4f7c9ef0ab930ae0118a148b0b161409649f589a227d2614ca5902b92aa601081891551309e443889f00f621da550c47d08c22a824e8c9d102f530960bb8476945700cc3fb45638ac628aa51ac21b1469308e1e1850898430f0c1b24c1f877e0f141b24c1d83a602d260dc15109d5253e115894e98330ee420c8444982f09fc071813a943f038c09e45f1853e287a1eec2cb07fa16fc2f883dc982b0a941844c138982117c23b4685808e0052340c68b0d021a1400a41f381ae08440f946858cfe05e434146818d0205e4342468b8d161a3400a4c1184ba065a369c1cd032d04260e78196820f042408380148da31b443698014981f07240d44c0d84a608ca529c05f14a504960308124980315a431d41f384fe07ca5ffc34f180126e612c81dc936b097414d81cd039e00ea4d7c37717fd260600f855885df0834177497f834205724b7c433051a16740974967881e11124aac95512af255c1eb83d91369255e4dc83db135d25564b7896907aa259a4a9c97f12ae25541ea895292ff26041ed83d912fd302e5ac83249813104416983f6980f182452a4c0587420e741dd82ae980704f40464125883e0492600c1d701612ffe2678366818b039c00d80c497fb1304523c493091e097c5234bfb8892111c5fcc2d906ce0da420b83b917352bf62078afc97ef27e423b4bed97da13925fac34108e52f5e22a8bd697e70d1c1a28a2281db03ac0768bf188f22fbe23981d513f92fb612d81dc8a0b14141e580e301c22fae13f81f097d3079411a827902212f9e12781dc94f7113410a821908f11d0639e8741054a1d12530c44d14f527be4f78a6097cb11842c14be380c6) (ReplayFast.packedGroup 6 0x3434043078b261a22109c2130e8d0b9625481aa85c31914099421385ca087c10c821d0de20c1c38382130e720b8414c82910e1e18640d54707843e086410e86f1060e084c39c832905c20d341a5865b0e9206fc383870f82b61c7a383c299052228140d58073092e2b4a378c00700760d3402042e585c205a41724619889a131c23b45078ebe2afc32e450388a6113426384b2860f140c0a188da85c3140c07d8007043a0864109821f05320a4437685070c321bc437c870f05c20c1c59581ab0aae1ba4383849f11b11c3e30c87168de3186410e844d0de21c5a30cc507043a001c109821f077a0f1c02086188de30cfc35fc34108ed186633e801101c618644674507843a087c33e87470e1e141c10c86ed0426140c226829905220c1c0d586f108ee1bcc1a786be8de31be40068453069a0d1415d809105ae2482183c2e10dde0044229844d052a0a4424b8a81098e12cc1cf870114c2281406f834d026a194c11981c3164e1bc4510856485c31be4194867d0dde114c22682910dfa10ac1d584f50e0e155c24b84c709661c045308a05069a0d1403986530dee070c59386130c3617842bd856d060e0b8404d47478a0e1c5a38ec937070e24ea38bc0fb08891c3e1a1833f0ca61b8e01786f28dbb00c434746bf805e194a35cc02d0066198234cc0f7125d18fe37780330ea5186637780cd0df917be2f7875901921b622f7c0cb019a1b3a2dec0c1017a1ae22c9c67d02b61a0a2c6c42f086a1f3a2a2c14303b91506008800d03ca09dc618453d970612ba220c4550022110229ac2110a670a040f845138eb20a943a94511838e06a2286c3bd139511be28c848e88830f041dd83648877114c22683e1149e130c2478519095d108607d8a9706230c44222441f8022038455680e4883b06240108a948833030c060867887f31f8c3e084d90e990f4e22a814303c6085c5f643d1889a0f2410d8bee876707344fe43778f620a943c94353982e04fa19ac255046909260a1824881f703ec172c14312e109264a7824884a325ec4bc4249828625da113c4a70aa5081e0cf892484070f6c0a3c22b0ef503ee12483f908aa00440068453028603ec20d841f082a1084275836705b2123c24a81d11822014402f811d028e1d1c10189a513660f5c4b6420381f6107c12483f908361054210845509d6114c24a8143091e0744608805100be04740a3873f0cb60cdc3a1874d09aa1d2c23686ed02ca05a404f85750bb217fc235873c828f076c229800d05b211540088367133e25844d283d70fb21e7c33782470a6a0cdc19a40fb840e080c1e880fb049211542298147082e103c247849504a2089c23684e684a31154229825106ee149413d8352844f09241038203028e103c3a3800d00221cec089845b1875051e10183d10492081c3a680fb08aa114c0a184eb0e860b940e68227032e09141478147091e11b4260874b0356135438f81a11375051e124845500222b7c20882ed028d089e1248743087e0bd411383b285cb0924103874304060b941d9c0bf0d0d09160a181cd04890b96124820701f600e439e843f043603cc01b865b067200ac3a1820307a21d3412683f908a61244385846d0312060c3a5809f09aa2f542ba424b828609161288196828f1d1c22a8011001a114c2958146840f080c1e880fb049210fc22a8011001a114c0a18207091e124420b841105ea0bb40e6819709d6094429581130a19089e10d8007001a01bc03481cd006e27f2103c20307a203ec1248455000e00340ea8207048a086c4fe803708da19dc27381db01861f0420b87a500d2089a122c20307a2081c05e869e840f03ec0ea820307a2092422a846d08de139c10387930766092c31e863f0bba09143d1841701861efa122c593048a11041fc83330ada106417281190bfe0f4c3df840f0fad106602880550cea307401b80bd0d39092e2298a09148a1efc2858417081e1f5c288824b0efd0ece10183d101f611041fc843b074e0eb41da87c90f7e1a7457e841704361f5c3d189fd006e19d41d98a450a1614443bf88fd04a20dda1d9c055066b18f42ee82e6840f0fe4003800d09ae081c1d983b7075e1a3c3c4821b082e27f43c3803700d21984113c05511f5080e07d824907f21aac11382030d8a11b423786c30d660ecc103c2070bea135c600422784921aac07d843f08aa114c0a182030d8a123c248841708220bd40e684eb0d721afc0cb84dd04a214ac35785111351080e29e8419083a004420986bf08a6003416c845506ce15141bb81478226255207dc2490022003407d8413083a0f4435586a50d6e14f40a382030d4e097c1bb81130d5e08f40b2822709121b044f48335097d0f461e884130a7a144c12a83768a27004429e8413001a044c20c841d08a6003420982d90a8214360ed80c3133e26a44b083db0f750f4620c841d04920044229800d08260b6422a83670e8e0f44089853d12a90f4620982550a7a0dda125c24b06ed0d4e11980f506a503ee07d83d1081e105c229849508aa0044006845304a20ddc292827b04660444229848f0982290a1bbc011001a2fa207dc3d1081e1154008800d08a614ac08980fb0e0a1a94378858d0dfd03ee2298417092a105c207816502ce143400680110226114c22a852b17120924289874d0d8a1e043ec81db01f625744b18c3b07aa))) (q (q (ReplayFast.packedGroup 6 0x226c4568893114622ac2188691875a045a346cc130a6e11f42478655099a14e427282190fde047c17b466d916613d44474669982618e623e84cd0c71195623e84cd1059193e29b847d091e1334521852715be20745598af88c972a24303c27503e116fe13b8a988b57133429b84e50a0211f424783e785d20bb42224337906e02fc46043338ff21fac3fa87f30c0e1fea196c42b0c6e0cb2195cadf0a6e11f426685270a721fbc272821907de20940c7858e85df042c2fe4241915a22cc45088b1109e0e94197894e84630e9408b41b5875a253a094c129070a17bc067868882a310142974117880a045a08fc2570326077208bc5bf00cb18dc297400f8a721fbc266853709ca08645a685390fde095c266853709ca08640a881d105360994235846d0982122c280800f00ca0a84009829d08fa134c285814502aa047c118852715122c9443d8399148602540728bff15d20bbc1f381170d1a1e0c3b9876b0d621dbc1da832b129d045e08b86690c9602fc327411788160ccc31b852f0f2a1cd436387a70d420e9c0da8241022e0cda199c333065a090c3ca43e7964210bc36b4333865a1bd42d58690865b0e9c19942ef88161b6c3ce87cd0f721eb4336878f0ef21af421980f7075a293a118c7ef02a2122c29b80650a72095c26684e508da055408f840b0432074414d846b09821404150829f09a6142c13d827905de09dc56f83cf07e6088c1508013053a0a7c10c8bab07321db40728bff15d208c429786350c7616542c4832d0db61cb43ad866d0fa21a5c21a80c9163d0cb6196878b0d6a02fc348432d853a0a7c1d3832d1026180c32a8033041203a2118c7e90eca13d43e64151899a14dc29c84e504321fbc14f844b08fa123c0a88c1b031a055423b834505ee10445ab827b15bd054629b847d091e1334272850100ca0a7c22587ef0a7208640a8823107ce11dc161882b032a0bdc416c4110c7120ae266853709ca11f424785390fde140412b829305ea065a1f3c7ef0a6e11f424784cd09ca140429c82f513f10b1e06782e0846311f4247844b046211dc0e6817684630a7416341518a6e11f424782f50a6e11f4247844b04ae065c4fc8293038a11dc570833f088a2f7c5ab40658a721fbc12b84cd0a6e139410c847d07ce123c415823100ca20b45a6406584ae16e40a8806490f70a1454c482d8026003c0c68155161e09ec143810e80cb004c007829304f60a1c0cb8065021d08c614f847d0a6e13342938adf046210440ca82f6905714dc23e84cd09ca14e410c87ef07ce123c1a282f308962fda1f3c47d0a6e13340e888250a560f9c26488fc903b11f429b84cd0a4e2b7c208810d07e5205e26085568edb003c04a808f03921db23f7c9fb08fa14dc2488347099a13942608501149a18e23f6c38b03da1d62301c6030fea1fb403d87ee9027242c48785a91211204640b8813019e0334408481b8822260a196c32d019e033440e881b1022181c40f432d902621ec21780cb105620b4196883090f721f443d887f0c0f10ac196c32d129d119630381dc8347119422c417f82fe068c60385ae8c4f011c01481430c4e0052433c0430142300a42fc3eb009a2b3c16a844f06160d9c1b489e90772106c222485d92fe271c4ee4403928e0dc44a142e388060b8a21fc43f15750cce19c85be85c70ccc171440b88162174202840710bd2176205885d081a230a205c4030812102c4334ab5810a2ad2375c1db127d1b2654088da8cab1b2432a80750dd5138612d84e095ef02fc3a14a2b885610b4450483388060eb42fb85dd0bfd202e4198a2b101520ce018802d1065138610c84e103bd28be12c8be2823328bc08c450d877614322a1c347088913b62a184e5166a13b256fc4cd08fa2f723a6c45f0e992b4e0258afa959b01a457b806a95930cfc1a6808e94130c3c16b46318fc618c4129812686af0d0c504406d870e0d5a022c06d092a01144fa4aad94a202cc555c3490925028e02180a2954b13441508aa49193007c00d88c8952b110c19048438096210a207cb4f081e2d62540c16904a1163e221843f05ed0bae02382ea85df093c1774337866e163a527c32b159928fe19e844494530a3c14b81a8942704540888253161d28260448b9493e308340f8828f03bd27b6161803c93d304443f38112857f0e5415f82b093cf029403449bb969e11124d9c287027914a64fa8123082a14a24d7cbd9032d10e603a8271086e10e456447a5865a1e924d4c08716fd268610d817685c32dc403d827105c10c26197849d16e2279c1844119881a093408c499f84da10cc099497b805e07fc1da80e892f30a142aa4977891e2d2c24946459672191459345e58bca284a4b1c3bb0889257612a829a8f132c9c5198788843b087414d4955849a2daa4a9c431065a15b24a7c40d1582291247ec501088923ee135813091ef137c28448cf819207fc074421f843e0f2c07847e784f205023f1ca110c191f6e20b87d9868a11123ebc3cb043e14223d2c42b18291e4e1db856c8f130cec61a4787877e11123c0c0cb01d11dee5b6851d16e91db6127827705351d362608a288b530bfc0d085a881a307b41c780d08e932fec5a4839714260c641b18b8918151d1e27a872a8dbb0f1c51f46b98d721b74324470f91b61ce2383c1ed119d1a0639387af09361ed22c9c011000e) (ReplayFast.packedGroup 6 0x81e0fa8937034604a43b384ef15d21d820dac14d08aa0044229841f01ca038410886070a4e14b41e78231036a1cdc27781530e6506d607d8453089a06840cf8995123e12d418a82f9063611144c880eb05a229c446b414d88aa0044229844d029a06d420f80e501c21cac10886070a4e1ddc118817903421c540c68994836b1f3c07d844d03ea1d6427881a30f920ac436e82b2834707b449b417d889a0ac41e381a2829b05bc3e780fb08aa00442298143089a06d45828273029a107c07280e10e56084430381f10a4e1ddc1478293088a05e438a8489032e12c43e38ab909360c3c103414d8f9e07d43ac84f10f92084c28482e10f9e13c43e48011160a11542298143019224cc49d800f06d6137c27185270a4a1d1411183cf06aa179c2f680010b6205340be427384e611540088143054603820dac7cf02de11540088143036a09cc0708c1f05470f1407583cb07a61edc1e8874509d21b2437e427383ea1d6427887c907961a540648934836b0b1c151841f03ea1d6454f850b02de1f3c16382a3035a125c41f86470b3a107c139858d08aa114c1778939025e273c07a83cf036a14b2177c2a3083e07d43ac82c7140a05bc06482e181de1a52151c7cf02de1634285872b054609cc0d0883f0c8e167409980c703ef07b40fb42a382de0b1c39582a300f61eac5128326858f03ec22287cf001a114c226828b05f2023c1a78af50f8e0aae24c898a851700343d582ab0686173404685670332107c537893484df03ec5ce4231889a0ac41e481a2836b09dc5148232834703ec22689ba831b1224258416f82de1b9436c845508a6149c0c682130c0e13d4367418d831a1b620b7c6d90dca05bc0c6c4ef0dc105be37280110db213d436781f501c2054e29b87d682a30c3418781ac823f042c6064117868600fa083c6811586127c24e87e0819f050c5d0409385862bba027c315088900c614282770a4d003e266853709ca14e410c87ef04ae151401884cd0a6e1394007847d034500c600785390fde133429b84e5043211f4269850b091e14040da8a3f0462045c16384590b3e2784233864b009e149c521887b0aae111418482650652024c1cc839f1562031c2fe8437065e02fc0678603020e0544522828b03fa18f401887f0820f0bbc40f883b023e20a2049c4cd0a6e14e423e84e50432003c163845913c2192c24781b50a02013c222852b0652149c2ab82650fde28fc43d83091486119c11881170a16024c067c257043207745778153007d024e2698107012608240678151017e11a20a8c24d148a18f43208a210b8a28640d981bf1011033e40884368127180c04980ce820f28bc08385fc8127024c0df80310c7a05444aa8814819f0bbc40f883b106220e441480cf023f10cc170409386661fe41d287f6809f133429b853909ca08643f7804f04f60632018c56b1442027450c80311069013e0278539099a14dc27282190fde11f42478501001e06d451f85bf06120b1c22c89e10c96119c118811709a62b7c137809306521112049cb51043216fc12b850b023e070450c80930c3a185403985ad0c6e056c301820903ba05140b7880b006600b40a8880c84df2ba4577803f0006001404880e502b709e4086813e823f047c0ad826f10a5047e41788bd017e2162027c539099a14dc27282190fde047c23e848f0a02003c0da8a3f06120b1c4f0859f178e2b7c52682e907322ac41b0804f031b06345a6426f916e02fc413409384de286430d86150c6e25541778469066e0ec405f840712a620f2027c5bf04ae09e40ee809302a6013c00a432f88d2291431a863d0b2a288450c832e886f119421b885502b6216a1d8c3b1075a20da234c8bf02b622e2197c8c5110222f4197880e84df12fc309861b0c2a190c2bd863708d2054413782ee88d31ff4405809c84df21a442d826f086212642a644378a5e054421b886510c22144170884088cb18d431e8595144228644318859108a1ffc197c077133d0c261a4844485df22ec0ad88b4858f14dc26684e5001e14e43f78257043211342324241865e12fa118c257043211a423241b5899a03ec4f08654822f133429b84e50a0211f4247800f0a721fbc12b821909a6142c0da823108b2167c4f084670c961954120852715be16fc1778a4d06520d241cf80c7022e036413c829b03620b1c18488a7109a02fc411430982a2255442542c78c7618f42c48a21097e2254410880512f62232120c50b148621ec1cc8445073e2ac41948349018e17f408bc117086e090430a86370a5e227c2198876848309042198803143a2272120c875143621aa08bc11710922244401889d1132227c20683ad0be5045e1208117115e221c1708876848321c444282e11149045e0a881170c6a0eb42ca886d11062c7c40042318a6e11f4247844d01f61f6423b41b5801e133429b84e508fa134c28581b508ce116437c86fd0e0a1bec380832f085608c20dac5ab099a14dc29c847d09ca0864609864b0fde134c285864f0d1a0ca40da887b0482226c4398893114622ac219869084830904215842f10dd09061208231113e22bc44b8887184e0a941844241911621c44428899058e22920dac68d065219a460984cd0a6e14e423e84e50432192c24787ef09a6142c29382ef0d2e28ac336824109ea211c44481b51115090612088a88d2f)) (q (ReplayFast.packedGroup 6 0x1154229844d0cd619cc0de8657135e0bd424786630a3219bc21183fd0546186c25c42a3842619d419487930c9209c610d80f8837b19cc24b832908a611340c081bd092612f419e83450c2612cc33286610bc2281403987a4810b0d3c04241fb80ca290c26181fa842f033449a41fb812607ec00884550a320da403282131486110c513821506f5081e13385c483f7024c109845509ce085407c409380ca290c24b82870022142c0f884c7010a0a2c26981fb162e287c0398315045a0a6c103853b012611341948143068a11dc0bb802b042e17f42298490842f085c138864d0cee1994330840d166e10ac1d38ac084e31e2436087df0f5e1e44206832d166d07ee0328a43050e131c042844d08a609c419e834517e612cc23b81c7035204d40fd427180ca290c1458287098e114c13882a3053614ec24742a3838a0734281833f0c31024e049835084e301941388a428517131c2218453089a14245308a27040e0cfc0e384b284e3131c135c45309250216229844d068609ac04284b284d7114c2268343181e12ca123c2cb07fa178a121c315001a114c2268091069e12ca116c315001a069c0548090842f1f1c33587cb164e1aec30a8637166d081e2638143089a289c23982c302ed07ee0038143089a11dc0bb8ae90079068e0e381aa80f3068c36580790ca1068e03d80770cb1060e1a7800714790536006808d06860252099c40107fa1ada096c0750af103de19f847280cb0534008812d089a04cc5a78065029a115400881f503062a8c53c83650a4224d4094838f03f6068c4ad86cf0ea203dc35641fb96aa0a542e441d988a60cf41a0848e830707d42268133169e01940a6800d08a6050c0f486cf03b2060c1c381fb0eaa081c047809506920d3c0528976840f24240cf80770e4219741428c0e83f707d40068ab706861c84046819f1211060e0fa800d1296060c3a982a50eaa2adc1a18721011a067c48641838d9e0034564834d067e060c48641d9889a04cc5a7820700c9060e32e80770ea904ce0328455002211340c180e5026607641588717183e07ec103c7ed071e26aa0fdc4550022307c38e41f787a613a20f4c1ed0e39076609980fb03830f24222413381f6113409982b1057a26ea099c065026613cc0e0844d03b211cc0a6818300ca04a400880e5126e1c741bb8b05094e0c7a099c1830d1207043b0820b00ca0eac367842f03b21d4c226847908e607540a68129002203940a181e90eaa2adc25387210aae0c94138829100e605dc099802b087a16620f4c2a512810766032818302520044072819b0e3906e600681b88383060c03281290022039407d81b5088906e60d581ad0392023a0dac4550022050c1e1850106ca078c201874303671bac499419b802229e422083e0825304a42f7867a830700440c1821101c207d20c1c533029905961e480ec825f0f4423c4065829a0044032812d81ca14d407040f9889a11e41a58ae6819f067c0d0892480cb019407c87c9029a033c28c812f0eee1f2c121817d079e07d43ac86d904d6114c0a18933126e07a409680f501ee1aec0d9819b0b2a16ec0c181650e2a1bf42fe846d091d06ce039819f0e560a1455b81a903921eac03b866a833707d43ac86d901f611540088907133e277c1458445184224ea096c3cf04d6142c497822d07de16dc49c859d139e04b2097c1f5040d03e60fb80f900ca1ddc36c814d002200340678519025e310c08786990d7504be3e584fd08aa04bc3a240cf83ea033c3ac40f98db201943bb826b029a1134148829903f2084c3e480f90d2a066c3a282150dfa06cc0da823f04861c543e5848908e906ce0d981c10e560b943e341b5876e050c2e2862b16b6078a0cdc1f503b203e434a82130f9201940a684550eb217bc06785190f9604be2738b1481f3084c3e48065029a115410882170eb21d1406785190f96139c26b81ed127d033e3bb86d9002200343e2811501fa07b44974065829a146c3e5806501f207d42f78695019e084c10b812e819f01940a6851b0f9603e40fa85ef0d2a134c067874509ba17243db40f98db2053413d85210f8a03e4214851b0f960ffc28581b50f92084c0f7875904da06e43a2824703f6066a0dcc24f0a8906d603286d9029a09ec29087c501f210a428d87cb07fe142c0fa87590bde09b410086950372066c11d82470a8a1d120cdc5310c6a19042ca85c5026206c4039819b036906e610b821b0e8a1bf412385310c6a19042ca85c5026206cc0dc80730e562dcc38a42078bde2ba434a412f8f92135c3a240658db2053413d85210f8a03e428d87cb03ea081c3ac84d300c903e607a80f90466094c35d406584da10a41ff850b025e01942cb4207828624cc22d893e836b0a6c514872a82df1cdc277873282a71e14277877e829b05bc0088143029a06d41c3820701ca0384108860702a60a8c4f882c712ea26940ed82e18e9e13bc3a542c782de05340da82070546115400880e1183e2e42151c16f029a06d4103801101c20394108860708a6115458c415388a611540a98526840f0e1c1c780fb08aa0044003800d08a6050c0fa8933127609cc5518b0514f20d94118892f12720f3c1e1821307c223dc2938b010446008c07f885711da241c17a89e6836b05340b781b503ea081c139817d046109ce27784f30ecd08c63f284f50ec1) (q (ReplayFast.packedGroup 6 0x1c1e383cb001a114c0ca858f091e11b402080b505ca02420e7c05901f6111412b83c300ca071405182ef045e050c131800f03c5071613082ca81470194061813917620b1c56c853f000e016407d8445005a114c14d81c50146163c2658492838b00340e781c50121095e032837304ae14dc56c425784ae0dcc22a8065018604e4016805901f611142ab81a7053614ec27384e507822b9212bc37308aa01940618139005a0cdc2ab81a70536097c12b84e6866f113403280c3027200b419b83e108e90dce03280c3027200b409a81ef06e608c21f0c45508a612240e888250a4d0dce0a181e306e50ec6399877f02f21c6a1b9c3e1089a016407d844506e60f2423943738186019409c844d005a04d40f7855706e60b2c02c80fb088a0ec41d4c3a907f90f8603280c30272155c5918ae08753100420341a7801a114c22681a715210dce229844d05de098414d81a706e5030e02c80fb088a01940618b7f07c2035c1d443e180ca030c5bf8287005a00441eec1f101c50ea62268011074b038c57583cb01d9030e03282c71546016407d8445005a115422980c3021a149c5f580fb088a066c22682b30022050c071823109c20f0c0f9c3a906ed066e1e581f281870044006811313d2181c07183cb046100b602c80fb005a0704016821b074900ee35c86530dc619f2016c213018601941488011143e083c22684790426030c032829100220a545538a1f041a2f5c107813f00b203ec222829908aa114c226819b0782048c1ee83550a5a0fcc016881b090e12bc0d583a9081500b600383c1001a114c0a182d7133a021c045803b081610dc01688da87bb030c03282910022287c109820f07b9030e02c80fb0832030c00783c10889030e0a181e301850f765bc8556818710641f0821305320a4402c806501f6088422283c101860f74385842f02061cec0bc871f08ce06a21eec441178601641f0841901f6019410984450186001c1e083a3154603d400684530a1611941638105059611a40358493187e0f743cc87a9187a1eea1eec3a308521bf437f86f707ba1be2234c48715cd00b634986fb005a199a232c44100b20f8420c80fb00ca084c11084450186001c006806708ca119e09a81f488cb0a6422982c51559110602c841901f611141e08295087b049c21dc3a9085f10bc34340c384260f8411080c303e910de21480c10cf910a60a18a81058a236a205c3c102861bb438f87431502068416288e08187084c1f08ae700ca04d4063845508ae0a5414c844d135e106402c80fb088a0f041d18007001a122424582cb081608e401584290d0e1a4c06186788853084c0fc80e90b0e18dc214842f95ee1aaa214c0bd0d8617d436243dd88560f7220cc213075e0f86109820f07c208c2206c48708e5101e3db84190e890f86008820f01c6084c10a805901f611141f083c107fa10043db80c10e89100610b873901821d5a1ffc31b17610ff634a869d09e61a221f0c291089a084c4e5855687a3113415981e887630f0423943af889a11e21d4c4190b7a1a4a1d2c44d042611e21bec3c108f10dee0a189330fda25d21bbc74503d21ce21aac2950522115422985270a4a0434119405989920162042c45508a6149c13c808481ef0b1c4fa408588aa003422985270a4a04340ad8aa701220a5c0d5405980ca021407b82130886114c02c835509220d8629b850886ab1154229848d0a4e149413c810d17bd0cde22a845315fe0734293825f0535016607b821308860cbc284405780ae01643884333876611da197c45317910b1e22a8453020a040c29640f7810a019407b81f383e608c2139c18910b908c613982310f9103de22682c7010a0194008800715ce0cb407189ed08a6050c2268473067e12bc0d180f702820a44149817684e709cc3e784f10eb10cb613f84b683470a0c0d140f7801a113407b8090862b0ecc24942ef8022003428c851b02250b9e353870b017a19fa02cc05700b21a9a163c34d08e5015e02b8053058d015e32680570d6d0b2e22a8453020a0b2a163c66300b32da402c8656854707344ab41fb96d216420e5c657005e19fa01bc14303a600dc0bb41bd93fa03e2049c1cb035502160328a43098e01941438a430126084c14c844d08a6021403982ee810b024c10980850fba06f414a829900ca290c24b845708aa11340fd871b135e01445b041fb8126084c04287dd037a0194521849703f62fcc3d141fb80ae2d82042c065050e290c042844300220b9c16e832d062a0d440fd843b14f107ee04981bd0546186c2bd82e7065a01cc19980651486090c18a82dd03f6125c2218329065e0cdc0288a310f5e0b1c2158246866f0b74229814312ed0cce14a829902861f1c518805100ae065c38a432f81f60ea41d7837d0f6d0cb603282871486024c1098299089a114c177c1a901ee12ca173c2a30c36024c0fd8443065203ec22a801108a60b9c3cd83a9091e14641b4879f084615b41fd837d0f310b9e1098bf28597040c29542a3837a0194521849705462c9c3e342a3837a0194521809307520a8c24b8b2704262fcc3d042a3837a024c0328a43052a0a6424b82a305ba2c9c163c45308de1f4a151c2dd0652114c21183fd0bee17744ed83fd0652115c22a844d164e1c644d7805105cd06f60498065050e290c04282950532125c221832908ae) (ReplayFast.packedGroup 6 0x90a11fc0070499069e11f81a7000e0214126c03d048f050c2268a230426309211fc053005a03ec22a800d08a610ec1dc844506820d1c16b8adb070608fc273853b154e14b458b8b23012108fe0168453001a03ec1dc8445068e0d0416b8adb08aa137c295852504f22c742ab84a9012108be22283bd08f1069e14c81a7030202140e7802d14d2001c01e8221889a2fc20d3c085089a08840d381cd03a211da110c1cf0286078c17341cf805a03ec2298537001e27ec24883b90a85069e0428007007a00b422b845508a6050c22689af04960a3c14a853f02ee149c29581a7037b29a41d741a7805a003c2ab861915f904660a1821516de05da029c007010a014c01e811915b200b40cdc3bd04260d8208cc02d01f60ef42228213010a114c143855705de186426383b3092102fe01683bd0426050c0f184e103ba138c56c828f156201662ab84210731014e07a8085000e00f428581190336014c076821500b21a3c35980bd0e790166042850b01ea04640cd8053000e00f4076821500b21a7436180bd0e95016602c8085000e00f428580f50232066c02980ed042a115422b81d5089a0a544d782e7037a069c0e782630d0e13c435182ef017e135c34f41cf805e193405e865a837b1a2435680bd0e71069e0a188d30312231a029c007007a1bcc33e86530d4a00bc02981a70dcd014e02988c6834f122424587050dee10241268a4500aa2d7a0cdc085089a2cea08cca23010b00b407d8011001a114c1dd844506960d140e78119010a069c0cd81130926091407c419b810a046401680fb077611141a581cf08a60034520834508aa050c0cd8aa70a5a2c5c4bb8090833703ec1dd8445052e0a540cd81bc834f04640c7c0fb024207140934085805a114c07d83bb088a0d141a5846f005a03ec1dd8445068a0d2c229849301f600b45208453089a0eec222834b095e021408c81cf08ae115412f89af039a03e208cc02d08a6003407d83bb088a0d141a5800700d2123c07b8007001a00b407d83bb088a0d14035818f0696114c247806904ba01440e781a7023203641948a4100b20a1c28c829b044208bc09f80730122068c24b823f04ae2d843ee869b0f5e091c3d042578cea19243328663048f0edc2128246847f19bc5b087d2845f0a1c229844d026a2dcc2598556836f06dc0e1865883e7084c0da802c839f084c01680fb077611141a2834b036b0cbc53441a7805a03ec1dd8445068a0d2c0a1832f03c5066e1dd82c30889046601680fb0776111415d839e817f1a7c08c867881471154229813b16fe1f9c54d4065850606aa02cc02d01ba07d2016c05901f611140168065017e028a0b2c99703b625ca076c44d17dd02fe008844d17d60e92051c0a300b203ec222806508aa004422989b3027a2ef4293828f04fe02fc0768b05136603ec0a1819b04620f0c270812303e503b603280a31366115409e827f08a62ef4296805901f6111422b801113fe0f0c11840bf88a6115403280a313662ef4296813b00b203ec2228457002211340c88c2f13fd028e03280a3058e0a1c2ab806501460b1c143802d017e097414d81cd0596122402c80fb088a113407683c708ed03b603280a3058e0a1c01680bf04ba0a6c0e682cb0912289a051c05901f611140168065002203b405183c702ca2fac0718b7f0461059602c80fb088a028c1e083c7005a02fc0a180ed169a019409c813503de073c4ea85570461028e076802d00ca0044051813707b9028e05f802d01da001c0518065089a0ac41728087007a0ecc09c8477036a0f82076c44d00b203ec22283c905622a8c0d383cb0792033622680ec817f016407d8445089a02fc06683cb02c903360088065017e04dc01683dc817f016407d8445089a02fc15e82b0817f033402c80fb088a00b422a8143017e0f241e383c1039e078c0ee853b09c9073e016806505ca04e40f783a8817f08fc00680cd00ca2a8c02c80fb088a00b4008814317d6073c1e180bf022608bc0ee81f2817f001c02c80fb088a028c03280cd05ca021c0e783c3005a2fac11f800d00ce0be455183cf07de0bdc02b8257066e07b435680bf0ead0cde47889df11dd0b9605180590022003419083ef13d1073e03281cf005a2fac11842638cf219fc0298648839f0194051844d050e073a11fcaa3034f016407d8445078a11541e583d309d200b40328beb047d03360518aa300b203ec222802d00ca115422682c7038a0a1c06683cb07920f142a282b109d2069c0f7823f86ee0dec10bc1db1319069e09a83211786049a066c065058e069c02c80fb088a03341e083c700ca0b1c143802d038a0a6c0d88103020a028c09a8087011607bc2ab84a70762164c11f82170e2a1ddc0bc872a847f1d6438687510e421d7c3ae865d0eae08fc134842307f60cec2e142578d2a07a434440cd80ca0b1c0e282cb0206028c02c80fb088a050c0d3813504ae0f3427080cc84af0a1c22683c3039f155c2538472819b0194143805901f611141e6812700a203340dac4a70aad03360328287005a07bc0438073053606c402c80fb088a155c24b8507039e1f1c34d80cd0369073e25d8abf1442196c2b2865e834f00b4032801116fe030e5f580e2814700b403280c30272028c0e7829b034e155a0e7c0a300b203ec222825700ca030c09c802d17620a5c0e282ef039e))))) (q (q (q (ReplayFast.packedGroup 6 0x113407d802d00a601e45948472809f014c0188453009e124c0068095000e050c137806f17fe01e402b88eb08b62392027c04f017e00340298095005a03ec22681c5088a0eec0da41c5868e2f1c08340bf80a600b4008800d08a6113457d82d705b614840de8107068e2932027c00d00a600b40088453089a013c05f8afb05b606f41748a4c837b0efc06f8c04817f02fc029800d012a11340dac2af031d013e0068053012a00c40038453092609bc0378bff009d02fe0188053037a0a5c12980bf036906f60168053006208cc14983bb01f6048c3ec81b5801a0254003806f1492013e03c805711d100c601680fb009e2ca401840858d9e1d5403d8720806302140278031015600b407d844d036a066c23941b5891200b4042804f006202ac07d8445077e0ee41de805f0125063e49080cf0e4d024e0d3843a806311340c780310766056c14882131396024a018c085009e063c1ab8031014a00b407d844d045d066e1de8444806300c40d6418f809e063c042804f00be014c01680fb089a053422283bd08f20efc1dc8a070875063e2268a51027d056e226822d0765013e042802d000e0034226804f077a0efc1dd803d02b611e423983b30912122c1488069023f155c08f415b805a028c027403188aa114c2268b730062153c24484ae81471134286404f810a0604029802d070a03ec22a800d08a61134051848902b6013c0c7819916e60a1457182770a6e0be4520852d084211dc1e783e302c6066c56e89d108b626fa0cdcadd028627444be418f805a03ec229844d096629042228a61067a0cba0adc02d0146122422680fb02b629040cd847282b7014c006808f035a01e4051848902b60636083892482b7028c24480fb088a056c246835082b703ec051844509120b0c1a2815b0522155a0adc02d076606d4573404f809e023a051c0fb088a13240518084823f11542298525023e149a051c45305ea123a042c05301f611540068453089a0214245848d031a056c051844503b2023c259803116e5056e051815a817f00b41dd80be831b028c04280bf031a11342458476831b050c042848d08aa114c12281cd0a4e065c147855682b7021407d8308827f093451140bf81f61f62051c0850916028c0164085810a12240e887b304960a3c2298455102e149a053c92b00f301e436a866500ea1c9a042c02d01f6021422280a3877a0eec5114085865e115422b844d08a6123c12f89af005a073414c8a6901f1016605f848e80a7014c07d8059088a0d241a6834f03e6288a02cc08500b2041401683bf0772050c00781a280b300b41dd83bd00b2028c042815b01f611540068453089a04ec58b83930a4e0fcc20682d680b3028c042815b00a600b407d8455000e0034229844d0686111407b805902762ad409f8b1707260e5414785270246206c192818d00dd016600380fb005a014c051834301ee1114042800d08a611341f7810506462a541ca89a900b22e5c05384b0810b06f400380fb005a014c0518085068603dc222818f08a60b1c03089a916ce0e5454a41bd800e03ec0168053014602141a180f7088a063c008800d13d20e545ae832081ef11141df81c4810b028c0de8053050e00b4525818f01f6001c07b8a5103ae2cac0ba808481ef06f40518053050e303c229844d01ed06f6229818f01f6115429681bd088a014c1a7834d089a0884412822d842611ca110c34f069a11340e98476837b014c051845308aa14b413c802d149603ec0038443037a071605880af03a62caa0dec18f058e001c051802d08a61154296827914960ee4221800d01f606f411c806f165616e421d41bd805a0ee40a1832b0347078c21d418f81461154229813f162e09e429640f78966290a054c2950441028e01680a30152113412b40bf8286097c08440a980a602a4050802d01460efc1dc8143001e078c0c7843a8153014c226802d01460eec00383bd001a288c576847901da0d5407b80a78912121c03740a380a603ec222834d069e02a40538246810b0044006829b104a07140894053817e00b407d8053077e111406c8085001a113423980f90682131c15781a30736024405140bf805a014c06c8ae88133026455f85750f221ef43d085d90bfd016656c845508a626cc5de852680a7021401680fb08aa114c0a1805300b209640de8213077a02fc2708445153a149c1438557162e08b414d41bd810a001c01e805900cf113453d8bf080b3014c042802d01f611340de82c700ce2ac402c8263088a095e2868a4280b30a1c1de805880cf019c042802d1832095c13182a3842629a2131c44d099211ca12bc02d00a6019c60c8261010a03ec26f8127000e003412b8bf300d5095e226848908e506f602989f500cf014c0428007007a00b407d845508a6050c1658067077211140de84e7042609bc2938287162e155c11681770c3104661dc8118837b00b41dc80fb0705019e003803d005a03ec22a814309d6048c14b829502ee06f2029c085000e0034029806900ce122c11fc2a3047d093610983328487073423b41a788aa050c27281e280a7050c0d3805303c504661ae837880a7069c0428007007a04640a1844d00a6138423c4053805a014c0d38a9d010a001c01e811908aa003422985270a560a1c58b89570486139457e8adb06820d1c16b424381f60ef42ab84450952) (ReplayFast.packedGroup 6 0xaaa0bec3b7005a07943b8877702a605f43b482a513090f860a38153005a07941db8723040603ec22a8011001a114c25683f505ae0d941e183e682a700b40f283b70e46051c10180fb08aa00440068453089a054c2568b8f09520fd416b8365036a11ca0a9c02d03ca0edc0a98776831b001c226847308f212ac0d5818d00790ede17b83b6870700b40a380fb07ea004422a836504060b4c0da83e7005a11340a3801108aa0d94207838302860dd40f182490e810f66393872b054a1c920a3c20307c20edc01681e512b2051c1ec898887c31154008800d08a62fe2101c3b7005a079407d8959130e0fdc101424984920edc11583e0849300b412443e38286078c0088007001a1cec36887770d16032c0d943e183b625821efc14303c600b40f2838302ca1cea1eec453089a12d40c743cd88aa004460f839306a603821dbc02d131d0de61bc8ace8763011c56643ab84f6154a187c0bb168a2b3a16cc30f08890b561a78090845b01341f58acf05aa2724116424789060b5c16c830d048d0ea60168aa487330e6458d43a58822105c1b1439b90860e662238aae8707256c115899886f7021c01e4379889e0d9a197c0bb065d0dce4bf81a1138e2b52116c31904590d86148817686ab068417a433b805a118450142ed809a0ba423f804d07ca0b5a174c47f05da0ba45268b9a866f263c2a5898a866700b4230857c8393012c50440358c1a012430b808f039200d2198cad1072e1124159432f809a0fac5fd432b87b208ac310862f0bce15242d88b8709690c5e2aa81a909690c264c782f78456256217ac1ed14de169427d42f383b625d215ec19f1239087618b848315c21d3426089790bca145c24782e905da2a3415e8444839b073410e42ef870a18ca173c01b05cb0e1c1b88a7285970e1c5d64263804a098a163c3bf14990a8e13b895c85170ef4141c349149904c62198130846f11ec11b426f85e22672131c29f0d09095e0cf8c2884a32e040878115082a0fc2126c3d706b1031653b857f0189091e1ef8444848b0f044b3423988261dea119c0b90e91063e193818e845b02ec42f4221816e30b210bc47b17f9013e1b5804e84170eac3c041ff88be14320f9c29f0c4d071621f81c483bf02dc61941d188be272a038c0b900e1073e18e8a96838b104451f41b587821f6a091c0b701c1047e141827d01bd03f6003844d007a0634255847281f307fc105876081b7113435f403183ba13a2016c02d0062073a029c70b0cfe0304389404f81f20fe426a874a808b09dc288402d805a013c02980a30089014e07d80db0889013e01680fb00a60114027854f01fa028c222411986ce301207ec0fd05320a2a07ec443096e03ec008800d08a60a2c10d80df01fa10841cf40fd94820eec5948445073e023c1a581a91621013e07d802d009e0eec2228453001a29041a5844d008a014c56484b3140a0a2a07cc4dd07f1036e022803108a6113426184af01530cf4249404f98260116022804f041e02a40168a8301f611344b1847881530114027820f005a2a0c07c409b85e601aa022c04f150e011414981f0808b02a407d845308aa013c14d82750a4e14b413e809b005a2a0c0188007089a036c294812707de03f42498045069e2ca423c89fd01420c8c596818e81fb113407e40db81f6046406d40fd9606103206dc0db087502a6027828f03e1026e0a189f0809f00c4003800d009e026c07e806b00de0d0c0548323178203ec09189f5051e047a054c02d009e03ec0038031001a026c07e806b068611141df83bd14822b5c05480fd01f600b40278a41000e00c4006809b00d60d0c22283bf15ae0ef40da8067009e001c018800d013603f40358053005a03ec1a18445077e0ef41dc806f0286048c5588557037b06ec0de821704a106f63ab87bf09e21f0a0ddc01101be1b3439c87430d0e032420141b581fa03ec016804f1482001c018800d013601ac1a18445077e2b5c1de844d05222fc20c6c089035903f607e80fb005a013c04d80310286063422283b9077e068a0c6c453031906ae0a181c702ee0a440d540fd813600c422980fc831b0d0424940fd9032125205fc03f16560d0c3c3409b809e03ec0298011001a0cf405f809b02420bdc1698a12813702fc016804f01f60cf422283bf077a2904003844d00c200f45f88053001a0a4414c8b3d013502fe016804f01f60cf422283bf0772050c0d1409b85e22c1a027c03100a600b407d8455002200342298143089a013c0d681b9011e0a3c1488277050a077c2968057088a2bf40de83ed024603ec22283bf0875015e1a78aaa809f00c4029800d012a013c07a80bf00ae03f438486cb0e4e1c8432c826d08660cc40dd81310b3615ac04d8189036903f605f8053001a025407e4057809e2ec40068053012a00b407d844d00ad03f60c6845b01f906d60a18918831b050c0d0891a81fb068449640bf809e2ec40068053012a00b407d844d00f2015e0c78b29055d013e0068053012a00b407d844d00ae013c03c8bff16522ae40da404f80ae013c0068053012a00c401680fb0022050c2268919019e244438486cb0e4603f40c4872f11ce2ae40c78adb07e60abc1a58a8a80af013c0068053012a015c0c6800d00a602540188453124a033c48880bf0d9603f43978519092102fe3be8723093a1dc202bc02d0546)) (q (ReplayFast.packedGroup 6 0x440068143089a014c2228341067a0d0c01e815b08e601ac109817705260a5c0a0823516620452029c3b9077a110c045800702860324076803d01fa03dc3f38141051e077421d8a5300a6164c39480c10e3d03de016844d077a0324076847302fa03ec003808b088600f407b817301fa0ee40fa84550022050c0748151051e077427481c716020d9c0de41c7877210ea0a8c055005a0044003800d05362bfc129811100de28041c881c481d30154008800d021e0a240a840c987720ef41d1844303ea022c016844d05220a6450282150aaa05d4059847301921c1c01784c1019d00be3928683005e1962045c1f501d203ec22681e5088a0ef40458bf0837f18fc344415182360a6a045c1e501d2022c14780fb088a0efc56b814303ba03ec22283b9077e10f2045c0fb03ca11141df8007008203a40b983b90536022c12782530875022e07d81e5088a0efc003802d0aaa0dec045819900aa004450b81bf02a20fac512831e837f00b407d8011000e114c1d08bdb07e103a602a80fb0022001c006829503f603a40f28445077e04ce1bd8ad7159503a6109813301d21a743448291005a155427886a281d3084c226847904260a440458199005a03ec226821508e6057c113844507460ee4064870701ce0684051893c819303ec14a802d04261154274854703f607e43b087510e721d9c3ab8763047a136428784050c4902fe0fd827503dd027613680c90b0a233a045c08b070a0be407d800715ba058c05f838505f2022c56e81630ae6071c39280fb089a04cc341809d068608ba04ec033076a07f40398055005a0034046865902720ce40df809d0aee15ec2c480e903d62374146823b044a08d439141c781160e1417c8007011215cc56e8163007e04cc35c8706831b050c0e3818d042605da0a8c391178904ce07d83bf178a0e7a045c08b0056088c039805501ea00b400382030e461c94099868306f60ed40a886cb03fe0eac39b8b390b32173c15b41fb805a0922099c07300aa03d401680fb000e0efc222815106820cf41a18139021a040c398803f0cb208d439786a90266086c57f823b03f5080e0038089007a28d401f408b811607962218313073d022e0fa802d01f600440038453088a0efc1018bdb072207941f8808b0e4a1a0c3908707006600bc374865903a627f4124c291052a08d2045c02d01161502101c0fb088a0ee41df83bd08aa050c101424797ea1112111c22303ca2612101c067031a1c7c274816483cb015401680fb0022001c2298bdb178a0e441f883bf03ea285c045808706f61c9434187210cb2075e01787068393096c0d341a381c60cb41d7417d894e15420afc00d06820b520a9c01114ce07d20a8c0fb029a1112094c5ef02521a520a3c1d1064904f64f2815e824b1a2c3b4802f0cbd047e0088453089a06b408f853c82432bc406f40e1820e01e446640cb8076232a05ec5130ea9015601681e501f61154008800d08a61134101814702a206640928055019e02f416b84b3096a0d1c58b844507ea0e0c60f83cd06ca0dd41f140bd82a201540678125028e080c01681e501f61154008800d028630241fa824706ca307c1ba83cd06a6078c1f182490e8a1a1c36680cb033e241a02ac147040600b407d845500220fd409e82d9183e050c092814701f600b41fa8203027a0b64008845506ca0dd40f18c0903ca001c00680e1010e0ec409080550d161cec05e86ae80ab03ec0928147005a0fd4101813d05b2302400383b10242050c008845506ca0dd40f1824911e61cfc35580550cb50386092814701f600b41fa8203027a0b64008845506ca0f0c18d855101c207d4118413d824a004422a814701f600b40a8819907ea0d94101800708a62f6c0f2800d05ae02441c181b506921da43b88777088a0a941ba83de824b05440cc8147040600b407d800d02860fd41ae815305a605f404a809106920a0c1638393027a0a3c148812503ba10ea0bec203028e054c169815101f600b41fa835d0332114c0a1844d019e12cc25a8347058e1554147829103ba0ba40a34153805a080c0a380fb07ea05440be800d08a60b5c520815303a1014e029819902f2164c3ba80c10e7505f6101814701f600b41fa835d002205440be8445072607d41c88455183e003422982d71482054c0cc81e50286113419285510392075c23c828b010e0a24186886702ea048414d84ed03450c36101814702a203ec01683f502a6003422982d7148211340e4819902fa11141c98391064a075c23c84550022307c1ae814300ce05dc14a82e996aa10ea145c007001a050c601803d06c1075e006829303ae300a0e4c203028e03ec01683f502a2003422982d71482054c511417d801a114c16b81c9061a033a0a9c0fb001a114c1de844502a6091c0e480ce82a703ec1de844503320034229844d05a60a2c1a380910966033a0a8c203001a114c0a9815105ae05f41de82e882fb0edc01681e5028e0034101845302a20b5c3bf817d17e629320bec14702a603ec01683f503ca0edc391839312f207d43c284f10ea1054601681e5076e051c0a980fb07ea0e14391820305f212b40a88785088a0e441de898516c61dfa0a9c02d03ca0edc3918147040603ec22a801102a605f40a883f505573084222417d805a07941db83e10f0a054c229844d0ee205f4235877d095e) (ReplayFast.packedGroup 6 0x1d6028803f000e01d401680fb089a122412f8547010e11141a1803d027d021e035802f00220ef4282407583b2014401f806b042600bc02a80fb002201a622283bd0186048a028c06b01f61b7201fc06b079600bc02a802d01f60044003800d08a600fc06c844506820cf41a1805100d2043c0ec849304aa036a028c0fb00d60f2c222833d0682114c028825d0925014603580fb0796111419e834108a6050c226849300a2090c0cb405188a603ec03583cb007e11141a0833d09260604043801100aa00bc06c800d014604541e783430652084c17c805101e600ac03a86610cce19cc33183ad019a02240cc89d080eb00b403a84ad0132070c25f8a33013d02663de87e10f221b7c3d08435106501d604c80cd0dbe01d439840a381f601ac1e5803f088a0d0c19e8341065200bc06c80c700aa00b4006845302861134129810b046a2e6c2a08265052609ec258814d064e0e5c23b89a100562e9c0938051019a1ef43f087910fa61b7c3988673075a0fec213812c807f01ac1e580fb088a02fc00380a3068600fc19e8341065200bc015806b018e015407a801108a60764249808704c220640e6805104ca04dc20f80e5050203343e387e10f221b7c3988673074e10b403a84390af103360db84bf0c3615ec2ef809f0cc2199c2ff8662817f001c0518343007e0cf41a0800d08a6050c03481d90926097c36940a395de01aa043c33d068201ac016845303b2137c523406b819a01ac0038087008205d4077802f089a021c15f806b088601540518135028d013e02780bf0e85028e051802f000e01ac0438041028603f40b180ef089a0afc17c805501f61154008800d0246037c1c283b903ce12dc303828f021e1514274812700be056c09e8164810f028c092806b005e0044528808701be0ebc10780ec814703bc221806b005e0154008800702660efc1ca803d02a203b410780df026a028c192415b8e761c7c0bc870a82a301ac1d7413380d600bc02a8011019a068c09140cd81de01ac066802e824b01ac511411798620452077c06b01f6113412340e985260a5c11a40db84960a4c11a406b81f60cfc22280fb148200bc02a801107922bac0918137096e00bc0088aeb0782050c035820d03920772064c02d049e08d2035c0fb148200440178aeb00aa0f240ef8123026e01ac50281f080d70f0422a84e9005e015407d8a410792048c09b801115d6077c0168ae7044e2fac14a854700a7014c03580bf809e0fe426b87be80d71154274806b02de1caa035c19f124d014e1708744805f07d401780fb148200b4226805302c601ac1e3823102fa11d2035c02f067e1c5a029c0fb005e290402986ef08e208c419f802d01f61114035855480a7014c017833f01f6290401686dd088a08c427985550e0601ae0a18291052602fa029c02f067e03ec520802d0286014c3e784450dba15540be855105220a4c03586fd017f0b140bb406b82c6289a029c0fb005e29042a486dd046100be0fa802f00d6014c045cae90461022615c82e280d700bc035808907960eba044c02f00d602cc14880fb000e111408b80f080d700bc07d806b088a0f2c016844d02fa11ca035c02f0436110c077402f811200bc13d80b2805f0224029844d00d600bc1a182b101f6114c222808b064a01145b2408b811202fc02980c900d6050c01781d302ee022c003837b01ee08c2044c0c900d6050c01781d302ee022c02a802d0022001c006845301b607d4044829b01d20dec08a810f038a26d4130849481ef07d409483c30a020492074c1d302822dec0d480e88113036c0178343019201ac0a181d302ee113402982b100aa07d404480fd08e60a2409c84c1064902260fa80db01f600bc1a1844500d6022c2268053056211b41e1850101ee02245cb8129024b100c3db875709ea1f0a07bc05508a6113414484b102720c9206dc0fb005e0d0c222808b089a014c158802d135202cc140812902fa11cc1e1850108061edc0f48756816700b42aa402f819201ac003803d13fa0a4c0168297046a2ddc0ea81b1076606340298555005e2dbc059402f800e00f4008800d01b61c1c0178125000e00f438380f702f2072a07bc79709ea1e3206dc7210ea61a243a887670cba1d7c19c820504d208f424d89ea819301ac029802d0522084c10780c18aaa08c2059c007007a1ce439e868703ae196a045c44d01822fd4226845500a601ac045820f042a02cc008836900aa0fac1b282b101f6050c190844506ea0324383870e819307ec14a805501f60044003800d0265022e060801100a611541b4805507d601ac22682b1000e03b401e84730686022a060c06b00a6001c229821308da030419e8343007a0c52059c05300d6114c01580b3042611b406083b3015102ce008805308aa0da402a83eb089a0ac423983410117130418f406b83ea014c035808b010e02241a18073000e010422682b108f202cc0df80c103d200ce37e869500661e32060c0fb08aa004415540b382522344183805501ea1c1c37787210eb21b3c1c68209033a2ee4105408b800e0104226803b08f211dc1a0808a80d7001c020806b007611344ab834103ea11e4045c0fb02861114280870703c61c3a035c44d00a60ac4016845306860d5c0598a5105260c942aa84b080a703ec2268053045e036c029ca350116001c02a802d01f6))) (q (q (ReplayFast.packedGroup 6 0x6b40c74033808a00cc0d68041005e00b42a88107014e00c4226834d1446084c01b4033808200c401780550c2e298c0dc8033014a0a3c5994045805e00b4229844d171900de01b8476808300c42218041008a0a64079404580aa04dc09a81a901b2035c0168b81008a013c0cf87370e8e1c82027c02f089a0acc018800d08a62494083834705ae0f72020c02f01b2015409b80d7026a00c405980410352011411881830586041c492802f089a0acc4ca802f033e0f62020c031015a001c0b98b9e807f0d14249403181f600c4027805100a600bc2268041056600fc0188055005a03ec22a8011001a114c0a18ae900be01945bf84450aaa307c1e283c9010e0a3c13d806907a60ddc08782d702ca049c03080bd00f22a7a032c04100a6022c018405f8082014c0188ae9005a25e4118405383ea00c402780fb00a303ac222404f806203ec0e0844d006203ec22283cb025d01160178055005a114c2268137062d010607d8787006100fe01880fb0f0e00c407d806b005e0154006803f008204e404a4041807e09f41428230807f00c4059823104222fac0a94033808200bc13b8065037100c60188453028600fc1098053006611b4020817708e2011456b824b0921011601f80fb03360144017844d007e00cc236845300a60114259804f00aa03ec13d827904ea041c0918129088a14044a6405180a600fc109803308da114c0188aff0921010601680e88067014c01f802f01f6003422283c30082014404a803280a3010402a802d04ee15040648076808301540168103021a312421d4033802200fc07d8445077a014c109860701c60f0c033800700be010401787e70252014401983d1037d017e07d8075007d014e07d84450022015400680530226013c01f80310426050c4dc83c30739014e01f80fb00a6015408284450786050c21d850103c5014e07d803f033601540918053005a11141e180670aaa03da029c055001a0044087802f0062114c1478053011e017c03d8b2e80a70a4c02a80fb007e066c091802f005a001c229844d00a60a04142844502520f1c2a884b308da2a1402080790195014e149805501f600fc0cd8123005e1134229805304fa06b4257803f08da001c094846b150a010401d805080a70a4c006801100aa043c018802f08a6014c03c8a53016201ee030849480a7013c01f80fb11fa249a027c4d3007e00c40a181e3009e014c3e084db0e85014e01f84d3009e019c0a181e306e20bcc01f80670426014c284406781f61154008819b06c9014e017844d078e0ef415787411355013e1098c22807f00fc0fa80fb00aa013c222803f01ba04d4018802f005a11345c0832d17d6047c106837d00a500fe0278031005e015401680fb00220034229803f026a038c22283b9072a2e0408f8093020a0b6c1ee403f80ce013c01f8055020a00b45c0823115fa10ea033c04f007e00c401681a715fa2e04118403f809e03ec222802d170200fc118405f8286097402f8108809f01540168011001a013c08881150a82094c11a827b04ea00bc2268453096a003404a8088809f00c40338afd0286115427281e3009e263203bc10b0875019e0188055024601dc03381f5046201540168011001a2c4c0878555051e2c32033c055024607d402a8011001a019c2268455025200c403b8055024600bc159802d0286046c11882450aaa0a440ee84e7126e00bc0a181b30e8101de02a812308aa0044272836500f607d4094807704620154085814303c600bc0168011001a114c128897905ae025403081bb00f22e4c499407b80aa048c0fa802d00ee2cbc14780c080ef0154008800d00cf043c5898230807f00bc22a8011089a0ee408c4031806202cc01f802f00aa03ec033807700f6021422283bb077e026409a811f005e113422984b50113033c0444099889a00bc22a80550022050c6028367020a10ec0e481dd042a0eba042c077007e08c203dc077007e30641184077806200fc07d81f1041e01dc22283c1075d01de01680fb08aa0a5410684e90a8d019e0188099007e015401680fb08aa0044006810f04c2151c222809f183213a4033820d03e1019e07d802d001a004402a8099021e09842a3845509d2027c1df83bb0746134c0178077010a027403387b109e21ed2033c02f08a61134033807300f602240d48b990359027637084f10dc9019e133805501ea04c42b78066810b1dfc278878480cf015407a80850d3a02740158066810b080427f407781f600b4006801100aa026408782610a8e134c01780f50eaa1a243b087510ece1b3c21880f900ee23ec2b4859880ef1b3c017875500e601dc0428c0f0cb9027e0a98230813300b419a403181f600c422240898e6e1ccc27887208063022407d802d051e151c1498291005e0154008800d089a00c40c8837501322ae41f88115054609ec04a83dc8133022402a8031077203ec147803f00220034093810f04ea09ec118403181f600b41478547052200fc22a81430061022613f803f050e08c407d802d051e151c148803f08aa050c60c8030810f11541e281f680eb0f1c222406b87961112034c055005a0044006827b04a10146226802f055e1c1c05e88d0807f00fc07d88fc807f050c270802d01f6151c130844507960f0c21d402f80aa03ec008802f00d6084c028803f00d201d422983410151) (ReplayFast.packedGroup 6 0x44009805b010a262a008c0110146013c034898715620dac551838507da0a84028805d004623540b48047126a031404581db013101760278aa3070a23544c28071147224d2028c2a100c2016400b80a700a1011e024813500aa01ac03c805d011a011c047407980d6106c03c4069804601a2003c135000d02664c6805b131501a60348989000217b422d8099131901a64c2829d08c200dc02b4067813e2de2027c023009e019c00880a300d2022c26882a10113017c4c54069854215842d3806900c2237c0b4897f011101a62b085b3120206244ee808880cf2614199804f809e2622028c0bf11f1013e008804f0146008400e8987002e019c4c288f911aa1144030844b00ae25641eb805113160e1c30284c10a6e2762033c06711f1013e008895900d2013c4c34069815a01a44c240a780b6015a052cae10c3e08da03fc07f0149028e01180a5123900ce18084c108be067c15385af0ba205ec01982cc813f138c007408b85fe022a044c3a9136102062d08bca80ff053c0a5855a80d30a74240833b00af116c4c6404f87ae013a008c97100220fbc5d88bc100fe01a402b40118102012c0088069090a027c1f48ad305b6210c17c808912c9027e008806912d102060408b8500d200440408bc312d10206034808117622f041f7807f125201a404083ef17622f0403f80a91205015e02b80b08103004405388f480ff02ec5a1406588c20192034c069178601fa031c05500c601aa03fc0ab12a201a403f8ab901662d7203fc0c301562ed405580690102244c2ac819f00fe25ac22f8ab909820be4153407f860a01fa040c09f15720be4489807f83422994040800104ae156443c818704da18440b3857116a628b403f409f92ca08744b5406992e20304064809f17620be41f783ff178201a405b88f90042028a034c2f90096284c09a8069002e23e4051c1890ac2171c2d9838913ba251204fc0c901822ec418c88ff004203040648bb106320ffc04f89ac80af121414f80a300ad032605588f501560a7c0c480210aba16c44ee845b12d6016c4b640c3815612145f289648183030c5d882f90182008c06440c3815623d40618bb101820be401080c9870e171a061c0ab014f0a7c0108189014e15842d989dd122a016c22d89168183261447c821d004202fe0c48ba9131502060cf8080817b008447c40ab802225c204ec5eb0b960e1c1ad401181562e140088988808f0be40cc8adc802302ac0088485008e027416540b3879e0be44ef40ab91f202ac05980210ac216cc0c489dd1312262c1f48b40816702ac00884850096008400082ca8163116c4db40ab923a02a447c4011930a02ac05880f5003a0bac10e8485053e118402b8b8b185e04ec0d6801108b6238a058c985043a02b6041898a80230bac5c58461090a0a7c0088381077e014c5d181f502ea2d74178851f0a3a148c24a8289032902ae4c280ab185e0874242829f00ae033c22d841d120902ae230898481530084053c18914c90296532814904ad028e22f8638813f06245d440898112176a04ec0230001026e18181a514a901ee17f81a105a2274403d85d08133003c1b5806c81271304248409187162c22045c5c714fa275a044cbb50c5900ae17c82b50055021e28a82d080a30bfc02889e2810b008c041c559175201ee4e2814912fd00d62f48a0a800f001c01a4079800e18c203bc007158d01d6003823880d7001c3f14069800e17c2033c0071399019600385d480c3001c59f405f800e278202dc00715e501660038a0c80af001c5014055800e183200ac0070029014e003845880a3068417f86090945013e1c38a14808b0e1c58440418a960d5201ec1a1007900fe0cc8163144a2de42a484fd09f100f60b082ff14b6168a019c2dd006500ee5788a24806f001c5a34033830208da018c02702e22cb402d8a8f0582020c5ff402f81ce0342016c9c305fe1292015c1d10e9a13f427b4011800e098a006c39701720d8a003c00d006200ac1a28007069200f4008844316f900ae01b802f08a6003401882c300560d42006c031001a131c022800d806200bc02a800d08a6113401b802d08ee0d341a28033035a023c09c84c5092500ce006802f08a600c401b844d005a11dc1a282d7069a013c048818e805b00dc01f8031035600b41a68050805b00cc3988011005e015407a802d001a00ec32c80910282154c3658079020e191439b4033808200c40068199005e02440af803280a300c4226834f03a611cc10989fc809f00c4017844d14fd010601781990062140c067403f802200c422180f1043e09c2008c03109920044019c453006211341a6814308ee11cc0e9821302ee00ae055805700620d242298058802301140198031005e0154006845314c606b4008823f068a0aec16b818e802300bc022805514c606b40088107006600ac003803f007a236201fc03108a600fa01dc031000e0a4414989ed13f900460168553050e0042015c143007600ac0198031000e00341358bf3042605dc14b809b005a03ec2298143092213842a384df087900ee019803108a6010401f803a808300cc01886f1008a00bc02a8a63035a010409b801101c101060d6802f005a154c08388d8802300cc0168011024100de2648030806701040198031068e0d3c1a584c7001a00bc047800d005e114c16b844d055e)) (q (ReplayFast.packedGroup 6 0x262c0d0897f083a05a4028400180062624008898f130e0f54000807b131500064c4898f130e0f54039849709820004034801d004202f402880150142013a00cc00312e1005e1ea808102962f82000ca5f0002158417c85d70b6600640524015804a0fc2004c2a100060024267898512e200444c7801f0056262c0d08041126a005402e801705ee295a00fc00312e200444c7898700be262c19b81a1008200f403c802d126a079c177895880370f6c1158a5d15aa2edc080400980ae000e00481f30005003e4c7898b06e62562001c031000500264c38009001e0a74230803700e2006c006898900ea263a007c9870006003c5e980290036158402d898b0012120429b81930125003e4c2800317a6263c00484d3028a006c00780911311003e00484cf0542006c014856100b60222001c003003e003a001c0331316007c013800280670254004c03303e60022018c031000500ce4c3800902aa05c4014801b006601ac48e403382b2055410a81e104b2058c0c98029008601bc16e85590ac227dc4e2805b05f205740cc8ae113150026001801f0012009e0138bce8013000c004898a80330b74167400f8032000c013856100b6003c4c540198032007e00f88f8803300644c28003004e00cc00180270ac2016c000806b1316247424180988067158402d89a300d6014c491402f80aa012449d81ed14de06640434019930a00042f68989131e01144c3400f82ae05c40338009804e05c40ab8b0b03c208645bc400391aa000c004821d05922324006800f11f226341bf898901360dc40d08a73011e0e141e7846107362d3c48e81ad015e025c4034009919200042f68003001a003c47c898d1312261c53a824d070a25642308a93126a0acc5c582f904420af400c891c80072324004800f130a23e44c68033130e00bc48e80771312000c035402f9302160403b898915a600bc5df4033930a26342b082e713120ea44c5805b000a022a004c8c90ab21604004898511f200bc4c785590ae215842d98033057a247452b8ad5185208a4112816d00f900ce4c7805300ca262a004c8c9001e002403580010bda263c47c898d130e247401d806100b22622004c8c90ac2169c00086230bda003c0048985131e23e44c68987007626240308065131600d4019803f00be247401c893480c3263c184895907b603fa01dc3d506b100e6002813503be037c1af803b04fa018201acaef03a200e45bc400f801e00d4266829d154100d6269800f119205144c788f9006a027c04d40358002175c2f6800d131200d452f8b09059e0db41b7842b05be0212023c9bd00ea26c2015c483008d003e01584cd11f2261446484d3028a15842d385b3001e0a8402f898b034225fc4e089dd14ae11740b5816d0316081a007c0010bda003c1b5806d131100ae4c788f91192134c0a2809f131600ac4c4809585420252015c14509a6027c4c580010c4617344c28387055200ac2e340918bf2024204fc5610b66169c0d089dd12fe295c0c5818508ba05b411485c4812300042f68a0b14be0db41b782fd05f61702001c003000a2bea003c135053a073c18e800680cb158430785b30b4e06844bf89dd0a96295c52a816b02da062c250822900c9014e18d805281030204048409b930e08744c5409980960b2a030c049022d017605b805c804b00940304047899e011a04ac4cf00bd023e4f985ed06b1011e1508046811b274c1c382f9065501f604b801902f601f40c2896e80f30bfc03c4087871e18b453680d2810b17ec2fb4063979a01c200ac2a10172005202ec2a1002a017403140798a960f6c042401580960052031c04b05420fac09a8a1300f20de202ec2a107d62844031811d00ba28dc1c982d8810b08ac0434019803227ba020c38f008101de00f82e480eb0f542af4071930e00c40388381165a0e1417c8971002206bc4c74071801a2622030c043082210545d2400d80c202e41cb800d00e20c645578399055a11240da836480e3261c038807506660034030839713aa263c4c5895907b616d203ac00d00c20e5c14e8135009201540ef8633042207c4149827d04ea02540468abd062602d2038c07100c3018449a40658b8a18741204061801a0ccc030833308c20cdc4c7898b034229bc17a85a3070a182c3144061863a014e57089790e99013623f8582801b24740298075001a02144ac83eb009a2724030405380ea0194006821d01ea24d44c5898f0b6a01dc1e78052810b02144984075801a087403a8085801a08741f5822d065e02ec0428601074a0d8c1858c0a810b02140064075818e07d409d807480cb01940064075835a01d2042c39105d90036006898680ef24d41848a0f05f205fa03ac959131607b40954071872e0e02034c971003a2352006c0690062003400dc01b11a901a65d9800c80b7169c2d98bd0801b2474199800c80a71124568400d85920034029800d00d21584307894501362522006c463053a016c231806908f6003449a406b94ca28ec12b406994b229aa006ca0f171602e41cb829d09820c441d28237042e123c12f80750019015e02b8970807f07b4537803f179500c606a829d004e00c400a406184660cc202ec3eb061d00460a2801080b7133c03b4053872e11845a78323141d014647c806111a9001e5648006809f19c43c487d4808f117c029401180ae) (q (ReplayFast.packedGroup 3 0x157a003c019017a23e40c4800714ca2472003c001000e018c46a4007803223e40c480bd000200340088989131e05a42b1827312b2262c04d8049000e005c49a400588c201340088083008d0006000891d000601fc4b84001800200640028009130a00440058309155223e4137898b001e052c041400b81ea002c1e78023168202b2004c0091311001600c8011000200144c2898f130e0f54005822b0b52262c23d845f0119002e5dd83891855001600c80110002002c004899b1326269c01185610aba16cc2c585d30036008c2b085a7000a004c017895e8003002400c8989130a000423f804b053e004404e85a700a6) (ReplayFast.packedGroup 1 0x64051800100c60004003800d003200444c4898f000601a40028ac5130d00161ea800508c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19751 : (runProg 6 (evenMask 217) (s19751,get4 s19751 0) p19751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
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
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  intro h3 h5 h9 h25 h34 h50 h67 h74 h83 h85 h89 h98 h111 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6493 u25 25) u34 34) u89 89) u98 98)
  have u80 := (R (R (R (R Z6494 u25 25) u34 34) u89 89) u98 98)
  have u64 := (R (R (R (R Z6495 u25 25) u34 34) u89 89) u98 98)
  have u128 := (R (R (R (R Z6496 u25 25) u34 34) u89 89) u98 98)
  have u10 := (R (R (R (R (R Z7238 u25 25) u34 34) u74 74) u89 89) u98 98)
  have u19 := (R (R (R (R (R Z7578 u25 25) u34 34) u83 83) u89 89) u98 98)
  have u21 := (R (R (R (R (R Z7633 u25 25) u34 34) u85 85) u89 89) u98 98)
  have u59 := (R (R (R (R (R Z7695 u25 25) u34 34) u89 89) u98 98) u123 123)
  have good : Claims4 f s19751 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4789,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R u32 Z1420 32),(R u48 Z2352 48),Z3764⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5294,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1605 96),(R u113 Z2718 113),Z4064⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6993 u34 34) u98 98),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1990,(R u116 Z3092 116),Z4298⟩,⟨⟨Z1095,Z7545,Z1095,Z1095⟩,(R (R Z2187 u74 74) u98 98),Z3424,Z4546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4948,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1463,(R u112 Z2390 112),Z3855⟩,⟨⟨Z380,Z5396,Z380,Z380⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2809 u51 51) u53 53),Z4116⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z7120 u25 25) u89 89),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,(R Z2025 u111 111),Z3147,Z4374⟩,⟨⟨(R u21 (R u19 Z1161 19) 21),(R (R Z7711 u25 25) u89 89),(R u21 (R u19 Z1161 19) 21),(R u21 (R u19 Z1161 19) 21)⟩,(R (R Z2241 u111 111) u123 123),Z3500,Z4606⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5066,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u32 Z1522 32),(R u112 Z2478 112),Z3879⟩,⟨⟨(R u10 Z475 10),Z5772,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u116 Z1854 116),(R u118 (R u116 Z2867 116) 118),Z4174⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z7353 u34 34) u98 98),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u112 Z2064 112),(R u118 Z3201 118),Z4438⟩,⟨(R u32 Z1219 32),(R u112 Z2279 112),Z3618,Z4666⟩⟩,⟨⟨⟨Z288,Z5165,Z288,Z288⟩,(R u96 Z1561 96),(R u116 (R u113 Z2604 113) 116),Z4010⟩,⟨⟨(R Z560 u67 67),(R (R Z6844 u34 34) u98 98),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1933,Z2985,Z4242⟩,⟨⟨(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),(R (R Z7441 u25 25) u89 89),(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51)⟩,Z2122,Z3325,Z4502⟩,⟨(R (R Z1356 u74 74) u89 89),Z2327,Z3680,Z4718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4822,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1430 32),(R u48 Z2362 48),Z3820⟩,⟨⟨Z336,Z5353,Z336,Z336⟩,Z1624,(R u118 Z2775 118),Z4074⟩,⟨⟨Z653,Z7059,Z653,Z653⟩,Z2002,(R (R Z3101 u123 123) u128 128),Z4314⟩,⟨⟨(R u21 Z1101 21),(R (R (R (R Z7690 u25 25) u34 34) u89 89) u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2204,Z3434,Z4562⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4977,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1481 21),(R u48 Z2405 48),Z3861⟩,⟨⟨Z389,Z5402,Z389,Z389⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2822,Z4134⟩,⟨⟨Z724,(R (R Z7130 u34 34) u98 98),Z724,Z724⟩,Z2030,Z3155,Z4394⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7731 u25 25) u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u48 Z2248 48),Z3506,Z4622⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5080,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1533 32),(R u113 Z2512 113),Z3974⟩,⟨⟨Z518,(R (R Z6721 u34 34) u98 98),Z518,Z518⟩,Z1871,(R u118 (R u116 Z2878 116) 118),Z4192⟩,⟨⟨(R u50 Z896 50),(R (R Z7361 u34 34) u98 98),(R u50 Z896 50),(R u50 Z896 50)⟩,(R u112 Z2071 112),Z3211,Z4454⟩,⟨(R u96 Z1235 96),(R u112 Z2286 112),Z3645,Z4682⟩⟩,⟨⟨⟨Z295,Z5192,Z295,Z295⟩,(R u32 Z1574 32),(R u116 Z2663 116),Z4024⟩,⟨⟨(R Z590 u16 16),Z6897,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u118 Z1953 118),(R Z2996 u114 114),Z4258⟩,⟨⟨(R u19 Z992 19),(R (R Z7446 u34 34) u98 98),(R u19 Z992 19),(R u19 Z992 19)⟩,Z2135,Z3333,Z4514⟩,⟨(R u59 (R u19 Z1369 19) 59),Z2338,Z3703,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4904,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1445 96),(R u112 Z2376 112),Z3825⟩,⟨⟨(R Z349 u67 67),Z5374,(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1644 96),(R u118 (R Z2782 u114 114) 118),Z4084⟩,⟨⟨Z666,(R (R Z7071 u25 25) u89 89),Z666,Z666⟩,Z2009,Z3115,Z4334⟩,⟨⟨(R u118 Z1139 118),(R (R Z7697 u25 25) u89 89),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2217,Z3455,Z4574⟩⟩,⟨⟨⟨Z160,Z5000,Z160,Z160⟩,Z1508,(R u48 Z2409 48),Z3871⟩,⟨⟨(R Z403 u80 80),Z5414,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1815 u67 67),Z2835,Z4148⟩,⟨⟨(R Z748 u16 16),(R (R Z7297 u34 34) u98 98),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u48 Z2039 48),(R Z3181 u64 64),Z4406⟩,⟨⟨Z1201,(R (R Z7744 u34 34) u98 98),Z1201,Z1201⟩,(R u48 Z2255 48),Z3521,Z4638⟩⟩,⟨⟨⟨Z247,Z5108,Z247,Z247⟩,(R u96 Z1547 96),(R u113 Z2516 113),Z3982⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6770,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R u113 Z2936 113),Z4210⟩,⟨⟨Z920,(R (R Z7401 u34 34) u98 98),Z920,Z920⟩,Z2079,(R (R (R Z3258 u111 111) u123 123) u128 128),Z4470⟩,⟨(R u96 Z1242 96),Z2307,Z3663,Z4692⟩⟩,⟨⟨⟨Z299,Z5201,Z299,Z299⟩,(R u32 Z1580 32),(R u116 Z2674 116),Z4032⟩,⟨⟨(R Z616 u80 80),Z6925,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u118 Z1960 118),(R u59 Z3006 59),Z4270⟩,⟨⟨(R u116 Z1031 116),(R (R (R (R Z7512 u25 25) u34 34) u89 89) u98 98),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u10 Z2146 10),Z3384,Z4522⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R Z2342 u111 111),Z3735,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4923,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1452 96),(R u112 Z2386 112),Z3830⟩,⟨⟨(R Z375 u16 16),Z5390,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u96 Z1652 96),Z2795,Z4102⟩,⟨⟨(R Z695 u16 16),(R (R Z7084 u25 25) u89 89),(R Z695 u16 16),(R Z695 u16 16)⟩,Z2016,Z3134,Z4354⟩,⟨⟨Z1148,(R (R Z7704 u25 25) u89 89),Z1148,Z1148⟩,(R (R Z2236 u111 111) u123 123),Z3463,Z4594⟩⟩,⟨⟨⟨Z187,Z5045,Z187,Z187⟩,(R (R Z1518 u85 85) u89 89),(R u48 Z2462 48),Z3875⟩,⟨⟨(R u65 Z447 65),Z5570,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1844 u34 34) u52 52),(R (R (R Z2861 u52 52) u54 54) u64 64),Z4162⟩,⟨⟨Z764,(R (R Z7345 u25 25) u89 89),Z764,Z764⟩,(R u48 Z2048 48),Z3190,Z4422⟩,⟨⟨(R u32 Z1212 32),(R (R Z7753 u34 34) u98 98),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2269 112),Z3613,Z4652⟩⟩,⟨⟨⟨Z267,Z5134,Z267,Z267⟩,(R u96 Z1557 96),(R (R u113 Z2521 113) u114 114),Z3994⟩,⟨⟨Z545,(R (R Z6835 u25 25) u89 89),Z545,Z545⟩,Z1922,Z2962,Z4230⟩,⟨⟨(R Z934 u114 114),(R (R (R (R Z7434 u25 25) u34 34) u89 89) u98 98),(R Z934 u114 114),(R Z934 u114 114)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3319,Z4490⟩,⟨Z1307,Z2314,Z3672,Z4702⟩⟩,⟨⟨⟨Z310,Z5223,Z310,Z310⟩,(R u96 Z1601 96),(R u116 (R Z2678 u114 114) 116),Z4050⟩,⟨⟨Z622,(R (R (R (R Z6982 u25 25) u34 34) u89 89) u98 98),Z622,Z622⟩,Z1977,(R u59 (R (R Z3021 u51 51) u57 57) 59),Z4282⟩,⟨⟨(R u21 Z1044 21),(R (R Z7524 u34 34) u98 98),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z2183 u98 98),Z3395,Z4532⟩,⟨Z1413,Z2348,Z3760,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4791,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u32 Z1424 32),(R u48 Z2359 48),Z3778⟩,⟨⟨Z330,Z5330,Z330,Z330⟩,(R u96 Z1606 96),(R u113 Z2719 113),Z4066⟩,⟨⟨Z647,(R (R Z6994 u34 34) u98 98),Z647,Z647⟩,Z1993,(R u116 Z3093 116),Z4302⟩,⟨⟨(R u21 Z1096 21),Z7551,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R (R Z2188 u74 74) u98 98),Z3427,Z4548⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4950,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1466,(R u48 Z2402 48),Z3857⟩,⟨⟨Z382,Z5397,Z382,Z382⟩,Z1765,(R (R Z2810 u51 51) u53 53),Z4118⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z7121 u25 25) u89 89),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,(R Z2027 u111 111),Z3150,Z4378⟩,⟨⟨(R u21 Z1164 21),(R (R Z7714 u25 25) u89 89),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2242,Z3501,Z4610⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5067,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1523 32),(R u112 Z2481 112),Z3880⟩,⟨⟨(R u10 Z478 10),Z5800,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u116 Z1863 116),(R u118 Z2869 118),Z4178⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7355 u34 34) u98 98),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u112 Z2065 112),(R u118 Z3202 118),Z4442⟩,⟨(R u32 Z1221 32),(R u112 Z2280 112),Z3619,Z4670⟩⟩,⟨⟨⟨Z291,Z5168,Z291,Z291⟩,Z1570,(R u113 Z2613 113),Z4014⟩,⟨⟨(R Z562 u67 67),(R (R Z6845 u34 34) u98 98),(R Z562 u67 67),(R Z562 u67 67)⟩,(R (R Z1945 u34 34) u54 54),Z2988,Z4246⟩,⟨⟨Z989,(R (R Z7443 u25 25) u89 89),Z989,Z989⟩,Z2131,Z3326,Z4506⟩,⟨(R (R Z1357 u74 74) u89 89),Z2329,Z3684,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4861,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1432 32),(R u48 Z2363 48),Z3821⟩,⟨⟨Z346,Z5356,Z346,Z346⟩,(R u32 Z1636 32),(R u118 Z2776 118),Z4078⟩,⟨⟨Z654,Z7060,Z654,Z654⟩,Z2004,Z3105,Z4318⟩,⟨⟨(R u21 Z1103 21),(R (R (R (R Z7693 u25 25) u34 34) u89 89) u98 98),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u59 Z2205 59),Z3445,Z4564⟩⟩,⟨⟨⟨Z141,Z4992,Z141,Z141⟩,(R u21 Z1486 21),(R u48 Z2406 48),Z3864⟩,⟨⟨Z392,Z5406,Z392,Z392⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2823,Z4138⟩,⟨⟨Z735,(R (R Z7133 u34 34) u98 98),Z735,Z735⟩,(R u48 Z2032 48),Z3156,Z4398⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z7734 u34 34) u98 98),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R u48 Z2249 48),Z3512,Z4626⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5081,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1534 32),(R u113 Z2513 113),Z3976⟩,⟨⟨Z519,Z6732,Z519,Z519⟩,Z1873,(R u118 (R u116 Z2879 116) 118),Z4198⟩,⟨⟨(R u50 Z899 50),Z7363,(R u50 Z899 50),(R u50 Z899 50)⟩,(R u112 Z2073 112),(R u59 Z3222 59),Z4458⟩,⟨(R u96 Z1236 96),(R u112 Z2287 112),Z3649,Z4686⟩⟩,⟨⟨⟨Z296,Z5194,Z296,Z296⟩,(R u32 Z1575 32),(R u116 Z2671 116),Z4026⟩,⟨⟨Z600,Z6898,Z600,Z600⟩,Z1954,(R Z2997 u114 114),Z4260⟩,⟨⟨(R u19 Z995 19),(R (R Z7449 u34 34) u98 98),(R u19 Z995 19),(R u19 Z995 19)⟩,Z2136,Z3335,Z4516⟩,⟨(R u19 Z1377 19),Z2339,Z3704,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4909,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1446 96),(R u112 Z2377 112),Z3826⟩,⟨⟨(R Z351 u67 67),Z5376,(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1645 96),(R u118 (R Z2783 u114 114) 118),Z4094⟩,⟨⟨Z669,(R (R Z7072 u34 34) u98 98),Z669,Z669⟩,Z2010,Z3121,Z4342⟩,⟨⟨(R u118 Z1140 118),(R (R Z7698 u25 25) u89 89),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2219,Z3456,Z4578⟩⟩,⟨⟨⟨Z161,Z5014,Z161,Z161⟩,(R (R Z1513 u85 85) u89 89),(R u48 Z2410 48),Z3872⟩,⟨⟨(R Z404 u80 80),Z5417,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1817 u67 67),Z2836,Z4150⟩,⟨⟨(R Z749 u16 16),(R (R Z7309 u25 25) u89 89),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u48 Z2041 48),(R (R Z3182 u54 54) u64 64),Z4410⟩,⟨⟨(R u32 Z1206 32),(R (R Z7745 u34 34) u98 98),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2259 48),Z3524,Z4642⟩⟩,⟨⟨⟨Z261,Z5111,Z261,Z261⟩,(R u96 Z1548 96),(R u113 Z2517 113),Z3986⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6795 u25 25) u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1899,Z2946,Z4212⟩,⟨⟨Z926,Z7403,Z926,Z926⟩,Z2084,(R (R Z3259 u123 123) u128 128),Z4474⟩,⟨(R u96 Z1244 96),Z2310,Z3665,Z4694⟩⟩,⟨⟨⟨Z300,Z5202,Z300,Z300⟩,(R u32 Z1582 32),(R u116 (R Z2675 u114 114) 116),Z4034⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R Z6935 u25 25) u89 89),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,(R u118 Z1966 118),(R u59 Z3009 59),Z4274⟩,⟨⟨(R u116 Z1034 116),(R (R Z7513 u25 25) u89 89),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R Z2157 u34 34),Z3385,Z4524⟩,⟨(R (R Z1409 u89 89) u123 123),(R Z2343 u111 111),Z3756,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4927,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u96 Z1456 96),(R u112 Z2387 112),Z3831⟩,⟨⟨(R Z377 u16 16),Z5391,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2796,Z4106⟩,⟨⟨Z705,Z7091,Z705,Z705⟩,Z2019,Z3135,Z4358⟩,⟨⟨(R u21 Z1151 21),(R (R Z7705 u25 25) u89 89),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R Z2237 u111 111),Z3464,Z4598⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5052,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1519,(R u48 Z2465 48),Z3876⟩,⟨⟨(R u65 Z450 65),Z5685,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u116 Z1850 116),(R (R (R Z2862 u52 52) u54 54) u64 64),Z4166⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z7346 u25 25) u89 89),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u48 Z2050 48),Z3191,Z4426⟩,⟨⟨(R u32 Z1215 32),(R (R Z7763 u34 34) u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2273 112),Z3614,Z4654⟩⟩,⟨⟨⟨Z276,Z5136,Z276,Z276⟩,(R u96 Z1558 96),(R u50 (R u49 Z2531 49) 50),Z3998⟩,⟨⟨Z548,(R (R Z6836 u25 25) u89 89),Z548,Z548⟩,Z1923,(R u50 Z2964 50),Z4232⟩,⟨⟨(R u19 Z941 19),(R (R Z7435 u25 25) u89 89),(R u19 Z941 19),(R u19 Z941 19)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3320,Z4492⟩,⟨(R u10 Z1327 10),Z2315,Z3674,Z4706⟩⟩,⟨⟨⟨Z320,Z5248,Z320,Z320⟩,(R u96 Z1602 96),(R u118 (R u113 Z2708 113) 118),Z4054⟩,⟨⟨Z628,(R (R Z6989 u25 25) u89 89),Z628,Z628⟩,Z1978,(R u59 (R (R Z3025 u51 51) u57 57) 59),Z4286⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R Z7528 u34 34) u98 98),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,(R (R Z2184 u74 74) u98 98),Z3397,Z4534⟩,⟨(R u32 Z1414 32),(R u48 Z2349 48),Z3761,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4795,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1425 32),(R u48 Z2360 48),Z3780⟩,⟨⟨Z334,Z5333,Z334,Z334⟩,(R u96 Z1607 96),(R u113 Z2724 113),Z4068⟩,⟨⟨Z648,(R (R Z6998 u34 34) u98 98),Z648,Z648⟩,Z1996,Z3094,Z4306⟩,⟨⟨(R u21 Z1098 21),(R (R (R (R Z7688 u25 25) u34 34) u89 89) u98 98),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2189,Z3432,Z4550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4971,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1475 21),(R u48 Z2403 48),Z3859⟩,⟨⟨Z383,Z5399,Z383,Z383⟩,Z1770,(R (R Z2813 u51 51) u53 53),Z4126⟩,⟨⟨(R Z721 u80 80),(R (R Z7124 u25 25) u89 89),(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z2028 u111 111),Z3152,Z4382⟩,⟨⟨(R u19 Z1167 19),(R (R Z7715 u25 25) u89 89),(R u19 Z1167 19),(R u19 Z1167 19)⟩,(R u48 Z2243 48),Z3503,Z4614⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5069,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1531 32),(R (R u112 (R (R Z2487 u80 80) u111 111) 112) u128 128),Z3881⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z5819,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,(R u116 Z1864 116),(R u118 Z2870 118),Z4182⟩,⟨⟨Z883,(R (R Z7358 u34 34) u98 98),Z883,Z883⟩,(R u112 Z2067 112),(R u118 Z3204 118),Z4446⟩,⟨(R u96 Z1229 96),(R u112 Z2281 112),Z3620,Z4674⟩⟩,⟨⟨⟨Z293,Z5174,Z293,Z293⟩,Z1572,(R u116 Z2659 116),Z4018⟩,⟨⟨(R Z564 u67 67),Z6887,(R Z564 u67 67),(R Z564 u67 67)⟩,(R Z1948 u54 54),(R Z2993 u114 114),Z4250⟩,⟨⟨(R u19 Z990 19),(R (R Z7444 u34 34) u98 98),(R u19 Z990 19),(R u19 Z990 19)⟩,Z2133,Z3327,Z4508⟩,⟨(R (R Z1358 u74 74) u89 89),Z2330,Z3699,Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4866,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1440 96),(R u48 Z2364 48),Z3823⟩,⟨⟨(R Z347 u67 67),Z5359,(R Z347 u67 67),(R Z347 u67 67)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u118 Z2780 118),Z4080⟩,⟨⟨Z660,Z7061,Z660,Z660⟩,Z2006,Z3108,Z4322⟩,⟨⟨(R u118 Z1134 118),(R (R (R (R Z7694 u25 25) u34 34) u89 89) u98 98),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u59 Z2206 59),Z3451,Z4566⟩⟩,⟨⟨⟨Z158,Z4994,Z158,Z158⟩,(R Z1489 u25 25),(R u48 Z2407 48),Z3868⟩,⟨⟨Z398,Z5407,Z398,Z398⟩,(R Z1813 u67 67),Z2833,Z4142⟩,⟨⟨(R Z745 u16 16),Z7167,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u48 Z2035 48),Z3157,Z4400⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z7737 u34 34) u98 98),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R u48 Z2253 48),Z3515,Z4628⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5086,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1535 32),(R u113 Z2514 113),Z3978⟩,⟨⟨Z522,Z6744,Z522,Z522⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R u113 Z2924 113),Z4202⟩,⟨⟨Z900,Z7392,Z900,Z900⟩,(R u112 Z2074 112),(R Z3235 u64 64),Z4462⟩,⟨(R u96 Z1238 96),Z2292,Z3651,Z4688⟩⟩,⟨⟨⟨Z297,Z5198,Z297,Z297⟩,(R u32 Z1578 32),(R u116 Z2672 116),Z4028⟩,⟨⟨Z601,(R (R Z6921 u25 25) u89 89),Z601,Z601⟩,(R u118 Z1958 118),(R Z2998 u114 114),Z4262⟩,⟨⟨(R u19 Z997 19),(R (R Z7450 u34 34) u98 98),(R u19 Z997 19),(R u19 Z997 19)⟩,(R u10 Z2140 10),Z3337,Z4518⟩,⟨(R u59 (R u19 Z1380 19) 59),Z2340,Z3706,Z4734⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4914,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,(R u96 Z1450 96),(R u112 Z2378 112),Z3827⟩,⟨⟨(R Z352 u67 67),Z5378,(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1648 96),(R u118 (R Z2785 u114 114) 118),Z4098⟩,⟨⟨Z670,Z7078,Z670,Z670⟩,Z2013,(R (R Z3131 u53 53) u57 57),Z4346⟩,⟨⟨(R u118 Z1141 118),(R (R Z7701 u25 25) u89 89),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2224,Z3460,Z4584⟩⟩,⟨⟨⟨Z180,Z5017,Z180,Z180⟩,(R (R Z1514 u85 85) u89 89),(R u48 Z2411 48),Z3873⟩,⟨⟨(R Z405 u80 80),Z5564,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1818,Z2839,Z4152⟩,⟨⟨Z761,(R (R (R (R Z7343 u25 25) u34 34) u89 89) u98 98),Z761,Z761⟩,(R u48 Z2044 48),(R (R Z3184 u54 54) u64 64),Z4416⟩,⟨⟨(R u32 Z1209 32),(R (R Z7747 u34 34) u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2260 48),Z3525,Z4646⟩⟩,⟨⟨⟨Z262,Z5113,Z262,Z262⟩,(R u96 Z1549 96),(R u113 Z2519 113),Z3988⟩,⟨⟨Z542,(R (R (R (R Z6829 u25 25) u34 34) u89 89) u98 98),Z542,Z542⟩,Z1919,Z2958,Z4222⟩,⟨⟨(R Z932 u114 114),Z7404,(R Z932 u114 114),(R Z932 u114 114)⟩,(R (R Z2104 u33 33) u57 57),(R (R (R Z3260 u111 111) u123 123) u128 128),Z4482⟩,⟨(R u96 Z1245 96),Z2312,Z3668,Z4696⟩⟩,⟨⟨⟨Z308,Z5204,Z308,Z308⟩,(R u96 Z1599 96),(R u116 (R Z2676 u114 114) 116),Z4038⟩,⟨⟨Z618,(R (R Z6936 u34 34) u98 98),Z618,Z618⟩,(R u118 Z1970 118),(R u59 Z3018 59),Z4276⟩,⟨⟨(R u116 Z1035 116),(R (R Z7515 u25 25) u89 89),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2165,Z3393,Z4526⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),(R Z2344 u111 111),Z3758,Z4743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4929,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1457 96),(R u112 Z2388 112),Z3832⟩,⟨⟨(R Z378 u16 16),Z5393,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u113 (R u65 Z1701 65) 113),Z2797,Z4110⟩,⟨⟨Z706,(R (R (R (R Z7118 u25 25) u34 34) u89 89) u98 98),Z706,Z706⟩,Z2022,Z3137,Z4362⟩,⟨⟨(R u21 (R u19 Z1159 19) 21),(R (R Z7708 u25 25) u89 89),(R u21 (R u19 Z1159 19) 21),(R u21 (R u19 Z1159 19) 21)⟩,(R (R Z2238 u111 111) u123 123),Z3465,Z4600⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5056,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u32 Z1520 32),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3877⟩,⟨⟨(R u10 Z471 10),Z5689,(R u10 Z471 10),(R u10 Z471 10)⟩,(R u116 Z1852 116),(R (R Z2865 u52 52) u64 64),Z4168⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z7349 u25 25) u89 89),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u112 Z2058 112),(R u118 Z3192 118),Z4430⟩,⟨⟨(R u32 Z1216 32),(R (R Z7765 u34 34) u98 98),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2274 112),Z3615,Z4658⟩⟩,⟨⟨⟨Z284,Z5158,Z284,Z284⟩,(R u96 Z1559 96),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z4002⟩,⟨⟨Z557,(R (R Z6838 u25 25) u89 89),Z557,Z557⟩,Z1924,Z2965,Z4234⟩,⟨⟨(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R (R Z7436 u25 25) u89 89),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51)⟩,Z2110,Z3321,Z4494⟩,⟨(R (R Z1354 u74 74) u89 89),Z2319,Z3675,Z4710⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5250,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u96 Z1603 96),(R u118 (R u113 Z2712 113) 118),Z4058⟩,⟨⟨Z634,(R (R Z6991 u25 25) u89 89),Z634,Z634⟩,Z1988,Z3052,Z4290⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z7531,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,(R Z2185 u74 74),Z3399,Z4538⟩,⟨(R u32 Z1418 32),(R u48 Z2350 48),Z3762,Z4761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4819,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1426 32),(R u48 Z2361 48),Z3783⟩,⟨⟨Z335,Z5338,Z335,Z335⟩,(R u96 Z1608 96),(R u118 Z2774 118),Z4070⟩,⟨⟨Z651,(R (R Z7057 u25 25) u89 89),Z651,Z651⟩,Z2001,(R u116 Z3098 116),Z4310⟩,⟨⟨(R u21 Z1100 21),(R (R (R (R Z7689 u25 25) u34 34) u89 89) u98 98),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u59 Z2203 59),Z3433,Z4554⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4975,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1480 21),(R u48 Z2404 48),Z3860⟩,⟨⟨Z386,Z5401,Z386,Z386⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2821,Z4130⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z7125 u25 25) u89 89),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,(R Z2029 u111 111),Z3153,Z4390⟩,⟨⟨Z1184,(R (R Z7717 u25 25) u89 89),Z1184,Z1184⟩,(R u48 Z2247 48),Z3505,Z4616⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5076,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1532 32),(R u113 Z2511 113),Z3885⟩,⟨⟨Z512,(R (R Z6720 u25 25) u89 89),Z512,Z512⟩,(R Z1866 u98 98),(R u116 Z2872 116),Z4184⟩,⟨⟨Z894,(R (R Z7359 u34 34) u98 98),Z894,Z894⟩,(R u112 Z2070 112),(R Z3207 u128 128),Z4450⟩,⟨(R u96 Z1232 96),(R u112 Z2285 112),Z3644,Z4678⟩⟩,⟨⟨⟨Z294,Z5176,Z294,Z294⟩,(R u32 Z1573 32),(R u116 Z2662 116),Z4022⟩,⟨⟨(R u10 Z567 10),(R (R Z6890 u25 25) u89 89),(R u10 Z567 10),(R u10 Z567 10)⟩,(R (R Z1950 u34 34) u54 54),(R Z2994 u114 114),Z4254⟩,⟨⟨(R u19 Z991 19),(R (R Z7445 u34 34) u98 98),(R u19 Z991 19),(R u19 Z991 19)⟩,Z2134,Z3328,Z4510⟩,⟨Z1360,Z2331,Z3701,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4885,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1444 96),(R u112 Z2375 112),Z3824⟩,⟨⟨(R Z348 u67 67),Z5361,(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1643 96),(R u118 (R Z2781 u114 114) 118),Z4082⟩,⟨⟨Z665,Z7064,Z665,Z665⟩,Z2007,Z3109,Z4326⟩,⟨⟨(R u118 Z1137 118),(R (R (R (R Z7696 u25 25) u34 34) u89 89) u98 98),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u59 Z2209 59),Z3452,Z4568⟩⟩,⟨⟨⟨Z159,Z4998,Z159,Z159⟩,Z1502,(R u48 Z2408 48),Z3869⟩,⟨⟨(R Z401 u80 80),Z5413,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1814 u67 67),Z2834,Z4146⟩,⟨⟨(R Z747 u16 16),(R (R Z7296 u25 25) u89 89),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u48 Z2038 48),(R (R Z3179 u54 54) u64 64),Z4402⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z7741 u34 34) u98 98),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u48 Z2254 48),Z3519,Z4634⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5087,(R Z244 u85 85),(R Z244 u85 85)⟩,(R u96 Z1546 96),(R u113 Z2515 113),Z3980⟩,⟨⟨Z531,(R (R Z6768 u25 25) u89 89),Z531,Z531⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R u113 Z2927 113),Z4206⟩,⟨⟨(R u50 Z902 50),(R (R Z7400 u25 25) u89 89),(R u50 Z902 50),(R u50 Z902 50)⟩,(R u112 Z2076 112),Z3252,Z4466⟩,⟨(R u96 Z1241 96),Z2295,Z3654,Z4690⟩⟩,⟨⟨⟨Z298,Z5200,Z298,Z298⟩,(R u32 Z1579 32),(R u116 Z2673 116),Z4030⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z6923,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z1959,(R u59 Z3005 59),Z4266⟩,⟨⟨(R Z1015 u52 52),(R (R Z7452 u34 34) u98 98),(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u10 Z2143 10),Z3339,Z4520⟩,⟨(R (R Z1407 u83 83) u89 89),Z2341,Z3710,Z4737⟩⟩⟩,⟨⟨⟨⟨Z35,Z4915,Z35,Z35⟩,(R u96 Z1451 96),(R u112 Z2385 112),Z3829⟩,⟨⟨Z354,Z5380,Z354,Z354⟩,(R u96 Z1649 96),Z2787,Z4100⟩,⟨⟨(R u10 Z676 10),Z7079,(R u10 Z676 10),(R u10 Z676 10)⟩,Z2015,Z3132,Z4350⟩,⟨⟨(R Z1142 u85 85),(R (R Z7702 u25 25) u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2230,Z3462,Z4586⟩⟩,⟨⟨⟨Z184,Z5019,Z184,Z184⟩,(R (R Z1517 u85 85) u89 89),(R u48 Z2456 48),Z3874⟩,⟨⟨(R u65 Z443 65),Z5568,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1842 u34 34) u52 52),Z2840,Z4154⟩,⟨⟨Z762,(R (R Z7344 u25 25) u89 89),Z762,Z762⟩,(R u48 Z2045 48),(R u118 Z3189 118),Z4418⟩,⟨⟨(R u32 Z1210 32),(R (R Z7751 u34 34) u98 98),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2261 48),Z3595,Z4650⟩⟩,⟨⟨⟨Z263,Z5132,Z263,Z263⟩,(R u96 Z1556 96),(R u113 Z2520 113),Z3990⟩,⟨⟨Z544,(R (R Z6830 u25 25) u89 89),Z544,Z544⟩,Z1920,Z2959,Z4224⟩,⟨⟨(R Z933 u114 114),Z7410,(R Z933 u114 114),(R Z933 u114 114)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4486⟩,⟨(R u96 Z1247 96),Z2313,Z3670,Z4698⟩⟩,⟨⟨⟨Z309,Z5206,Z309,Z309⟩,(R u96 Z1600 96),(R u116 (R Z2677 u114 114) 116),Z4042⟩,⟨⟨Z621,Z6945,Z621,Z621⟩,(R Z1972 u98 98),(R u59 (R (R Z3020 u51 51) u57 57) 59),Z4278⟩,⟨⟨(R Z1036 u83 83),(R (R Z7521 u25 25) u89 89),(R Z1036 u83 83),(R Z1036 u83 83)⟩,Z2168,Z3394,Z4530⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),(R Z2345 u111 111),Z3759,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4935,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u96 Z1458 96),(R u112 Z2389 112),Z3854⟩,⟨⟨(R Z379 u16 16),Z5395,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u113 (R u65 Z1704 65) 113),Z2807,Z4114⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z7119 u25 25) u89 89),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,(R Z2024 u111 111),Z3143,Z4370⟩,⟨⟨(R u21 (R u19 Z1160 19) 21),(R (R Z7709 u25 25) u89 89),(R u21 (R u19 Z1160 19) 21),(R u21 (R u19 Z1160 19) 21)⟩,(R (R Z2240 u111 111) u123 123),Z3467,Z4602⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5061,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u32 Z1521 32),(R u112 Z2477 112),Z3878⟩,⟨⟨(R u10 Z472 10),Z5691,(R u10 Z472 10),(R u10 Z472 10)⟩,Z1853,(R (R (R Z2866 u52 52) u54 54) u64 64),Z4170⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7350 u25 25) u89 89),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u112 Z2061 112),(R u118 Z3193 118),Z4434⟩,⟨⟨(R u32 Z1218 32),Z7773,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2275 112),Z3617,Z4662⟩⟩,⟨⟨⟨Z287,Z5163,Z287,Z287⟩,(R u96 Z1560 96),(R u116 (R u113 Z2602 113) 116),Z4006⟩,⟨⟨(R Z559 u67 67),(R (R Z6840 u34 34) u98 98),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1928,Z2984,Z4238⟩,⟨⟨(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),(R (R Z7437 u25 25) u89 89),(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51)⟩,Z2121,Z3323,Z4498⟩,⟨(R Z1355 u89 89),Z2326,Z3677,Z4714⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5256,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1604 96),(R u118 (R u113 Z2713 113) 118),Z4062⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6992 u34 34) u98 98),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1989,(R (R Z3078 u52 52) u64 64),Z4294⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z7539,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,(R (R Z2186 u74 74) u98 98),Z3417,Z4542⟩,⟨(R u32 Z1419 32),(R u48 Z2351 48),Z3763,Z4764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19751 ok19751)
