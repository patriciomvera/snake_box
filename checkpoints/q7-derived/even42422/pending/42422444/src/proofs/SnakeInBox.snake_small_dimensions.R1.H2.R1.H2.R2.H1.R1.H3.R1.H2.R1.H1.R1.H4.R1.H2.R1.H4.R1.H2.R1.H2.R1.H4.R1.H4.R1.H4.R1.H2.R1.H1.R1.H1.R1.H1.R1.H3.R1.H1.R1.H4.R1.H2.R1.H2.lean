import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s27858 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 882794047046451212) (lf 1204363) (lf 1204363)) (node (lf 134153036538020) (lf 7453376396575170412558) (lf 134153036538020) (lf 134153036538020)) (node (lf 134704470319301) (lf 7453376408669798318116) (lf 134704470319301) (lf 134704470319301)) (lf 1121531562716496056)) (node (node (lf 9731956877) (lf 8657944626) (lf 9731956877) (lf 9731956877)) (node (lf 1548445) (lf 108856349179924) (lf 1548445) (lf 1548445)) (node (lf 104576584825608357357895706) (lf 1108000964973576242) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391803)) (node (node (lf 51129237069845) (lf 7748308127873434304524) (lf 51129237069845) (lf 51129237069845)) (node (lf 57730333745223) (lf 9224110709665224228886) (lf 57730333745223) (lf 57730333745223)) (node (lf 1810649) (lf 9224471024023693590598) (lf 1810649) (lf 1810649)) (lf 6862963493724590800912)) (node (node (lf 11879653541) (lf 9224434963340837355532) (lf 11879653541) (lf 11879653541)) (node (lf 44535523139655) (lf 882790193923768346) (lf 44535523139655) (lf 44535523139655)) (lf 62129856946281) (lf 8855211861385427648542))) (node (node (node (lf 13423149200) (lf 107762944606228) (lf 13423149200) (lf 13423149200)) (node (lf 8120639543) (lf 9076743918260092289038) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 8707809048879858073636) (lf 119311441748167) (lf 119311441748167)) (lf 16846135485)) (node (node (lf 1237015) (lf 1126008769299300422) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 1107993268392067092) (lf 17114325175) (lf 17114325175)) (node (lf 138003407790235) (lf 9002902928456405270596) (lf 138003407790235) (lf 138003407790235)) (lf 3391829)) (node (node (lf 52231030431771) (lf 7231862344203410636812) (lf 52231030431771) (lf 52231030431771)) (node (lf 14564270277) (lf 882787997719232534) (lf 14564270277) (lf 14564270277)) (node (lf 16577781959) (lf 1126035154961088622) (lf 16577781959) (lf 16577781959)) (lf 6198817663272125448220)) (node (node (lf 103915460010125) (lf 6051207674188580175886) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 9076680874462378754074) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846315731) (lf 8043618172535514284062))) (node (node (node (lf 342297762815148045) (lf 891797393312587802) (lf 342297762815148045) (lf 342297762815148045)) (node (lf 4094124083) (lf 909809593067159572) (lf 4094124083) (lf 4094124083)) (node (lf 9076798002144061571222) (lf 1125990074984284196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1056889)) (node (node (lf 963870386017198226) (lf 639588114242846732) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1450145) (lf 1044950569250865172) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 1044942873072304196) (lf 14832804045) (lf 14832804045)) (lf 3375481)) (node (node (lf 270353) (lf 76973196328972) (lf 270353) (lf 270353)) (node (lf 8634004080183119200394) (lf 9002920917566147346454) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1117024664621465800) (lf 8043537106642709839900)) (node (node (lf 104465417232526) (lf 9002704740385986658318) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948553) (lf 8707908122574102265882) (lf 16174948553) (lf 16174948553)) (lf 69826975031351) (lf 8043618178033072422952))) (node (node (node (lf 42884040736783) (lf 891802894830452772) (lf 42884040736783) (lf 42884040736783)) (node (lf 137451571470490) (lf 84669777526804) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885013) (lf 1062958370958917682) (lf 16711885013) (lf 16711885013)) (lf 3490073)) (node (node (lf 50031738740763) (lf 76969169551372) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630279) (lf 8559982887014198624278) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 9224281872839343685702) (lf 14967070879) (lf 14967070879)) (lf 981891931754414110)) (node (node (lf 15436464296) (lf 8707754992490189996044) (lf 15436464296) (lf 15436464296)) (node (lf 112713566560397) (lf 1107967979624972310) (lf 112713566560397) (lf 112713566560397)) (lf 15906726061) (lf 8855274910680699322396)) (node (node (lf 31889461510195) (lf 945833992576712718) (lf 31889461510195) (lf 31889461510195)) (node (lf 8929188018558074372242) (lf 891802890870865956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9372063017957968363734) (lf 8043699252721969889338)))) (node (node (node (node (lf 172045) (lf 725164211931660302) (lf 172045) (lf 172045)) (node (lf 65424767508503) (lf 891790798927478798) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269854716114) (lf 891802893555384356) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 8456724538)) (node (node (lf 11879456909) (lf 909834885526011972) (lf 11879456909) (lf 11879456909)) (node (lf 8523341883) (lf 129749620244500) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139083) (lf 129749754937394) (lf 138003542139083) (lf 138003542139083)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 6051225687487578062860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912455614661) (lf 945838390623223830) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777825) (lf 9076861044835752968266) (lf 1777825) (lf 1777825)) (lf 6862999522521609830416)) (node (node (lf 376876) (lf 693632409685622798) (lf 376876) (lf 376876)) (node (lf 61029271330891) (lf 1044919782925025306) (lf 61029271330891) (lf 61029271330891)) (lf 111225898279994892218925104) (lf 8043564129339985739806))) (node (node (node (lf 10403029131) (lf 7382245396) (lf 10403029131) (lf 10403029131)) (node (lf 8120639513) (lf 1062927584767868942) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 9224317882944665042980) (lf 122609976631495) (lf 122609976631495)) (lf 137454792966332)) (node (node (lf 47832447049751) (lf 111061479833674) (lf 47832447049751) (lf 47832447049751)) (node (lf 499769) (lf 1044943972181000212) (lf 499769) (lf 499769)) (node (lf 9224371956933029609626) (lf 8560199085085080240196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3539291)) (node (node (lf 87421577519247) (lf 8560027917512914272268) (lf 87421577519247) (lf 87421577519247)) (node (lf 1663051) (lf 7453376400973216923670) (lf 1663051) (lf 1663051)) (lf 66528037642313) (lf 6715326497336932417564)) (node (node (lf 846773498580074636) (lf 675618016813301774) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999912930287337614) (lf 8560181047596826542106) (lf 999912930287337614) (lf 999912930287337614)) (lf 8054022196) (lf 8043681222930297585694))) (node (node (node (lf 112711552868493) (lf 1044919782924886042) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341811) (lf 82470754238484) (lf 4228341811) (lf 4228341811)) (node (lf 5973401625) (lf 891820483057057842) (lf 5973401625) (lf 5973401625)) (lf 3482023)) (node (node (lf 31337759301653) (lf 7231763265011608305676) (lf 31337759301653) (lf 31337759301653)) (node (lf 1663171) (lf 1108000964973576212) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 9076861041537218084932) (lf 14832738461) (lf 14832738461)) (lf 3506553)) (node (node (lf 1319057) (lf 7305793435686459179020) (lf 1319057) (lf 1319057)) (node (lf 59928820162635) (lf 8707809041183276679190) (lf 59928820162635) (lf 59928820162635)) (lf 1117024664621220008) (lf 6862972507520915324956)) (node (node (lf 7583703057) (lf 7305649321597894688782) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 9224416956638909235226) (lf 50033618231379) (lf 50033618231379)) (lf 69277219209270) (lf 8043618180232095678508))) (node (node (node (lf 96217938911371) (lf 945846090358997028) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094124061) (lf 90163309215764) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 1126008766681628722) (lf 16711884953) (lf 16711884953)) (lf 3473693)) (node (node (lf 120407060603019) (lf 945832893064839180) (lf 120407060603019) (lf 120407060603019)) (node (lf 5771952199) (lf 9076491721079005593622) (lf 5771952199) (lf 5771952199)) (node (lf 17114587343) (lf 9076743949046417866822) (lf 17114587343) (lf 17114587343)) (lf 6862873421732043227152)) (node (node (lf 57727649128485) (lf 9224263826554996965388) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323589) (lf 9224480004834669281302) (lf 130306155323589) (lf 130306155323589)) (lf 132507057627309) (lf 8043735265026314502172)) (node (node (lf 1482805) (lf 1098956382189010958) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 1062939679261081636) (lf 48933972369477) (lf 48933972369477)) (lf 2039929) (lf 9150566947541339553850)))) (node (node (node (node (lf 565269) (lf 1044923633766301710) (lf 565269) (lf 565269)) (node (lf 12416639127) (lf 8560199055398266290190) (lf 12416639127) (lf 12416639127)) (node (lf 1761367) (lf 7748542328248197529636) (lf 1761367) (lf 1761367)) (lf 17114816747)) (node (node (lf 14161207443) (lf 107762944950340) (lf 14161207443) (lf 14161207443)) (node (lf 4228243487) (lf 137447141163028) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 135247849963570) (lf 138003676356819) (lf 138003676356819)) (lf 3547567)) (node (node (lf 990895282853224602) (lf 7748326142271943819276) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 128107132035271) (lf 1098960780235522070) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 9224480033421971603530) (lf 1990887) (lf 1990887)) (lf 8043618164838932889616)) (node (node (lf 7315267629) (lf 891790796242714638) (lf 7315267629) (lf 7315267629)) (node (lf 114912858300615) (lf 1107970178647736346) (lf 114912858300615) (lf 114912858300615)) (lf 132506990543024) (lf 8043591150937750011934))) (node (node (node (lf 13624369291) (lf 1062938032812687382) (lf 13624369291) (lf 13624369291)) (node (lf 16711622839) (lf 1125977980356378638) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 9076843009546522525732) (lf 118211661586583) (lf 118211661586583)) (lf 69826975227999)) (node (node (lf 47282624118807) (lf 1126015366369067090) (lf 47282624118807) (lf 47282624118807)) (node (lf 1564857) (lf 1107994367903711252) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 9076707919149887209540) (lf 6241869901) (lf 6241869901)) (lf 3473761)) (node (node (lf 8191075032088930599054) (lf 9076536751577721241612) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5235114059) (lf 891795196973989910) (lf 5235114059) (lf 5235114059)) (lf 61579698176040) (lf 7600770212876601507868)) (node (node (lf 1062952877763625100) (lf 6051225688587089690638) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436416017) (lf 9076689881661633511450) (lf 5436416017) (lf 5436416017)) (lf 16712114389) (lf 8855364983772758523934))) (node (node (node (lf 918828891648401546) (lf 88521021702170) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 67623924949019) (lf 738675003700232212) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901705) (lf 1062957271447273522) (lf 8120901705) (lf 8120901705)) (lf 3440913)) (node (node (lf 10330573028833030774806) (lf 8707502790911056789516) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 5704851525) (lf 134148204118036) (lf 5704851525) (lf 5704851525)) (node (lf 6376087631) (lf 9076897070334237114436) (lf 6376087631) (lf 6376087631)) (lf 3383707)) (node (node (lf 99517413531813) (lf 8707745985290935238668) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551710733) (lf 9224317875248083648534) (lf 59928551710733) (lf 59928551710733)) (lf 137454793089226) (lf 6863008536317934354460)) (node (node (lf 16174686383) (lf 8707601871202370748430) (lf 16174686383) (lf 16174686383)) (node (lf 6040502355) (lf 9224434971037418749978) (lf 6040502355) (lf 6040502355)) (lf 140204444672215) (lf 8043735278220454035508))) (node (node (node (lf 927828394321764490) (lf 90168611422244) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107373) (lf 945846087204503572) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978075) (lf 111058056986674) (lf 67626206978075) (lf 67626206978075)) (lf 3522847)) (node (node (lf 8043492070650799079562) (lf 1098955282677137420) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 127008023109831) (lf 7305649325995941199894) (lf 127008023109831) (lf 127008023109831)) (node (lf 761945) (lf 9224416980828165046342) (lf 761945) (lf 761945)) (lf 6862891436130552741904)) (node (node (lf 12416524453) (lf 9224281840953506480140) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 7453223280784909303834) (lf 130306960629901) (lf 130306960629901)) (lf 69826572574767) (lf 9150566931048665137180)) (node (node (lf 33538661720085) (lf 7453367389375915655182) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135158293) (lf 7453367401470543560740) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955258445950812216) (lf 88520082333708)))) (node (node (node (node (lf 13490266257) (lf 88521021014036) (lf 13490266257) (lf 13490266257)) (node (lf 16577388695) (lf 9076707889463073259534) (lf 16577388695) (lf 16577388695)) (node (lf 65426781003847) (lf 9002920925262728740900) (lf 65426781003847) (lf 65426781003847)) (lf 16846332125)) (node (node (lf 46731190542357) (lf 108862456578118) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325103) (lf 1044942872669356052) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356763) (lf 7748524331441874059332) (lf 138003676356763) (lf 138003676356763)) (lf 3539273)) (node (node (lf 34636696870935) (lf 9002704739286475030540) (lf 34636696870935) (lf 34636696870935)) (node (lf 15638012103) (lf 7453367393773962166294) (lf 15638012103) (lf 15638012103)) (node (lf 133056612319426) (lf 1098993765584846930) (lf 133056612319426) (lf 133056612319426)) (lf 8043483061248158040088)) (node (node (lf 7315234829) (lf 1098956382188765198) (lf 7315234829) (lf 7315234829)) (node (lf 113813078204559) (lf 8560172040397571784730) (lf 113813078204559) (lf 113813078204559)) (lf 16846332147) (lf 7527109338470707314718))) (node (node (node (lf 3020038157) (lf 88521021210650) (lf 3020038157) (lf 3020038157)) (node (lf 12416524441) (lf 738672804676943892) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068439) (lf 9076861023945032040484) (lf 135804653068439) (lf 135804653068439)) (lf 140204578889919)) (node (node (lf 118208171532435) (lf 134148204118049) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548465) (lf 111058056986644) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 945863681269973060) (lf 14832853205) (lf 14832853205)) (lf 3457393)) (node (node (lf 1318945) (lf 909804095509250060) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 7748542320551616135190) (lf 129206509478091) (lf 129206509478091)) (lf 136905372803273) (lf 8855148809891132719132)) (node (node (lf 7449600047) (lf 7453178238191565750286) (lf 7449600047) (lf 7449600047)) (node (lf 16174948559) (lf 945840591525789722) (lf 16174948559) (lf 16174948559)) (lf 1117027414004367540) (lf 8855419026968287068190))) (node (node (node (lf 25840603766799) (lf 882795691481792545) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001528610971) (lf 909811792090447892) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384969) (lf 1126007667169984562) (lf 14564384969) (lf 14564384969)) (lf 3375385)) (node (node (lf 1269787) (lf 9224011624975863758860) (lf 1269787) (lf 1269787)) (node (lf 954875284611965122) (lf 693636809342795798) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523603999) (lf 8707773038774536716358) (lf 8523603999) (lf 8523603999)) (lf 878288799225069596)) (node (node (lf 12282355881) (lf 9224254819355742208012) (lf 12282355881) (lf 12282355881)) (node (lf 130306155323595) (lf 1062931982814380054) (lf 130306155323595) (lf 130306155323595)) (lf 7517085740) (lf 7527109337371195686940)) (node (node (lf 11879653521) (lf 9224110705267177717774) (lf 11879653521) (lf 11879653521)) (node (lf 133605092909203) (lf 9076897047244492931098) (lf 133605092909203) (lf 133605092909203)) (lf 140204310421719) (lf 9372062981116543303732))) (node (node (node (lf 1187857) (lf 107760797122610) (lf 1187857) (lf 1187857)) (node (lf 12685058205) (lf 1098968476816801812) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 1044950569250865202) (lf 67626072694859) (lf 67626072694859)) (lf 3391797)) (node (node (lf 8043618172539877081226) (lf 6051207673089068548108) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035945575865442498) (lf 8707601875600417259542) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1827037) (lf 9224434995226674561094) (lf 1827037) (lf 1827037)) (lf 8043492064049366286352)) (node (node (lf 15637815465) (lf 9076842996352382992396) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 738675008666370074) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69276749652014) (lf 6641602572536254922782)) (node (node (lf 134702859460773) (lf 882783599672721422) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307530437) (lf 882795694300626980) (lf 119311307530437) (lf 119311307530437)) (lf 136905641238745) (lf 137449759055994))))) (node (node (node (node (node (lf 1597579) (lf 1125988426924900364) (lf 1597579) (lf 1597579)) (node (lf 1098981675520925860) (lf 7748524301755060109326) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 7748524313849688014884) (lf 134704738771141) (lf 134704738771141)) (lf 1121530463204868280)) (node (node (lf 114908697059469) (lf 891820483057057825) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228341815) (lf 111055640870932) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 1126015363751493682) (lf 121510733439179) (lf 121510733439179)) (lf 3440955)) (node (node (lf 33537051025421) (lf 8707538819708075819020) (lf 33537051025421) (lf 33537051025421)) (node (lf 12101460473106039095364) (lf 882787994900512790) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1810641) (lf 9224480031222948347974) (lf 1810641) (lf 1810641)) (lf 7527046280379342618640)) (node (node (lf 12416524453) (lf 1098955282677874700) (lf 12416524453) (lf 12416524453)) (node (lf 61028331806795) (lf 891797393312727066) (lf 61028331806795) (lf 61028331806795)) (lf 62129722695761) (lf 9371720695450234617886))) (node (node (node (lf 13423149208) (lf 111061479538708) (lf 13423149208) (lf 13423149208)) (node (lf 3825639449) (lf 8707908115977032499214) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 945846089083928612) (lf 119311441748119) (lf 119311441748119)) (lf 16443613373)) (node (node (lf 30238650343447) (lf 945866983227408458) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 1126007667169984532) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 9076689904751377694788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3539285)) (node (node (lf 86441664369572614550798358) (lf 7305649320498383061004) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15638012101) (lf 9002893895968383074326) (lf 15638012101) (lf 15638012101)) (lf 2023655) (lf 6346391615862070296604)) (node (node (lf 130304812884133) (lf 7231799294908138962958) (lf 130304812884133) (lf 130304812884133)) (node (lf 936862535504150670) (lf 9224254827052323602458) (lf 936862535504150670) (lf 936862535504150670)) (lf 2007157) (lf 8855274911780210950174))) (node (node (node (lf 95117487743115) (lf 891801247240732698) (lf 95117487743115) (lf 95117487743115)) (node (lf 33539064487963) (lf 945838390622994452) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076770979996205891734) (lf 9076897052742051069988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1056881)) (node (node (lf 963870386419859607) (lf 5534662810227242549260) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 855787295642878112) (lf 1062964968028782612) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1810645) (lf 9076843027138708570180) (lf 1810645) (lf 1810645)) (lf 3424633)) (node (node (lf 1319071) (lf 1098955282677383180) (lf 1319071) (lf 1319071)) (node (lf 8634058123378647646346) (lf 9076707893861119770646) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1117024664621465768) (lf 6862963500321660567580)) (node (node (lf 7583703087) (lf 9076491716680959082510) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 1044919783328120858) (lf 14027399313) (lf 14027399313)) (lf 69277286588502) (lf 6862999537914772619308))) (node (node (node (lf 96216999387275) (lf 909817295487451172) (lf 96216999387275) (lf 96216999387275)) (node (lf 137451705688218) (lf 1098962979258581012) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368537) (lf 108859033698354) (lf 14564368537) (lf 14564368537)) (lf 3522841)) (node (node (lf 49481915793435) (lf 882782497342128140) (lf 49481915793435) (lf 49481915793435)) (node (lf 47284235075655) (lf 8707556839604143472662) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038159) (lf 8707809067571555745862) (lf 14967038159) (lf 14967038159)) (lf 981891933633462330)) (node (node (lf 15436529832) (lf 891789699415851020) (lf 15436529832) (lf 15436529832)) (node (lf 130306960629963) (lf 1125982378402889750) (lf 130306960629963) (lf 130306960629963)) (lf 130307900154029) (lf 9150422815860589019164)) (node (node (lf 3624304691) (lf 1044913185855258638) (lf 3624304691) (lf 3624304691)) (node (lf 8929206032956583854226) (lf 909817289648783396) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 9372063017957968363702) (lf 8043708259921224646714)))) (node (node (node (node (lf 303117) (lf 738678859104550926) (lf 303117) (lf 303117)) (node (lf 65424633258007) (lf 9002902898769591320590) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098997070630109380) (lf 9002902910864219226148) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8255127610)) (node (node (lf 14026940557) (lf 945863679390810145) (lf 14026940557) (lf 14026940557)) (node (lf 4228309039) (lf 7382384660) (lf 4228309039) (lf 4228309039)) (node (lf 121510733373595) (lf 1108015258624950322) (lf 121510733373595) (lf 121510733373595)) (lf 3473729)) (node (node (lf 85837127663781805736230924) (lf 693631311784656908) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119310502125765) (lf 1044917583901769750) (lf 119310502125765) (lf 119310502125765)) (node (lf 1712289) (lf 9224434997425697816650) (lf 1712289) (lf 1712289)) (lf 7896026197850478526480)) (node (node (lf 475180) (lf 738668406630416398) (lf 475180) (lf 475180)) (node (lf 61028197556239) (lf 1062934181702942746) (lf 61028197556239) (lf 61028197556239)) (lf 132507057856721) (lf 8855220868584682405918))) (node (node (node (lf 13624254603) (lf 137449758998548) (lf 13624254603) (lf 13624254603)) (node (lf 12416639157) (lf 9003074035555431710734) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 8707908128071660404772) (lf 135804653068499) (lf 135804653068499)) (lf 134156258083004)) (node (node (lf 47281013456919) (lf 115456103563297) (lf 47281013456919) (lf 47281013456919)) (node (lf 499761) (lf 1062958370958917652) (lf 499761) (lf 499761)) (node (lf 9224362949183415074970) (lf 8707773037675025088580) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375457)) (node (node (lf 105014032031887) (lf 8707601870102859120652) (lf 105014032031887) (lf 105014032031887)) (node (lf 50033081294923) (lf 7748524306153106620438) (lf 50033081294923) (lf 50033081294923)) (lf 66528037642281) (lf 6862900449926877265948)) (node (node (lf 1062952877965025444) (lf 9002686725987477143566) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465225) (lf 8707755000186771390490) (lf 5436465225) (lf 5436465225)) (lf 65978550091828) (lf 8043699237328807100446))) (node (node (node (lf 112711552966797) (lf 1044923634571608090) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341787) (lf 1098960780235292692) (lf 4228341787) (lf 4228341787)) (node (lf 5973385289) (lf 909834881834975282) (lf 5973385289) (lf 5973385289)) (lf 3514795)) (node (node (lf 48929945346069) (lf 7305550241306580729868) (lf 48929945346069) (lf 48929945346069)) (node (lf 1728707) (lf 1126015363751493652) (lf 1728707) (lf 1728707)) (node (lf 1810589) (lf 9224434994127162933316) (lf 1810589) (lf 1810589)) (lf 3539321)) (node (node (lf 1351717) (lf 7453367388276404027404) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 945838392502534166) (lf 59928551710789) (lf 59928551710789)) (lf 16846266603) (lf 8043564128240474112028)) (node (node (lf 11879702701) (lf 7453223274187839537166) (lf 11879702701) (lf 11879702701)) (node (lf 49483795300435) (lf 1062934181837635610) (lf 49483795300435) (lf 49483795300435)) (lf 140204444672243) (lf 9150512897748741242926))) (node (node (node (lf 113811198697611) (lf 1044925280483049505) (lf 113811198697611) (lf 113811198697611)) (node (lf 4094074909) (lf 882795691481792532) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 945866977925742642) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 120407194820755) (lf 1044912086343385100) (lf 120407194820755) (lf 120407194820755)) (node (lf 5772001351) (lf 9224065673668950442006) (lf 5772001351) (lf 5772001351)) (node (lf 14966972575) (lf 9224317901636362715206) (lf 14966972575) (lf 14966972575)) (lf 7600743184681767469072)) (node (node (lf 1333122668064800809) (lf 909804097925365772) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 130306960629957) (lf 738675004639838234) (lf 130306960629957) (lf 130306960629957)) (lf 15906480301) (lf 8043744272225569259548)) (node (node (lf 29140480991253) (lf 1107963581577969678) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369429) (lf 90167335862308) (lf 48933972369429) (lf 48933972369429)) (lf 66528440393833) (lf 9371927876426256826426)))) (node (node (node (node (lf 565285) (lf 88520216395790) (lf 565285) (lf 565285)) (node (lf 16577405111) (lf 8707773007988211138574) (lf 16577405111) (lf 16577405111)) (node (lf 48934106587207) (lf 8560199067492894195748) (lf 48934106587207) (lf 48934106587207)) (lf 140204578791643)) (node (node (lf 14161240211) (lf 107760797466692) (lf 14161240211) (lf 14161240211)) (node (lf 8523341871) (lf 891820483057057812) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 137447141654578) (lf 122610245066907) (lf 122610245066907)) (lf 3424585)) (node (node (lf 990895282853224588) (lf 8559982881516640485388) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14027399367) (lf 1107967979624480790) (lf 14027399367) (lf 14027399367)) (node (lf 1892547) (lf 1044950569653698642) (lf 1892547) (lf 1892547)) (lf 8043708236831480463376)) (node (node (lf 3020201997) (lf 909805195020632078) (lf 3020201997) (lf 3020201997)) (node (lf 114912858300559) (lf 1125984577425653786) (lf 114912858300559) (lf 114912858300559)) (lf 132506722107568) (lf 6863008537417445982238))) (node (node (node (lf 909811796654784651) (lf 82470754328598) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12416622761) (lf 9076897040647423164430) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164759) (lf 9224416962136467374116) (lf 135804116164759) (lf 135804116164759)) (lf 69826975227967)) (node (node (lf 100615582834835) (lf 127554154250344) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564849) (lf 1126008766681628692) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 9224281871739832057924) (lf 6241869853) (lf 6241869853)) (lf 3490145)) (node (node (lf 8191210140627843104918) (lf 9224110704167666089996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6040420427) (lf 9002902903167637831702) (lf 6040420427) (lf 6040420427)) (lf 65977744687144) (lf 7822131141761518780444)) (node (node (lf 8707709976289488437388) (lf 693632411296284686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965201) (lf 9224263834251578359834) (lf 7583965201) (lf 7583965201)) (lf 16712114357) (lf 9150512888952648220702))) (node (node (node (lf 918828892453707914) (lf 1098966830100152346) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8254873627) (lf 84665750994964) (lf 8254873627) (lf 8254873627)) (node (lf 5973286937) (lf 107759522054194) (lf 5973286937) (lf 5973286937)) (lf 3457297)) (node (node (lf 10330573028833030774804) (lf 639588120282644492) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 5704884293) (lf 135247849963540) (lf 5704884293) (lf 5704884293)) (node (lf 8523604059) (lf 9224480030123436720196) (lf 8523604059) (lf 8523604059)) (lf 3408255)) (node (node (lf 11544101029) (lf 882782500161093644) (lf 11544101029) (lf 11544101029)) (node (lf 59928551661581) (lf 1044917584304865302) (lf 59928551661581) (lf 59928551661581)) (lf 1941613) (lf 7896026204447548293148)) (node (node (lf 11879686313) (lf 738668411596603406) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 1098962979259269146) (lf 120410953392339) (lf 120410953392339)) (lf 140204444672183) (lf 9150539922645040398388))) (node (node (node (lf 927837190414786698) (lf 1098968476816801825) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107357) (lf 1044925280483049492) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905995) (lf 1098989367538040882) (lf 52232909905995) (lf 52232909905995)) (lf 3424553)) (node (node (lf 8043618172539944263826) (lf 1107962482066096140) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 963883583378350274) (lf 7453223278585886048278) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761937) (lf 1062958371093446726) (lf 761937) (lf 761937)) (lf 7600761199080276983824)) (node (node (lf 1384613) (lf 945832894944395276) (lf 1384613) (lf 1384613)) (node (lf 8707854109071898132676) (lf 7748371185964799000602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856700463) (lf 9371927859933582409756)) (node (node (lf 64324987297813) (lf 7748515294555805351950) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 7748515306650433257508) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955258445145505848) (lf 10805583892)))) (node (node (node (node (lf 13490266265) (lf 90162369667092) (lf 13490266265) (lf 13490266265)) (node (lf 1107989974287310998) (lf 9224281842053018107918) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 47834326425623) (lf 9076707901557701165092) (lf 47834326425623) (lf 47834326425623)) (lf 16846332093)) (node (node (lf 3556974613) (lf 108860309094470) (lf 3556974613) (lf 3556974613)) (node (lf 12819325087) (lf 1062957271447273492) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 8560181070686570725444) (lf 138003407855819) (lf 138003407855819)) (lf 3391821)) (node (node (lf 52228882915351) (lf 9076491715581447454732) (lf 52228882915351) (lf 52228882915351)) (node (lf 128107132035269) (lf 7748515298953851863062) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1108000964973805650) (lf 16577798375) (lf 16577798375)) (lf 6862900447727854010392)) (node (node (lf 97318390243469) (lf 1107963581577723918) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439694991) (lf 8707745992987516633114) (lf 122609439694991) (lf 122609439694991)) (lf 16443662547) (lf 7600896314765679738910))) (node (node (node (lf 24740957921293) (lf 882790193923629082) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622825) (lf 82466727706644) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 9224434976534976888868) (lf 135804116066455) (lf 135804116066455)) (lf 140204511576254)) (node (node (lf 118209782145171) (lf 134151224066158) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548449) (lf 1098989367538040852) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 9002956971651933814852) (lf 14832853197) (lf 14832853197)) (lf 3482023)) (node (node (lf 270367) (lf 945832893065084940) (lf 270367) (lf 270367)) (node (lf 129207314784459) (lf 8560199059796312801302) (lf 129207314784459) (lf 129207314784459)) (lf 136905372803241) (lf 9150296715071022415900)) (node (node (lf 7449468943) (lf 7748326143371455447054) (lf 7449468943) (lf 7449468943)) (node (lf 14027448465) (lf 9002956948562189631514) (lf 14027448465) (lf 14027448465)) (lf 2023543) (lf 9150566932148176764958))) (node (node (node (lf 43432789811215) (lf 882795697723179044) (lf 43432789811215) (lf 43432789811215)) (node (lf 104466222637210) (lf 945840589646282772) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885015) (lf 909835981346619442) (lf 16711885015) (lf 16711885015)) (lf 3408153)) (node (node (lf 32437673631771) (lf 675616911396077580) (lf 32437673631771) (lf 32437673631771)) (node (lf 112163609419970) (lf 7231817313704694988822) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967070935) (lf 909835983762571334) (lf 14967070935) (lf 14967070935)) (lf 878304192388087836)) (node (node (lf 15503646889) (lf 7453376395475658784780) (lf 15503646889) (lf 15503646889)) (node (lf 114912724082829) (lf 9076861016248450646038) (lf 114912724082829) (lf 114912724082829)) (lf 61579966644268) (lf 7822257242551085383708)) (node (node (lf 16174686377) (lf 882783596854001678) (lf 16174686377) (lf 16174686377)) (node (lf 133605361344659) (lf 9224470999834437779482) (lf 133605361344659) (lf 133605361344659)) (lf 140204310323415) (lf 8043618185729653817398))) (node (node (node (lf 82209907429036952849072140) (lf 115459526115378) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548469) (lf 1107975676205760532) (lf 1548469) (lf 1548469)) (node (lf 50033349713947) (lf 1062964968028782642) (lf 50033349713947) (lf 50033349713947)) (lf 3424565)) (node (node (lf 1286173) (lf 675616913275142156) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 738672809643114518) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 1098987168515080262) (lf 1827033) (lf 1827033)) (lf 8855148803294062952464)) (node (node (lf 1515689) (lf 1062926485256241164) (lf 1515689) (lf 1515689)) (node (lf 8707854107422429315212) (lf 9002749782979330211866) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 61580100878382) (lf 6862963501421172195358)) (node (node (lf 103366442524836) (lf 9002893891570336563214) (lf 103366442524836) (lf 103366442524836)) (node (lf 134704738771155) (lf 9002893903664964468772) (lf 134704738771155) (lf 134704738771155)) (lf 136905641238713) (lf 88520081440780))))) (node (node (node (node (node (lf 1597587) (lf 88520215658510) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 8560181040999756775438) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 8560181053094384680996) (lf 134705007206597) (lf 134705007206597)) (lf 2056315)) (node (node (lf 11879456911) (lf 891820487016497220) (lf 11879456911) (lf 11879456911)) (node (lf 4228341807) (lf 115454224252948) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 1062977062656868402) (lf 138003542139091) (lf 138003542139091)) (lf 3375425)) (node (node (lf 51129237069837) (lf 675616917301673996) (lf 51129237069837) (lf 51129237069837)) (node (lf 12101532535098593321030) (lf 891795194289471510) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1810593) (lf 9076743951245441122378) (lf 1810593) (lf 1810593)) (lf 7822194185559232315408)) (node (node (lf 15637749925) (lf 1107962482066833420) (lf 15637749925) (lf 15637749925)) (node (lf 61028197556295) (lf 909811792090644506) (lf 61028197556295) (lf 61028197556295)) (lf 62129722695729) (lf 6862972508620426952734))) (node (node (node (lf 109962438312080) (lf 115459526115348) (lf 109962438312080) (lf 109962438312080)) (node (lf 3825541145) (lf 9003056021156922195982) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 9002956954059747770404) (lf 135804250415303) (lf 135804250415303)) (lf 137455329968348)) (node (node (lf 47830836387863) (lf 1044946175029739594) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325167) (lf 909835981346619412) (lf 17114325167) (lf 17114325167)) (node (lf 8191345281055680184474) (lf 9224263857341322543172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3359067)) (node (node (lf 86441664369572614550798350) (lf 7453223273088327909388) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15638077641) (lf 9076680872263355498518) (lf 15638077641) (lf 15638077641)) (lf 1892551) (lf 6420178592157042720796)) (node (node (lf 130303739076749) (lf 7305586271203111387150) (lf 130303739076749) (lf 130303739076749)) (node (lf 999913480378728590) (lf 7453376403172240179226) (lf 999913480378728590) (lf 999913480378728590)) (lf 66528305913909) (lf 9150422816960100646942))) (node (node (node (lf 112709673787531) (lf 909815645750247450) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094124059) (lf 1044917583901540372) (lf 4094124059) (lf 4094124059)) (node (lf 9076798002144061472918) (lf 9224471005331995918372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3449251)) (node (node (lf 963870386419851410) (lf 6051171644292049518604) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1614019) (lf 115456103563284) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 9224416979728653418564) (lf 14832803997) (lf 14832803997)) (lf 3449251)) (node (node (lf 1319069) (lf 1107962482066341900) (lf 1319069) (lf 1319069)) (node (lf 8634058124478159274122) (lf 9224281846451064619030) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1080992019110232232) (lf 7527046286976412385308)) (node (node (lf 3288702993) (lf 738668407570071566) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 9003056027753991962650) (lf 16174948497) (lf 16174948497)) (lf 69277286588470) (lf 8855247897879028072492))) (node (node (node (lf 113810124972175) (lf 945846087204503585) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124085) (lf 1107970178647539732) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 1098987168514752562) (lf 16711885001) (lf 16711885001)) (lf 3375389)) (node (node (lf 49481915809819) (lf 891789696731086860) (lf 49481915809819) (lf 49481915809819)) (node (lf 47284235075655) (lf 693636813369327638) (lf 47284235075655) (lf 47284235075655)) (node (lf 17114587351) (lf 945864780781600838) (lf 17114587351) (lf 17114587351)) (lf 954875284275494988)) (node (node (lf 15436529838) (lf 9002902897670079692812) (lf 15436529838) (lf 15436529838)) (node (lf 121509793849485) (lf 9076897045045469675542) (lf 121509793849485) (lf 121509793849485)) (lf 16175177933) (lf 9371783744745506291740)) (node (node (lf 3892740147) (lf 1062927584633176078) (lf 3892740147) (lf 3892740147)) (node (lf 8929206034056095482002) (lf 945846087204618276) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9150697582724241866934) (lf 8043735281518988918842)))) (node (node (node (node (lf 565261) (lf 891801246435426318) (lf 565261) (lf 565261)) (node (lf 65425170161687) (lf 9076689875064563744782) (lf 65425170161687) (lf 65425170161687)) (node (lf 1098999269653364932) (lf 9076689887159191650340) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 69277487677498)) (node (node (lf 7674638256168252850316) (lf 945863682545041476) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309023) (lf 134148203626516) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139035) (lf 1126029657402867762) (lf 138003542139035) (lf 138003542139035)) (lf 3506497)) (node (node (lf 103914386186381) (lf 7231817308207136849932) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595147973) (lf 1062931982679687190) (lf 128106595147973) (lf 128106595147973)) (node (lf 999920078052524192) (lf 1107996566927294538) (lf 999920078052524192) (lf 999920078052524192)) (lf 7600896307069098344464)) (node (node (lf 475182) (lf 78068681179150) (lf 475182) (lf 475182)) (node (lf 61028197523471) (lf 84669777723418) (lf 61028197523471) (lf 61028197523471)) (lf 132506990739664) (lf 9371729702649489375262))) (node (node (node (lf 10403045515) (lf 725164212468531222) (lf 10403045515) (lf 10403045515)) (node (lf 12416639145) (lf 1098956382189502478) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 1044925280886259748) (lf 122609976631447) (lf 122609976631447)) (lf 2089087)) (node (node (lf 387339256781275159) (lf 115459526344786) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 96718788214909369626001440) (lf 108859033698324) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956382669815962) (lf 909834884250943556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408225)) (node (node (lf 122606218076303) (lf 738667312084975628) (lf 122606218076303) (lf 122606218076303)) (node (lf 49483258363979) (lf 8560181045397803286550) (lf 49483258363979) (lf 49483258363979)) (lf 65978214719560) (lf 7379409283991684235292)) (node (node (lf 1062946280693858444) (lf 9076473702282449567758) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436448785) (lf 891797395997245466) (lf 5436448785) (lf 5436448785)) (lf 7852425268) (lf 8855355976573503766558))) (node (node (node (lf 774704907479523466) (lf 1062938033081122842) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3959840795) (lf 1107967979624251412) (lf 3959840795) (lf 3959840795)) (node (lf 8120901717) (lf 945863679390810162) (lf 8120901717) (lf 8120901717)) (lf 3547567)) (node (node (lf 10330428900450345598996) (lf 7453124193896525578252) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1613893) (lf 127550731649044) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 1098986069003452484) (lf 1826911) (lf 1826911)) (lf 3416479)) (node (node (lf 3557138469) (lf 7748515293456293724172) (lf 3557138469) (lf 3557138469)) (node (lf 42336231399437) (lf 9002956946363166375958) (lf 42336231399437) (lf 42336231399437)) (lf 15906726091) (lf 6862999529118679597084)) (node (node (lf 11879702697) (lf 7748371179367729233934) (lf 11879702697) (lf 11879702697)) (node (lf 5772050515) (lf 9003074042152501477402) (lf 5772050515) (lf 5772050515)) (lf 136905775538359) (lf 7822257255745224917044))) (node (node (node (lf 113811198828687) (lf 90167335747617) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009373) (lf 891802890870751252) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278219) (lf 1044946171204288562) (lf 51133398278219) (lf 51133398278219)) (lf 3522845)) (node (node (lf 102815008776331) (lf 1062926485121302540) (lf 102815008776331) (lf 102815008776331)) (node (lf 118211393167559) (lf 738672805616582678) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587295) (lf 1044943972583931974) (lf 17114587295) (lf 17114587295)) (lf 5829873768000938803216)) (node (node (lf 10920940896786848227364) (lf 9002920912068589207564) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 121509793800333) (lf 7231862351899992031258) (lf 121509793800333) (lf 121509793800333)) (lf 1080994218401956012) (lf 8855401011470265925660)) (node (node (lf 64324987412517) (lf 1125977980355887118) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 1125990074983792676) (lf 64327135158341) (lf 64327135158341)) (lf 66528440295513) (lf 8855365009061525962828)))) (node (node (node (node (lf 1170973288927756300) (lf 1098966829294845966) (lf 1170973288927756300) (lf 1170973288927756300)) (node (lf 12819292311) (lf 909805197436993550) (lf 12819292311) (lf 12819292311)) (node (lf 65426915254355) (lf 8707773020082839044132) (lf 65426915254355) (lf 65426915254355)) (lf 9372076526007534436538)) (node (node (lf 115459056910483) (lf 909835987185123398) (lf 115459056910483) (lf 115459056910483)) (node (lf 8523341855) (lf 909834881834975252) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 1126035154961088562) (lf 138003676356811) (lf 138003676356811)) (lf 3457353)) (node (node (lf 1302559) (lf 8707556834106585333772) (lf 1302559) (lf 1302559)) (node (lf 128107668906183) (lf 1125982378402398230) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990891) (lf 9076843034835289964626) (lf 1990891) (lf 1990891)) (lf 5829873772398985314328)) (node (node (lf 7315234853) (lf 1044913185855012878) (lf 7315234853) (lf 7315234853)) (node (lf 114912858267791) (lf 7305793443383040573466) (lf 114912858267791) (lf 114912858267791)) (lf 1085497268139327664) (lf 8043600158137004769310))) (node (node (node (lf 1155085) (lf 88520753266710) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 9224470993237368012814) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 1062939679395774500) (lf 135804653068487) (lf 135804653068487)) (lf 115457138711704186634616894)) (node (node (lf 100615985504407) (lf 1126027460996972648) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564833) (lf 945866977925742612) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 8560235113882099269700) (lf 6241820701) (lf 6241820701)) (lf 3514795)) (node (node (lf 8191210140627843104910) (lf 882782497342373900) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6040436811) (lf 9076689879462610255894) (lf 6040436811) (lf 6040436811)) (lf 132506789404841) (lf 7895918118056491204636)) (node (node (lf 1433647) (lf 7231817309306648477710) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 8560235090792355086362) (lf 14027448525) (lf 14027448525)) (lf 136905641074869) (lf 8043735266125826129950))) (node (node (node (lf 918828892453732493) (lf 1107974029354909722) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 94905178124558541550665754) (lf 882790193923571732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 1098986069003108402) (lf 8120901657) (lf 8120901657)) (lf 3490065)) (node (node (lf 14563877015) (lf 9002650696090946486284) (lf 14563877015) (lf 14563877015)) (node (lf 46184589230149) (lf 137447141654548) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376087583) (lf 7748542346939895201862) (lf 6376087583) (lf 6376087583)) (lf 3506559)) (node (node (lf 12080971941) (lf 9002893890470824935436) (lf 12080971941) (lf 12080971941)) (node (lf 100344827939109294114947084) (lf 9076843001849941131286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722466349) (lf 8043600157037493141532)) (node (node (lf 11879686289) (lf 9002749776382260445198) (lf 11879686289) (lf 11879686289)) (node (lf 118211795902611) (lf 1107970178648227866) (lf 118211795902611) (lf 118211795902611)) (lf 136905775440055) (lf 9371900851529957670964))) (node (node (node (lf 927837191354318991) (lf 1098968477689872420) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548475) (lf 1062939679260966932) (lf 1548475) (lf 1548475)) (node (lf 52232909905947) (lf 1107996566926999602) (lf 52232909905947) (lf 52232909905947)) (lf 3457321)) (node (node (lf 8043618172539944263818) (lf 1125976880844013580) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1035941177416278210) (lf 7748371183765775745046) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1056857) (lf 9003074066341757288518) (lf 1056857) (lf 1056857)) (lf 8043483056850111528976)) (node (node (lf 15637749925) (lf 8707908114877520871436) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 8560027925209495666714) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826438094895) (lf 6862945487022662680606)) (node (node (lf 93091568025198314593337364) (lf 8560172033800502018062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 8560172045895129923620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 113643749955257345633878072) (lf 88521021857818)))) (node (node (node (node (lf 11275534480) (lf 90170758299668) (lf 11275534480) (lf 11275534480)) (node (lf 3825655861) (lf 945833994456023054) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 9224281854147646013476) (lf 65426781003799) (lf 65426781003799)) (lf 16846266589)) (node (node (lf 46732801155093) (lf 1098987171535028294) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292335) (lf 107759522054164) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 8707755023276515573828) (lf 120410684874907) (lf 120410684874907)) (lf 3457357)) (node (node (lf 34636696870927) (lf 9224065668171392303116) (lf 34636696870927) (lf 34636696870927)) (node (lf 14027399365) (lf 8560172038198548529174) (lf 14027399365) (lf 14027399365)) (node (lf 15638257863) (lf 9224480037820018114642) (lf 15638257863) (lf 15638257863)) (lf 8043492068447412797464)) (node (node (lf 130304007577765) (lf 1125977980355641358) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439662223) (lf 882790196742488090) (lf 122609439662223) (lf 122609439662223)) (lf 16846348531) (lf 7822257243650597011486))) (node (node (node (lf 42333143965709) (lf 882794047985975322) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622809) (lf 882787994900283412) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 1098968476817408036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204243140798)) (node (node (lf 819742003801809042) (lf 135250735710318) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1515697) (lf 1107996566926999572) (lf 1515697) (lf 1515697)) (node (lf 1810651) (lf 9076743947946906239044) (lf 1810651) (lf 1810651)) (lf 3506545)) (node (node (lf 270365) (lf 1044912086343630860) (lf 270365) (lf 270365)) (node (lf 8634058124478226456770) (lf 8707773012386257649686) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 132506789159081) (lf 9371657643955939688476)) (node (node (lf 11879702671) (lf 8559982882616152113166) (lf 11879702671) (lf 11879702671)) (node (lf 14027432137) (lf 9076743924857162055706) (lf 14027432137) (lf 14027432137)) (lf 69827109511255) (lf 9371927861033094037534))) (node (node (node (lf 43433863553039) (lf 882795695575695396) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451705696443) (lf 1044919782924828692) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384921) (lf 945864778902454322) (lf 14564384921) (lf 14564384921)) (lf 3424537)) (node (node (lf 50029859676187) (lf 693631310173995020) (lf 50029859676187) (lf 50029859676187)) (node (lf 116561655931074) (lf 7305604289999667413014) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967070927) (lf 9002920943954426413126) (lf 14967070927) (lf 14967070927)) (lf 981891931620196380)) (node (node (lf 15503646895) (lf 7748524300655548481548) (lf 15503646895) (lf 15503646895)) (node (lf 121509793849541) (lf 9224434968838395494422) (lf 121509793849541) (lf 121509793849541)) (lf 7315488812) (lf 7896044218846057807900)) (node (node (lf 16174686353) (lf 891790796242960398) (lf 16174686353) (lf 16174686353)) (node (lf 8929206034056162730178) (lf 9224480007033692536858) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 140204310323383) (lf 7896125297933001785398))) (node (node (node (lf 10035389090458612408334) (lf 127554154201138) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12684992669) (lf 1125990074983677972) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 115456103563314) (lf 67626072694811) (lf 67626072694811)) (lf 3522871)) (node (node (lf 15944730714125) (lf 7305586270103599759372) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 9002749780780306956310) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827025) (lf 1107994367904038982) (lf 1827025) (lf 1827025)) (lf 9371657637358869921808)) (node (node (lf 15637881001) (lf 9003074034455920082956) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898083468) (lf 9076536759274302636058) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69276682272814) (lf 7527046288075924013086)) (node (node (lf 134153036562613) (lf 9076680867865308987406) (lf 134153036562613) (lf 134153036562613)) (node (lf 121510330785989) (lf 9076680879959936892964) (lf 121510330785989) (lf 121510330785989)) (lf 1121531563521933528) (lf 725164211797442572))))) (node (node (node (node (node (lf 13020315786) (lf 725162012908371982) (lf 13020315786) (lf 13020315786)) (node (lf 65424767508531) (lf 8707754993589701623822) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406084) (lf 8707755005684329529380) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69827243499579)) (node (node (lf 14026940559) (lf 909834881834975265) (lf 14026940559) (lf 14026940559)) (node (lf 4228341791) (lf 127550328553492) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439131) (lf 127550731649074) (lf 121510733439131) (lf 121510733439131)) (lf 3408193)) (node (node (lf 85837127663781805736280084) (lf 9076473701182937939980) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12101532535098593321028) (lf 909809593067388950) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1777873) (lf 9224416983027188301898) (lf 1777873) (lf 1777873)) (lf 8043555114444149587984)) (node (node (lf 3959808045) (lf 675618010907705358) (lf 3959808045) (lf 3959808045)) (node (lf 43435743043599) (lf 945840589646479386) (lf 43435743043599) (lf 43435743043599)) (lf 111225898279995991998988336) (lf 7600842271570151194654))) (node (node (node (lf 9597722763) (lf 127554154201108) (lf 9597722763) (lf 9597722763)) (node (lf 8120639529) (lf 9076842997451894620174) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 9076743930354720194596) (lf 119311441649815) (lf 119311441649815)) (lf 137455329837244)) (node (node (lf 47832447000599) (lf 1062960573539254346) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325151) (lf 945864778902454292) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675162) (lf 7748542345840383574084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391835)) (node (node (lf 86441664369572614550765582) (lf 7748371178268217606156) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8560262142083443769540) (lf 9224254824853300346902) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1908841) (lf 6641539521041959993372)) (node (node (lf 130304812884109) (lf 7453160223793056235534) (lf 130304812884109) (lf 130304812884109)) (node (lf 999913480378695822) (lf 7748524308352129875994) (lf 999913480378695822) (lf 999913480378695822)) (lf 8054022228) (lf 9371783745845017919518))) (node (node (node (lf 112711552835723) (lf 945844442769276954) (lf 112711552835723) (lf 112711552835723)) (node (lf 67624059232283) (lf 1062931982679457812) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798001593970114710) (lf 9224480012531250675748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457285)) (node (node (lf 1253401) (lf 639588116256112652) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 1098993765584617492) (lf 1630403) (lf 1630403)) (node (lf 1810637) (lf 1062957271581818948) (lf 1810637) (lf 1810637)) (lf 3473785)) (node (node (lf 1319065) (lf 1125976880844259340) (lf 1319065) (lf 1319065)) (node (lf 1679437) (lf 8560235088593331830806) (lf 1679437) (lf 1679437)) (lf 1117020816129196200) (lf 8043555121041219354652)) (node (node (lf 3288670225) (lf 7231862345302922264590) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 9076843004048964386842) (lf 1728595) (lf 1728595)) (lf 65978684325942) (lf 7896044227642150830124))) (node (node (node (lf 113811198713999) (lf 945846092506480676) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124077) (lf 1125984577425457172) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 1107994367903711282) (lf 14564270233) (lf 14564270233)) (lf 3391773)) (node (node (lf 120407060603027) (lf 909804095509004300) (lf 120407060603027) (lf 120407060603027)) (node (lf 5235081287) (lf 9002704744784033169430) (lf 5235081287) (lf 5235081287)) (node (lf 14967038111) (lf 9002956972751445442630) (lf 14967038111) (lf 14967038111)) (lf 6346364587667236257808)) (node (node (lf 1384489) (lf 9076689873965052117004) (lf 1384489) (lf 1384489)) (node (lf 130305886871693) (lf 9224470997635414523926) (lf 130305886871693) (lf 130305886871693)) (lf 16175177901) (lf 8043699236229295472668)) (node (node (lf 3892756531) (lf 78072707956750) (lf 3892756531) (lf 3892756531)) (node (lf 1744981) (lf 1044925280483164196) (lf 1744981) (lf 1744981)) (lf 9372058511608756486326) (lf 8855419042361449857082)))) (node (node (node (node (lf 303125) (lf 909815644944941070) (lf 303125) (lf 303125)) (node (lf 11437512784544570728470) (lf 9224263827654508593166) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1098999269854716100) (lf 9224263839749136498724) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 17114816755)) (node (node (lf 10403111059) (lf 107759522054177) (lf 10403111059) (lf 10403111059)) (node (lf 8523341879) (lf 135247849472020) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 134148204118066) (lf 122610245066955) (lf 122610245066955)) (lf 3522881)) (node (node (lf 121506572230797) (lf 7305604284502109274124) (lf 121506572230797) (lf 121506572230797)) (node (lf 13490512069) (lf 82470754467862) (lf 13490512069) (lf 13490512069)) (node (lf 1925351) (lf 9224471026222716846154) (lf 1925351) (lf 1925351)) (lf 7822257235954015617040)) (node (node (lf 1417261) (lf 882783596853755918) (lf 1417261) (lf 1417261)) (node (lf 61029271330831) (lf 1098962979258777626) (lf 61029271330831) (lf 61029271330831)) (lf 132506990739632) (lf 6862999530218191224862))) (node (node (node (lf 13624270987) (lf 1044923634303172630) (lf 13624270987) (lf 13624270987)) (node (lf 12416639129) (lf 1107963581578461198) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 9003056033251550101540) (lf 135804116164807) (lf 135804116164807)) (lf 69827243729007)) (node (node (lf 47282624069655) (lf 115457378861138) (lf 47282624069655) (lf 47282624069655)) (node (lf 1564861) (lf 1098987168514752532) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 9002920942854914785348) (lf 6241869909) (lf 6241869909)) (lf 3440993)) (node (node (lf 122608365592731) (lf 9002749775282748817420) (lf 122608365592731) (lf 122608365592731)) (node (lf 49483258363979) (lf 8707754997987748134934) (lf 49483258363979) (lf 49483258363979)) (lf 65978214719528) (lf 7526983236581629083676)) (node (node (lf 1062952877965025420) (lf 9224047654872394416142) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965257) (lf 9002902905366661087258) (lf 7583965257) (lf 7583965257)) (lf 16443662549) (lf 8043708244528061857822))) (node (node (node (lf 918820095555379338) (lf 84669777584154) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8254873651) (lf 1125982378402168852) (lf 8254873651) (lf 8254873651)) (node (lf 5973385241) (lf 1044942872669356082) (lf 5973385241) (lf 5973385241)) (lf 3375377)) (node (node (lf 84628054252200188107210772) (lf 8559928838321111941132) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 5167980613) (lf 1108015258624950292) (lf 5167980613) (lf 5167980613)) (node (lf 6376087639) (lf 1107993268392411204) (lf 6376087639) (lf 6376087639)) (lf 3359103)) (node (node (lf 28590255439909) (lf 8560172032700990390284) (lf 28590255439909) (lf 28590255439909)) (node (lf 59929625469003) (lf 9076743922658138800150) (lf 59929625469003) (lf 59929625469003)) (lf 16846250187) (lf 8043591149838238384156)) (node (node (lf 11879702673) (lf 8560027918612425900046) (lf 11879702673) (lf 11879702673)) (node (lf 6040485971) (lf 9076861018447473901594) (lf 6040485971) (lf 6040485971)) (lf 140204444672231) (lf 8043618184630142189620))) (node (node (node (lf 783713206245908618) (lf 90170758905892) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685107381) (lf 909817289648668692) (lf 12685107381) (lf 12685107381)) (node (lf 51133398212635) (lf 1062960569982206002) (lf 51133398212635) (lf 51133398212635)) (lf 3359007)) (node (node (lf 6862900449933387776138) (lf 76973196083212) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 127007486189767) (lf 7231862349700968775702) (lf 127007486189767) (lf 127007486189767)) (node (lf 778329) (lf 9076843028238220197958) (lf 778329) (lf 778329)) (lf 6346382602065745772560)) (node (node (lf 11879653541) (lf 9076707888363561631756) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 7305649328194964455450) (lf 130305886822541) (lf 130305886822541)) (lf 69826572574799) (lf 8855419025868775440412)) (node (node (lf 64324987412501) (lf 7305793436785970806798) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 7305793448880598712356) (lf 46734814781461) (lf 46734814781461)) (lf 66528440295481) (lf 9150548944137946316878)))) (node (node (node (node (lf 11342651537) (lf 1107974028549603342) (lf 11342651537) (lf 11342651537)) (node (lf 16577454263) (lf 9002920913168100835342) (lf 16577454263) (lf 16577454263)) (node (lf 65427317907539) (lf 909817292064899108) (lf 65427317907539) (lf 65427317907539)) (lf 16846332141)) (node (node (lf 29139004497941) (lf 108859033698337) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325111) (lf 945863679390810132) (lf 12819325111) (lf 12819325111)) (node (lf 122610245001371) (lf 7453376426261984362564) (lf 122610245001371) (lf 122610245001371)) (lf 3490121)) (node (node (lf 17044242358287) (lf 693631315811188748) (lf 17044242358287) (lf 17044242358287)) (node (lf 14564270279) (lf 7305793441184017317910) (lf 14564270279) (lf 14564270279)) (node (lf 1925315) (lf 9076861049233799479378) (lf 1925315) (lf 1925315)) (lf 6862891440528599253016)) (node (node (lf 7315365933) (lf 78072707710990) (lf 7315365933) (lf 7315365933)) (node (lf 122609439695047) (lf 7748515301152875118618) (lf 122609439695047) (lf 122609439695047)) (lf 16577896691) (lf 7379535385880762466334))) (node (node (node (lf 1946296333) (lf 738678859909857306) (lf 1946296333) (lf 1946296333)) (node (lf 16711622837) (lf 693636807732150292) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 9003074047650059616292) (lf 122609976533143) (lf 122609976533143)) (lf 115457138711704186097745982)) (node (node (lf 118209782161559) (lf 1126029660020228204) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548473) (lf 1062960569982205972) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 8707809066472044118084) (lf 6241755165) (lf 6241755165)) (lf 3539297)) (node (node (lf 8191210140627843072142) (lf 891789696731332620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 120410416455883) (lf 9224263832052555104278) (lf 120410416455883) (lf 120410416455883)) (lf 136904835915977) (lf 8043492070646436053020)) (node (node (lf 7449485359) (lf 7305604285601620901902) (lf 7449485359) (lf 7449485359)) (node (lf 14027448521) (lf 8707809043382299934746) (lf 14027448521) (lf 14027448521)) (lf 16443416757) (lf 8043744273325080887326))) (node (node (node (lf 1171471) (lf 1125988427864424474) (lf 1171471) (lf 1171471)) (node (lf 138001394393243) (lf 891797393312530452) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384981) (lf 1107993268392067122) (lf 14564384981) (lf 14564384981)) (lf 3522833)) (node (node (lf 972878685320454294) (lf 9076437672385918910476) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 117111747322053) (lf 6051225692985136201750) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 8560199086184591867974) (lf 8523604055) (lf 8523604055)) (lf 3539327)) (node (node (lf 12081004709) (lf 9076680866765797359628) (lf 12081004709) (lf 12081004709)) (node (lf 114912724082885) (lf 9224416954439885979670) (lf 114912724082885) (lf 114912724082885)) (lf 7517085772) (lf 7379535384781250838556)) (node (node (lf 16174686381) (lf 9076536752677232869390) (lf 16174686381) (lf 16174686381)) (node (lf 120410819158163) (lf 1125984577426145306) (lf 120410819158163) (lf 120410819158163)) (lf 136905775308983) (lf 9150548929844295155764))) (node (node (node (lf 927837191354310794) (lf 107756703334433) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058221) (lf 90167335747604) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 1126010965704917042) (lf 52232909840411) (lf 52232909840411)) (lf 3522857)) (node (node (lf 8043618171440365453450) (lf 5682272791614206427148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575462789314) (lf 8560027923010472411158) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 106390194915959185433296928) (lf 9076861042636729712710) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 6862900443329807499280)) (node (node (lf 1450153) (lf 1044912086746726412) (lf 1450153) (lf 1450153)) (node (lf 8707800064226900869260) (lf 8707601877799440515098) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69276749652046) (lf 8043537107742221467678)) (node (node (lf 134702591025317) (lf 8707745986390446866446) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400518164) (lf 8707745998485074772004) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905775554793) (lf 134151224172660)))) (node (node (node (node (lf 13423018128) (lf 90168610816020) (lf 13423018128) (lf 13423018128)) (node (lf 3825655833) (lf 9002956941965119864846) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 8560235096289913225252) (lf 65426780905495) (lf 65426780905495)) (lf 16846266557)) (node (node (lf 5704687637) (lf 1107994370789785670) (lf 5704687637) (lf 5704687637)) (node (lf 12819292319) (lf 1098986069003108372) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855771) (lf 891820485741428804) (lf 138003407855771) (lf 138003407855771)) (lf 3375445)) (node (node (lf 52228882915343) (lf 738667308058443788) (lf 52228882915343) (lf 52228882915343)) (node (lf 128107668906181) (lf 8707745990788493377558) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908967) (lf 9224480052113669275756) (lf 1908967) (lf 1908967)) (lf 8043618169236979400728)) (node (node (lf 130304007577741) (lf 5682272792713718054926) (lf 130304007577741) (lf 130304007577741)) (node (lf 999913480378728646) (lf 9002893898167406329882) (lf 999913480378728646) (lf 999913480378728646)) (lf 16577880275) (lf 7896044219945569435678))) (node (node (node (lf 42334217707533) (lf 882790198017556506) (lf 42334217707533) (lf 42334217707533)) (node (lf 1531963) (lf 891795194289242132) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 1107975676206366756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1056895)) (node (node (lf 963857191877664914) (lf 137449758998638) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1515681) (lf 1126010965704917012) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 9224317900536851087428) (lf 14832853149) (lf 14832853149)) (lf 3539313)) (node (node (lf 270361) (lf 1062926485121548300) (lf 270361) (lf 270361)) (node (lf 8043708269824413548682) (lf 909809595483504662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 136904835670185) (lf 6862945485923151052828)) (node (node (lf 12819226767) (lf 693632415322816526) (lf 12819226767) (lf 12819226767)) (node (lf 14027432081) (lf 9224317877447106904090) (lf 14027432081) (lf 14027432081)) (lf 69827109511223) (lf 9372026940224896368670))) (node (node (node (lf 42884040622095) (lf 891802890870751265) (lf 42884040622095) (lf 42884040622095)) (node (lf 1126004373065261210) (lf 1062934181702746132) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 1044943972181000242) (lf 14564368585) (lf 14564368585)) (lf 3473689)) (node (node (lf 50031738724379) (lf 738667307118788620) (lf 50031738724379) (lf 50031738724379)) (node (lf 116561924366530) (lf 7748326147769501958166) (lf 116561924366530) (lf 116561924366530)) (node (lf 17114587355) (lf 9076707920249398837318) (lf 17114587355) (lf 17114587355)) (lf 878304192522305566)) (node (node (lf 12215238824) (lf 8560181039900245147660) (lf 12215238824) (lf 12215238824)) (node (lf 130305886871749) (lf 1098960780236013590) (lf 130305886871749) (lf 130305886871749)) (lf 15906726093) (lf 8043618171436002656284)) (node (node (lf 32439284441139) (lf 909805195020877838) (lf 32439284441139) (lf 32439284441139)) (node (lf 8043744303020015894674) (lf 882795691481907236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204310192311) (lf 8043681238323460374586))) (node (node (node (lf 10035389090458612408332) (lf 7382384673) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1548461) (lf 107756703334420) (lf 1548461) (lf 1548461)) (node (lf 67626072629275) (lf 1098993765584617522) (lf 67626072629275) (lf 67626072629275)) (lf 3359035)) (node (node (lf 33537051025429) (lf 7453160222693544607756) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729796874311) (lf 9076536757075279380502) (lf 57729796874311) (lf 57729796874311)) (node (lf 1826977) (lf 1126008766681956422) (lf 1826977) (lf 1826977)) (lf 6641602564839673528336)) (node (node (lf 1908905) (lf 9076861010750892507148) (lf 1908905) (lf 1908905)) (node (lf 1695823) (lf 9224110711864247484442) (lf 1695823) (lf 1695823)) (lf 1974385) (lf 8043555122140730982430)) (node (node (lf 134152768102564) (lf 9224254820455253835790) (lf 134152768102564) (lf 134152768102564)) (node (lf 134705007206611) (lf 9224254832549881741348) (lf 134705007206611) (lf 134705007206611)) (lf 1121531563521802424) (lf 738678858970333196))))))
set_option maxRecDepth 524288 in
private def p27858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x379a723c271035d39162c281910ab5390e11f86529c8337dc71481b5047e0632707c5ed0d1d37a62f583f10b55379e0f2818b03d21b460c781568d9b17ac2d346c586fe0cc235dc2e50d6f0cc4341c2fb0cff0d1c16d409f813e078a33dc2c71b550a2e1a88330843b16642dc416985160874132867b04aa17ac33f868502d2070c297467b84ca0954341867b001e07d235ac46b1a891ace23d83d08d630e1c17546af8d721ab2329c5c907a218b42358614827f04fc329469189661aca1d7c641075d18de0188e0e8beb113c6f445f38c8217d209ec6410be5042609e8108820f04f4083410b827a042a31ac63f0c6917c631f8636828319042f8407f828201fa03dc14100f51626321858881a704fc06940cf827e033a066c13f0199034609f80d08b0f190c2c3466d8d2219b234bc6b50d2d005635d80148d3b1aec34e46938d8a1a4a353c6cd0d4d1a6e366869a8d031b3434046a58da21a9227bc6b709ed1ab635884f68d571abc27b468d8d5a13da345c6ab09ed0ab634682ac8c8f1a2c15640158c8e005209dc2c51a4d048e09d8122824b04ec092407d828201f2093c13b024d37860a48de69bab05246f04dc5828e37126e3c2c91b8d1b1e0a086c69b9b12cc6e64d8d8c8636326b6c2c51ad903b60a180ec9adf0ef46b742db858a0b6a046c14901190d061648340826f050c09b4133828604ca16fc2c505bd0f8616583e087bf0b2c1ef43dd85960f7216cc2c505b10bde16382f685e70b1c17942f5858e0bd21f1c2cb07c50f9616583e4867b0b2419e434585920d1206bc14701ad0cfe164833e86870b241a14d2581223492098c143026104d60a181349b370b146cd46c3828e3752339c6c50ce51a3e15684f70d861a3a71fcbe31c7b003c5414e3b801e2a2271ccbe51c6f003c5424e35832a0622719c2fb05cd1a1634282ac9c630ab4348868e9c5f04a40384e2d804e02040284e2b95e22dbc714c08f02523622713c08100e137d60f38df507a13896040806e9bef00b46fb43a988320baa1d1c3a909fa0e8a3c3c1170f0d388e2cd85189c430e341754e1f88360baa70ec47b0669386e2d085189c3307a40f24e1784a234da70ac1ed029d384e20f82ea9c2317ac2e34e0f893a0d123b6c0fd083216043b64e0d88d60f42705c62f1c1311f43064e078c5e1832702c47f0669380e23e83d09c03023c09480c49bff15c40c64dfd840a079a6fdc41907a137e6317857c9bef04a403b4df58b8218326f9c51305b537c60dd818c9bdf06ec6c04ded868e0cc26f5c1b5031137a609e8099044a034a2d7c5af0a31379e0ea808c8b8b15e429585c49bcb0a043144de3877a12ec2864de1878602326efc5b71bbb130c3134ddb846e16cc2ff4113828a044a6ecc1d5035d375e2ce851b1aa5375605b822f1b89374e27c84fd06f1374622c84e31b9f0edc2864dcd827a09a406f81069b9704f4136803b021537260f681f31501194e114845509ee194c0674dc780560cfa6e2c45d01ad021604281810041089e113816c9b870d846e0c02b009d36fe0498da88cab1ad432a46c783920ecc03d43af875e14a422886c69b7b165c28d85189b7705cc0a94db9858e0c3c16d466b8d6a19aa3f5c5970a311dce18780228ecb1fac3b9876501c21cf23f5cdb90f4e03743f5467185ae0df2326c64d0ce135266a485889b73037c06d87bc9b6f14946dac17302c136ce129818a9b630b1c18782dc9b5f0c3c00f4dad805a364233ac6bb0ce9196e09f865a9b57023c6d4c029000d1a2615680d10d121976362865c9b4f1a241564da5827e034c03f867d8cba1b14328420f8d96083c326867c8d6704f406e84d50d660422330c6b50cc1368e01780069b4313dc329c65d0d8a1aba324c6490ca519be368866e8cb7034c32d810a9b3f09440f34d9d88220f326cdc32305b5195e32686568ccf05cc0aa465b8cce1b3432d46b98c921ae2363c5f5060e1b1c34ac6bb0d29365e6cb83069b33052c1014d97859a103a33bc64d0ced36560c281529b2705440d54d91811e001a6c7c031000d36360e483b30b11198e32686629b17168c0fe4d89805a03e26c3c43105f136160498d83805a001a6c0c18f031135fe274850c81db0a6c07681349afb14ec30142f9858e0be26bdc02900a135e613c8111828a04426bbc14504e635d614b82c29ae7166428c4d71839606ba07ac45f081103ce07a800101e5359e16283b709ba35b46b3850d066e117c16f4d6f85ae13041ba4d6d897212ec16f46878d0e0ab26b5c5810af5359e1db8d670a1935a616282dc9ac335841564d6786160e826b2c5510a31358e2ce85e08d87193435b46458c8a1b0a359c4f70cce1b3435646a18d9a1a82325c64b0d6613da6b0c6850d9f1b443674d5f985211ec60e46798d9a19e26aec4650c01356e1e380949ab314fc3014d578a9615b23ffc7ff058519ee362867a9aab167428c4d538a9614626a8c4c70c55353e29285189a9b0b1428c467f8da219fa6a5c6cd0ccd352615686b90d761a2a6a3c6430ab135161bf83349a870e1c19a4d4185920d8416f4d3f81fa038a69ec41107a134ee1a883329a7307b40f24d3783de079269ac347066534ce1c283349a630d2c1994d2f849a079a696c027010201ca695c2d706e534a61c2857a8a2f145c693c027000d349628b851508620f92691c38505d5) (q (ReplayFast.packedGroup 6 0x14940c4818b066a06d40dd823f08d611ec0b08ec102ce3ba2439cc2f10e621d418145859066053c75581991dce3b4c604892d1d26274c0bf83230b093b9e28f830d1d520bd46a5c4111a953aae769855c908339645364833832a3b9c0c4818b036a06ec2b9883306962104755823f0822106420e8edb1d5a09346244841832a06242b9834b10662104755ceab001e348c5494eab836a149472dc165040a3baa420c195031215cc1a581b5082210644208eb91935210629282f702c20bec0b38ee9001e396a419c195031215cc1a38d9b032a06242b98347106606540c4818b047e3bb4166857306a20d1c0dd8d471d76106420a841d05be0f9c1e7846b08f6210475585590b022cb2420cba910820c0a776c1b50a4a05941028eaf08223bae2e485710ab13ba62c085309dcf06540a78ee5831206d4771c51f02fe0582770c0131db13b7e5cf83f114a93b760788145021e143276dc51f1d9d3b660078a929daf082c5044ed5864635a2769c14f068e0d444198347058a104420c841d1d52258c59882df1b560f9c5d68ed188f60f3a767c31905ed3b365fc8ecb802229da715c331066606341c5846b08f608fc71589c89d9316042ab4ec787ce36c2762c30905e93b0e28e830d05e93b065ba8af71c52273a33fc30d05ea0dfc33f83309d7f06ec0c44ebd88320e1435b8eb49d7711cc1c483349d53147475443038b023ae43198191032e0d3c1814633837218cc2bc4eb98b021562181c3490d1e1ab42f78695060614b275bc2fb05c93ad61c282e48ae70cc42b9855a9d670d1c6dc4eb1832a1572757c30f05ed3ab65ca89ef162e38a435a8df69d5738a40478e4f11953aa618682f69d4f1a7c743ce871ad13a961a583309a970dfc6a54ea39ad20b6c22b84c10a1937362a285410476116c2ff4d4b86620d1c74382d8941307b40f148b980222942369c1990d030d442ae45a996ea0a3e0078a5c84ab0bf417441df832e171c2e182050c7e0a3c2f881650da61b5c0da8681031a095410381df1c6216a445c48298696327c35dc3d106560baa2c2c08100410f2e20c8c9f00222ab2020c14f1052161444d8041175a106435d8893068e0cac16f83e7079501060a78829058a1614020884f1125010620c8415083a105c0208b30913711ec44bc333079e223e1a383e705bd010644b889b1b5636b44b18a0903320d440c4818b0ab60ccc198805d0b0611b400480410d1a352c6e645858a4a161475186b3111e2e740088a60911f149430285851d46223c449ce8b0ab9223e1a8834f06960d244a9888f112619ec5908a9d079a0f4462983eb08e6082c34585c903ce1b3c14485f09d47104420e82f906fe0cd4198847b06a20d2c5ce89530cf62c822c2c585109e3a862928e9f86622d7e1bf830f05e9213e1a388339d0e0b7a2c2c5250822105420e82f705f20bec1bf833106a23a5c74c8d470312062c0da828502c2059c29985310bde16144278833130619ec5af4833882a1074292841105f20dfc1988e991a8e062c0c4828505ee0bec0da816102ce14cc2f785310b0a213c1a382df06160c242028832909f0cd423d884f10e209045c64e99831e3a640b381529067149416383291a8e06240c581b5050a05840b385330a6217bc2c28833074a14346d6883490670dfc19a846b047e13ac079861b022619ec5878833048221c274ec2051d37059c0b14e99868e155416d82fb0a613a5e1a382df07ce1b3274ac5eb0b5520a67468ced083220a2749c38706613a46333817303f205840b18e8f853a0b0a660c69f05b520a61e683e7105233041f78acc9d1b053c6dbcdb71d17063c6dd4e899bd636d26dbcdeb1b6d3a1e1f383cc9d0b326c5d48e8386963a0623d83329cf7095c73d4e7f83ee05c40aa4e7d83de078a73dc259058539e623580f29cbf183c28c487186620cd41a7834908e61a3a436c4cb0502044a0b4c36d05bd053e72f814f02d2302420c83cd14ee0f9c1f78bf9105335a434fc2fb05d105a60a782c70a4a05a40cc892d10521acc73a8b790bd217ac61e85991b52023c5f58afb04161a7a414c2c70822107417c8afb06fe0cd423d8dab16f105a6292814f031606240da828502ca0584102816702d2171c2f485eb187a16645f5869f879a078c1f383f783d216e20b4c52510da21c42088415082e0bdc17c82fb06fe14cc298833517d617bc2c2858308da0904347414f8c0a06546a3818b031208fc0da82850d3e20a435983f70a1e1444329820502be059c0a781df10fe05a21fbc165040a17242e385eb0bda004c00783cd07ee0f42414c419083a20a45984e518016258a414cc63001609340098963175a394464f469f8a4a05940b0820502ce053c009800f04ca20a42e485c7079a0f442f585ed07ef11cc23683f70be21b3c34f48298822105420b82f705f20bec1bf85330a620cd42f785850b0611b4414868e9cbf397c6164e77883210745784e758b8e08140b181670a6614bc17d85550d8a0bd2739cbdf1ce300445344e6f87da0fc45354e6d97f60fbc53c4e6b97de00445364e69840a0592733c6b31ccb0cd4731c41106fe0be2730c47b1a8b351417a4e5f801e2b3272ec27f0c55396e1a58a989cb30fc41e64e5785f60dfc17a4b1d9b5a2c7272ac34707ce0b62729c01114e539460478e4f8052393616280069c970b146b94e49849a) (ReplayFast.packedGroup 6 0x149c2c08ee90a5e0bec22885eb05ea0dfc19a857708d618c41f1840110e519fe2d0867f061a3aa47618eef07a614942d083e301920fe420082ed1dfe19fc0bc8ea08cff273c09d8928815b0a041f580ad0cfe300c1c28ea50d6e2fca33fc281015a14941f5867f17e60d2c752837f0b0a3b2460f467f87d60a04056852505c2219443482cd0d6a19fc60f85811d9215ec1bf838905ea0c0c17d85ed0a591ad616683eb050202b429282e110ca21a40da816102ca059c10286b50822171c2e485750c620cc433f8df7183d1ad675482f7183e0ebe17d8ee8853f147417a428187d606540c485730696062c7598281053e0ebc04980911db20e147098adb049a2c0a1d7c3eb1d660a0414f85a1059606540c4857306960d440dd818b047e154c2dd86b50a1e20cc1c2833508d60f8c0648615082218b4272863d09863ad42bb85c30b920abc110862b0b460eba419c9ef1a4e252235ac195031215cc1a58351037606d40c58e5b08220324235849f066a0dfc419429f832a06242b9834b03160a7c049800f1df90a7e0ca86b485033acc2d083eb032a06242b98351068e06ec0da818b047e154c2dd8d451e2a0004048829f0a1e147c16f83fd08020f5c30a862b0ab20abc13f82810b0218f402984e909da01dc467429f832a06242b98351037606d42dd816102ca3b2c116821b001e0a7c4c88e2511c93c5e1c28e129e2b06540c4857306a206ec765800f132204ec4724f13870a0cd42358f1181923be62088d229de30c3c77883d505ed1ad62928e5b08221ad417c4eb387d606540c485730696062c0568eb31e223c4c64c83851c262c6c0478ef89e270fac0ca81890ae60d2c0568f11036a149472d81610822059c17b82fb06323ba465a4f1187d602b46a28ecb1e0f003c5534eb387d606540c4857306960d440dd818b047e02b475989f3129a009c7728c99070a384c19a8b1b08d638a477ccc4d049a2e5a772c2c7000d3ace1f58195031215cc1a881bb015a35147598ecb870a1ada759ca03027625726a2c3eb032a0624759857287d70fac77c8ee507d635146048ef91e0e3b2c5fc4f0785963a941c389d3001a001c013892c9d970fac6a28c091df2213c4e9813b0da624b26a2c3eb1df23b2c5fc8d451dcb024c0488b7915f63b045f54d458a4a21bc2dd8f07185a35141f3840114ee30f42f585ab03de2faa6a2c5a107c63b9423583091a893c1e754830d08420bd478883fd08023c1c1dc85450a8205f42ff4f119dca0ed416c4f0f95e22dbc7608be09e1b248469389c69e172db45778ec117bd3c260da818c9dcb16841f183e108421b321f5c3eb032a3b92783c6cd0a1a10a40644eb1853a07021f5cef900260fac568c00f15390fae758834705be003c20083eb15a13c160498a8b049a298213ac61504ea18aa781c17f00453c0613d862a9dff08c42ff4eeb9dd6013a77eca7f049a295277cc0ad1df2308a77dcbf3002229c277cc00f15893bde1c386b69deb004c779c00f152d3bc618782f506fe0cc41a382d88d6f1adc1734eef87c60b642358d349ddb28e457e8ad71dce2bb2775c27d03553b9e1268d369da703840304ed18416079a760c20b1a5d3aae2008d688d6b1ad40644e758b420c4418a86cd01920f8c21483ff0a192b361fe82de82d30ff40b4484f870e350c175846b08220322356c09701a51a5618386950d5920ce4198d2d121a093449a4833936a09344ed46cd890a124428646bb861a0b6a319c62b055e18f220bc40105bd0fae1f386cd159903262d083e4815b03241f580ad1d4a0e141bf80111066105c28f8a6d0b0b0c6417a44179d92394a1f5c0c9002220cc53b414f85f60bd2064c585106602b4064833106fe0e145f7852505ea3b2442740c98b0a20cc5fc40ad906616141a580ad17de053c35d40ad829e1acc2c2834b1066053c42e8859082e14945358e7515de0d241a78e5b0322065c2aa8ebb0c660f341e883eb06561a2c347857b0cde082406481bb024a02b273ac585069620cc73a8b6c9cef04340774e75906616141a583510cf62482715c52505c20d2c72d8ebb1cea37de2f68302882f20cc2c2834b17f1053e2c288330822106420e8417029e3aac5f78e771d4a38ac1bf838b036a27241998df708f62dba755c5250bf121d60f481e2829f1064419814f181117e636282f8882f105c20a841908221614419834b10ba21645f7852505ee17e4181884f86322fd22fcc8330b0a10641a58bef029f149420882f70632053a2c2c84f0b0a17e4420c385066117e64278eab0d6620cc43a8ee70bf206642ae45f996de147c760808f1082302c0bf83230a8e008c2fd85f901ad3aae42788330b0a21d47738419083a39dc7408b6f011e3b040cc85731c55213e755884e9d830b144918da916dd3aae1a88347106621d477382c5083239dc4918dab05be2dbc1f38ed09d431504720c3b90b2121d641982cd0b0a21d47208eab0d6615740cc8ec91d413aae41982cd0b0a21d4720884e9d430b146028b7512520e147098dab15ed390620c8415083a105c73b8c0510be21841818e2b03760cc419989c906fe11ac23d8e4116dd21d67508875109d396e0c481b51cb521d6292841105f20dfc198852508220bdc17d82f906fe161441988750aaa15ec2bb81870b8216f40f3852d17cd21d6292841105ee0bec17c837f083a))) (q (q (ReplayFast.packedGroup 6 0x226c1e683cf0656160c5c44865868e0b6c17d82df07ce023c432887f9d7231e2432c3cd079e1074195858316150f56427804107020b1400383d50332219443f89b311362782432c029005a231a1eac2c5000e213c02081890ae60d441ea886510ff009c485889b127521960c48573070227841a382db05f60b7c1f3838111360f341e789bd0656160a1eac02907a9213e0568e8b015a06240da817302be055434ac20510e9160e2c0852d0b7a15da1eac041031215cc1a88381005a233c75c804087030e2c0efc1bb010f21740c4404183be147c02080ad16be077a020c865008202b40ef8583069606140a9818f17a5010605681df0082154c19483d5109e0ca41ea82cd0a4e366c1a38331066611ac268846f01c2318c1c0808701223c14587887f1102107c05582e901961a52043c5a105960ca400383e307fa0b5c5e1813b06f206140438020978703641948033008a0614010484f8da62e3404988ab115a234c427896290cb02b40ef886516bf06344c1c1b507d522466fe816290d706640c54865815a077c020824d10ca21cc2ae48658aa60d1c1a8834b1a320b7c16d8401063605d40a9815504ee07f415e82371121160e0ba815310d605521eac2cb1d863aa418684e305ba0b6c1ea83fd076a0de409d83a483bf02b40ef82099d16062a0efc1df015a0104432850f0b421b4c11f8bc310fe22044a088ad171a091412589831c8a0cc4199846b09a211bc5af86150aba323c316818f0aae055c2c185b707c60f740488411161e17242e182091c1d260e1a583471306314a5e1c0ad008221942d086d3049a2f0c199846b0aba063c0ab815303d208cc45785b707c6024c04881e304162b925e1c34b178634664a988ad173921963698d1883bf077c432818d036a34a40088a8a9a5337f40b248658696351405641df83be21940c546819c32055a0efc68103be314c0568d291a8b3a2c5e9cbd3031134a63408041068e260e74b82df0802323a0efc041049a077c5ce88ad0da6254a0efc24d008202b45e18e4506620ccc1bf846b09a22f4c0c4818f0332055c0f481df122e078c1058ae50122361c09d8bad070e26fa0efc1990b42181404988ad07c603242008411130617ac0ef4bd3830e15725e1c34706a23a5c16f8401130622b45e946818d0201040c4818d033225dc4568bc3049a321a340c0ad00821a040c581991a3325dc4568d188d0302b40c386811a332f0c7248c868d030104456868112ed344e008899896bf17ac2d086150c5a170c2d3841107ce0f725a5c49f0126032250ec2b9057a07f2457c27b03f922b61658dbe91570b2c6c2489384ee072c16148698c2a12f47804847908e0b0a020c04110d122462c8854290d709dc44883eb02c6072c4354873831e3652435c22b1d1d21a60c48865831e02b40a9817301592186540885f8022312242cc5050a1605140a48373009d20ce1a8834b1269010605681b507d60102414c46301ad1ade0c281548bdf106475343eb8a3e0faa149cea5066a11ec5ca41c3962e004451f4041838606d402085ef19ca32e4752837f070e0a4c50e45ef838601042f78bb9015a392463e4699822a02c233fc18f031517be16281c3008206d42a9832919ca17bc5a5841f1c260ba41bf838705f6287416e82db005a01cc26083bf1a5a0de22f7cdab1b5a25cc50e853186a23a4a1e5c18f02a5010602083cb015a20a444944cd93f200444cb43cb80820f2a228c9ef002226420e1c1b5015a070c28e83ea889b0ee417a43eb82ea0582149c00d1a5a25ca0e1ce8d115e344c45581b5015a14940b0816705260d2c0e18cb8852714940da8165040a05840b3860506660cc472284d106fe0bd417c82fb082214cc2ae85c90bde065c1498d610be1070e45788ab115a0d1c1a783491d2e3a6416f82db1a32062c22f840505f60c24142850d0a6614c426685ef0bda070c347824118f90c1619883cd06fe104417942d588f6399a0fbc1f702a90a061df8de0815b1134056828107d619fc4198189031a06440cb88591d920cc41998385070611ac42f886117de155c2b786b70b4203241f1841107ce17242e182d5050608842288e310d320c1242cc34b0aaa34a45f7483387d6113414081b5037620cc198857306fe0e140cc89c91a5a248a419c3eb0cfe11340568281069620cc7898bee8cff0fac22680ad050219fc0c4819910b2217619885550af521661c2838b10b119fe1f5844d015a0a040dd867f066215cc1c2819910b32724491813b0d6f024c0488f0e8cff0fac22680ad05020d1c33f809301223c3c1c28e13082e3bb233fc35107d606ec22680ad050219fc09d8f13124519fe78989c8889b1adc33f8525015a0a041f58189031a06440cb88591d920cc4199837f07120e0c17a82f90aae0bec20886430ade17242e18205050608840b1817f17ea21ac16a8e31095e113427b485983120664165834b0aaa20cc2bd838b1e191ade29281b502ca08141f586b707d614940da816102ce19fc140834b10ba2164318817f17e920ce04980911e1518c61a582e10b023ba429782fb08a20bd4181837f0c6215da33fc5251d3e0fac33f81890a4a15545af857a8cff0fac29281b502ca081433f86b786621ad61bf857505f210442e4467f8b7602b429283eb036a05840b28ef102ce06ec16682e10b420a042a983510cfe) (ReplayFast.packedGroup 6 0x16840648eef07c53de620a84dd06853dde28e830d0a8938ce71982da9eeb05240a2804e9ee705240a180709ee305240a18f6f873201c27b6c1eb03c93dae0a18147005202fc4164f6985d2210a7b3c65d1b4d3d9628484ff0a4614942224f638bee151a7b0c22f02c53cc61dd8f309ebf08cc11581629ebb06940ab41b1803a008c1e18de0835b06b415c81b09d1f08ac0aa467d8046007422c83c30a19111e1c6883e83a307340e88e8e888708a422a80d10cfa01f2148c44709f6110a093c0590522049a7adc2c50592131c30b83729eb308a40a04f5789da04da7aac47d079d37ce1b08df29ea7117c22b82f69ea313e428183a49e9f068c0ce82c28343066c0d082c29e9b09ec6ef4f2d805e0e641a042dd858e0bb479682db09820b72226c3c1089a164a7a5c1d107720f0477e4f49976a143c0b14f478a3e15127a2c5231aa93d0e10a81649e83106c1e64f3f89ba0e9a79ec367034a014279dc1730a3e0fac79cc1551b76058c14e822b11253cde79b823502a93cde00e8dd511053cd631e86149e673ccc1c5838d18b53cce638838718c53cc60e7806701193cbe30a85990c553cb66e884e305ba115c2864dcf85be0d0c16d845f09ba12e46e74f2b85ea0be4787c4db1e1d3ca623c83349e4f11e41e744c98992044a792c4c50225060e0c1815287830f042c94f2382e63c860a9827702a90dee21d80c086ef0dec28183769e3f13a431d4f1d847202f278dc17b02bd3c6629281649e2b126c0644f0f88b2378a786c38b06693c2e1ae830b0a193c160a4814702e6007274bc5211d2d0ee61dc81d10b253bf629282f48b1b0f042c64ef189ce04c2777c4571ddb138c2864ec389360d0a75dc027010238b40278eb384fa04422eac02f0a9e0d0a2e6ceff0b9a17546a94ead8bae3bfa753c45b0c01356604884330b3e0f8211dc23b1ab102d605a80d6882b0d7c20a4ea184fe15ac3144e9f88b2119c0604e9d88d2035a74bc43b05f13a3e28985429d1b126c2d0834300020f8a742c36f05b539a625d84c107c5398e0308e630161098e0be821302c50986127825314a5080613082af04c507fe10082b703fd399e20c82e49c2b065470a4e5b849e0792722c3f1079d1f4e1f881ef0fa51dfe14a85f08ef715bc75247678ece1eac06d87e08e471c8c3bf80df0ef5016e02d83309c5f020400f4e2b883a0f32712c081009d386608486c70c9219a2707c1670a65171e2f585331d3a171a69ec47f0f9d0cb6196837f1a7a0be26fbcdb51b7636060da8d809b7f00b47174d8586fe0b9a6b0c43107c9351e2b783308d5719143554d45806212741a14d298f3e1e4c053871a9a3300ac0034c8f832a062a5dac02b06c20d02501c1ab009927d61c382e6911b10641e642e38b7a0b8a445c20b0b8d22162048d68910705cc01145c38c5e170a438c24f031921762f585c29093045c030483f85fa0b9a41dc21b02c51ad61f683cc8d030d341984631849e079a2f6c47907a1160e1c282e68aaf152c6b945558a9a00ac1b38340882b15341a043d5897212a21c4c27d035d0c0e0e88590852707040e68162826b0a8c09a42418b02156a0dbc5a1093e024c1f141918bd614ba0a7c0ad109e01040c8814f04820d2c0db8ec9031a2ed41268c78836f3a941c2837f06960e040da8573033206dc5018d2d12b909060a783d5032202b45cb8e491899053e0208191029e0d2c120414f80820f540c880ad196a22344458581052615ec764837f070a0e241818c990bda14940a7852c85270e044f9888b111a06d41498c99070a384c0b98b1b02c2144c6d64293836a14940b28161040a059c35a863106610906764820780222b020dbc5250d6a065e0da8e6883230f544fa80410322065c19883851d923a120cbc19706963aec1c2832b1d0a220c4428414832f219414941918322065c0208525036e21741bf82f908221acc1038ec91732004452e420786962e6441d883f1c5506de29281b502c205940b382050d6a0cc42aa834b066a15dc23d863f173220ec3184197808206242b9834b032e06dc1c28eb91d0906de19a847b1701065e02081890ae60d2c2928e5b08220be417b837f05f60cd42c1847b1731064602080ad0322065c0db818d10ba09341c28e85172a06e61a58ec8836f063c0c38680832f064402081890316351c0dc81b70ae608fc120824d0696323c5cc883b172a143c2888419070a3ad43298301040e21c20c8c0411d76149468c8191032e2f0c0c6885d049209341bf838305f210441e683d1095e0cac2ab8ec90c8615bc5cc88490b920fa4103868e9a33149402081890316396c0da8573049a10440b0834b05ee059c1d78b9897a7004447049f587aa02b45e98e8b01b201041c081890316323c0da8573047e143c2888513069627d41c2832b1d5a2c7620e83d093eb0cd423586150c5a15dc2c08c9b13ea384c58e4c8f80820e040c4818b1cb606d42b9823f083210741a58eac97a70f540568e8b0a4a0b1c02083810312396c0da8573082210740b0834b05ee059c17d8ee9163a27d25e1c1b5030e34a220ac3d1082a0c0a5afc17507d6058c0aa822b13070a7410d467f8cfe054a440c4e9073d21fe41782c290e704ac0df807690cb106469143d587aa02b4427c873130606221eac0ad1d160f544278041031215cc432887f068e0b6c17d82df07ce)) (q (ReplayFast.packedGroup 6 0x16c43014127824e3ea40a1814102921bdc293853f0eea089403f86510ce605aa0d9c14302921bdc0a2872b0a16141401a803d0ce21e62093c50b0582049a0a0c14302921bdc28582c107660ec43d18797024f14e42ca41218232050c0a280a90e5612cc09c84f70cc6046405487170286051439582bb0a0a18ac2d885b30f3a1e3c1118fac8153046438b8149028604e40a282bb0a0a037426a86f101521d9431f8fab0ec20ecc314862b1e5e168c2a781211f4e16c42d9875b0e9a12bc227809d0d1a208c350847b07e9048628282bb0c5202a4797854f0a1e18ac2d18149028a046406e86f11f561d841d981430eca18fc26a87170a1608a422a8141036614a43ab8127028a046406e8fab0ec213540a180a90eca18fc0a486f107661c5c22a8fa10272192c36a8dff024106ce09c88a50be611bc35541418bd205240a286f10ec20ecc09c850b0a0a149c2a085f30d92192c093c4b1095e1d64695875a8153051408c80dd0a160b0405485910ec102a608c80dd028a12d43a481490de2135438b84ff0576141415a863d0c76090c2dd8fa708aa050431586110b4606cc7ac85db0bba1b043ae87510cde02a409344b58232037427f82b50c7a18ec2dd82431f4e05043088eb30365050608c871708aa08a40a4814501ba1bc41d9864309aa04e415d85050c961b240a085a30c55090e27f82b50c7a051406e8717057e050c15d85050582051c2e982850ea2030c0518831106a160443f85f70c5506ce0a286db05761414257875b0b5e18aa08cc1b30a160b0408c84b4824313643bf4119828e06cc38f82430fd2115411486ad028a1d7c0a4871102861e8409c81c90766046406780ff0206369208cc1470e3e052438881430f42041608e81190885033e09083b303921a3c1568101020a195433086c7022e033a090c1c90242047c08d82ad0caa19847d242438d5a06cc0a3871f0576141412182230ce91ab60d9850b0582190c25ac5910fcd090e0d9828d0d5a090c0a3871f028a1d7c09c82bb0a0a0ab433084b50f8217d43f285b10c5512d60d9828d0d5a090c0a487111f3e12d41d987e6851b050c3d08145052a0a343b285d30fb51ab60a281b30ebe0aec282826b0ceb1ab43e744b5828e1c7c0a2875f02921c440a187a10a1204e4156866105061f7c11d85b10fca12d422780990d1e046c06742838cc219542298d928487052438881c703921f047cf87e683673e840a481430272051438e824301b609a437c81b309de13d4227844908a611543da87b70f521eec14182850eca17443228e31038e07243bb8f670f7119162848143044a088c3bb87910b6a08ea2e8c509057e1b5c31a85bb0b6217fa142c4ff056a174431e42838286051414182890f2a089e2e987648367050c12180db02921be4134871d057e04e40a282bb050a1ddc0e382250ee21d947d587b90c860ecc3c482830f2a174c3dd852b0366369403f80970ca21e4432286730be6089c2d18d98836708940e38143028a0aec1608035007603f439180d30366197c0a58675044d1e2611281c7055a21f432a87f28ee31c7411281490286036c37c81c704d204e428582c10c7e0a2443e82ad01fa195403f83b30ee10a160a1824301b61c7415d8505050a08a411187bb0f221ab62d9862a8ba713fc15a85d30c790a1612180db02861ab414282830f1205643ca46ad8486036c0a481430df2142c16086ad03921dc62c887b88d5b090c06d81430d5a1e4438e81390ee209a46d3865d0576141431585b71f5a1ed2356c1390486036c3b882691b4e1974356871c9f5b02640694f678a160b0429e85949b270ec4453c0d30fe703f403f47718286190c32087b91f3e1eea121c71d0292050c09c81450576141439b86f5050e18ac12185b30b621d3c3b482650446027422787f310fa1d047cf876f03921dc243ec1c70ee33d9c06942438a0a0aec0a2862b02861cdc143871d0a160b043b8822908aa3ec42ca876f114e3eb4133826504861d1c3a78d930e8214ac43e4d9385760b046c94fad828a052437a81c908aa08a432085a309fe04e415a8e310d963eb2453c14502921bd4160850b0e3a1dc411484551f6216543b781c90c82141415d86290c5616642d181430e6e0a1c7d081390c2a1d942a784d9048a38c436b86cb0be217cc2c0856f066a229a7d8c1450ee2190428282bb0c5218ac2cc85a302861cdc14381490dea1b7409c850b0582149c2f985910d961dbc0e48e3104ce09943a3874f1f5e18542878d930a853ebe27f82b50c2236f431e4fad9eb216ec31e4fab8a160b042c84fa98292050c37b81c90f453e9e0a181450f4a03743b14717828605140a3871701ba1c6a7d2c6c701fa033a7d1c77101b61eea38ec143028a051c38e80db0e313e8628282bb0c0a18a27cfc50b058214ec2ca4f9d80fa19243234f9b908a1ff41a8884c9f330d845da83431e5a359c16d4f97883239627cac09102fe147c0b180230a8e08bc74e4f939ad20bec75a4a0385820aec0a2814914053ace1528e6f8a4618f2736ce6f1cd912fe25f8eb29f23144c6c14f8f837615ea025c04b09913e3611b85b50c053e2e20184050a193e261af83429f0f0bdc1db82f89f0b16742a586149f070d0c1da83449f0312ec1bc46378592024c31b849d1eff14541f24f7d86c20cfa7bdc54f04e93bbe1da85a11cd2) (ReplayFast.packedGroup 6 0x5240a280550ffa00fc01d8758806f050c0a280f310ae00dc41c8149028605140798147049e1ba437881270e1100de15d8143028a03cc42b8149028e377c41c824f0dd21bc4090870e802b00dc0a28015031e016c0a4814301e6029c026802b108a37b402a40378286051407980a700b600540c78149009a009c404802b108a0e2c428401580b600dc0a1814501e6029c426814902320d1c7ba802b004e2114404834b107a00540658713070e36e44214015814e050c0a280f300b60aec1608107035604641a38f7500562114195884d06960d3c1a4814b006a00dc02e87f50292051c06586f30dd6005438640cb8232016c1a38f750056009c27f850b0749005614384d504d2042434886650cd219bc09180cb0029050627f82b50c7504660538143028a03cc2ae884c820f016c01a8037014e050c0a280f300ba052402a87010e0e1bbc1a3828709aa0504259826902121814332866f0d4a0494240816b10a1016e01b80a702860514079884d02920aec285850505821ff40d7819900b60de47cd870280b7050c0a280f3014e00dc16082bb035e21343fe819902921c0438381410c0a1bbc13484b300ba13540a386e7057e0ca424086a90cda041c04b80990dfe1c142db81fc806f029c0a1814501e60174426803700b6211408c802b005e1ff44048199096904661a382bb0a0a0d0c2a7862880b70d1c0a4814506523e6c02a818f009e009c25a8808806f050c0a280f3014e213402e8149006e063c0cc87fd08ee013201bc0a702860514079805d0a16141401b8119108a0de402d8243101111d60a4814508e904660a1814501e6029c26c8809031200bc0a481430231136602e84b580b2062201bc0a702860514079805d05760b0425a87fd035e00dc3a244b59eea11de013802b1012016c422446f8bee1502122c5f70a85061e23c8332815311bc41b405d814e050c0a280f300ba050405481870592091223ac02b009911be009883c848b141415d862b109a21442c08faf1095061e054814100ba050c0a280f3014e183c3088505057618ac2bf884d09fe05240a2850b056a214431e85811096146c2fb8541048a061c0c781990ffa35cc7ad8054848b2114426834b1a9a20f20c3c851108a142c0b581871012009c7b98859061a2202121c0270d8a3dca0c3c1430576142c28282c106f206bc3be416b87160cc2054c14100ba029c0a1814501e60aec2828f2f10a2153c05487a70ae209143c240a98286051407980a7109a01740a088510b02212c15d85051e5e153c054814905820ad41348243096605ac37e81870382015c70c8035007606bc3c1418782860aec160878d030e1e0c1f581aa82d72114426816b10a10916428884505820ad40e082451ee6009c7cd8d46848b0b0442688510b02212c28282bb0c56143c2bf84ff0286142c1cf8245061a3ddc2a081750b66206441b81ab107207ac0ca8778848b2114426877b1079090e4268851108a050c3de816b8ae215bc04341418a0a0aec314405d8576141402e86288243026440c405d824201740538143028a03cc428862d0aed048602e80a70286051407984ff02920aec285850505823cbc2c8854f0f461ec41d281210f1601bc0c38027035e1e02090c845029205140358331068e013c7cd405d814e050c0a280f30576142c28282c1056a0dfc02e8f2f0b2221442a787b90f7e15d4422878b0656070409087ac80bb142c160859106fe05240a186fb02821e2c03a805c828318b40da857910a1049e04b881882430de40138f728153050c0a2850b058202a42c88738823306d403740a98286051407980a7109a21442c0884b0db20aec28286290c563ebc39e8f2f0ae215bc2a780871089017602e8808814f050c0a281190152038406f8fab0e721b640a3871509fe0ad4090850f024e050431e85db1b7a177406187350e52029c41a88310b0220ba0a0c1210a1e051408c80a901c2050c06f8fab0e723e8415d85051e5e22dc45f85810a3e22d2093c2bb0a0a18aa090c2bb0a0a18ac0908145023202a407081490286037c3768fab0e720ecc0e486430db2051c38a8139057614143148599024e16cc2db873b0e6614641148455095e184432587650512091415641278a0a0aec3148121028a046405480e10292050c06f86ed1f561ce40e48643028e1c547d081390a160b0415a872704ca088c09387651e5e0a242a782ad1c62195436b85f10ae21c940e080570d8e00d41bc81af0e5e00fc3914127828a050c28282bb0c52166436c86110a31048608c80a901c205140a180df0db213fc15a84cf09a611dc23a84d10e6a1d940938730815305240a1850b058202a437b8121076616443d141218a160b042c881190e2e04847d384550272050c0a280a90e5612cc0b581410eca134c237414182321c5c0908fa708aa08a40b58143028a02a439584b302921bdc09c850b0582050427b8591048511be27b822902921bdc121cfa90367198c32b88a6828304640a180a9099e11dc23a84d10f3e1e6c0a186df09fe0ad4093c63d0c76176c2ec81270a9e1462093c4ff0a160e7c21788a2824305ac0a180a9023205140a081270242133c269879f050a1d920b5c14301521b7c7d081450576142c28282c10c8618fc3fc87a30eca16547d7862a824f050c05481190e2e142415f844f08a61e743cb81b3024e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d3a054c05d04523e7204bc14500f61d7c0a181490dea000c054801480f7000c04b810301b6092c03d40db8292050c001809701b61be400a81450c86090c2b285670f56015401e87f0820705240a18003012e036c37c8015028a07140e484070e4501ee0a18003012e036c134871d0272051415d850500f613bc224844f08aa114c3db87b500ba1ea414286450eca38c42e886050b62189a03dc1430006025c06d871d00f6087c11482230f2a01743c881018ba6033e00a8509057614146ed85b31f0a189a03dc1490286000c04b80db0df209a438e81390c8e0ab435c86610506033c3c4807b02061a3c08080d28207000c04b80db02861ddc3d480150aa6142c16081030b0e090c29e85928207015c0a18003012e036c370801509fe051428582b5071e1ebc1d382ed05de1edc26b876501ff049c31d407b8272025c13480cf0c8e19240a481430006036c37c8015028a01ec01d803d0e4615ac3b340cf8292050c001809701b61be400a814501530eb41d987670aca090a04bc1470e3e02a402e84550c82040c07f81490e22050c3d080030272025c3f381c907660414067409782861e843718003002a13fc0a2850b05820ad404b82950eca164c31d8dd70c79042e2ce8d52812f051c38f80a900ba1154081809701fe052438880150272142c160810b0a4e164a085c6410be61b2c2b38e31038a1f22054c103012e03fc0a48711028e000c00a85530a120afc09c828d01521fdc3018527096a1f9c6be80be8153000c146810301fe052438881470e3e050c3d080150272051430b81410eca18fc05487e7019e113c2d887e48207051c38f8229044601743e785b3028e1c7c114805d043e00dc37180150a120aec28285cd0c4d025e0a3871f0dc6005428482bb0a0a168c3138097043e08a401b85cd00b9025e15d85a3028e1c7c15f8103012e042a081c1490e22040c3e481c501fe051c38f8003027209ac27a84f108aa372c02e866b051a0ab2135c1490e22040c3e4803b038a051c38f826b09e63692135c1490e22051c38f81030f9200ec07f865a8207168c081410b83fa1f3a081c0ff02921c440a3871f002a159c2b587e70fc200f425b81030cd2042c13580970f9d09ae15f82bb03f9040e0a487110766072400a855309fe142c324869d0d721b1c1aa858700ae0e2c19483a50fc503fe001801505520aac136810304d603fc3e487cf0ace1f9c0a487110766051c38f80150aa6142403f8da50caa113c22a86bd0fca01742c485271f1912d60e483b31a9111de0a281490dea1d7c0018015038a07243a384078ace090a1fac3b30d5e36321a7c3ad007a1a3434d83548133050c00180150c2e0d2404e80dd09661c5c2d185b10b661e743c7844f0132088c1a7409d80060d2438b80150c2e168c0a285b10b661d6c3a684af089e088c04e834f905611f41fa86a30cc6034a1a4c0150c2e000c0a1814501be03840a087650c0e050c0a381450e2a16c42d987330e4e027441541f5828605140018737050e1c742d18139048e09442d885b30ed21d3c111809d0d0e19e40fa4243828605143b780db0f7104860a181450e82036c3bb40a98152142415f86010292051c29d80bf8a720092054c50b058217dc2c9405d800601743f440a78a120afc15d85050132025c0fe84090f9901760a181451f4500de0018143028a1f6c3c980dd0ea1000e00a8143028a03cc05f87fd006e152c02e800302423e1442880a7108a185c1a48242800705240a280030151090e15a82bb057e0b04423859d10a6152c1a7824308ee20dc41c81ed080e16b223bc149028a14640d28521009a210c20d8f6a8487152c2ce88510a321484121434f8bb614621a4c0c9082210bc121cd231085017600a80370a9613fc15a805d0b423cd2090c149028a0004054c04d0ad6013a02ec2bf002a00dc30b8143028a03cc42a885305760b0415a884700ba02a4416841d069d02a60a1814501e602fc3fe801502920284090804d009e06941b780a8824300047b5411980560d0a02ec50909fe10f40a1814501e6005405f87fd00ba0dbc6dc40bf8286051407980bf006e04642858505006a0dd416282430b42167400a86170a220ad415d82bf0582211c42a85090bfe048442988850a1614141ba82fb08ed048641c850b0a0a0dd442982bf0576104420c88431d520bdc4258d6f103207f42f587d28233050c0a280f3017e211400a80370c2e1424282811906921684090840905bd11de2e3884b061a3da2203c3f1103104860a1814501e6048208cc8530a12141416282cb107a101c1a681190dc90d2601b80150a96185427f82b50c7a00dc00a854b024502fe0a1814501e6005401b86170a960b241a48343000202fc30a812309fe0ad431e40bf8a1213fc15f81490286051415d82c1056a051c2d0859d1072211c42a80bf017a20b4220820b083a1f743a9803d0e1502fe15a82bb057e0b0442388530286051c10d80bf08220d3e72c88188693050c0a280f3002a0d7c0904243802a152c30a84ff056a39bc093c54b1cbd048e29185188243003441e411987e62062084c2c1056a070201bc143028a03cc01b8838820f18bc2e44037828605140798857006e016a065c54d014f00ac1b3834280b7093c0c54037828605140798857049e00dc00a805b00721ff41b7805d907a004440c405b831e) (ReplayFast.packedGroup 6 0xdc38b822908aa19043cc856500bb050c0a486f702721e8c7d48098807f050c0a28003002a016439584d502921bc401b8717045211543208139007e01ec3b0805d038a159c3a1405d828a04e438b81490de2050c39584d500f61d84052805c80f707241d9805c807f051400180150076185c02c8717095e11c43ad85b70e9a026c415403b806e000c02c8717045211543208015029204e40a2807b09aa0374378803b0ec207241d9803f0e860174258856b0eb100fe00a800300b200fc03d80dd028a12c43ac84af0eb60524378803b0ec20ecc0e480370e2e08a422a855300fa045c068865f0c9200e403f407d8292051437883b303921424282807d0caa1af46c68529081e0b5c3ab403f8292051402c800300f60374378803b0ec20ecc0e484d5006e1c5c11484550c8204e402e403b828a0164001807b01ba135401b871708aa190400a8139015200ec27b86570ace1d0c04e8149028a1bc40e2803f00fd00ee02c800300f603740a280a30e7e052437883b10eae14f401d40a3802a000c02c80dd015205240a286f109aa00dc38b822908aa190409c80a3014d02a60a284b10139029e0e3805d80ba13dc32b807c814b05240a286f101470eb404ec5650eb101ee00a814902861bdc053814300f61dd40a486f7006e01640018015014a1c5c0a181490dee071c0a2872b0dbe08a422a855309fe0aec28282b503661afc313860f013a1e8c01d8d530a3618f204ec52b1b1901ee0a186df02921bdc0018015028a142c160807b1f52071439185690f320eb404e80a30b2501ee0a181490dee005403d80a7813a02961d683b30f3215943d1409d800601640a181450eca134c39584b3006e1c5c32080150a1213fc15f82bb0a0a0ad40a386270a963e1430a85a1014e04fc050821b088234a204bc3b1012d01ee02c8143028a1cac25986df02921bdc01b80030e2e08a422a8641002a154c09c807b013a149c05183f50f45028e27f82b50a6a03fa04ec143028a1cac0a486f70a160b0404e85930f45027609c80998766025e0d984f680f7050c36f8059002a13fc15a84cf0f3e18f431d85db024d00ee28582c10b2500de02c8003002a154c28482bf0292050c09c8145028e01ec06e84b301be1bdc38d87a50076026411d86031afa1e5c29380970f463ea422986431b1a1af4141864b043e134c1138036813301ec001805901be03740a180990f4900ee02c800300f603740a180df0f4a1dd404c800300b201ec06f814301ba052437b81c70f4a00542a98509057e05143018097013a01fc01d803d0e4615ac3cc409d8286052437b82bf0a12180c04b8527028e1c6c0e385050ca2195432e86930d7a17d42c4879d0f4614e43cb84531b2d025e1d983b10f4614e43cb407b80b2000c00a85530a120afc0a48145012e0274301807b01461c5c37880a9014a0ecc1d887610a721d5a052c149028a1bc439f81c7014a01f2054c149028a1bc439f81c7044a050c39582bf0a12180c293855302720aec08b811d01521d843218d8d096a1af435f86610cee03340b6814b03e2080c3a640a98292051c05f40a582920514378873f038e0afc28486030a4e051c32a86bd0b1202fc3b040a3857e142402c809d0c06149c0018149028605140a380e10e42028c05f87388147050c0a3814500060164070871502921bb40e38225002a154c1d98d8d0d7a1afc32a867700fe002c0b6407b8006016404b82bf0a1202743018527002a154c03d823b014a05240a287170de21d840518756814b0afc2848059013a180c2938003002a154c0a48143028a051c07086ed0e2a1ce439680a383920ecc6c684530d7a195434b807f001a0c1a04bc143028a3e9c070873a80f7016428482bf028a01ec3b1809d1af901ee02c80030a120afc0a1814501c21cec1a48d7c80b301ec23b805880bb045c08f8da101a101660a1814500f61cdc0a3871902921bd43af86dd00060054051811700b21d2c08180a5055209943a780cf00ba11540688015028a01ec36e80a302861cdc0a486f500b21d2c081875f014a09943a780cf00ba000c13387470ace090c3b280a9023e025c14385530cb2197c36786b9020216242958120814b050c0a28003002a01ec36e80a30e6e052437a80590e96040c3b2863f0152047c08b875f050e051c38c8509057e04e4052805d01b61a146d386cf0cba18d406885bb089e17fc2d88768820713fc15a8eb301fd04060a286350b7e05643aa40a9828a01ec0a187370146000c08b875f050e051c38c81390576141430282470c4e05043b2863f03ea0174052c45504521a22051c097028a01ec3af800302861cdc14381470e32052437a8139057614140518605048e189c0a087650c7e07d405440a3812e051403d875f02861cdc14381490dea005428482bf027201f432a80a5014601742ff80db1bb6185c3a787f904ca0ab2051c145029201ec37a809702861cdc0a38719057e0ad422180a10146086c3aa40a5828a052403d86f5012e01f432786cf0caa1d7c0a18737050e051c38c80030b76040402e84430146029408d87550ed618d42ef87648203051403d875f02861cdc14386dd002a04e406d8103055a099c13287470e9e158406785cb0201040e0a2807b0dba000c00a81430c7e1fe43b2854b0c1e04062e7851881b7051c0a2807b0e32087c11187550202)) (q (ReplayFast.packedGroup 6 0x2a32069c0d901a51a1e0078a3c8bbb1774049809115b11a165428091147519e60498a528cef003c54a46758cea024c0488ad68ceb2dcc0478af48ce72fcc0488aee8ce3023c5bd466f95de023c5b6466d8126023c58d466b947a024454b4669811e28f22fac5f501222b9a332cb9701222b6a330c0d90129197e20d86b28cbb0454713465b956a024c52c4659947202445384657958602445234655812629c2328cac30126297a2f9c5f301260244571464f9842024457c464b9842024c5bb45db8c96176c0488a368c97036404985da8c9329640478a408c8f004c00689248c8b004400688dc8c87004c2c94641801a242231fc01114dd18ee0068bd28c6b0034307462b801229c2307c01111d117d65a6808f177517ce5a4808f176d17c600788e88bbb2c240478b868bb7290c0478a5a8bb323a404888da8ba713ac09945d1801229fa2e7c00b0b9b003c47045c78016171a2e5c5bf1241172600589348b7f002c2df45c7801e238a203c013080d16fe0048a6a8b7b16f40068009153516f64a8801111d916ce2d9800d00122a8a2d9c959002223d22d6c47d0b2b09443054593801a004446f458991b6023c46e458783d623c22c2c3f11e8115d65b68571801e29522b3c45f08c638ba2b2c01317c915860b988908a8313d45ef453f953e003c5fd453b802639c229cc013002229e229acef317e514ae25083448a53003c54d4527802613d60078a7e89e72a6c2748a5489e30fec1ee44ef836a00f2274c195099d13665d1824d18b1135e24a83a689ab020400e44d39476023c52944cf849a062a265ca39011e294210fca4b011e298a069c0a11ab502c605580b1043e034a25ecb75011e2bda25bca5f011e291a25aca45011e2972259ca49011e2982258cb8d011e2c3a256cafb011e2de2255c1eb03c511de1288d3888e30c8416c446f8026325a233cf07180511560078aa488a7003c55a444f80262a52224c0811c5e01fe03f8020888713e4281839e881b0eb400e440b854604ca203c01114710fd620d82e88763004c1d8407d80fa271a0e4c1c90767271c1d8c00f131d0eb606b846700410e3e20880cc86cb0bec20880a686b700ac101850d07220d021aac39704050d3e0a2814900990d2622b840e82f30acc15e817910750cae0bf808b064a0082101c35b04050c1e2f5888a85c7082c0f142ad849a34e2155c34b10810aa61a28f831dd90a561088f1d02c50a3614c8164851313e427d840e850f140c283840e850b05ec0b1413189c204c2141c9b9137e0e144db422f845e035a136c34704d7013c13e8050834f108418a80a6833f069c0cf82c284d309340f242679f0613a41d34265897213041a142638122261a125c2eb048f0dfc7068344848b126c06e8eef0689090e21d82f684771034280840a845b106c12a422993be0d2c4f2422780262732112cd371315088e2d58411040a17a42f2420386ca14320fac25103c907c678783448393004c03e41c78056126c06e80cb06ca3dea0e2c9c90367003c4c8416d80523b720a0c02b1f3104fe0b98f3682730c2478541279b9e0d0202ec3b500b904861168e8e823f0d7c7bc411d8a3611ba08dc51b048904162a68f88820700bc7b741018122358207fc02b1ef903860158f3c816b08bc05a40df8a36098a06ec54f1d85036e0cc818881a3153c746404b84fa012a067c02f1ee1033629282f8817f14742c240a9854e3d5a053c52505ed029622d8eac814708f474e409d898e3a8204dc4cb1bc90266235841107c9025e003801f011e01fe11c80d680fb00444c5407b858e353a02ec3b705b5016625684f9095500fe20f82e8807b148c10c8164807712f43134037834a054a00ac50f06ae0b6c1db83408007050c0a28003007e1d9402c803b01c2037c00a8037099e1cd401e86d9024e050201ec4ff056a176c31e4037800600ec1258143028a000c01f8765006e016401d80df028e038438a822908aa052437686d90c8200542a9850909fe04e428582b500ba01ec3918267007a12c4257872f0e66159439c84b50a4e14a4396863b0c7a0b5c0938521064d00f609c803d09ed01ee0a2814902861bb409c807b09ee0eb41d9872f0ad21ce203dc143028a12c42b5872e80bb000c0a2814300b200ec0708139006e190406f81490dda051c38a822900ba1c8c01f87650db2005427f82b50ac218ec31e860f0245017613381c51c6100fe01d828900b2134c30380370006037c0a18147028a038438a822902921bb432080150aa6142409c850b007e12c4257872f0e6615942b587390e46072413384b51c62149c29486d70e5a17c431a82d70ade16f4193873105da1cd201fc0150006016401d80df01c200f414484d30c0e00dc0a18147028a1c5411484550c820afc09c82b50d1613dc36786630c6a16ec2df872901a2028410d403d828a05240a186ed075a0ecc39785650e7100ee01b864100b2000c00a8149028604e40a2871708aa08a401d8617007e037425986f702821d94269803d012e01740e285670e4500f602c8143028a000c00a803b0c2e00fc06e86df02821d9426981490dee12cc2d180370e2e1154320855302721e5c03d8347075a00f41a7864b08fe11ec19586c9100622c43cd8f5900aa166c17185610a320bbc450407b80b2000c01f80dd0286051400a803b0c2e05043b284d30966) (ReplayFast.packedGroup 6 0x2cb40478ba88e4b004438e80d3000a1ae42a78f4507d20ccc16887308e3b00443a480110e4a001435c854f1e8a1c741688a8e8e931c741698a828e8b002449b471d8022392435c871d0a9e152c1698a6f09d22ada38ec71d05a2004c35c8e49000a3d1453d4723840a057a38ec3330e45034e00883330e8a1c7406980110026003435c8333154a29b43a48ab114da23941ad873715551d263a4874b8a1e37da069c71d01a51cce2a7874881a7004406946c98a9e1b22295c54f0a55034e35c854f01a60ccc3a48ab1083a082c35c83330d6a2abc2cc8ab11c861cca3a4c0051e891d1e0bf81628e87227c6068f3b19dd1cbe28f8cee8e53146c6aa46b98e521d0c39780110d711cbe38e83330e5e1d0e394833300221d0c26987458e3a2a023a1c729002600443a184cb05d3093c6f342d188320ba416883cc8e87004400987290666093c38e8a6d0e421cca3a0cb6f011e2bc239fcb2f011e2eaa39ecb31011e2eb239dc15502ae05c40d04739842e06fc0b243ad875a135239bc1a51b751cd617d83f48e671cc45408ed115611cc652b808f147d1ca6394873100222a42398c729002600447248a7c8e5f0044559472d88d6032a394c7250e52004c0088a691c0610643908a8e8e53004c394872b87de3d52394c25108fa37d435f8e490a4629ea393c01115011c96199801115020ccc00887238026392453647218a4637da38fc51f16bd048e2cb81228e3b106c1e682d107e91c6e20d8d2285a711ec16983ce8e2f0e1470e471388fa3382199c3c70e250b4e16983328e2b165c2fb86ae8e270384383c0110a4a004c6fb8a6881c30044292801301c237dc35f8706854f0a9c31e446d86ce15b2070c0110a4a1c4c6db80e1002602c453a8a7b0416107453b846d0e2a041c53e4715800a155a236c2cd08d91c4e00885251b6e1afc00984ca8d731ae45274711831e15b2387c1171cc519865e7808f16b503860088711014219840708521002637dc38340e18e22028404a852100261c54006870f0e26109438c81490ff6038440e47138a42004c002870f0a32167438d87130e3a0dfc79487168e3b367417c471b8a42004c002870f0a32165c1668df71cd91c6629080010e320bd417c8345068210d46f1471987220e5c286836309160d0a387c0130a421c5408587130a9a148438787179bee29ba387c52108f21c3a38ac0b11bee29d2357c5210d5d1c4603680130022198438847139bee29f2388c5211bee132a387ce650bd9042e002810a80db1484047806c8e1b004425b40b1802602c2385c2531c0d1be6565809314cd1b66562809314c11b16564809314c91ae60478a668cc71ae42f0411d8bee04742a381db1c8119762dc827b03f517e6181854288e700344c243f79722023c58940b18a4a02c21f4ca65011e2932103c5e907ed02c60088df714d21afc1038df701620b3400284cb14d20fa41278a7d0a9e0fac28c8a7b0b3211b67368e2a87d337dc36c8a688793153c1a240b19bee02c21c1c3c70cc102c60088a770162004453784cb06961b14103432d9602023c5bf40b1802229bc1a580b102d6262a058c20706960cb42fc846d08e60f241f480011036207c752837f070613dc331800d0162197446f4695962a023c5c943eb8a9e3552103c6950df20fac28e820687d7004437c86950e162b0441283ea8e171be434a8553183e1c2618c817f02c2151401083c506051c1e32a8b728e0b11fc19947038176058a2c8c3110b21080e101850d09160cfa37cc5250df2004434a8a73104e3c8c6da81731b76058c0aa81cb053a3d7c161470187b214621f5c3eb02ea3ce237fcf5f11251abe2f285e10d5e0be237cc3191f291a5634a86ff0a4a05cc37c46ff8d2a1bf60088be50caa2dcc35ec5250d7d1a5600886fd0a4a1af454581730d291af629280910b021af40b9815502c605847af89828dfb0044292809314a21afc53446f982aa054c0b181610d2a3d7c14e86f88df707e40ab46f990f6224a1aac1670bd214ba061c54f06a901b6061803d00da3a5c27581348def3a9c2dc469582aa1a540b146f5841618c2379c54f1c351af62cf842f0d791bc66dd8db503963a42377ca3f01222a9a376c6ed011e02445d346ed95ba024c59546eb83de302a0f9c1f31d2901b674b80c300da00f2152c2a51e3d19c63388afc8dd3004c53a46e784220a1236cc18d03ce06d436c46e5958a024452440c3843210ec12181630036030a370c26f03f91b7e00689268dbb066449846db849a37c236cc2051e311b5e72b8ee88dab143436683ff07b90e761ce83950a191b3e21a839d05f11b2e25080ca812f025c01046c989420d0a35ec2f70d7a0be2363c00d11810d6e1e3814e86ab0d5424a848906b502a605480f28bf30f3420885f88d8b11ec1964355868a0d541a14425884a1b0618b82f68d4717ac20e888a819f3cb41cc80cf0d4507c606781f08d7f093435f46ad868a1ab41a046bf899e2f0c0c646bd85f60dfc29685770bd218b42f046b98bca1abe1508f1e8d5b0cdc77e8f0f01991aae10581068d530c54352c42505ed1a8e795834483e33cb41cc8efd03e20332342c0110d091a86581809118991a76586809118f51a6e0098a3c8d2f00442e5469380222db22c6c58f0b1a07740ed80208d232c1c0488c6a8d1f2c1c0478b848d1708c43014689801e))) (q (q (ReplayFast.packedGroup 6 0xb6a3acc59b0e7710040014713859616846a947118632008237fcbbf049e2e1a378c54f019d000e00183e08dab0004039400380061d72366c0030dfd1ab600187128d4f000c3b042a980060aa233ec0030ec519b6001877c8ad3000c3af456380061e422a2c0030e75080e00182028a1b000c36a450b80061bc2284c0030d591416001866c873b000c1ce40c38006030a122c0030489067e001819e89ff000c7c54141800605020d0c003034112960018f4e88eb000c33e42dd80060b7209cc0030271049e001812688c3000c44943a1800639d21bac0031d450d3e00186cc865f000c73d42f380063742177c0031acd0b0e0018d7e8583000c28642bf80060b0a15dc30906ae0b6a15ac003005e0bcc3b1834484bb000c1cb86a6846f0d7c16f422f8e8e3c0c059822e841f054c0aa82db1ad215a42a285490a3611842da82370bfd06a61c681bb1f1e06242bf8710828f00bc08f410180060244187843105e60bdc28881471ad2040473483b507f21d620b6c2c5024505262a58f44828f0bbc16d41458b420f720a1c3851c09015621780cc808f0f5c16f4003800605240a28147008e370c02a83471e0a06a46d7820f0002009c1d0816d08d6050c197420f808e000c0a281491b8601541b7850883533c1400181450292011c6e181a8808f3c14023800b0949011e15f82bb05820ad41a787fe8007000c107878704ba142c282804708ea0df2023c003041e0d9c27f400385761414285820f06ea1e1c023802906e6000c15f85631eba185c0fe47879042003c782885a8a133c14501420f8292051410787870a1237044004509841e14223c3c20f00aa1e1a107c797041e01560a4814500a91e5e0068149028a370400887fa8f0f1424400471d8326133a27fc4ff001a1426004882089ff083c40044a5801e1fea1a7c0091039011e0a48145069e011c02741098326062a02ac10900a90e86402800f101506a6411800f10c5056e1af82da82133c1408441438286225438e889882870e1c1c688a882130aec16081ab03521e5c2b18149028a013c01382c50052000c2a58799094a14640848e8505f6142427f82bf0286142c0a3830f064600741d0852302b6180405e86170f3622944258811116620bc0dd871d0f0d1e6e29184ff0a160e840a1879b1152204c44c88bd106a214445d83870bd6045c3d9479b9eca148c27f850b074204243cd879d071a1c7444a479d8a460b9c44e889f037617ac3e5479b89fe142c1d0880f101a205c40388150e3a17ac20f87ee8f3305240a28001009d1c761c2838b1019129600184ff0a0a1684252816c8ac7158c38e400389fe141425480028f2f097416082bb035606a41b7871d90b6003c410456380261c7212ec047041f004400687fa8007000c15d82b504b9011e782804705760b040d58367041d011e16683470a161414194837306ea06942b180470f2e004c3cc84ff0292050c285839f00e105b628484ff02860aec28582b5000605b412d4797858e01ec00380d30f2e004c433479785760ad43cb479990de05ac405479781260f6c12d8002841f004c431413d841e04f23cac4c108111e4e27184408f2307340b282a305851e263c480d68f1f3cc401241cd82c607340b2478d82ee06f40b0478988ba118c1f0422f88c608ba3c2c253049e2daa389c4570d4f130c286468d89022e943898cd489031204675847f174d120623d847917650f161648d8e81d31a34353848081cf03a4073800683bb0f140ee41818302054a1c4c1d307111e0e26284088f0309e4089477f84f23c921ffc3ff0ed51df61158d748ef708640b147798ef22dfc5b9847916e11de66af847f08fa30423bbc4bb066e12a23bac23501791dc6148844108b20bd23b7c5010889174e03785d300e50446262811083bb0774046476b8b360f8a3b4c56d0ecf09fc6ee47658b3610041f042a98a22143c1a183e307ca130422b82a88ec712e422b84db0a191d763ae8d688ec33e0c6bf83448ebf3c3c1ae8dd106891d7616f8f0f07c51d6626e850c8ea70d8416d4719805600c448446f38a3a1484618469988221a6208ec51b0239080e01482028dab153438c466d8b421b520bcc51f02f114fe16486f28a7314e429f46658cda1992122c54f0489071e2d081c6827f0af409f47398a461ce2212c52108491aa628e86a88b7f00342df411f8a9a047a364c0310d9114ae018852a84871484121406180c211ac11f811501f1197e7248759045a1d743ac87530026197c609475d8eb208b4164875301a600340088007005623aa3acc6bd0eb11d6e1638d268eb31d643ad82d302e609347688cdf0a4622423adc75900260b4c6004759801a0b243ad802b049a1d644b4854f1e8a3b444b3475981a612d4006875b0056232c08b824d0eb11d6e06982c9000d0fae16483ea8eb311f407247578b32152c03d47558632151a3a9c7250e8d1d4628f80bf1d9e0c640bf84e30a8e116c220474f8592147c3a6c54f1ae51d1e28f87468e4b0814697471d8022207235cc3ef07da2aea067c02f019d12d61648da286670e6417c41f1805e07c2069c011096a0ccc392871d01a619241f484191a4612ca25ac6b906661c9438e80d30022192425984b50e530e1441f46b9800a1ae439480d30e3a1c9419986b90a96004432484b3055612da199c71d01a60ccc00887308e93) (ReplayFast.packedGroup 6 0x7bc3e881e50c0e08fc04d80a90fa91d36069841d1cb22fec3a686ab17fd1e660698799158e2fec5fa8bf90a3a1d345ff8ad30732271c591c2531be1047628e874d000a36f42a6811c95a7034c28e874d17fe0be4565c4111c052b1e763879901a62b1c5fd8bf50a3a1d347aa8bfe8e9b00143a64ac786362b2c18d8799185e08bc5604ac58a9e392a3cccac50f320c6c563479981a62f7c069879895973d546194ac794e607bc5f34ac581a62b145ef8ee714d52b1618d8be7063607d4619854f02822b06494800914e52a66185842105ed29e6129860a94970024491422384463962522c00f1501134e00784d29487003c54846a586161a92501c00f131927de0078aca9373003c545498784723d824c1c983190611fc635498388f611f463b4951951600244a0494f8bd6170a4a1c2b3043524760f182050daf05940b181b502ce1b5c6b548ed801e2902475c00f15792346563809314c517d62fa808f01262d3245fc00f149522f60078aaa917707b40f182051d36385245bc19500b509c613880f2916b2e6c0478b1e91672c940478ba0916311ec78648a9832a3afa453c1991059229600c80729147003c55048a1953200244a7489f868e3a0244ec00f153122660078aa2912b120c16040a9811e02a23fcc1bd04261fe2449c2190189221629285f79d5e0c3c44085f705e9220602e8ec490ff149416a422f805608ba09bc093026d1fa611587e8856b0e6415a487d90c6055a43dc09307891f062d087c08fb7001428c47b589761f6a276c45f0f690a9e27682a68d9f148436745e38bca13942f145fb9d0a0dbc0d280371eba14f46ab88628a87147c0be85fb0a8521be0d681d31dd5219e7a5881e90c73d3416f467d902a19f23bbc0eb01fd0cde25d84dd066e128c049877690b709340c648399072064c0ca88d090b330d460a8385180d1a5e007869690af11641e182c090ab003449646eb8dd631946e48be090a7003c5694851832a249a3cbc79703260654476484d98ce106c640484b80263262375c6eb03d607b455746eb8dd629b21b4c31d06d20b6a423caed001e28ea422c00f151d210e1a780c8907b1264160446185321182249c4dd073d098e4d1801104c5085e40484930581084e10b8213057d20ee2a7849b067920e6462819913a120de4878965126e0ab4491483586be056c22f82de90630e2c7698f0c8b0f161c0f781ed11bd20be2fb82f68f3f10bc1cb85210f3e0bda416c351048120ae2cf83e4904f366c76a83231b2a1adc0c28049004a209611a8828904706ec3f845d3804e02042e94821858e0384003481f8a4a058240ec49701fd083e0c28323041d04de24e80311a8a0cfc28a839707220f8c1f2813708ae1314160440b82720b7a0d4c54d06be06a2039c071081601ca40dc0010eb10a5e14b8a4b16460fbc5a64297852e290c1f98b1a87db2bf457681ef14710a5e1f883ed14790a362898297051920665388ac703da2a122c3c92f0b0e250a40bc4790c19157e263855f0c51205627e8507087d204e1a38e3290230d5c160422f8a9e2ed43a98d41076e08ba407c33d0cfa0be23b5c4010ed510560a3802f09fe0e4c20a480d85fa00fa405c02f048920261f283e3100f10a4402c3fd058112fe02784bf00a118de0db80930c6e1b222dcc5110b7110d6290843490070edc1e1807090030e4c1a0479385ee1e4c17a40c18122108c06a80c0822709cc08947ff80560d841a147038a4a1c0c05347fd89820b02392c7250f991fee28887aa8ff3148c39c81cd057d1fde0df8f428feb11fc69847f389b612a20efc38703bd1fc61c68d6a8fdf06840c082be8fd3086c15781fc8fcf27dc4fe89f106b627ca3f2c38b1ad51f8e5a78b39029e2d223f0c009152501160bf80448fbf0afc1978e76807300e402f47dd8a4210bc25cc3e507c20be47c384dd09723d4c160466d857e129413d8156818700ac061426f84de19b23edc4dd076a0b022c8c51d0a8e16442a145f789c60dd218dcedb1daa36e405f84570982138c18d82c085db0c3428e842f05ed04762fb85970a36198c176811c8fa700ac12247bb86c236e2117c54f09fe0b5c24a8342808b147c0b082c506463b546cd822f00420efc0038063008a1eea3e7c1bd02bd18de24e836106ae0d7401883f905821f3c27384eb0c6d1f3e07c80f104e61322366c0cb0aaa13741b3815b00ba0b7c22f8d6d058114ce2f5853282bb057436647cd8a4a058a16ecefd014e0ed416e47cb8a9e166403d4135843200f409a80c48d832e94015890e826f03c409b80f6884f109c36047c985f23e1c16147c189360f8a3b1c54f0ec51efe15782b903811ef66b881cb055e07023ddc1cf01191ee626e83a48f6f07ac0f78b7a8a7b076c29e83c08537093c6524137853604da3dac4c108d30ef4160427d804e38b413e804e847b11a411e85fe8f671ec4603819912451ec60ca819312c11ebe2cf842b07c91eb629287ab82c2058c0aa81530d9b0a7436647a9882a0414177815a8f4f0fe416047a585de0d0a3d0c361024d1e7e232879d876e0b0221ac43505f11e6e1b782de8f3307bc535479794ea066446f47919cda2fcc61283f314e11e1e126824f16fd1df60078a668ec712241a14761802631423afc75f128e093448e475f84a6093c48545798b0215e23aec17702f60afa18dc3b50636)) (q (ReplayFast.packedGroup 6 0x1da64db8d27121d13ae00988b885eb0bd417b443b815a2e2a1eccb7d001e299209ac0ad16ed01ae78c806d1d2e10ec3b4800700d613ac09a42dd85ba0b6a1bac81507b20dd23d3c36f1981184e40f87cd036a08146fc8107071f0dfc1c745c582ce207c3e681b5040a171226fc3e71119008e01180d50f290f56291859f059602446ac82191056179c28c84df0c260f522e0c6b71daa20940c28d9b0646083c4138dd30f4e0efc01240c18122081406080c50bfa1f5c2e082a70fb1296652c8b710cce07a40f18b8496e3081452c81731b7636040af446182e636ec230815e8f6b1bdc20b8a990f6a0be2319c42908421004408863305810bd669882f494b32dc40078a588fbb167c3ee411b82c20c0c08d4d7384321d1a6b7ce7d14a1359e2c18b788e33003438c43ff890a0ffa6b0c38b1d49122624a84891abf35a4569c32115a5356e20b834710811bf609d86fd0eba001c15f815f046a018a6aac51316da002c693890c9a9f118c22f801e8d4f16841be837908020fe42a786a71ef51ff61da87fc82ef02240bb801c80ff01fc00f4d4d80262a826a4c90512c6107c4c24d47870a1a0206bc50701ad34c6210839c9a5700343af4d29832a064c49f4d258aca313268cc36f1d75294e0078a5299d70c841854bd199d6093c1268bd099d732341298b8a8d17034c05880e118f51a0e12086831dd117862f0868b0bcd33562018d408ed310ec062456d81263dfc6a2403b8a9a041401d856c897b0edc16143938a9a1da2185c393097909fe303813a807709fc01d430986160c2264cc06f09d60e7a2c7c15b0b1d04de018849d1a8a0cfc692813696bf00ac3d44b3987fa0d8c160834309b600041f2447187f211c23e4c5210b3e1f242f0430b87f20c2c16c430986120aec5af839716710c26403850f05be0fe41fe82db06120b041cb82f885af167c29083b507ba0b5c41747a789821e9a314c34f0289180613d8601056e18a213dc27b0b7130c65598a5704a22a02616cc2d049a094c6344c2d9706093c5d9427b84f618a25e1ca1d04ef09dc0d746f78802166c1ee43df87ca0f7c2cd82888dc3055c0c186e08abf157c15b827b0ded15260eb8548900b115c4024ba58b02257a403c42908420d64403830905b5201e214842106b2201c16f4b5f85760d8c19e4851833221420e9c1d31c8d28e6179875290af024c51c4137873204da41dc02f00e6215c17a4811898e105a234c401082e05a42348d688c670c246b442758c6609d23cec35907fa20ec3ce82da8ad30e9c41d43919036105c2b48eaa86b30d74408411d86b2153408e834107220d8a5a7cc590c5e314a5a6c51d0e25162e28e858b1b99136e26d84e306792006017880096732b3416040e9895e03a2569c31d05810dae1b58acc958f1684160834f085a0f92560c3e7000529ee1c682e69497094c704457f8afe355a25cc525097128e6018849d05511b7e00986de929b003448548db8332133a44ac00d11ed0d8e247889486b30d8c1ac82c089b31364440c253049e2e0241ac8db001628e23fcc0091541183e3078009001a2a5a307c60f129905be0b78171057d07e60b781710a8a07e415f427d810209f220ac02f06be20d408282df1ada105420445338a660d9470847d5869615723e8c92f032a25f23cacd690f2a0b6a34ac9830d2a2e1c23c868e829b05340f247cf82a6063c02d47a597c62dc4608865f15e51e7e132845f05811e66009894a8e9b004c4a441cf801e2392031c023003a018c0e78dd48e2b106470146fd82ee1f3a374c387075108860188093048904f6110813c85330044374428185321efc12d4017802e02f2024c049050110fe014803d0ff204a473b43d988b210fa1ebc75d02c10c561648d18853f34d4027411d9f060d0c1b182c081370a7c1ec850f0002005404d875306c22ed430387a481370c5408e832301350c5628f8a7281370f5c6b483e701360c5428f8523111a30c2379ca4b14d91abe53486a98012247a303c0011a821d4c5da850d84ca117c25ec39b05810f5e14f83d907ae147c60f43d98a3e2fd21ebc50f00020f646a0836107ae0d0a1ecc51f15810c5628f8c04853f147c729423b802229ea054c0d317c9026e292823b013602a414f8c1f17ce024457b820b01262dd429f8d9f18650a7e1ec8091053e153418a80b10c962fa47608af8862b0f64049867317be3b045b6429f8a3a0f640028314847702a404d86f304760a7c1ecc6fd17e50a7e002829f062b14641ec8eda853f153414f8bfd016230e214fc54d0a7e024c2178715053e02c45ef8b6d14d63b9c5fd429f94ea192c5f48ee7186d08ee37980a9013600145fa8c1f186202c42cf8c2b0a9a1462054c09b000a0c6c60f80a90de630c429f859f085e146435782f906722b343cf40a98636026c60f809115ee024c5ba8be7015214fc619814184a23b42054c31b028229ca04dc09b063629cc05481418a1e050408ec009125102a604d831b0f3229cc5f384bd0152107472c8c2f185a2b143558c328153026c18d86f318622204054830f105d02a6352800105ea10d409c82c11ada0cfa04dc79901a62fd45fc8b6d0cde14745358bdf01360a7c18883150e9a2ff421a80090406248204dc0d317be29ac28e8bf9078e0e641c883970e9a2ff41f586a9023a2ffc28682c117f639b40ff823b0916) (ReplayFast.packedGroup 6 0xb6a282c5051be60d845da82ef023114160158df31a822ed400a850c89e3126c2a780c3038e032c08c84fb0cb90bc6288849b09e2153c1a28f8305e20e5c28244f1884213c21c8c3910ded197631e82af1aa117c63fe84450c5115a673485688b87002c2f8451780161d3221dc00b12c907ce0f982c314b204d421d85970ef907ce52c813500d601440f98517176612046168e06858701ac6bf428f8a462f520f9c5230a4a2ec209ac28f03e6014452c85c3026a197438d80d30586148c1f4c5ef001e0fa2161c86505851976291865c826b170c0f9806b00a219d428b8b830a46003c5d8873104161074768823f026919d62928ba68b8707cc035805116e6034c292852316da2dbc2f78b7c8b530d1c12042d78a4a2eb20f9c1f3051f36345bc41f388762964147851700a20b5c0f9872910ca0b0c77b8523138604ec61842c38a462e820f9ca59051e10ec28b82d700d6014428981f3172e3bdc16141f3870a111c34081f285af2964028806b05ae148c5d880ad1756004c5ca800b121e0dbc30b82df175e0f9c2b8c1ed1d290b5e5c38b830a4621945c8428f88760b5c147443b8a2e296416b8b7516de1ca45b6806b16e601442918b7d14b20e146b382fb111a395419842c3801607ce16189ba826b1444287865280d70144291813500d607cc21d442d83d6396a0f9ca5900a204d40358525078e07cc04888150dfe082c40f41f394b2014409a85a900d6004c29285710fe610b42888ac114ae07cc5d7406b8b5204d416b805114b22dfc5be8b6b0a4a2dbc5bc83851c262b5c3948b6d170a29445bd81ff0f6e17ac73e806b0b8516a616b85a88cbb003c1ecc6c51e2e176a09ac2d700a2296409a865d0a46004c147867501220b841e386ff07b2298c39d8793801e1b1239dced7103d0f66048861707b11bfe3ec8b908ceb19d421685110e7519d65ce8385066a11ac06484110d6235544da465d826a145c6ba45e181222b1a28bc52500a110b600585110a26000c77b83e71b3210b469388dd03e62462216c98903e6270209ac2d700a229645ba852516de04d42918b7c826b0f1c288813516f20e1478b833515ae19d423580c907c610442168eb505fa2db41b4880489d739f45bd42d78a3e0142161cd271221067e2f08f51058503063c984e30a0e0e92035c411018101460cf80510cba07843be4051833e01ac02884eb0b3a20ac28b86ff008a29643eb81951c6a06d445d82d7175a387c1bf83870506002c696891685af06d41c0857306a21c6c4db82d7121d22ee5728ae1070220b44cf82d711ed1f5e5d58ae30e362f2a37fca59061e3abc6a58efc8a2f197427580510b3a20ac0cf806b008a1bfc5db851711762eea28bc59d10562edc0ca816d17723afc4dd80950a2e299237fca590dfe363414781951d7e20b4120800f068e23744c48acd1d751bfe2ce882b16e11976529819f96d6067c5bf828b849e18c40cbc1970319067e0358ad714b213ac028819f16e635645b7841b1a462de20cfc59d10562ddc0cf8b6f16f20e141c08087051626c40da890905af1ce42e9419f85da0b5a035c05109d629641ea819f00d61f5c01e406b80d62dfc5b98b6f1e520e145bc419f80d600f40da859d1056067c71a8b70833f2dbc5bb808716f10146028819f16fa10ee5c88bdd03c3093c0a6419f833e014452c84eb03c235643ec85ef1b390786028819f14b210ec6ac87d90cba2f6c1278ed103c22b9a32ec05114b2067c21d8b8f1ab21f6432e8adf0dfe3b4232ec4eb14b21f642cd84011d56299c127889102f6357432e4b8f808a13aa533caeb1b5e299a3ebc1b5001e367c3be443b96d62dfc37a8ad6833f296402884eb033e2f740c3819f00a22df45de843b1a622f620cfc19f00a21f5c3be8b8f03c2298a5c7cb8f1a631df452981e183da093c438819703c11f5e5b58b7f16f61e140c681b502ca08146b7419f80a2356452c819f0fae1df42f684191ae92e1604887f28faf067c3eb843b89d6166c048873a833f356452c8b6f033e13ac05082c516e619d46d3419f90ca2de2028c4eb14b210ec6ac8b8516fa2ec45c88051179e2f541c281df1c3e0cc44e18351001e246c1f4813a80a30b142ab8bd903da078c77b82050016270c0b282851236020401381bf06de067c0284b859afa0b1409a8b6b0aae2dec52887b707e23a540228b74887713ac52c8b851afd0f6621d83d9026a36946988daf83d60b8a5c2c5a110560f645c281349b4f206c0034da5815a2b8a6d0c041179510ee21d8b909b3f09840c6438f9e520e3c2f6406b858e0864035414d829a062a219cdfd0e8d0f5621983d49b3b2b746168ed09b33246c69389c28eab05fc3aa4bdb97262f6c76b8aea9b2f0b0418882f49b270f9c6b1c2df068e3b2269acf2707ce184669a82de8b2f0e1479444bd858a165c28c86111ac50bde6b484030891021e1c2808685af18cc217859f15320bdc7c382f90bc20d3c16b8acd097936360078a609b030bec7434d7f8fae2dca6bec5ef1ae9061e0c3888f1e4d35d60078a5694c7003c53147f38eca1dac40887f29ab317dc2754d31815a297a618c00b12352e160568b71801e297a532c00b122118ce31987b490570b146a944eb89d615d2413c4190bd9207e00785da902b1f640f181e703d630c42ed8f170db11f665c18ad91e2e2e323ebc00f14b5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c0f3413980e601ec29285a102720c6c41586330d7e2c1c5898b0b161a2c4452980ad0dae05643d6417583de247209cc07300f601f435e8b07160604e45a681a702f22c34058801305ea2bb42fe81750b2104e658185a10a4a0b1c5858d5303722c32039c0d90a4a01f4017839902720ccc21480731bee02042df407b910a36dc11d807b1d82193c03d8ec1002631642438c4a8c9f2fb42438be280cf019c012407b9b6e1dfc2d0807b0a96149432780b10cb230e40078ace8cb302c4760801317d1193e32c864e8eff01f4380c75b0b7d19667608c4b015a3142327c6bf18ad192e00689048c8f191c6fc8cc31ad63322323ccc51ad6332a31fc77f07110c265418009127101f66db807c8273201c18480a7019a0e5c09c45b185e63c5203ec88500f913b618a85be89d7004c65843ff900a0ffa25cc1eb13250ce60078a4e826f04dc24e84b900f60f8c214833909da3bf21f9c00f157d0fb6005894687bf07ac0fa42f1801e2672176c1eb153d01f603e83de8533004c2e4407d80fa072208ec01313fd01f614c807d05da04745fc8afb012213aa08ec2ed053201f41e382f10002024432c86730162193c2a6850900f60e5c2cf859b023a2bfc57e83ed034e0fcc74a8af685e30bb403e82f1078a108436d8b7e85db0a64292807d05e20bb414580910002149459380b116ba15343808509014e0e5c18b811c85db0f1418a88b500262e8c38e89588533072403e82f10b620bb414c8ecc89d70c5442a42998c7e191c05884eb0b3e01ec2a6829889d702c404983c70f6a2df4528864b0416153403d859b09d51ed612887199da208ea323c2c7000e1c641288df08c7f18fc04986db16d918fe1e284d91be10bb600982f100fa18fc04982ed0ae918fe3ee83c5062a136400581e70416255a2d8cd310a73004c44c4421849e37c203ec07d084201f422742f185e216fa218c54f0b4201ea1ffc6471296002c5f842f185e20ffc049806b00fa1af43e443ff85e216c42d0843107fd108631f8bf087ff01f417885a109721044210842917b20ffc11d8539080e1ed410587c98a76312a3dace11154e304a383c9871b890ffe1ff82c10626022c03f46c7949e003c58044bf88fe29e21ddc3bb097d16c62178521084a3abc7c382f90c523d443e485b1081d1a5e04682bd03b220a43b9407d910a01f4383807d14fe003c6db8bde886310c425c407d80fa36dc2df467d8ff2255a03ecdb700f9101e203867c8477228c009823a80fb22b403e83290d7a04d233ec68715dd0bb61268df115a22fe20cfc9c50026276a03ec32900fa1484217819f0fba0be41bf8db701260ca403582ed1c0a22645ff42ed802600447028a7c833f167c217852105da1ed433e8f87033e0be21efc53b0a8101f603e832907bd16fe34b86430b7e238a03ecdb700f90ec61d8863b919200244c743b180221b1a03ec885106a01f441a83b08ba318ec2e88934908f297c52e8ee914c120d66db8c31108e20d445a8b00906b003c527800f149a003c1948835115a01ac128847f1c0e2922618cc31110a39cc19480130016314c62c8935115a2c8c0354c31910a32646188d3197fe004453e4c31865230c42c94c998026003c55183290d4e30c6456806b022e094423f80e49147228c5fe4533841614ca1c4c1550712055a59cca9f1c222a82529c52502ca058410281670a6522d6292828a8f7318bc2bb43df8a4a361c2188f8701220e943dc810107bd1e761fc879c8b170fe459c443f811e10fa188c3110b151f2621787c88bff0d7c1c9403b86be00ea2fec5ff0bf90dae048836a89830d84260435786ae0b7a2c7c3c10b1d1c3638688b48e13147c384456d893a15b2380c2cb0e0120261ae82de8d4b0b2c711467d8a421a921e9c3d30cf91dee291877a84bb0edc12e42178126085a3aac42114a51c2e28e8754890f11fc3854217842e121c4044bdb9be22fe22ffc5ff1dfe05f43e64bd982f21d1c7588ee2977b0d34740409f883a027c1e64bbb825a2b4a1cac3951d892ece7c983e71e81044616f8111009d2e3e0098c52970b003c4774b759a4e24da5b8c05d19312b7e20d8d8107e92b5e040840c954f004c6544a97805a39322bfc3f10c2e32ba2b3caa701c22a5a224c567089115ee2bd8347031e15fa566cc5d01222c12563c00f1a662a2a560c00f1575299e004895a94cb004c54e4a6380263122529c51d0852365a4ddc2c51b59267e62e875b127523c647882ad11c1247e69388e28743002c49c42f58a3a0ffc1d082f49233106435948c18832106c59248bb91de04ec54e489f913e366a40fc46b1a6520561628d90900b00a4772436b8b420da41b5800307f217823b1c24d0299113e007844e8a37146c7b14711817e3b6c38884e301160e92179c5a10936153c00080dd068a13041ae83dd05e635a2278c0110cb10bc629f802b0ec60bc427842ef85de1d4a3fec00d17dd197632e8f7a8fe7002c49b47d98a9e09fa2c9c5930b951f5e49587b7801229d23b1c52107d51d36496800914ed092e20c824a8137026c25a462b8c56249a39dc00d123d09fe5da805d04fd1a062a783610232125401587630d011ca6005800f11811a9e00985c6898316841ab84c106be126c39480010d4d1ca624d876b1e2a201437fc4e51ef5181e1b088010c0d1a0656987528ceb002c0e7450d95a6) (ReplayFast.packedGroup 6 0x275a1ffc38d07510efe1c68f8e874b00041cec4150f51047e2a6811f005e06a44ec4395805e308c0d489cc86f739141208ebf08d60d1c2ea89d686e30f3c1f38d3f1a8224c21b2c35f082d09961fc884282b71a7c0ad411f86be041408f84a704ca0b7a18dcadf16010c4618a85ca860b0f9c6a042f98596349c2df42f586d6305216ac35f06d2162c16f412d90da03da07ece4f11d10186786838b037601846f8404d910a36dc07e804d05aa034c2a0404d85c20134096821681fb0b5402a8c4d1b6e03f416acdb700cd033e1f880ce80cf221403342d38016003c4734067809a019c52c805505a62fc407083fe85a7019c227426d8afe2a5204bcd4f012d089e18782db1ad20f9c1134243861e100c03f83bf0d2d089e1a38304842f01440f982d680cf2214033420783e62ee20dcc38b1d7e15ec198413783263afa033c04d00ce14946db805100aa03841638da91b6e190a08ac3ef1e4d019e09b8525009a36dc02880671b6e045429281b905162ffa0dccdb714d605e45fa8525058e05240dc8bf917ee271c36b891d0f1a084c0f7861b17f506e60a48bf907022fda08ac179113a04541c78898822b0b1c0a4811515a2171c0148525001e2a6c4c78e35032a1b5c3c680810ae609b4109411595a20e042944067826e14940268db700a2015403381b917fa2fd4072852500aa04541458bf70eae2ffa0dccdb70b8e01541638dab03722ff45fa8aef01ca10742f68bff06b61d5c5fb41b9858e36ac292828b001e2a845518a3d1dae0d6c54f8617153503960728bfa82fb11e478641799db61d1c2eb870a826f015409b8db7058e1494026805101c236a436f41379b6e081a096c2c71b5216fa08acbfd0516053c5ff40e58f2229ac067c1ef1d29006e121877b0432006c1bd40c1805a01546df82f900e204b43b8404d910a1af402680ce817f29bc004892480cf019c10b407d9dce29ba026c885017e01f4060804d177a034c3ad8bd2809b02fc02a80e5018201f406c81150d160134006893a809b000404081a51eba38b402683711af1045602a80bf018201f4170800d133d039606080bf0a75030605f8055026d02fe43f8e490181019e76d8319017e019c3a340c180fa015410380e10eb6015436f407d9b6e015403e81b90182260c0098178818301f40dc817d002611ec292805501c2089c1288e6101ca079c08a82050f9a006c05e80c0844f27647868c4082fb0154113801300aa30a40be8c22842f015476d8319017e1d443a3817f1dc602dc388878e840f015429a41b980fa21fc02a89f300aa32fc65c817d87163812060c47b02f2197c57d88b1134101f603e80c10a420b52060c0551df6004c02a8ef280fb030405f807d1db610dc1d287090a3a0b1c2ab8310818321fc060417997d63c344e240c181821af407e40c180aa32d45f98cbd13e631340608757197632e469c8a53036a20c2060c055015a32da03ec05500fa3b6c05f851d0632030207ec0550ac901f603e805501fa05e4169856482f303f443f801300aa309c7608af481fb015407e813790fe313207ec87f01f904066668b211dae333a07ec055197a27cc65a8b1b19761494529820b036a1c3a03ec87f00aa349402a875700fa288468d8cbd1ac2345a03ec05500fa004c4e68c231ac2308203ecec1163501566db805480e703f423f80e280ab01f402a810101221c0202ac073085e3b6c039807d00aa10941ce859f0a420b1c28c842f06661ce43c68137056e188433185510c46180a09bc2130eba1f32033c17f1dc61b0c03340cf9506004462540b18416078c103888a80f7093c1268aea80e72214292807d00e600bc1cc8333019e10a441d8483098e0cfa039c07300f6314c039807d002604dc5f5407b80fa22ac039852500f61afc572407b80fa01cc03d80b11a1a2f546678d210e4a38141bf800d019a3bf44c28429004e2292058c07300f602c209bc52502e636d40b18121037e086a058c20b1d8218c45eb407b8a4a0b1c2d0807b1aa602c45ea8107849a1582058c6bf1b42296203dc6bd00d501ce44280b100e601f403d88ab15b101ee058807b00e606e4292828b15d502c60dc80b0819f024c292807d019e145409b40b1816201cc03e8525020e05d62a680ce820f36dc03540b180e601ec292870901622e4c5c88b891716184c36b8167040a3ba41b28106816301ec03981750a4a02c41458bdc816301f41638ed109b202c46938d2a82eb2f3c5e88ed080f701cc292807d0b4205e403d817d153220ac1ca8633042e2b9c56c8ae1146e05d4571417d80f601cc0be81b9915601f20bec5a10a4a01f41638adb1aa62b8c0588d27112901ee039817908621684292807d00f62a644158395042e01ac0be87ad05ba2e245c581a782ce0eba0bec5250c6601ac3d682dd02ce0bec423817d178e3ba45e7417d841605f473e8bc482fb3ba42998bcc80f701cc03d81b882f310c403e8b4d034e05e438f817d00d506e603e88ab0b42149403e82c71702354c5c580b11a4e25320bec02d01262d2c24f81b705ea1d542fe84c501ee0cbc0be859080f701cc03d807d115610c42d0852500fa0b1c0358ba11aa62f3c0588d2712360664744407b9da208fc03d8197841604e60f181e90ccd01ee105843100fa01ac0498b4b093e1a646c4407380e604e403d86bd160e2c4c2438b1482b3)) (q (ReplayFast.packedGroup 6 0x3b2c01140bf8a461afa03ec0911c9a206c03e836b1dce30dc0568c4280fb3b9c62240238046026c03e8af3017e22ac45689cb0072249205fca59049a3b4435f8523183501f60228c1300fa272c1c681bb084235ac17a8c1c80fb0244726881b183222ac03e8a58804702fc011809b182204641628149184e3c5c57a83851dee27341628c111b5a07cc1268331031a079c2678347036a08140c782db02be14f46ab4111858a36b41b78027010209f408841198232309c291828b18510466614824f18220e146f88e051c2627340f989bb15e902fe011809b058a02fc1c2811902920cf42f78aff1c3a07cc6d68ef713ad046605f838501360cf47948385058a2c0408c8ef71b5a276208cc779066902fe011809b058a02fc60c81190292092208ccc1d049e09fa05fc0230c2e008c04d82c5183a046460d819115e6106c3d380be8323307407ec24f1e1200f2011c09b00463b2c6084023852603f404d8023013630541708859032230e418d82eb0b3a148c01e8219039a070431c8ef90bcd0c6e60a82c5065a0bae38d8af88323219460a40239d96306402282eb1826148c2c08c1b032217ac35181670a5a2bcc17d8022852703f404d8293182230840228c1f070a077c0568087114e0cc44e68c27036a249c1a387390a4609f41eb429381fa166404d82c505c20c6c60a8859075230e4291833d15f200f410c832d039a070431c82930bcd0cf620d8bb2865b36b470e8b7686370b14022832d0a460cf40ef80ad0636225c23d81f2867b304c60d8d9311190cb676582ea8637275c6d6871b15fd0bae02282c51826160435f8135077e272c6d68adf15e50a4e20882ea849317bc60d40fd813615440228249052630446128c211852307c1c2824f114e0cd4702828b1a6e1de429183d901f90a4e1248045058a0a4c60e8c3b18660e14453871b066a24cc5808dab0ef1092602282c5024609246088c211852307c61383850b021ee2124c2c50492307475e8c468527165c1278c1904ff34dc53742498232165c60d4119849e381c76888651be21de45798dad1395026e04d8beb023230d42a6835f049203446a28c410f0a0b5428881588493026c5f58119186a0b14611811f187e052404d8beb023230d4611811f187e148c1458c40823304641248c410a9e18dc24d8a7716f20e441268d3718790926127811904fe092461e427f880235043a641199846046461e827f1882153c1498b79049a0564435850512590a4e295842906fe387c57d427f849e092669b8a768233308c16281190a9e16641178f45125a30fc0cc8419111a0f9c05884cf15f610a45bc411998463104127886b125a35043a9831507ce0bec1fa8f550959026e162809b06be04641248105073a011c0034249805e06a44e24119813604640adc15b01a30d7c2a685a101a2162c27e879c82b70d941af854d008a0da416a847105b60b7c1b185110bfe0cf429e83b902c1047e20c815a8233026c36682c50232052431583a506be12d416f83e70849046604d83a5058a04641d284b5078a06a44d885ad023d04661ca80068137046404d8249080235043eb4249858a30843db892b045e35043a98c3b07ce0bec1fa8af91b563d545bb4225805e0c2c1e4413d8806101427f830b092a0f2204dc0450232120c112809b045e33546a0875307ce101417d813d079e11ac6c280fe827b307c614827f1dd218c41858167040a3d2204dc2c50526153c5628123049204f418d81991d72026a18dc02f1262106444683d107ce11ac25342498a420364124429385260cb44998199099e2dfc214831a865b093c43588df15be23e42148871121206d423e8715007a0dc2149c927098a30a2112c81b0802350424384011a8210c4112893311b62dfa112c4011a8210c4127886b12121afc305850f08d60e4208cc483044a04646108293008a30aa149cc37058a0a4c61d854f1e8a30e47cb8a7480730e340dd80391d7d0a4e1458523187210644a74119808a046213fcc2908422732124cb7310a2133a09ec13d139e24a40cc8ebe827b16041df88390482133c1a386c9136104661128483058a0b84196854f027a0d845da811900ba09fc26b413d89960a4c124824d0a4204f453987970a3a294209ec54f03de39f472c83f11f2e161420985ab1e8a04f436e837a8a432dcc4288c1f0a3b16a436444cb985e24bc0cc8241099e0d1c3648b7a865b07fc11284830a3a14842658a7d185214cc7738585065a12d2265c24f084234dc4c58a71096a2b7c2d684ca8a4331142908c25096a2b7c3388d4107ce3d5228ec1ad0a3a0a4c2c6824f186629f4499858103de06643e242258906089461b8a7503de3b9c0f28b77049e18dc61d4225808a0892149cd370f2e062a112c483052600ac1b080dd09821484299824f08420892299cc3310462762290cc4508422752260c361096a011c16d81691a8203fc22f830a8527120c1498a730f2e3ae2149c29305e6024c28e87871a6d0a4e290854f0b62168424d87c1101613041fe84db04ea3dec29185df0c720a4c0b24521858a147469b824f049a363c5bf451d925e3114262c19900b5129e16f8d6907920d74675448785e60912241c04514d22fa4354836117ce16042ac818f077e38b44e2443786c235042028eba8863024c24e876a885f0e6c40e442980622052212c1a9111a) (ReplayFast.packedGroup 6 0x33402a8e6b019a0154011807d13922f84536808d004601540998223180104ce02a854f093618dc1c88b6f1dce302a03ec0cd00aa008c0468a6d17c239ac011805501ca30044558b6f0c0a01f45788ee71816185c40d8401180e35a418e83211d8218a46068739085604cc234839f00ee248c0da80da81cb202c2a7860705e50336066808d061e013473980a5056a14942a781f1138e2fd40dd86bf031a2db411f852b09420dfc6b5857d17ee18b43ab8f8501c902963858edb0e9e02943a3430f910a033601180cd1cd5090e00e8987057d033601182431802023406689c9044706ec01183810372301a066c02317c2300c1218c01061e30141628a6d011a033406c8a971b5a1d041888c07015a229c60689230b3a148c17b8c0b0dd60fc41118e7c86230b140a48c0d0d46185c60542f78a46160417b82fb1dd214b40b385e909aa1c1c25e430f858a227c76a832316de36b422486f28487008c0468be1048627240ecc6db16de076475f4243804602340228c050a9e12d420a80cd0c0e301c3d9851c81eb03d416f41db8a4a219c0ed844c81cb03945fe41d9894200c4364810506c21eca066c02316de300c04686f30fb2226c600408d804602341218023011a01545f08c0f03b22dbc02a8a6d00aa0b2c1878c01019a248c69380811c0a0dfc42d81b50da90c3e02a82eb15e21bd405f8c0c83b3008c04681d90487015412141d9811a024c0118055152e39aa066c47f049e34fa046c1d917da02345b58be5019a0c3c59189c4861f14940268acb06650ad607084ec83b3033435e80cd011a2dfc52881d913621e146f841d9809a076434940cd811a008c5f08c0f16de033459189c8819b2dbc6018a6d019a1cac5f740cd96de29b46018e17181611f40668d35180103365b78415086e1ecc6d9409789ba128a046c023011a0ca40268a6d181e300c23c8f2707ce0fbc3088bee811b008c0668031012e0b240038243011a072473981bb01c221c45ff424397c2303c21089c883b30c3c2fb8db105760ad2066c04d1801025e04b8e6b0b7e0e642928081019a3bf4060843508b20c4c1014097896a22145f08c0f0de6181c287828a811b00c416482bb102a0c3c3dd8d6905b6025c121808d0f2a07642318772856b143c15a4303883e1aaa175c2cb0122368a130c401072220246b4848f15a5056622d827a82370c84112409b88fa09447034023804604640ac809b02363b3429d800504c21ccc0088a6f02920aac53a426184c20bac126871885d7024c45c42618122101a08dc1190136024404983c702b200140118bf90ce62f7c5358b6d049a37c44e38ed117fa09840a4873917e22fdc1c28d3700122fec490811b0ba62fd4054c1b51ad5026e08c802305d6008c08c809b01522f7a04dc11902b2001404d80d306060984608838502923a94610430381a6309c18180110caa3b045b9430381a613c204dc023023205640028bf3013609845f8871b070a2fcc70e866e84c3153c7a2409b80462ff404d8bf30232056400082611a462fc2130c54f0495056608c802302b20c0c29d809304c2004405f8a5084c3024404980110476101c53e82611da10c0e04983c70ce62ffc5ef8b6d11023b4405f8bfc82b30464011815905d72fe40698c2282b3008c08c82eb01a605645f280110caa02fc5b942eb80462ffc08c815904e62f7a06fc08102fe037c1d6415982b2034c6148c2717ca093c76884f082b32fcc5ef8bff17fa093c768862f149619ba08cc11902b108b61658da28233008c08c822d05f20bac188832906060c6c03586db0a750c6e77c8b4a86070e1415589d1060620fc4e74311938e3c442358f0c8607147c38942eb85f2008c18180110a760bac53e430397be2ffc4e3824f17b50bae12782ea85f3046401182f885eb207c149c5a101920f8c30b84c3069109ce291828a845b0a4c008822d14dd097e139825e85d737c44c54293804613b45f8422d804613b20bdc2cb1b59046608c815980463b3208cc02302323bea08dc52302fe0cac30b811a823305ec01181190e36101a08cc17b0046056408c87a5062a08b40068292845b0c5439d8433049a190208ccbf115de2db408c84b5138d05660bd802302b20f14579841b045a1ad46098c1902fe0bac39a851a85d71d1c771829d15e62f8c60d821b0dea09fc2a18c1d064a185c181429391f208b4494427f8e8e08c428f817f0a8d05ee0bd80231df505ee13f8385065205ec70e81f282f70a4c01e877b02f6148c10c827f05d61efc2b18ef911250bae10c8ef91c010a4e011827f10ca08ea13fc27f05262f8c0f980bf049a008c5f88c1b083209542198c128527008c18a83110e76008c1888315001a12d448486db118909fe13f8011078a29ba13fc02302b30f145f8409b97e610645fe40238136008c149827f012601ac0488afb02b22faa13fc2930046026c13f4159849a05640f38523041630fa13fcbeb182e09fc0358e4d103630f47738a7680fb0f5403e427f915609fa149c0230136305c611829305d62bec20d82f50d662de217ac001083633043a6834706da0cc4749837f13a602047438bbb00e10bae0118c230136305c14980a1113612b2149c0231846026c60b829311362de2149ca9704ff3bdc4e940238046026c7658be28493104475b419187a6111427380f082330e340dd88488047))) (q (q (ReplayFast.packedGroup 6 0xd6c1558c5682eb008c5f0412d801e03ba027c04f03e23b8409d867481df2aac0568ab080ff1154600404f896a008c02781ab002d013e03f8017025a148c2ce882b009e008c077800f0d3604a638d8a6481df148c3c68175005a04a40c9886d01dd05d62918257065e084c142412d809e01fc011801702ea2a5c0e785131a4e0734235812d047e04242c381e4839f187c0e78a09040a05940b181bf0eb9073e0098cd110ca33320e6cdfb1a6611cc66741758c2e005a027c017039a148c25a817500fe005c0e6859d0a4620ac01184b5039e004c1e6841b009e2c620e6c4b500fe008c00b81cd026a075412686bf0a26349c101c1090f31075600b8135049a04ec30b8d39021225b20e6c07f004612d400b8a97039a073e30b86b904d9073644684ea809f148c10c8129112607342088e0d009d064e69385130f1a00b409486e70fee1f7a027c129009e38a203fc4b5002e064c29181750a461ce40168a970f1a073c0408243056e095c086827d087e03dc24683730a0e0ef403f41cf952e16fa0c9c4b50046005c0c981ab8ec604d20c9c4b50046005c54b800f1a9a003c227814f00262a6a096c02d025905d635f813482db1254112410399462a4c30b81eb1bd23282075c4190ca5013e14a832e802f013c00b8ef50181013e442804e818301f461140bb93ee093c6478bb707be2b0a027c04f002e38dc00b804f03c227da027c27f002f013c00b804c81732d3c62b40178182005c02783991dfa14941998095017602e43e680190205039e6478cca8183013c026801701ce013c292839906663bf422c80c10d9e03ac10185be81d7000440183bd01d60cfa060c017009e039c1cc8efd0a4a0ccc22c800102ea023c0608441078613e424b833f01020df2088c07d17f1039e442804e811b023c343404f809e005c069808d01ce044462480d305363db45494111802e044406987631896314c0a18c588223005c069844f001e2a7452a871b0cd1039e046801701a6008c5f7408d81ce0234027811502223d541f382df068e1c1422a411181ce02340278115002e04440c38c5a8223093c22a847901fa2c740f281eb0dd62ac40b687390a46154444886230eb903f6007873081cf023408a80e70ec611f4563801701b20254129804f046224e4647811118dd039e046804f022a005c07380fd1c7a1c6c4dc40fd8d1e165c25840e795be013c00b80e7011e014452c8523048d039e12780e701fa003c7938c8f07ce1e6c25b40fd83ca07ac084858881cf093c7b68a40811b045402c804f022a005c0468adf051a023c363405380162e12027c0fd022a005c06980050326013c02984d903c22e04629847d1c0e315c29180650a9a1fac62a83cf07e229fa032cc8f18a1014e06984f5000a000445b805301960d9c0738e2480a7034c294404f832603f400b86071a82143c28a83e7039e013c0298f551705014e6a083e71eaa35041f3888d17222b7c1e783cd15b211ac208803d043203fc15285e6809f1d4c6a0845f06c21054000842f043e1e0c2048053009e140c24581d5040606ac0328270839f005c07e8193022a073c20a88b71179087e21787531a82117c000840509fe0c2c3bb8802839f35041f38f55082a093c3a982fb07ea073c7b684b6839f13a41278d390ea6350422f83e7001e0f3c10f846b080a0c2c07f4193822a005c0c980d31131064e07e8115082a35041f3819318d232344468c95032a2b7c58a8deb0079064e08a8059002e03f43a982fb0c0e143c08a81930d7e1df20c9c08f07ea0ce207ec1cf022a005c069819301fa172413980d3001624344ab809b12a503f60c981cf022a105407e8d29001636cc48540fd802e10540d68193039e0454111800b01fa243c3d884ce81fb148c07e8adf0d7e23da111c24f056a088c4b1890f1c16259a111c24f04020c4c148831b0f8e06544bd822312fd0c6e20c841b120d0c4e0508b85001e162404d88f28327073c0c98114861f002c187419387da064c187c00f11e9064e0c9830e8623003c56a430f899e1df20e7c5bf002e045400581cf15be03640078588856b093c084428d83e62f5a13fc0231805025e221809684871d741214115804607c200bc017096a013200bc017022a07c4291800f15660a2c5404115802e119c25a801704fe04545568ab115022a94317824f102d045613f84b5002e07c408a82170d1a08c41e783ef07be312409d8936822b09fc25a801703e210b462d8115152e312213fc01704bf07c402cc00f1565005e25a801700b2008c2918051011a097c3b1826b801e050c545425f8a46003c1458a82811b1d8c5214059896a005c046820700b2008c22989f704a611fc12f8143046225ca12fcd27004e0204371829f051a097a046c4b5002e008c0468247123209ac2cb885284d711ec6998d20848f07cc5ea882717ad023652c88eb0e2a0fca00bc023005a005c7268ef4802f12d4011802d048e005c726844f0026002c00784070e3622ea00bc739005a04a410c877b11261d7400b843900e20e7c22183b5094609ac0464247896a008c0168e4d089e004c005800f0476219445d4231832636ca111c915127e026c4c041f180fa3022099c41b048e387a089c00f156103e63a3817f1dc609fc11883250bf103c65ae820b1a3d033607c8d7701e10236094802d1c52044c078407d8046) (ReplayFast.packedGroup 6 0x3e600b806501ba04b2072c01700ca03740728be307420b2c69340e5802e0b2c693806501ba005c02a80f901ca05640c9817503560ad447f896b12b60c0c4b741ab9a223384683880d1689064e03280dd002e015407c80e502f601ac126820282b3019406e801700aa03e40ac800f11da2afc55e8aa506062ae20baccb319621bd458c41598a3e019406e801702f6039e35f806a81cb005c02a806501ba03e4072813b001607b44b881f5152e2962072c01700ca03743ac8d0f027625b400b8055056a03e206ec01701ba126c072815881bb04a400b80dd0a4e005c25a80dd0252153416580e70a320f6c0acc0cb0b7d039e28f823b0122024c02a83c701ce093c0848ed103ca07ac37285d90e5a381a073c0e702ea056461641759da207940f58a4e82b301ec126841f04aa2f22073c4d91da22c9a06ec35f028e0b7c1fe850c80cb005c073806501ba015407c8e3d002e05646848ed7167a05ec0358ee7156d056600b84e9115604d2073c06501ba005c02a80f91c7a039c685824f1a71039e00788b7157d03762d1801700aa00bc07385a10a9e126c40580dd068a3e0c048815881cf005c02a84b501ce05d471d8195001e06ac33c40e780aa064c048809301cd06ae6d98a908327008c6048c0f181a03c6317824f0c11019603280f115823062078c01700aa00bc25a809101e216842a7849b01ba0d147c18159873617c4280865c81e3005c25a80910126015407880e70d1103c60118c0a80cb005c02a806501e2056407c8e3d002e0194078805501f202440c98d09156e36bc59e4193802e015403280f101f2024c274806a82b3056403280f1002619dc3ac801682b301940788017025b015407cc023180103c600b80550a9e126c110880b005e14fc06e83c91f0602441cd85f10a020fec0a2845b0c3616e40fd82b10c7a096c79740e781ce093c45b81e503d6291c7688ace81cf1df412684e901e2079a032c1290026019205cc6bf001e194445b877c80cb04a400b80650172147c0738cab196622dc62540e78b36100407383e107ba0b7c04984bb095213ec30040e7880220440ac8600817304a403280170b360b2c6b24065802e00bc03280f910ae13642878055078e064c07380b908d60aa41a2809106fe04b46248e130d4104b67688c8f163d02e63068e070172331c2748b9c81f3143c1304065802e03e40d584ed012604b426c80648357166c16584010a32105c19d855f0ded03e600b8ee30e8e03e40df82eb0435064e6698c57116e3322096c00f153622dc5514129802e013e02a8114802f013c00b85250de2013208dc07d17d5044e03e874c8207073c62540b19ad20d74569408d88320f341f38d6907a20bec0d5404f811a38e4046804f04fe3c1c05880170a460fac00281490d7e003c32d86510db20e147528ecb1de502c60588103049a3db440c81e4816302c43b180170c2e1e4c007865b015a1942058c0b10ec6040e3c9800f0bb63b5c46840b1802e040c058824d09d2345c7608f6d0cad040e20a8ef481633bd42a785990fb6000400a800f027a176c3628d6905f600fa046c08d016203a65228174816302340ba804f01a603a427a8017000a052405840e9811a05d402780d3002e03a40818c530326312a081c04f011a05d407481031372003c38b8a8282072b7c26940e981a6001400080170a9e3d14074824b18ad03a600b80050a9e3d14058c5ef108902360278017022a02c404680e901fb034c76c40e981d2226c1268f6d154903a600280e9029203f40078ab10416078c30b86ea81d3085c0008455025a148c07481ff0dd601142c6800f15562ab455481950016078c2c0824111ca08143e28347010221bc0b140e9811e003c5558aad1c6a0654022857315520d4417b88e4811b02c4027811501a6005c30281030ec6023420d8e1f079a0fd41e8844b07561344074800f025103a6444888701d102360468134820702c4027811515be040c29186bf001e192476584b282072b7c3b183e88163013c08a80d3000a005c2a78f45023602c41d28103194234e4005824d12921b2c5ca41038e9e040c64d40b1809e046c00280170a9e3d1408a80d303aa327465181950426044c715841d0b320f9c05841d5809e046c00280170a9e3d1408a86070f66075410c81138226082c76b84ab155d08663d98213899e03f20eac0050a9e3d140008599158a005409e82df099e0d1c2ae8cf70e7e1074058411b802e045408d8017074a185c06981d5049a079469c82ec83ab00042a78133000a3d14069824b1165046e002854f1e8a046c0698001001e07361258aa0823700142a78f450c0e046c00081cd0266075412684cf021234e43e841d58cc212dc7cb800b12f9073600084e9001e04cc0058588823700045628015027a35a416f835d0912046a0d5ce6708d60dfc1e4404f809e09fc77a804f04fe04ec2e1404f809e06ac0ba8a63009e06ac0ba813b0fe506ae02781750a4e12d402781ab039a005c1628149152e04d423d87171bf632420e7c71718a507360278175096a004c625813b074106ae0278175002e12d471f81cd026a06ac00589370276298a0d5c017039e04ec0d541cf88f61c5c6448d3b128107360278175039a2a5c53141cd809e05d400b84b51c7e2a5c0d5cb8f03271c6c0c987610556021c2778b028327064c4328c8a8327)) (q (ReplayFast.packedGroup 6 0x3f41d280e7020103f618a8101035203f2080c101130a22a44bf41018202053420c824d122104060a68e21049a245a07ec985023e25ca07cc00f0d7e262205bc0b7156903a665683ff196102de05b8abc81c30ff424d85b10dfe1e7206fc4b903c902ee18a80e70a9e02ea04cc3870d62026419a40dd9a46026469940c3871a2ae205fc50f0a0901460288a5900d607cc14782070dd226fa05bc3ff1571007e00f81f1003e046c02a801f016e013418a87bb01c2044205bc01f0225009605f89dc803f00945228025003e06ca052c16b19fd02262008d40803f009400f800f155a1084559406786c212742b68169147203fa02fc0dd19cd009603380a5009a00940338089009a076c00987bb18a63afc0c7805f0a9a11b2044c0670026221449a813718a5019e45a8089003e019c08e87bb00162362044c067003e0224292828b062102260128013116a14940ed800f1d7e2a8c3dd80890f2d009602a81791db605fc3a383190ea21c0c05b80251e8e0c540ee4089858e15341af82370b5e0e4a00fc01f0236022400f8a44817f3afc63140a786520132044c01f01120296442819e81130224026801f014a028c0ed801318a604dc75f8935031e0d9c6ab40a38a96149415d835f046e0b6c7a980be8113007c442801300bf314c4548c50803f017c00f81f080bf007c0d9805f003e022405386170145029e053810101263c1a053c455014603f41e380a71d0a0dbc19082df09861022053c00b01bd028e0078aab11522ab2044c0a701d2017c0518747040a34bc09a8da91dc61d1c14e832b038202240e58f5b1af5028e05380e900be1d1c7718205053a34bc09a8da903823b8c0e88177047a35cc05140a7814e03a402f801f01f2030c456884a8187007c02f80e9014e03e409a86db018503e607c8e4f020304d412682ad031a06ec67d40f98eb2185c07c40a7803e3b8400f805f01d20404053836f05be0f9c1e7847b1c9e04d2053c01f00be03a41628da9014e04d2080c46f058a040466c814919be0dbc16f83e719ae185c2b88cdc8203065475f8cda81f333944548ce281df0d3464e40df92c606ec75f81b90f65017e00f81c5003e07c4164854f00be007c07785990a32037c11780fd1096024c24d80cb014e0b5c4548baa81bf03bc02f801f01be00043d487b11d7e3942077c05f003e03a4164854f1e8a039c07780011096126c0e38267079103be0698ca1194607b40698ed7162e023c1348b9481d3007c33a405f803e017c18a89230ffa076460440799d7e2eb202fc01f00f20c5402f851681bf007c30b87b11d7e030e0098c9e80bf0ca41648ac5000e00c430b80a700be0b5a053c24d09d237c46794079803e0c5419482c9000e00c403c800b0d8101e61268d390875017e09b86c0803f03a4033805501c2037c1d9805501be038408880550f9614941f5854f000214241bf80df01c203bc0618427062e029c22e801f00f204040dd805e81df037c02a80e10b8d03a6442806701d20c542c940e9862a1494009800b078a1afc48640e780022ed41b082ef0685037e29280010a9e0aec2848397105e1e7c20540dd81a6328205fc25d101d02e60048aa48153005c03280e70046148c29f80b90e7203a406e80930122042c09a800b0a4e003c05f8a8b1512037c2e9838501522a1a074c01700ca039c01185230a7e02e471e40e781ce019429180170b3e03743ed80b9004603bc19485510a4e024c01180e90b9903be01180e700ca148c00b859f01ba1f6c05c852701de03e42608e3c81f324e42a6893e81df154c2a884c10b99039e01a80b900161aba06ec2f901ba005c05c82cb053200d407340dd817204ec2e786ae817f003c0298d5b11e102e605c80650a46005c29f80dd017e04d2073c013001e247a05cc065002e039c0498023017201ac0778539001e004c2278143153903be00b80930a46167c3ed855100d603bc07482d30286014a077c0170126148c2cf87db0aa20c3c074c1691a3102e600b80650046039c291859f0fb6153404983c70171039e00b82cb1a4e019425a85bf002e148c54b80e681cb0bac45583d4815b01545224065802e015407480ad01ca07c404980650026003c33a8a9302d2346407740e580ca008c0728527001e3b2c54540e5815a008c03280170652024c07240ad802e03e405682cb1a4e01543f98be0815b019400b82cb1a4e03e40748119021202b46488c571a8e2512056c109015a04b417a8b8e8213211402a85a1015a38ec2a5836b06d2000c1fc834f108611142728615047e04244a08f1711f504b649f8c891a8e314207cc0f9002e019419488ab00d61d8c094c05503e103e60748065002e0b2c69388ab01f20ca40358119049a04240f281eb11dd03e6789801681d3005c07c805501d2019419480170252024c03580f9004609ac521412981f2005c02a82cb02522f840058b748253008c03280f9002e0b2c06e8d27065201ac0948c9304622502094c32900d6050c1f640f9802e0194194812901ba03963b1806a81bb22ac00b406580ca037471f80f9002e019407280dd025a024c0ac412d802e019406e80e501f204b40acc15900d504b600b8065025a03920acc24d1a7207940f58617157504b602a8b4b036e00b430b845702f618740c8840f027621b2072c06501ba38fc03280dd002e0394049806b0ec6) (ReplayFast.packedGroup 6 0xc1fe81eb09fa1d64019849f017a055c0c188ae817b02f42a580fa817b09d4436819d0242056419780ed043202f2015c1b7003e015401585a102e6213c6fb8dbb0cce2814291818f141a06ac0edc1e90b463a541f38189000606d404887e902bd06ae02a81ab136e133c4ee41b780aa1144015c21303b628bc00f81b70056087c46985fb008228a210fc1db0012265a0edc1b71d9600aa0dbc01f109e133401585a1070a06dc41f8011132906de4fe8f1703b500ae0158a19003e087c50982230056277c4c98225036e00ac50a801f0022054c4f8818f0b52105a10fc02b1326007c1128037043d08960b9801e843f002446641b78056264c00f8a1703de087c52c81b707ce3a54111c84f1421087e00f83cb099d084e390801e8057015401580d108a100ae068802b043e1f4c31d82130056087c3e98f150822095400688ce843f034404882628057087c24d802b044600041e4837f1c25088e00f80a100aa153c06887d30f823c5422b8445098613f426d837d0ad636ea10fc0d10a9e168429186a50fb6087a015c02b06fe088a015c0d113fa126c19483c9000200ac00680e0844703444fe8213107e289a10fc5a100aa126c3e08f150f5e0a1c2b4834882df05540ab81a302dd07ae04885e1084607aa089c31f0225086e30f81fc843308d411c8154842f08ac3ba42138a3e14fa107c84f002d034634080d083f339fc0fc811e840f0d7c1fc82d881931684064828707c503262d083e301920a2435642038092103206bc40d0362035c6f041fb81fa07f2090c121042a12920fac05503e714940f8cdf7002d07b6137846083d7168413283e081f73974780815681c7383c0aa408186863cfc1a040278102009c23f8253053e03ec07141e780222a1a085ce7f021507864f189e7048227920efc2fd107e160c1c3899683bb02040138b711a59076e4d1809101b9042e25286fb021502960528a0e83b3029c62441d58b4201546b482df0006374c1de8f8101220de43b78144830b0c8c0c28d951b36012401041d3801a24da0e8c2cb0122349a0e7cd1313f507364ed80111319072e0048a8a81df0d4407741c782ce1a0a02ec05d073d07161af82df0ece21f20dcc5eb1a0103d607a82da80df04ac03741b3871209e40c0cf2509920b7a08dc25310d5042e15f84a5030102c64d4841f145d0056562854f005e0054093810b06ba046c05841ab812622ac3ac8a0a833f067c0d4c8e5002225220cfc00d0fc102c605882de832b083c0c28d950d6e0c8c76a8bc304ee16d42a441939bb210320c8ca67154905fe1c0896282f312d41e289be82ef233c455891281c3235c25a896e81a30bcc3ac85a101a20bcc07087c0822303e4018849d02222f0c3c086e101ed05d61fe800282db023c1e241598c2a0a9c079414d922e24146d688d2827f13ec22c84a90ded04f6004893a826f054c7908dd9003904d61c38331059e27d2096c3150099047e0d08152823b00b452c411b89f605b208cc54f0f41044e1e082b90c4d04460ab81550712074c07b410b805e04f2084c5250dad027e105809e8203015441040e78c0e039a07fc02d10e501b6047822c803701b400d40fd827e007a054c0a9003d0196032801e81f30ff440440e98296007a00bc017003d030616286fc80fb01f402780c080fb008c0f880e900fa305c766807d0f761d32074c2270175032e11b835f0bfe1aec2c782b91bb902ee03e8ecc816f0d94165859b08020e4428c835710120d8c13d84651d55023657a805515e10186292852319d101461c08b2e803f007c011806100a2280a030c0510392007c0308051001e3b2c4cb406180a2003c030808d132622b418a80e70a1e03e2046c0510e510186028800f003e1ca44c98b5f06c20b6c16f82fb06420c741f382e706fe03fc2358d6d079e0b0440e80ba80a3003c009805114fe007c77b8051001e002c00f88e115060d8416d82fb05ce0e345454051803e02340308051016e16fa028c8ad0ec60142030c08d003e018405b8ef5089e0e1c7948538816f023400f8ef7016e003c0658e8505f629ec55c40b79dee0b4a030c08d01fa02dc35380e9089e007c0468013001e1d8c0288523021600a40308a9c81d3007c04680b7002603a477a801f0026003c3748aa081d303a465340fd803e023405b844f002603f465b81df197103f600f808d016e1a9c2278013001e1d8c0288029153a077c38d84b700c102de162808d003e03f40a4800f016d03f60078ef701972adc4548ab8816f3bdc05b408d8026007c046887b01fa032c26c814c819721ec065831506c20b6c0238dc705f63612065c00b019503f643d83c70592003c009854f01fa16fc18a866b1e8a15d41268ed1154103f62a7849b0b4221ec16a87ff001e002c46e8797099d02360078013011a040407e8523011a007c084831506c20b6c16f82fb07ce003c35f81e10df23d0453d84b2821302340f0830e81fb023407e800f002604060a6824f154503f6046800f003e03f418a836101ce0b6c16f850f05f60f9c35f828b0df2223453d8d2081fb003c00580cb01b20f142c48adf11d1032e3af814c811b0b242a78f450a9e003c009801f019600c404681cd1de9023601886c9001e002c1b088f3011a23a2065c01f01fa004c2df800f05c213cc01580cb06ce155424a83bb074d03f62a7800b003e)))) (q (q (q (ReplayFast.packedGroup 6 0x392404440f99476392451b409b82b201c404a407382b2025200cc01516522c142fd8b3711fa061c12786ed00e61bba00ac09b002a040400c81db01f2189204dc0150202076c0ea812703ee2d6c5ac8b5d169202fc04d8903001212da0fbc127002a04040fb821b040e2214598421b802e213c08088851659081e00b8101034e2cdc05f84c511f9069e16e81a70f5907de08080bf002e076c0fb8203857a0adc0d7818283ef040405f81d503ee241c2f7890083273c8c0c940bf802e02fc6fb41f7806a040400b81db03ee064e6dd8173032507de7918016824f075400a810103b62c545878b0d162618bc5848017109e2c2c2f78b0505ba17141d740158202076c06880170a9e039c3338dbb178600042a78127002a06da0eac1d503d60154390811483d7148c0f841d5820207540edc3a501a2076a0eac14b020207841e3805501a2024c0f581d501522c120eac4e903a907ae0548b2e83c3052c00b41db80020e9401787a883ab17cc45b8aea820304040ea8665078e005c39081d5020219941e380171b6e075459281010cca0f1c00b8b170e9604040ea86650002092a0eac1010393034c00885da820307240808b030d7a2c5a080c00101a6073c08080110ddd073e5848055160907363338173025e2b5a0e4c1c91c9202a20e4c3830d0a2c0a0e2c0130045069676f83cc8347199c00b417582e6005a03ac3b700e905a623d8e44816f02dc427816e81932f8c0538be0816f05642a58169000a024c047816f1e8a03240ba86170346174405b88c1034a0a5c1e641a58cfa2284460820b013e2ce205bcb1b197a32ec05b8cb48347034c307419d94c62f820b4c61702de03240b481a30cce07f46fb8f9101f903260d280c882eb07d40b4816f034a05640cf416f802e0b2c0a3416982d236ec00b4169859636ec0a340c98c2e05640b480170126127c06441698c2e3d740c1821a82b30b140a28147829201920a2c0fb093e168403882c50a96052445585fb0c3e21b40ac86e104b2067407e82be80df14446fb402d805a06fc037403b8076056207dc0fb0c2e0ac409fc2af024707f433340fb821605bc50e866d030615ac07a84c305bd02de20f83068113027401fc0711bee199c791852303fa086444182fb06420c7405b8089192200fc58740b78b4202440ba85e0811301c43338f2303fa08644418321063a0d3c17d81e91bee148c427807101a2160c6398c6d18ea3a5404483e70822051204ec05500e231942d0884f1bee36ec0b9866718be148c0c781db18cd01fe1628f45065201c403f81d507fa03ea03fc07102d203ea038c417068e00640a380550eb2024c038806b0e0a02a403f40718c0a027200cc417028e181400c8eab08b20d64215809d00c900660a3860508021bdc16f80b70dee1d9404981470c0a10042cd82df09763aac09f82c50032154428c827b0a6e048c30040198eca024c0e2806b00aa045437b81470c0a100416f84bb0952138419b8eab10361e6c00f80a900ca01c46168523003222441188936838b051c3028401013a0b7a0a3c14700aa105c04e80a904bd027604e8dba828f1d6420b8091028e06de00f8dbb02e639fc1014147880235a418e83210c521d64048881b00aa051c22281b709ce138c71340b7867602da0dbc75908020bcc30b81d4828f35a4190831d082e18a421584c70581044e08d8006807735b441e402f86ca15341af80f9005e20040a3803b0582044c10340e387ce35a417d81e90b4a038a0d5c11b1b550506693811b8596046a097c2350466135208dc51303e1044607e801f02e6199c6dd8df70f7a09dc291894302bd037e4fc89f110ca27f2051c0df0146007c0b98dbb03ee00dc0c780d7020b0484079cdeb02bd037e00f81730cce3c8c01b80fd1b15036609780f28117266c00889fc811317ac172885d0ade14b2024c02b0092022c0448a31070a0aac198881313fd0226024808b011211fc2ca4089805627b40a189e68093037c05180d9009201f40e480890e51037e06f807d020a11dc501410580560bc206fc02b01be27b4773899c81bf3a2c6d9408b81b200ac4ef8a1b04a2022c0518d371325022e4ef804901be01f2040c98f132a077c4c94049820a213c73f8091000201546dd81731bee10340c780d70a1e148c0458049006e105c04081110236133c4ed822903c1046e4da89bd050620fa088c02b00aa283c50689dd134a05044db41058eb207343ac81051c9200444da4105805626744c482511bcd028e0888a1f014604146db8df71416148c5168865146504464f4810500560ba451a40a3839e285c0518a1f02b6285c0828a2b0146287c0158a350222024418a83c511aa046c4e041118146287c02a8a0b1356044401f8721146504460e782fb0ea605cc065c0fd01d9028e00f80a31456032c4d58111109e2892088c1cf003e2b7c50587ad05ba059c17d8ee91459032e00f816d138239244f440a3819628d40e782c50a9e3d14519835f01460b7c26f8a0a8197073c30281050196071451540cb819626ac0e7816d1382094c23e886b11aa0c141e740cb8196041603e800f1331032e30280cb14162b7c0e740cb839e1eb416e80cb061a059c17d8a2d14563ba451240ed81ae36ea033c49d0062024c3ac810500ce044205ec0910596001c05e80910b42000c1fe87590bf603ea05ec0910b42) (ReplayFast.packedGroup 6 0x7c054806100aa003c005802711c9004e302814b003e02a403080550026003c5498aa500e200bc375801880e701840a580a901590186039817503e6317400b800502a605540f4807f05c6018200ac00501420052039c005011e005c0508df70cce36ec29181e9031e02440398c7d1d7e27840e6813c8123001454282e31591023e00b884f03d6023c0488d14812f07a41714091802e213c63c81970009023e0f58091011e00140f9801704aa107c4268e4900221b12048c1f3011e31740088566811f313400b80051bee199c29181e905c632f2039c72100e501fe0a8816302ba0582039c07300fe00143338dbb03d2063c171805b1a3901fe0b9807f011e07e442781550122058c14e816081230014050809504b216640ac850f0122057c15086150c3216dc24c8d5e8123148c0f48005036a06fc1718d151a36345c3f88a20811f01fc00280a1012a0564047813f02e6047a047c005056205c42a281e91ebe08ac291815f036a078c1058d1b1a2e021c682407f800a028404a815900d501ce1d280bf000a0284035c2030325006603881ff0126015406884c1040230b43d981ad0f8500562f183750bc900160028091002a005c00c8153031e041200cc005012205d200ac097003200540028091002e023c5d58e4918c1006600c888500d60054376807f159901ae00280970aa601ac0598019000a024405f801500321cf444d8cda80d7154c00280b300d6005400c80050122005c0478db70cce05cc05f8073025e040408f4073936e226c500406b802a00640028091002e213c02b806b1b6e199c6dd8f23017e063c0cd807303fa16dc16f834704821d2444d8cd680e70ac410881c11e3501ae2a980b30009005600280910032005405f83a50165005600a80050122005c047806b01ce01cc3908bdc80e703ac002809100e503ae002808f002a02440738a5900321a5444b85dc81cf01ac00a80050122005c03f80e70e423252073c07f00d6001404880171bee148c648814318e901ae0028091002e01ac724801500d6039c63b87150d21039e48c80050122005403f8c83028631f2035c005011e0054048801700d62e1c1748bbe80d717bc00c4015803200140488017109e023c0758df70cce36ec07d850f031e02cc0738015099e29640a78bcb176e2f0425b8419019e3e4c2db8bcc802b001400c80fb0122005c0598df70a1e039c6dd818f01d601ac170808f002a29645e7828f010e3afc0da81dd138503ae075806b003204642f7889b07ed04660028019012203ec640814f0d3904060df81dc81d700640028091000204040758c6a820301ac00c80050122005c427810118ea31b46dd818f18e203ec6378241111e223207dc09101f6005a080c019000a024400080eb874a0464059c091002e05cc6dd8f23026e35c4059815e80d7001404881ea80330064002809100d6005c07580f99b6e3122075c019000a0244035801701a636dc62e401980d600640028091002e36ec0c78df70a4614442878173011e313462b818b031208fc26c81b50e4603aa035c06b01a60014048808f00fe004452d406b80d600140488017011e025c7248b94812f001404881f280d701ac03fc015000901ae002808f0122005c5cb806b1bee36ec291818f1166062c20c84d90c2e0692035c0050122005c427808f002a2e643868dbb031e3ae45ce40158122392400b400580d601fc724800500fe025c0358adb002a02dc1748b26802b025c002866500fe001404b8b1f00d6005458c82e9164e0d6c3908b24812f07240358e4900ff0014203406b800a2c0c00cc0d30d09001600a8019078e001458385dd039e02a425f80891629001600c809300e20f1c00a800500d6011c15688be808f02a40464005802a00640498071078e00147248a590bea176c69b807b0e9601fa00cc005002a07ac00c87e3008e07ac0028015012e2cf45a18017109e2cec7248649019e2d0473f8b3f034e160459483bf01b2269a04bc1eb000a005404b8b5b16b221940268b2e812f00640f5814f002e025c4d6838116c1025e4278b5516c2229c0e68906808f00640f58005002a2c1c5868b0906b62c4a00cc0150032011c5a8807385d2005a023c1eb002a005c02382e91689011e0028017109e01cc0c38b69149e033c5b38e7f012e011c37489af01b307340c94097802a0132039cb47030e2d5a023cb2b030e2cda00ccb071612061c58a400580e60054002801906de17ec0a3801700aa01c404981ff00d6011c59486eb166e30b41008d3c803301cc00a80050032052c0a3801700aa024c03588fd04622cda00cc07300320f1c02a8071159a28fc3768ee716650066039809700e6005404a8145009a006204bc129002d01ce0548073002a03e404b8b07161e2c5443281430bb9025e174810080bb0acc15882af012a060407f805d012e03640f68666820303e403985fb109e00545a28b6316ae0e140b98f230cfe08fc03d8093149e06045a880cf0dd22d9c0518335021604ac73c40f981f201cc00a810105d22c1c5878597161104063908b6881f301c40498721024e2c4a039c00502b2026c03980f902020524044812796ca2ba47738a4c81f3056400a800501f229640a380151c922c1a07cc0f9020300140a340f980e6026c0ac80150b8203e4044810115ca2b9c570838503de0cc44478e948203)) (q (ReplayFast.packedGroup 6 0x1b0203dc051007201ec02a8091129202c603882cb02e637dc3fd852300ae000a04ec055013a0ba467c409d80aa0ba41c08cfe812300e4046c1730ff60b2c0038dbb0086007410c809080f701ec028805512c6256c166803900160b2c427808d121e00041d188cb071610844b480b701ce1634070408d9d82259c291810680f700e4028800b00aa0b2c03f8173109e001c45680370ff6163406e807b19b6280466b86c119b206ec2c0824d022e1e2c14087a280f700e402a8173006e22b4165807f00f600ac50389b70fea283a03dc039109e01540b98037115a01ec7248bac80f701540dd86db17521f945d5403980a200e402a801f124602ac7354051801a0142031c1bd037e0afa028c0550072013c028800b0e42065c651405180a2168401a82cb00e2000c390805782e6001c33387e9104a018c0af405180a200e4174812880a300e402a8c0f1bee002c02a852300ca01440cb8d0280a3148c1748064808f003464b4039807203a402a80150a2d00e607480ab00e2052c02a83c7115601dc161871d106d002e01c800b008e2cfc03b8050808f002c01c8b21167e006432540398016015401c8b29008e01dc0b980190195011e005805500722ca41e3808d003e006404b88fd056a2cda01cc0a9001600e403b808f00a2011c0dd818d1c4201ec20880608073002c1658e4914b2000445689a7007223fa028c01902b60442023c9a71346006400688c28017011c0288df70a460034005805500ae0bf412a858313ea352400a80b080af011c0b987fb109e002c0608b5280a3014400580471bee14441748e4901322c9c56d80cd005501460288071008e05cc3338f230fd207f450e815f056202740e040518e42011e054800b80aa002c2dd806505960ba47248b3715ba000405b8b3100a22692005c3c701da011c02a8057134a002c47e80ab038503b602a87211669015e02a8b3500ae084a075c55918a1030e1088215057d020616681df01860202073c961174a258a070c3770fda03bc4b0834b129103767788131009100060008d8281b3000408940d38002085a066c0011f21031e0008178818b000407040c18002037204cc001013102fe00080cc8167000414940af80023932056c00116e902ae000813a813b0004060409b80021da204bc0011015025600087d2812700046d440038002000a048c0010f11023e00083c480ff00046934077800212d2039c001048901860008f1480bf000474f405d8002031202cc00107c1012600083e4800f0004003403f800203da017ca05144601244de401980020c5200ac0010281004e73f850a801f00ac3f34005825a000600783c7002e36dc00980050002006400783c700c2005c0a580150e86027c5544015801e0f1c0f54001801e0f1c00b80150026003c00280010d46017c00c83c7007e00bc67a83a5016e337444d8bae805f0054002800100be028404d8e7f00b20f9c16f802f036d01660028e2b001d00fe00a8013001e001400086a30416107402f801911160f340f185e907ce07a401f821d19f50056000805f00b200640078013078e001467f8017002a33e404b803e802b006402c80050142017c00783c7002e004c00086a31a0239fc1d285fb021601740b980ec8003000400c8059001e0f1c00b87211a05000600c800f078e00040f58cfc8003000400783c7002d000602f80010e42006400783c719ee0e9405b8cdf11362ec2000c01300be00fc0f481e5047e00546fb855300be143c288800110d216dc6b140018b020064000862d054e15e42bb81b506fe01dc0dd8a0c802b004c02f803f03d2078c10285810b3a003c02f83c70a461eac1aa801480bf006400780d3078e005c02f87211945017e00c800f01a601646528013078e001420e86a305c6222c715805f03d217a41f3821c80b3003c1e3801705d2004a01fc15702aa063c0e34019807e003c1e380170026034c00280011bee199c287852303d201640998ccf0e3632c2009c013001e0f1c0308017003236dc62f4019800a003c56f801880c3003c1e3820e8033004c00780d3078e083c62740138026003c069801917be03e4002800f08360b84069801310ee21e400c8bdf0002387c1e683f507a20bec17f8301095e13444418df709ee031c28785230c9a02bc05581331e66040c62b820d024900fe0028adf001d004e0078013001e0f1c00b8db7001e0f1c01f8c5b017e1d14540403f801e0f1c00b803f0e42319c00783c7000a028404a818718d205640a78c60807f003c1e381f28033003c1e381e080272b7c002400f80c2003c0098019007e02a40aa81e902a6063c0f1820501e501661718004807f05cc054402f800a028406c401980c2003c00980a9109e01840028df70a4600645478a8b150e107c0178071007e2a344a78a90805f00140548df70a462a3c20f884f150e095453f4019803202a46fb85231e4605cc3338093000a02840088009005e01c401f8a1d0fd207f43af815f056207340e0402f815236ec0c780050142174462981cd1d7e276a00cc2090151004e049805500262f8400c8027985a082200cc0551502027442f401380aa04540498055000a37dc333852303d239241718bb0801f0184049814b015201942918073002600641618055001e0ab455780711dc1006602a853f00b1004e0a580610126004c19482c30296) (ReplayFast.packedGroup 6 0xa601480d880833a0c08d809b07022eb2005ca81005a226c6f38897047e11ac0058a56805b00b402580ab00822642025c02d15263a2c3ea402d808a07e415982af1cfe009442f8e4900222e5464f8381005227bc0008063005a04ac07f851302ca020c24980be808b02ac162889b008a0e0404989b6808b024c5d6404187022ab201fc003004a005c08d80071b76063c66d818b1d7e316c126811d14010096001801700ee023c6dd818f004a133c03c89b68063000c107402b8006005c018802b00ee00fc62d811b18c6000400380ad18ce229c5c18c6108f601a458e8b04807f01dc01f8015061100fe018802b0073046c000803917221c5c64840398236001c000801512322e3448588a7171601a438d8ad8806300ac03b802f0236213c6438001171231b438b8c5e805f000c00b402b80ee000c00a8c8118ba31ac49d801702e6046c4278c7d18f200041c28b871c0a320c0068c4d02aa07a4015834706a20b7c63d83e70c2e3a5463f402b800631ac4208c7c804f28f400d8aa08017000c014803f021e043407a804b0016055a011c00303e1007e4ad895d030e25a2005c18303f9000e001807b0006015400f805900160114015401f8006213c03240038006008c02a802718c2007c00582cb00b201947248bab00ce000466c8a07005e0272013c0550046007c038802718c633b467d800b00b200c40328cfd19fe17ac01c8e5a804f0154011801f004e317c005805900ca33bc0788e4919e22ea40bd802e804f01542c08027001601640328e4900820344017817b01562964453890e808301c402a800b00b20194020818f02a6055c0b381e90a5e396c0dc8d02808301541658ebf0316093c6168001141d009e2c080270ab23a64764402780aa2f8401387f2803f008c02a801f0057312402a8726803f008c00180550596007c03f802b00923272015c02300aa0b2c00f807f008200ac0188963098a33fa020c055193600344af402b80aa0b2c03f81a90b0201540cc88a7098a156c1a98ca5012e325a00fc023003e00c401581bb10b600ac00180550596010464e8bab012601260068960808306ec02a82cb0702036c020895b01262962020c05504421b0403940318016008c001805519e6016467e804119b6088404a8bad11b6258a00fc02300aa00c467f824f0412007a018c0230062093c00180551cb610840f48a07116e062c368807c8063000c02a8cf9141e3afc1c0819919c200644b440238062007c03780310092008c017800b009d00be068801f00b202f2011c02300620124015801f005e01b404c8e2108220184625406d8132388472484111696018452c40498062007c3908031004600bc040806d070a34cc420846b068e012412482da8103000c04089db011603c44ff408183760e34323406d8062007c0368031003e008c16580811b56006452c8e4913be2c8c63b4081811a007a018c031015602a4036c071000636ec5e18666809f02240544031804600bc00182cb00fe00c40278c51189e24d462c8199012e312c4198240809f00bc011800b059602a403f8209049a013c04b806d09b1013e02782cb0002014e5cc890d114e2962027c00302f62e6a018c2cb015200bc00088810411008e01881cb0062008c00182cb0016392402c804f018e014c6d68bcb17aa2964262804117ad014e0018a150da628a2027c023009e39240188ef700122ae40338a608063013c01182cb00a625040058e490142245c0a680af00623bdc4b540538156014c4f38ef7003231c2029c0ab0596002c7248dab003226fc77b8a588047013c011802700a5013e0178c530006331c165800b009e27e403f895311b605ec5ce404f815239240038b9d012600c44a98531195900e607185a6805f013c01c800300aa0b2c040807f0032024c01780a9026a015a040c03903cd013e01c800d12ee24f405481731c92054c6f78176807300e4027800d0102250441182ab118e01dc49c4081801a013c01c80a9059a0b2c00888ef10460ec41558077119a000402bce4914b100e600a8019002200e2027c1c5001a000c165804f190a25d40058dab1c922f02027c00d00060b2c027893f191201fc22389e4809f002c1668003002216f40e880190073020441f40278156007a001c057009e0154001806500b200e2001c055009e015c0018c4903a622b401340038006015c02a80c1185a379a060c2cb012601540278057033d009e02a8003004e015e02780570152000c0b9803701631f3c2d9405981ca084a02bc0a902e6013c05480370ba1013e027814b00aa03a403280a90156039400587f2809f013c05485fb00e20314058404f82b6013c00580c90bf602c2027c071018a013a001c16f0b4201640018071059605242fd805700b20b2c0a480d1017a02ce034800680b303042d082cb0c2e03140b980370cce3c8c0a480b303fa015c2428491046a11d402c40c582e600dc16580070cce3c8c0fd806982e601a2060c055003e019407280a9007300e40ce406982a63c840aa812102be018c03480d280f7213c054400b807202a4046800b007201ac054400b807202a439080390152213c01c800b00f602460cb80a880f700e4054805102e602c46dd818f0f9e133c66980b7174101460068979130a36ec17e818f1d7e160c062403980aa014403d832900720b2c003808f1c92))) (q (q (ReplayFast.packedGroup 5 0x255a011c01903b2213c0b98c4f0ef600e462b86e913b5003e05d87210176007c00c800f1182006e053800a801f02ec00f80190652006c026800b00320ca408d806b00fe1ac4007401b80363164669809f164d006e05d801f0bda006600d80190046392401a4023995a006600d8019006200946558033004632c2019c003194e32a409c82050416042458c800b07fe00ca012c0771b76023c0c784cf1d7e26d200dc0190062313c6288c530036008e2918012803716046db800b077e00ac4ed4019803600c46258c51189e314c00c8581126a0664075401b8062009400d802302da39245cd4023800600640b6803b01b6236c0da8b97007a008a01dc955121a3b9c471401b804a00c46548caf195632b42c0803b0a4a006c35f8cb114b2294c33d81b501b6252a01dc00b077e00ce4f8811b1b5a015a012c00300621c840128ca7195232c465786a31631009600c806a803f02ec00f8db7004a37dc08d80071b76148c0c78033099e00ec75f80a300ee047201dccad006b023c5ce4033801600ac6298c5707fe028a012c003194e000c6268dbb011e063c2678b96803f02ec6db8721003e0094194800b1c922e840b9811b000e024401b8adb016600ca012c7370ba1008e52a8b991742033c5cf401f8e6e02dc0b980b10ba1004623d8d42801b148c011400b8006005c005800d11ca002c0068937003e259400882e912d1004630b8010803f002c0068937002207bc1348e5b121e02dc4b4400d801a000c00f800b004a00d40088c5d189237dc16280070a4600ac0198c6313ba02dc0be8c68806b009405c401f807e003400886671bee0824126824f003e0a6c67f8c2d019a028c0b5834710c5007e0088df70a46199c0f4800b0236001c01280b7176200cc171806915b90046001801f19c6002c4b0802519b200441a380ef05b60b7c44d818708be18fc5d58cf902e637dc104831d0ff6143c291823f00750046001801f19c6009466c8035193a0b1444d8bab00020044679802502d6336201ac01f0016012200fc01f10c2007c00581a9006a007c006820900820a6a01ac01f00160094023895a803f00940058191003e00d4020c0031bee053c291872f114e33f201ac003058a002c4ae889b121e00040bf88ca803f000c0058025003e00d40128041098a3382020c199006a0b141a880410002016c05240418006120469d4035801600d40ca8c5e806b002c49b802518b6229c631400b8006002c62e811b012639245d3402d881a00a60218dba801700fc00580290e6e046c0498e49175500a639b8c608023028c503400b808a002c0168029002232840b48b94801700d40058a930082) (ReplayFast.packedGroup 4 0x85406181210342075c0d981b10d860044007842900263afc4a84013800627844f289e313ce27ac4c689b30eda231a008c01113ca278c4f3882d118d004675f8e9312820d44644400f93be3afc63840098006005c333822b0006005c6dd817301ae000c00b80af02e600b2003c20510ea001600181a2800302ec0048001000a00541018005002a01dc026800102e6213c0358f231b7604dc03181af1bb203540af8085064e02d403a40058e42003c00280fd1e46048a002c11b000e05cc002801100520082008c11b000e00a40b9801d109e3c8c10c80110fdd003e08d800702e6213c73f80131b6e36ec291800f023e010c0108011881a000c10a815f00be0c9c15184fd087a0172007cdb70016004c291884f000618d41688050800305cc01b8f230cce36ec0c7800101fa07f430b85d100b616ca000cdbb031e05cc01b81f51bee148c08d80010056133c3224009817600240018c4d0c1e046c0498e49172d002605d801f0032002454d800f147a029c005871b1539003e00180a1001e002c013838f029e2a8a007c003001e2a840a788271545003e01e81b5010e2a72004c0bb003e003c00c801b004600240b9877a8013002400880190652213c08d80151b5a379c1268b9d00a62e6a008c0190652037a004c01900221ba45d080090356)) (q (ReplayFast.packedGroup 1 0x5440c780f3001a000c00b80071b6e002a003c00905c2001c01540098006005c6db8003002e002c0038df7030a05cc79186671b76148c115818f0012) (ReplayFast.packedGroup 0 0x5e052c0008003002e36ec0018017000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27858 : (runProg 6 (evenMask 217) (s27858,get4 s27858 0) p27858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h53 h57 h68 h74 h83 h85 h89 h114 h119 h126
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u67 := (R u83 (R u68 (R u65 Z117 65) 68) 83)
  have u4 := (R u68 Z141 68)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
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
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s27858 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z6062,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1358 u74 74) u89 89),Z7137,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2170,Z7531,Z2170,Z2170⟩,(R Z3103 u128 128)⟩,⟨⟨(R u68 Z380 68),(R (R Z6519 u89 89) u119 119),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u126 (R u96 Z1561 96) 126),(R (R Z7239 u74 74) u89 89),(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,⟨Z2319,(R Z7716 u89 89),Z2319,Z2319⟩,Z3591⟩,⟨⟨Z678,Z6925,Z678,Z678⟩,⟨Z1826,Z7319,Z1826,Z1826⟩,⟨(R u112 Z2477 112),Z7795,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4802⟩,⟨⟨(R u68 Z1027 68),Z7030,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1978,(R Z7434 u89 89),Z1978,Z1978⟩,Z2841,Z5218⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),(R Z6194 u74 74),(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1420 32),Z7156,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,Z7547,Z2217,Z2217⟩,(R u126 Z3194 126)⟩,⟨⟨Z512,Z6598,Z512,Z512⟩,⟨(R u96 Z1605 96),(R Z7255 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2341,Z7738,Z2341,Z2341⟩,Z3708⟩,⟨⟨Z740,Z6949,Z740,Z740⟩,⟨(R u68 Z1859 68),(R Z7358 u119 119),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2615 113),(R Z7851 u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z5057⟩,⟨⟨Z1138,Z7054,Z1138,Z1138⟩,⟨Z2025,Z7451,Z2025,Z2025⟩,(R u113 Z2936 113),Z5263⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u134 134),Z6313,(R (R Z271 u5 5) u134 134),(R (R Z271 u5 5) u134 134)⟩,⟨(R u21 Z1471 21),(R Z7180 u74 74),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2238,(R Z7563 u119 119),Z2238,Z2238⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z562 u67 67),(R Z6884 u74 74),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1655 96),(R Z7272 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),(R Z7755 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3858⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6988 u89 89) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1920,Z7374,Z1920,Z1920⟩,(R Z2675 u114 114),Z5083⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z7079,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2073 112),Z7474,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3018,Z5368⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z6367,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7198 u74 74) u119 119),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z7700 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3437⟩,⟨⟨Z634,(R (R Z6906 u74 74) u89 89),Z634,Z634⟩,⟨Z1765,Z7301,Z1765,Z1765⟩,⟨(R u112 Z2431 112),Z7775,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4236⟩,⟨⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z7004,(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨Z1957,(R Z7393 u119 119),Z1957,Z1957⟩,(R u126 Z2769 126),Z5144⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z7121 u89 89),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2133,(R Z7513 u89 89),Z2133,Z2133⟩,Z3046,Z5720⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z6110,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1370,(R Z7141 u119 119),Z1370,Z1370⟩,⟨(R Z2185 u74 74),(R Z7535 u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R (R (R (R Z3127 u53 53) u57 57) u62 62) u189 189)⟩,⟨⟨(R u68 Z391 68),Z6539,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1576 32),(R (R Z7243 u74 74) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,(R (R Z7723 u89 89) u119 119),Z2329,Z2329⟩,Z3616⟩,⟨⟨Z695,Z6932,Z695,Z695⟩,⟨Z1845,(R Z7346 u89 89),Z1845,Z1845⟩,⟨(R u112 Z2483 112),Z7810,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4827⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z7038 u74 74),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1991,(R Z7438 u89 89),Z1991,Z1991⟩,Z2866,Z5230⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6217 u74 74) u119 119),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1432 32),(R Z7163 u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,Z7551,Z2226,Z2226⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨Z531,(R Z6614 u119 119),Z531,Z531⟩,⟨(R u32 Z1632 32),(R Z7259 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2345,Z7742,Z2345,Z2345⟩,Z3741⟩,⟨⟨Z761,Z6953,Z761,Z761⟩,⟨Z1871,Z7362,Z1871,Z1871⟩,Z2645,Z5061⟩,⟨⟨(R Z1142 u85 85),(R Z7064 u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2029 u119 119),Z7455,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R (R (R (R Z2968 u50 50) u57 57) u62 62) u186 186),Z5272⟩⟩,⟨⟨⟨Z289,Z6325,Z289,Z289⟩,⟨(R u21 Z1477 21),(R (R Z7184 u74 74) u119 119),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2249 48),(R Z7688 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3335⟩,⟨⟨Z568,Z6891,Z568,Z568⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7276 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2389 112),Z7761,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3863⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6992,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1927,Z7378,Z1927,Z1927⟩,(R Z2680 u114 114),Z5104⟩,⟨⟨(R u32 Z1221 32),Z7086,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,Z7478,Z2084,Z2084⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5459⟩⟩,⟨⟨⟨Z340,Z6375,Z340,Z340⟩,⟨(R u32 Z1522 32),(R (R Z7204 u74 74) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R Z7704 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3455⟩,⟨⟨Z653,(R Z6910 u74 74),Z653,Z653⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7305,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2435 112),Z7780,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4740⟩,⟨⟨Z1002,Z7008,Z1002,Z1002⟩,⟨Z1962,Z7397,Z1962,Z1962⟩,Z2776,Z5173⟩,⟨⟨Z1307,(R Z7125 u89 89),Z1307,Z1307⟩,⟨Z2138,(R Z7517 u89 89),Z2138,Z2138⟩,Z3052,Z5744⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z6146,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u83 Z1394 83),Z7146,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2189,Z7539,Z2189,Z2189⟩,(R u126 Z3133 126)⟩,⟨⟨(R u65 Z447 65),(R Z6554 u119 119),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1580 32),(R (R Z7247 u74 74) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,(R (R Z7728 u89 89) u119 119),Z2333,Z2333⟩,Z3620⟩,⟨⟨(R Z720 u74 74),Z6939,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1850,(R Z7350 u89 89),Z1850,Z1850⟩,⟨(R u113 Z2512 113),Z7817,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4854⟩,⟨⟨(R u21 Z1099 21),(R Z7044 u74 74),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2004,(R Z7442 u89 89),Z2004,Z2004⟩,(R (R Z2890 u119 119) u128 128),Z5242⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6274,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1446 96),(R Z7169 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2230,Z7555,Z2230,Z2230⟩,Z3228⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z6650,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1644 96),(R Z7263 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),Z7746,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3761⟩,⟨⟨Z772,Z6957,Z772,Z772⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7366 u119 119),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5065⟩,⟨⟨(R Z1146 u85 85),Z7068,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2048 48),Z7459,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u126 Z2984 126),Z5288⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6334 u119 119),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1485,(R Z7188 u74 74),Z1485,Z1485⟩,⟨(R u48 Z2259 48),(R Z7692 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3394⟩,⟨⟨(R Z590 u4 4),Z6896,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u2 Z1727 2),(R (R Z7287 u74 74) u119 119),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2403 48),Z7766,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3881⟩,⟨⟨Z920,Z6996,Z920,Z920⟩,⟨Z1934,Z7382,Z1934,Z1934⟩,(R (R Z2731 u85 85) u119 119),Z5127⟩,⟨⟨(R u96 Z1236 96),Z7090,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7482,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3031,Z5633⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z6387 u119 119),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1547 96),(R Z7208 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2305,(R (R Z7708 u89 89) u119 119),Z2305,Z2305⟩,Z3467⟩,⟨⟨Z666,(R Z6914 u74 74),Z666,Z666⟩,⟨Z1808,Z7311,Z1808,Z1808⟩,⟨(R u48 Z2461 48),Z7786,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4757⟩,⟨⟨(R u83 Z1017 83),Z7015,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1970,Z7403,Z1970,Z1970⟩,Z2796,Z5184⟩,⟨⟨Z1324,Z7129,Z1324,Z1324⟩,⟨Z2146,Z7523,Z2146,Z2146⟩,Z3075,Z5879⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),(R Z6174 u74 74),(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u83 Z1406 83),Z7150,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2203,Z7543,Z2203,Z2203⟩,(R u126 Z3190 126)⟩,⟨⟨Z472,(R Z6586 u119 119),Z472,Z472⟩,⟨(R u96 Z1600 96),(R Z7251 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2337,Z7734,Z2337,Z2337⟩,Z3660⟩,⟨⟨Z736,Z6943,Z736,Z736⟩,⟨(R u68 Z1854 68),Z7354,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z7827 u119 119),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z4916⟩,⟨⟨(R u21 Z1105 21),(R Z7050 u74 74),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2016,Z7447,Z2016,Z2016⟩,(R u113 Z2924 113),Z5259⟩⟩,⟨⟨⟨(R u2 Z259 2),(R Z6306 u89 89),(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u96 Z1456 96),(R Z7174 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2234,Z7559,Z2234,Z2234⟩,Z3250⟩,⟨⟨Z551,(R Z6689 u119 119),Z551,Z551⟩,⟨(R u96 Z1649 96),(R (R Z7268 u74 74) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),(R Z7750 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3829⟩,⟨⟨Z777,(R Z6984 u89 89),Z777,Z777⟩,⟨Z1900,Z7370,Z1900,Z1900⟩,Z2671,Z5069⟩,⟨⟨(R u21 Z1163 21),Z7074,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2064 112),(R Z7470 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2996 u114 114),Z5303⟩⟩,⟨⟨⟨Z308,Z6361,Z308,Z308⟩,⟨Z1508,(R Z7194 u74 74),Z1508,Z1508⟩,⟨(R u112 Z2273 112),(R Z7696 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3432⟩,⟨⟨Z618,Z6900,Z618,Z618⟩,⟨(R Z1759 u114 114),(R Z7296 u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2411 48),Z7771,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4124⟩,⟨⟨(R u83 Z967 83),Z7000,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1953,(R Z7388 u119 119),Z1953,Z1953⟩,(R (R (R (R Z2756 u50 50) u53 53) u62 62) u182 182),Z5139⟩,⟨⟨(R u96 Z1244 96),Z7094,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2125,Z7486,Z2125,Z2125⟩,Z3037,Z5651⟩⟩,⟨⟨⟨Z353,(R Z6495 u89 89),Z353,Z353⟩,⟨(R u96 Z1557 96),(R Z7212 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,(R Z7712 u89 89),Z2312,Z2312⟩,Z3564⟩,⟨⟨Z670,Z6918,Z670,Z670⟩,⟨(R Z1817 u67 67),Z7315,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2472 112),Z7790,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4779⟩,⟨⟨(R u83 Z1022 83),Z7025,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1974,(R Z7407 u119 119),Z1974,Z1974⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5209⟩,⟨⟨Z1351,(R Z7133 u119 119),Z1351,Z1351⟩,⟨Z2164,(R Z7527 u119 119),Z2164,Z2164⟩,Z3092,Z5951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z6098,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1359 u74 74),Z7138,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2176,Z7532,Z2176,Z2176⟩,(R Z3104 u128 128)⟩,⟨⟨Z383,Z6533,Z383,Z383⟩,⟨(R u32 Z1573 32),(R (R Z7240 u74 74) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,(R Z7717 u89 89),Z2326,Z2326⟩,Z3593⟩,⟨⟨Z679,Z6927,Z679,Z679⟩,⟨(R Z1840 u4 4),(R Z7343 u89 89),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2478 112),Z7796,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4804⟩,⟨⟨(R u68 Z1029 68),(R Z7031 u119 119),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1980,(R Z7435 u89 89),Z1980,Z1980⟩,Z2852,Z5221⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),(R Z6202 u74 74),(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1425 32),Z7158,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,(R Z7548 u119 119),Z2219,Z2219⟩,(R u126 Z3202 126)⟩,⟨⟨Z518,Z6602,Z518,Z518⟩,⟨(R u96 Z1606 96),(R Z7256 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,Z7739,Z2342,Z2342⟩,Z3715⟩,⟨⟨Z747,Z6950,Z747,Z747⟩,⟨(R u68 Z1860 68),Z7359,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u113 (R u83 Z2616 83) 113),Z5058⟩,⟨⟨Z1139,Z7058,Z1139,Z1139⟩,⟨(R Z2026 u119 119),Z7452,(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z2946,Z5264⟩⟩,⟨⟨⟨Z276,Z6314,Z276,Z276⟩,⟨Z1472,(R Z7181 u74 74),Z1472,Z1472⟩,⟨Z2239,Z7564,Z2239,Z2239⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z563 u67 67),Z6885,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7273 u74 74),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7757,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3860⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6989 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1922,Z7375,Z1922,Z1922⟩,(R Z2676 u114 114),Z5091⟩,⟨⟨(R u32 Z1210 32),Z7080,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),(R Z7475 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5432⟩⟩,⟨⟨⟨Z329,Z6370,Z329,Z329⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7199 u74 74),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z7701 u89 89) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3439⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6907 u74 74),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z7302,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2432 112),Z7777,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4536⟩,⟨⟨(R u83 (R (R Z986 u67 67) u81 81) 83),(R Z7005 u119 119),(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨Z1958,(R Z7394 u119 119),Z1958,Z1958⟩,Z2770,Z5145⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z7122 u89 89),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2134,(R Z7514 u89 89),Z2134,Z2134⟩,Z3047,Z5727⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z6114,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1376,Z7142,Z1376,Z1376⟩,⟨(R Z2186 u74 74),Z7536,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R (R (R (R Z3130 u53 53) u57 57) u62 62) u189 189)⟩,⟨⟨(R u68 Z392 68),Z6541,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1577 32),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2330,(R Z7725 u89 89),Z2330,Z2330⟩,Z3617⟩,⟨⟨Z697,(R Z6935 u89 89),Z697,Z697⟩,⟨Z1846,(R Z7347 u89 89),Z1846,Z1846⟩,⟨(R u112 Z2485 112),Z7811,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4843⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z7039 u74 74),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1993,(R Z7439 u89 89),Z1993,Z1993⟩,Z2878,Z5231⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6230 u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1440 96),Z7164,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,Z7552,Z2227,Z2227⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R Z6637 u119 119),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1633 32),(R Z7260 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2346,Z7743,Z2346,Z2346⟩,Z3758⟩,⟨⟨Z764,Z6954,Z764,Z764⟩,⟨Z1873,Z7363,Z1873,Z1873⟩,Z2646,Z5062⟩,⟨⟨(R Z1143 u85 85),Z7065,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2035 48),Z7456,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5280⟩⟩,⟨⟨⟨Z293,Z6326,Z293,Z293⟩,⟨(R u21 Z1480 21),(R Z7185 u74 74),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2253 48),(R Z7689 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3337⟩,⟨⟨Z569,Z6892,Z569,Z569⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7277 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7762,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3864⟩,⟨⟨Z883,Z6993,Z883,Z883⟩,⟨Z1930,(R Z7379 u119 119),Z1930,Z1930⟩,(R u113 Z2712 113),Z5110⟩,⟨⟨(R u96 Z1229 96),Z7087,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7479 u119 119),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3026,Z5563⟩⟩,⟨⟨⟨Z342,Z6377,Z342,Z342⟩,⟨(R u32 Z1531 32),(R Z7205 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R Z7705 u89 89),Z2295,Z2295⟩,Z3456⟩,⟨⟨Z657,(R Z6911 u74 74),Z657,Z657⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7306,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),Z7781,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4743⟩,⟨⟨(R (R Z1014 u4 4) u19 19),(R Z7012 u119 119),(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z1967,(R Z7400 u89 89),Z1967,Z1967⟩,(R u126 Z2780 126),Z5178⟩,⟨⟨Z1315,(R Z7126 u89 89),Z1315,Z1315⟩,⟨Z2140,(R (R Z7518 u89 89) u119 119),Z2140,Z2140⟩,Z3054,Z5746⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z6154 u119 119),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u83 Z1395 83),Z7147,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2191,Z7540,Z2191,Z2191⟩,Z3145⟩,⟨⟨(R u65 Z450 65),(R Z6555 u119 119),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1581 32),(R Z7248 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2334,(R (R Z7729 u89 89) u119 119),Z2334,Z2334⟩,Z3654⟩,⟨⟨(R Z723 u74 74),Z6940,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u68 Z1851 68),(R Z7351 u89 89),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2513 113),(R Z7819 u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4878⟩,⟨⟨(R u21 Z1101 21),(R Z7045 u74 74),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2007,(R Z7443 u89 89),Z2007,Z2007⟩,(R (R Z2891 u119 119) u128 128),Z5247⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z6277 u119 119),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1450 96),Z7170,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2231,Z7556,Z2231,Z2231⟩,Z3229⟩,⟨⟨Z541,(R Z6658 u119 119),Z541,Z541⟩,⟨(R u96 Z1645 96),(R Z7264 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),Z7747,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3762⟩,⟨⟨Z773,Z6958,Z773,Z773⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7367,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5066⟩,⟨⟨Z1147,(R Z7071 u89 89),Z1147,Z1147⟩,⟨(R u48 Z2050 48),Z7460,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u126 Z2985 126),Z5289⟩⟩,⟨⟨⟨(R Z298 u66 66),Z6338,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u21 Z1486 21),(R (R Z7191 u74 74) u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2260 48),(R (R Z7693 u89 89) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3395⟩,⟨⟨(R Z591 u4 4),(R Z6897 u119 119),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u2 Z1730 2),(R (R Z7288 u74 74) u119 119),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2404 48),Z7768,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3882⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6997 u119 119),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1943,(R Z7384 u119 119),Z1943,Z1943⟩,Z2734,Z5132⟩,⟨⟨(R u96 Z1238 96),(R Z7091 u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,(R Z7483 u119 119),Z2110,Z2110⟩,Z3032,Z5635⟩⟩,⟨⟨⟨(R Z349 u67 67),Z6389,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1548 96),(R Z7209 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2306,(R Z7709 u89 89),Z2306,Z2306⟩,Z3510⟩,⟨⟨Z667,(R Z6915 u74 74),Z667,Z667⟩,⟨(R Z1813 u67 67),Z7312,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2462 48),(R Z7787 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z4760⟩,⟨⟨(R u83 (R u68 Z1018 68) 83),(R Z7018 u119 119),(R u83 (R u68 Z1018 68) 83),(R u83 (R u68 Z1018 68) 83)⟩,⟨Z1971,Z7404,Z1971,Z1971⟩,Z2797,Z5186⟩,⟨⟨Z1327,Z7130,Z1327,Z1327⟩,⟨Z2156,Z7524,Z2156,Z2156⟩,Z3077,(R Z5887 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R Z6177 u74 74),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1409 u89 89),Z7151,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2204,Z7544,Z2204,Z2204⟩,(R u126 Z3191 126)⟩,⟨⟨(R u2 Z473 2),(R Z6587 u119 119),(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1601 96),(R Z7252 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z7735,Z2338,Z2338⟩,Z3672⟩,⟨⟨Z737,Z6944,Z737,Z737⟩,⟨Z1856,Z7355,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R Z7828 u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4926⟩,⟨⟨Z1133,(R Z7051 u74 74),Z1133,Z1133⟩,⟨Z2018,Z7448,Z2018,Z2018⟩,(R u113 Z2927 113),Z5260⟩⟩,⟨⟨⟨Z261,Z6309,Z261,Z261⟩,⟨(R u96 Z1457 96),(R (R Z7177 u74 74) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2235,Z7560,Z2235,Z2235⟩,(R (R Z3261 u119 119) u128 128)⟩,⟨⟨Z554,(R Z6690 u119 119),Z554,Z554⟩,⟨(R u96 Z1650 96),(R Z7269 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),Z7751,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3830⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6985 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1905,Z7371,Z1905,Z1905⟩,Z2672,Z5070⟩,⟨⟨(R u21 Z1164 21),Z7075,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2065 112),Z7471,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2999,Z5304⟩⟩,⟨⟨⟨Z309,Z6362,Z309,Z309⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7195 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R Z7697 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3433⟩,⟨⟨Z621,(R Z6901 u74 74),Z621,Z621⟩,⟨(R (R Z1761 u66 66) u114 114),Z7297,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2428 112),(R Z7772 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4148⟩,⟨⟨(R u83 Z971 83),Z7001,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1954,Z7390,Z1954,Z1954⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5141⟩,⟨⟨(R u96 Z1245 96),(R Z7118 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2128,Z7487,Z2128,Z2128⟩,Z3042,Z5658⟩⟩,⟨⟨⟨Z377,(R Z6506 u89 89),Z377,Z377⟩,⟨(R u126 (R u96 Z1558 96) 126),(R Z7213 u74 74),(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,⟨Z2313,(R Z7713 u89 89),Z2313,Z2313⟩,Z3566⟩,⟨⟨Z671,(R Z6921 u89 89),Z671,Z671⟩,⟨Z1818,(R Z7316 u119 119),Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R Z7791 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4780⟩,⟨⟨(R u83 (R u68 Z1023 68) 83),(R Z7027 u119 119),(R u83 (R u68 Z1023 68) 83),(R u83 (R u68 Z1023 68) 83)⟩,⟨Z1975,Z7408,Z1975,Z1975⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5211⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z7134,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2165,Z7528,Z2165,Z2165⟩,Z3093,(R Z6034 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z6102 u74 74),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1360,Z7139,Z1360,Z1360⟩,⟨Z2179,Z7533,Z2179,Z2179⟩,Z3105⟩,⟨⟨(R u68 Z385 68),Z6535,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1574 32),(R (R Z7241 u74 74) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,(R Z7718 u89 89),Z2327,Z2327⟩,Z3614⟩,⟨⟨Z680,(R Z6928 u119 119),Z680,Z680⟩,⟨(R Z1843 u4 4),(R Z7344 u89 89),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2480 112),Z7801,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4806⟩,⟨⟨(R u68 Z1031 68),(R Z7032 u119 119),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1989,(R Z7436 u89 89),Z1989,Z1989⟩,Z2853,Z5224⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),(R Z6206 u74 74),(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u32 Z1430 32),Z7160,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,Z7549,Z2223,Z2223⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨Z519,Z6606,Z519,Z519⟩,⟨(R u96 Z1607 96),(R Z7257 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2343,Z7740,Z2343,Z2343⟩,Z3733⟩,⟨⟨Z748,Z6951,Z748,Z748⟩,⟨(R u68 Z1863 68),Z7360,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u113 (R u83 Z2617 83) 113),Z5059⟩,⟨⟨Z1140,Z7059,Z1140,Z1140⟩,⟨(R Z2027 u119 119),Z7453,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2962,Z5265⟩⟩,⟨⟨⟨Z277,Z6318,Z277,Z277⟩,⟨(R u21 Z1474 21),(R Z7182 u74 74),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2240,Z7565,Z2240,Z2240⟩,Z3333⟩,⟨⟨(R Z564 u67 67),Z6887,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7274 u74 74) u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2387 112),Z7758,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3861⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6990 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1923,Z7376,Z1923,Z1923⟩,(R Z2677 u114 114),Z5093⟩,⟨⟨(R u32 Z1215 32),(R Z7084 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z7476,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5439⟩⟩,⟨⟨⟨Z335,Z6373,Z335,Z335⟩,⟨(R u32 Z1520 32),(R Z7200 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),(R Z7702 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3451⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z6908 u74 74),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z7303 u119 119),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2433 112),(R Z7778 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4596⟩,⟨⟨(R u83 (R (R Z988 u67 67) u81 81) 83),Z7006,(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨Z1959,Z7395,Z1959,Z1959⟩,(R u126 Z2774 126),Z5147⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z7123 u89 89),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2135,(R Z7515 u89 89),Z2135,Z2135⟩,Z3049,Z5733⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z6134,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1379,Z7143,Z1379,Z1379⟩,⟨(R Z2187 u74 74),Z7537,(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z403,Z6543,Z403,Z403⟩,⟨(R u32 Z1578 32),(R (R Z7245 u74 74) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2331,(R Z7726 u89 89),Z2331,Z2331⟩,Z3618⟩,⟨⟨Z705,Z6936,Z705,Z705⟩,⟨Z1847,(R Z7348 u89 89),Z1847,Z1847⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z7813 u119 119),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z4851⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R Z7042 u74 74) u89 89),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1996,(R (R Z7440 u89 89) u119 119),Z1996,Z1996⟩,(R (R Z2887 u119 119) u128 128),Z5234⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6234,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1444 96),(R Z7167 u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,(R Z7553 u119 119),Z2228,Z2228⟩,Z3211⟩,⟨⟨(R (R Z535 u9 9) u139 139),(R Z6638 u119 119),(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨(R u32 Z1642 32),(R (R Z7261 u74 74) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2347,(R Z7744 u119 119),Z2347,Z2347⟩,Z3759⟩,⟨⟨Z765,(R Z6955 u119 119),Z765,Z765⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z7364,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5063⟩,⟨⟨(R Z1144 u85 85),Z7066,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u48 Z2045 48),(R Z7457 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R (R (R Z2971 u50 50) u57 57) u62 62) u186 186),Z5281⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6330,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u21 Z1483 21),(R Z7186 u74 74),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2254 48),(R Z7690 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3339⟩,⟨⟨(R Z586 u4 4),Z6893,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1712,(R (R Z7279 u74 74) u119 119),Z1712,Z1712⟩,⟨Z2401,(R Z7763 u119 119),Z2401,Z2401⟩,Z3875⟩,⟨⟨(R u2 Z900 2),Z6994,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1931,Z7380,Z1931,Z1931⟩,(R u113 Z2713 113),Z5116⟩,⟨⟨(R u96 Z1232 96),Z7088,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7480,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3029,Z5601⟩⟩,⟨⟨⟨Z346,(R Z6385 u119 119),Z346,Z346⟩,⟨(R u32 Z1533 32),(R Z7206 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2300,(R Z7706 u89 89),Z2300,Z2300⟩,Z3458⟩,⟨⟨Z658,(R Z6912 u74 74),Z658,Z658⟩,⟨Z1796,(R Z7309 u89 89),Z1796,Z1796⟩,⟨(R u112 Z2437 112),(R Z7783 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4751⟩,⟨⟨(R Z1015 u4 4),Z7013,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1968,Z7401,Z1968,Z1968⟩,(R Z2783 u114 114),Z5179⟩,⟨⟨Z1316,(R Z7127 u89 89),Z1316,Z1316⟩,⟨Z2144,(R Z7521 u89 89),Z2144,Z2144⟩,Z3060,Z5792⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u4 4),Z6158,(R (R u2 Z61 2) u4 4),(R (R u2 Z61 2) u4 4)⟩,⟨(R u83 Z1403 83),(R Z7148 u119 119),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2192,Z7541,Z2192,Z2192⟩,Z3157⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6570,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1582 32),(R Z7249 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,(R Z7732 u89 89),Z2335,Z2335⟩,Z3656⟩,⟨⟨Z724,Z6941,Z724,Z724⟩,⟨Z1852,(R Z7352 u89 89),Z1852,Z1852⟩,⟨(R u113 Z2515 113),Z7821,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4904⟩,⟨⟨(R u21 Z1102 21),(R Z7047 u74 74),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2010,Z7444,Z2010,Z2010⟩,(R Z2892 u128 128),Z5253⟩⟩,⟨⟨⟨Z247,(R Z6278 u119 119),Z247,Z247⟩,⟨(R u96 Z1451 96),Z7171,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,(R Z7557 u119 119),Z2232,Z2232⟩,Z3234⟩,⟨⟨Z544,Z6670,Z544,Z544⟩,⟨(R u96 Z1646 96),(R Z7265 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),Z7748,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3763⟩,⟨⟨Z774,(R Z6982 u89 89),Z774,Z774⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7368,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2661,Z5067⟩,⟨⟨Z1148,Z7072,Z1148,Z1148⟩,⟨(R u112 Z2058 112),Z7468,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2988,Z5293⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6342,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1489,(R Z7192 u74 74),Z1489,Z1489⟩,⟨(R u48 Z2261 48),(R Z7694 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3397⟩,⟨⟨(R u68 Z600 68),Z6898,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z7289 u74 74) u119 119),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2405 48),Z7769,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3885⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6998,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1948,Z7386,Z1948,Z1948⟩,Z2750,Z5133⟩,⟨⟨(R u96 Z1241 96),Z7092,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2113,(R Z7484 u119 119),Z2113,Z2113⟩,Z3034,Z5637⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6391,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u126 (R u96 Z1549 96) 126),(R Z7210 u74 74),(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨Z2308,(R Z7710 u89 89),Z2308,Z2308⟩,Z3512⟩,⟨⟨Z668,(R Z6916 u74 74),Z668,Z668⟩,⟨(R Z1814 u67 67),Z7313,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u48 Z2466 48),Z7788,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4763⟩,⟨⟨(R u83 Z1019 83),Z7022,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1972,Z7405,Z1972,Z1972⟩,Z2807,Z5197⟩,⟨⟨Z1330,Z7131,Z1330,Z1330⟩,⟨Z2159,Z7525,Z2159,Z2159⟩,Z3078,Z5895⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),(R Z6178 u74 74),(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1414 32),(R Z7154 u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2205,Z7545,Z2205,Z2205⟩,(R u126 Z3192 126)⟩,⟨⟨Z475,Z6590,Z475,Z475⟩,⟨(R u96 Z1603 96),(R (R Z7253 u74 74) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2339,Z7736,Z2339,Z2339⟩,Z3675⟩,⟨⟨Z738,Z6945,Z738,Z738⟩,⟨(R u68 Z1857 68),Z7356,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2604 113),Z7832,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4932⟩,⟨⟨Z1134,(R Z7052 u74 74),Z1134,Z1134⟩,⟨Z2021,(R Z7449 u119 119),Z2021,Z2021⟩,(R u113 Z2930 113),Z5261⟩⟩,⟨⟨⟨Z262,Z6310,Z262,Z262⟩,⟨(R u96 Z1458 96),(R Z7178 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,(R Z7561 u119 119),Z2236,Z2236⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨(R Z559 u67 67),(R Z6694 u119 119),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1652 96),(R Z7270 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7752,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3831⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6986 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1918,Z7372,Z1918,Z1918⟩,Z2673,Z5072⟩,⟨⟨(R u83 Z1180 83),Z7076,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2067 112),Z7472,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3005,Z5306⟩⟩,⟨⟨⟨Z310,Z6363,Z310,Z310⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7196 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),(R Z7698 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3434⟩,⟨⟨Z622,(R Z6902 u74 74),Z622,Z622⟩,⟨(R (R Z1762 u66 66) u114 114),Z7298,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2429 112),Z7773,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4172⟩,⟨⟨(R u83 Z980 83),Z7002,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1955,Z7391,Z1955,Z1955⟩,(R (R (R (R Z2759 u50 50) u53 53) u62 62) u182 182),Z5142⟩,⟨⟨(R u96 Z1247 96),(R Z7119 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2130,Z7488,Z2130,Z2130⟩,Z3043,Z5674⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z6510 u89 89),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1559 96),(R Z7214 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,(R (R Z7714 u89 89) u119 119),Z2314,Z2314⟩,Z3579⟩,⟨⟨Z676,Z6923,Z676,Z676⟩,⟨Z1821,Z7317,Z1821,Z1821⟩,⟨(R u112 Z2474 112),(R Z7792 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4783⟩,⟨⟨(R u83 Z1024 83),Z7028,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1976,Z7409,Z1976,Z1976⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5213⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z7135,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2167,Z7529,Z2167,Z2167⟩,(R Z3099 u128 128),Z6042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z6106,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1364,Z7140,Z1364,Z1364⟩,⟨Z2183,Z7534,Z2183,Z2183⟩,Z3121⟩,⟨⟨(R u68 Z386 68),Z6537,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1575 32),(R (R Z7242 u74 74) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2328,(R (R Z7719 u89 89) u119 119),Z2328,Z2328⟩,Z3615⟩,⟨⟨Z694,Z6930,Z694,Z694⟩,⟨(R Z1844 u4 4),(R Z7345 u89 89),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2481 112),Z7807,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4808⟩,⟨⟨(R u21 Z1044 21),(R Z7037 u74 74),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1990,(R Z7437 u89 89),Z1990,Z1990⟩,Z2864,Z5227⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6210 u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1431 32),Z7161,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2224,Z7550,Z2224,Z2224⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z522,Z6610,Z522,Z522⟩,⟨(R u96 Z1608 96),(R Z7258 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2344,Z7741,Z2344,Z2344⟩,Z3735⟩,⟨⟨Z749,Z6952,Z749,Z749⟩,⟨Z1865,Z7361,Z1865,Z1865⟩,Z2628,Z5060⟩,⟨⟨Z1141,Z7060,Z1141,Z1141⟩,⟨(R Z2028 u119 119),Z7454,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R (R (R (R Z2967 u50 50) u57 57) u62 62) u186 186),Z5267⟩⟩,⟨⟨⟨Z283,Z6322,Z283,Z283⟩,⟨Z1476,(R Z7183 u74 74),Z1476,Z1476⟩,⟨Z2241,Z7566,Z2241,Z2241⟩,Z3334⟩,⟨⟨Z565,(R Z6890 u89 89),Z565,Z565⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7275 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7759 u119 119),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3862⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6991 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1924,Z7377,Z1924,Z1924⟩,(R Z2678 u114 114),Z5097⟩,⟨⟨(R u32 Z1218 32),Z7085,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,Z7477,Z2083,Z2083⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5458⟩⟩,⟨⟨⟨Z336,Z6374,Z336,Z336⟩,⟨(R u32 Z1521 32),(R Z7201 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),(R Z7703 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3452⟩,⟨⟨Z651,(R Z6909 u74 74),Z651,Z651⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z7304,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2434 112),Z7779,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4736⟩,⟨⟨Z989,Z7007,Z989,Z989⟩,⟨Z1960,Z7396,Z1960,Z1960⟩,(R u126 Z2775 126),Z5160⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z7124 u89 89) u119 119),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2136,(R Z7516 u89 89),Z2136,Z2136⟩,Z3051,Z5743⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z6138,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1385 u19 19),Z7144,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R Z2188 u74 74),Z7538,(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u126 Z3132 126)⟩,⟨⟨(R u65 Z443 65),(R Z6553 u119 119),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1579 32),(R (R Z7246 u74 74) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,(R (R Z7727 u89 89) u119 119),Z2332,Z2332⟩,Z3619⟩,⟨⟨Z706,Z6937,Z706,Z706⟩,⟨(R u68 Z1848 68),(R (R Z7349 u89 89) u119 119),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2511 113),Z7816,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4852⟩,⟨⟨Z1095,(R Z7043 u74 74),Z1095,Z1095⟩,⟨Z1997,(R Z7441 u89 89),Z1997,Z1997⟩,(R (R Z2888 u119 119) u128 128),Z5236⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6270,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1445 96),(R Z7168 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,Z7554,Z2229,Z2229⟩,Z3222⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R Z6639 u119 119),(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1643 96),(R Z7262 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),Z7745,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3760⟩,⟨⟨Z766,Z6956,Z766,Z766⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z7365,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5064⟩,⟨⟨(R Z1145 u85 85),Z7067,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2047 48),Z7458,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u126 Z2978 126),Z5287⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6333 u119 119),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u21 Z1484 21),(R Z7187 u74 74),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2255 48),(R Z7691 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3392⟩,⟨⟨Z588,Z6895,Z588,Z588⟩,⟨(R u2 Z1725 2),(R Z7285 u74 74),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2402 48),(R Z7764 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3880⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z6995,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1932,Z7381,Z1932,Z1932⟩,(R u113 Z2724 113),Z5122⟩,⟨⟨(R u96 Z1235 96),Z7089,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7481,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3030,Z5603⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6386 u119 119),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1546 96),(R Z7207 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2304,(R Z7707 u89 89),Z2304,Z2304⟩,Z3460⟩,⟨⟨Z665,(R (R Z6913 u74 74) u119 119),Z665,Z665⟩,⟨Z1797,Z7310,Z1797,Z1797⟩,⟨(R u48 Z2457 48),Z7785,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4753⟩,⟨⟨(R u83 Z1016 83),Z7014,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1969,Z7402,Z1969,Z1969⟩,Z2795,Z5183⟩,⟨⟨Z1317,Z7128,Z1317,Z1317⟩,⟨Z2145,Z7522,Z2145,Z2145⟩,Z3061,Z5825⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z6162,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u83 Z1404 83),Z7149,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2201,(R Z7542 u119 119),Z2201,Z2201⟩,(R u126 Z3189 126)⟩,⟨⟨Z471,(R Z6585 u119 119),Z471,Z471⟩,⟨(R u96 Z1599 96),(R Z7250 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2336,Z7733,Z2336,Z2336⟩,Z3658⟩,⟨⟨Z735,(R Z6942 u119 119),Z735,Z735⟩,⟨(R u68 Z1853 68),Z7353,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2516 113),Z7825,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4910⟩,⟨⟨(R u21 Z1104 21),(R (R Z7049 u74 74) u119 119),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2014,Z7446,Z2014,Z2014⟩,(R u113 Z2921 113),Z5258⟩⟩,⟨⟨⟨(R u2 Z258 2),Z6294,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u96 Z1452 96),(R Z7173 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2233,Z7558,Z2233,Z2233⟩,Z3235⟩,⟨⟨Z548,Z6686,Z548,Z548⟩,⟨(R u96 Z1648 96),(R Z7267 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z7749,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3764⟩,⟨⟨Z775,(R Z6983 u89 89),Z775,Z775⟩,⟨Z1899,Z7369,Z1899,Z1899⟩,Z2662,Z5068⟩,⟨⟨(R u21 Z1152 21),Z7073,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u112 Z2061 112),Z7469,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u126 Z2991 126),Z5298⟩⟩,⟨⟨⟨Z300,Z6346,Z300,Z300⟩,⟨Z1502,(R Z7193 u74 74),Z1502,Z1502⟩,⟨(R u112 Z2269 112),(R Z7695 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3399⟩,⟨⟨(R Z614 u74 74),Z6899,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1749,Z7293,Z1749,Z1749⟩,⟨(R u48 Z2407 48),Z7770,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3886⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6999,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1951,Z7387,Z1951,Z1951⟩,(R (R (R (R Z2755 u50 50) u53 53) u62 62) u182 182),Z5138⟩,⟨⟨(R u96 Z1242 96),Z7093,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2116,(R Z7485 u119 119),Z2116,Z2116⟩,Z3035,Z5640⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z6493 u89 89),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1556 96),(R (R Z7211 u74 74) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2310,(R Z7711 u89 89),Z2310,Z2310⟩,Z3515⟩,⟨⟨Z669,Z6917,Z669,Z669⟩,⟨(R Z1815 u67 67),Z7314,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u48 Z2471 48),Z7789,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4773⟩,⟨⟨(R u83 (R u68 Z1021 68) 83),(R Z7023 u119 119),(R u83 (R u68 Z1021 68) 83),(R u83 (R u68 Z1021 68) 83)⟩,⟨Z1973,Z7406,Z1973,Z1973⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5203⟩,⟨⟨Z1348,Z7132,Z1348,Z1348⟩,⟨Z2162,Z7526,Z2162,Z2162⟩,Z3080,Z5943⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),(R Z6179 u74 74),(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u32 Z1419 32),Z7155,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,Z7546,Z2209,Z2209⟩,(R u126 Z3193 126)⟩,⟨⟨(R u2 Z479 2),Z6594,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1604 96),(R Z7254 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2340,(R Z7737 u119 119),Z2340,Z2340⟩,Z3707⟩,⟨⟨Z739,(R Z6948 u89 89),Z739,Z739⟩,⟨Z1858,Z7357,Z1858,Z1858⟩,⟨(R u113 (R u83 Z2605 83) 113),Z7848,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z5007⟩,⟨⟨Z1137,Z7053,Z1137,Z1137⟩,⟨(R Z2024 u119 119),Z7450,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u113 Z2933 113),Z5262⟩⟩,⟨⟨⟨Z263,Z6311,Z263,Z263⟩,⟨Z1466,(R Z7179 u74 74),Z1466,Z1466⟩,⟨Z2237,(R Z7562 u119 119),Z2237,Z2237⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z560 u67 67),(R Z6698 u119 119),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1653 96),(R Z7271 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z7753,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3832⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6987 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1919,(R Z7373 u119 119),Z1919,Z1919⟩,Z2674,Z5077⟩,⟨⟨(R u83 Z1191 83),(R Z7078 u119 119),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u112 Z2071 112),Z7473,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3006,Z5309⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z6365,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R Z1516 u85 85),(R Z7197 u74 74),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2279 112),(R Z7699 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3436⟩,⟨⟨Z628,(R Z6903 u74 74),Z628,Z628⟩,⟨(R (R Z1763 u66 66) u114 114),Z7300,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2430 112),Z7774,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4212⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z7003,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1956,(R Z7392 u119 119),Z1956,Z1956⟩,(R u126 Z2768 126),Z5143⟩,⟨⟨Z1255,(R Z7120 u89 89),Z1255,Z1255⟩,⟨Z2131,(R Z7512 u89 89),Z2131,Z2131⟩,Z3044,Z5712⟩⟩,⟨⟨⟨(R Z379 u4 4),(R (R Z6517 u89 89) u119 119),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u126 (R u96 Z1560 96) 126),(R (R Z7238 u74 74) u89 89),(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨Z2315,(R Z7715 u89 89),Z2315,Z2315⟩,Z3589⟩,⟨⟨Z677,Z6924,Z677,Z677⟩,⟨Z1824,Z7318,Z1824,Z1824⟩,⟨(R u112 Z2476 112),(R Z7793 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4800⟩,⟨⟨(R u83 (R u68 Z1025 68) 83),Z7029,(R u83 (R u68 Z1025 68) 83),(R u83 (R u68 Z1025 68) 83)⟩,⟨Z1977,Z7410,Z1977,Z1977⟩,Z2840,Z5217⟩,⟨⟨(R (R Z1357 u74 74) u89 89),Z7136,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2168,Z7530,Z2168,Z2168⟩,(R Z3101 u128 128),Z6046⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27858 ok27858)
