import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s43240 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3277077) (lf 7453223274187839537166) (lf 548875)) (node (lf 8191210140627843072142) (lf 981884780365242422) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105535) (lf 8043681228427855724584) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 141297579819034) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217707533) (lf 3440961) (lf 909834881834975252) (lf 42334217707533)) (node (lf 101716168335497) (lf 7896107262643771342864) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 9298140897932261146678) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908967) (lf 1157562556476244038) (lf 1908967) (lf 1908967))) (node (node (lf 97316511015049) (lf 3285391) (lf 8560027925209495666714) (lf 97316511015049)) (node (lf 11879686313) (lf 7895918118056491204636) (lf 11879686313) (lf 11879686313)) (node (lf 43435743043599) (lf 639585916092006408) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188794928) (lf 7453232278088559411208) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 32437539397643) (lf 900803493190197272) (lf 7453376409769309945894) (lf 32437539397643)) (node (lf 8254890043) (lf 6715425577628246376478) (lf 8254890043) (lf 8254890043)) (node (lf 65426780905495) (lf 909815644944941070) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 8560027917512914272268) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3277083) (lf 9076680867865308987406) (lf 13355786375)) (node (lf 99517413531813) (lf 1144027563506122819) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 7527172396562072010796) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 90170758889508) (lf 6376054863) (lf 6376054863))) (node (node (lf 774704907479523460) (lf 3375433) (lf 1126027458379579412) (lf 774704907479523460)) (node (lf 1425580) (lf 8043483061248158040088) (lf 1425580) (lf 1425580)) (node (lf 8560262142083443769540) (lf 8855419042361449857082) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598065704) (lf 6051162634893771505672) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1243039680132481045) (lf 3449251) (lf 9224254827052323602458) (lf 1243039680132481045)) (node (lf 3557072917) (lf 6715425576528734748700) (lf 3557072917) (lf 3557072917)) (node (lf 14966972615) (lf 909815644542287880) (lf 14966972615) (lf 14966972615)) (node (lf 138555109834932) (lf 9076707886164538376200) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 102815008776339) (lf 963856087936163868) (lf 891820485607211076) (lf 102815008776339)) (node (lf 4094074925) (lf 7600896314765679738910) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 141298250317844) (lf 1777753) (lf 1777753)) (node (lf 17114816759) (lf 7453376395475658784780) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1188989886728962057) (lf 3309861) (lf 693636807732150292) (lf 1188989886728962057)) (node (lf 161631833538599) (lf 6715317483540607893520) (lf 161631833538599) (lf 161631833538599)) (node (lf 1026937276696404100) (lf 9372026949020989390894) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 778333) (lf 141298385125414) (lf 778333) (lf 778333))) (node (node (lf 43433863667727) (lf 3391829) (lf 7453223278585886048278) (lf 43433863667727)) (node (lf 846773498580074636) (lf 7527055291976643887128) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 99740291179273090748661770) (lf 9372062992111659581512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052578913616040) (lf 9076437670186895654920) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 118207768879239) (lf 3539325) (lf 7305658340891777351716) (lf 118207768879239)) (node (lf 101717107859607) (lf 9150422815860589019164) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027448525) (lf 1157509776025010188) (lf 14027448525) (lf 14027448525)) (node (lf 135805189939383) (lf 8559928838321111941132) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127537679366701088780) (lf 1134993975838007326) (lf 9224281872839343685702) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 8043735266125826129950) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 1157509776696098838) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 693632409685622798) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7379382255801213173892) (lf 3457327) (lf 1107970178647539732) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 9297870661063897497616) (lf 22542605918217) (lf 22542605918217)) (node (lf 963883583378350214) (lf 9371783759039157452854) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1777873) (lf 141300398391364) (lf 1777873) (lf 1777873))) (node (node (lf 927837191354318991) (lf 3539297) (lf 891795196839772182) (lf 927837191354318991)) (node (lf 11745419407) (lf 8043699234030272217112) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947084) (lf 9372026973210245202010) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114734823) (lf 6051225685288554807304) (lf 17114734823) (lf 17114734823))) (node (node (lf 31337759301641) (lf 927820693310562320) (lf 9224263839749136498724) (lf 31337759301641)) (node (lf 8120639541) (lf 9298140883638609985564) (lf 8120639541) (lf 8120639541)) (node (lf 14363033746) (lf 1157562552583929868) (lf 14363033746) (lf 14363033746)) (node (lf 2056315) (lf 7453160222693544607756) (lf 2056315) (lf 2056315))) (node (node (lf 52231030431771) (lf 963864884029186092) (lf 1126035154961088620) (lf 52231030431771)) (node (lf 12819292319) (lf 7527082322370501181480) (lf 12819292319) (lf 12819292319)) (node (lf 14967070875) (lf 1157560354231730198) (lf 14967070875) (lf 14967070875)) (node (lf 3260681) (lf 8559964868217642598414) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 9224110705267177717774) (lf 1204359)) (node (lf 270361) (lf 927851479636181059) (lf 270361) (lf 270361)) (node (lf 2105533) (lf 9150512894450206359592) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 1157560354500165658) (lf 16980353243) (lf 16980353243))) (node (node (lf 9887797121270329483274) (lf 3547567) (lf 1126007667169984532) (lf 9887797121270329483274)) (node (lf 101716168319113) (lf 9371846788543219826704) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 9298276005921082507318) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023655) (lf 1107996569813041226) (lf 2023655) (lf 2023655))) (node (node (lf 7674638256168252850316) (lf 3457393) (lf 7231871359099246788634) (lf 7674638256168252850316)) (node (lf 16174686377) (lf 9297870667660967264284) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300615) (lf 88519813005320) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011328954544) (lf 7305793433487435923464) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 50029859659787) (lf 1080947480969371672) (lf 9224263840848648126502) (lf 50029859659787)) (node (lf 8254873627) (lf 7896017198347805163550) (lf 8254873627) (lf 8254873627)) (node (lf 16577667287) (lf 88520216379406) (lf 16577667287) (lf 16577667287)) (node (lf 14020102025499227553852) (lf 7305658327697637818380) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 11208417415) (lf 3440925) (lf 891790798793261070) (lf 11208417415)) (node (lf 125905424130181) (lf 1117024657037197379) (lf 125905424130181) (lf 125905424130181)) (node (lf 1459212463857246274) (lf 9298077842039919706156) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 6375989279) (lf 1157562554194542628) (lf 6375989279) (lf 6375989279))) (node (node (lf 918828892453707908) (lf 3195211) (lf 6051225692985136201750) (lf 918828892453707908)) (node (lf 59926672416781) (lf 6862900447727854010392) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 9150666026733141884986) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 8559919828922833928200) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 47830836387863) (lf 3187075) (lf 9076689881661633511450) (lf 47830836387863)) (node (lf 103366442524836) (lf 8043591149838238384156) (lf 103366442524836) (lf 103366442524836)) (node (lf 8191291231262545068174) (lf 88519813726216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 9224416946743304585224) (lf 2023543) (lf 2023543))) (node (node (lf 837756402579759250) (lf 1144000075715338268) (lf 909834884116725828) (lf 837756402579759250)) (node (lf 8389107757) (lf 8855274911780210950174) (lf 8389107757) (lf 8389107757)) (node (lf 5973401625) (lf 107762944606228) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 9224263826554996965388) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110512261111943) (lf 3227943) (lf 909809593067159572) (lf 110512261111943)) (node (lf 127005875314855) (lf 7822122127965194256400) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027664488512367419458) (lf 8855256909476329340980) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 729169) (lf 1157562554328760358) (lf 729169) (lf 729169))) (node (node (lf 9961593105864873598986) (lf 3539285) (lf 9224110709665224228886) (lf 9961593105864873598986)) (node (lf 11879702695) (lf 7379517368183718068248) (lf 11879702695) (lf 11879702695)) (node (lf 119860593524939) (lf 9372062994310682837068) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727060930667) (lf 738665108095533064) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 118209782145171) (lf 3441023) (lf 9076545771971115532324) (lf 118209782145171)) (node (lf 135801968320663) (lf 8043681221830785957916) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027432137) (lf 1157516373094875148) (lf 14027432137) (lf 14027432137)) (node (lf 1117028512710705334) (lf 693631310173995020) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 121506572230797) (lf 918826688061136936) (lf 1107994367904022598) (lf 121506572230797)) (node (lf 8523341883) (lf 9298140884738121613342) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 1157516373765963798) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 891790796242714638) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7379454317793767399556) (lf 3227955) (lf 909817289648668692) (lf 7379454317793767399556)) (node (lf 26940786647049) (lf 9371720687753653223440) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 9371846809433940754486) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 1157562556342026308) (lf 1712289) (lf 1712289))) (node (node (lf 26939175854093) (lf 3260771) (lf 9076707893861119770646) (lf 26939175854093)) (node (lf 3288719377) (lf 9372026936926361485336) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849541) (lf 9298276037806919712880) (lf 121509793849541) (lf 121509793849541)) (node (lf 16174932143) (lf 7453178234893030866952) (lf 16174932143) (lf 16174932143))) (node (node (lf 84628054252200188107194376) (lf 1080943082922860560) (lf 9224281854147646013476) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 9372080982320913285148) (lf 12416639157) (lf 12416639157)) (node (lf 1531274456747122756) (lf 1157507577135939598) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 69827243630683) (lf 6125012663782550487052) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 86440483642843358226989070) (lf 1144008871808360492) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 17114325151) (lf 7896026211044618059816) (lf 17114325151) (lf 17114325151)) (node (lf 14698504347) (lf 747686059164614682) (lf 14698504347) (lf 14698504347)) (node (lf 3244301) (lf 6051225688587089690638) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 13221568645) (lf 3326231) (lf 8560036925811680657422) (lf 13221568645)) (node (lf 1319065) (lf 1135017065582231619) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 9371927866530652176424) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 1157516374705487908) (lf 14832803997) (lf 14832803997))) (node (node (lf 112709673787525) (lf 3293509) (lf 1107994367903711252) (lf 112709673787525)) (node (lf 8560118009301034123428) (lf 5829873772398985314328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119310502125705) (lf 8855337977568157040698) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 141302814310504) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237139) (lf 3211639) (lf 747682207786909722) (lf 1237139)) (node (lf 20535754804) (lf 8043537106642709839900) (lf 20535754804) (lf 20535754804)) (node (lf 114912858267791) (lf 725164211529007112) (lf 114912858267791) (lf 114912858267791)) (node (lf 16711983285) (lf 9224254817156718952456) (lf 16711983285) (lf 16711983285))) (node (node (lf 10404368998033204142090) (lf 783712101566103580) (lf 9224281855247157641254) (lf 10404368998033204142090)) (node (lf 12819325083) (lf 7600878300367170224158) (lf 12819325083) (lf 12819325083)) (node (lf 14967038151) (lf 1157560353694859278) (lf 14967038151) (lf 14967038151)) (node (lf 16980598973) (lf 9076545758776975998988) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1122313) (lf 3359007) (lf 909805197302775822) (lf 1122313)) (node (lf 1026915284316102788) (lf 5829855753602429288464) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125908377215173) (lf 7379508373079091216430) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587355) (lf 1157532867514368038) (lf 17114587355) (lf 17114587355))) (node (node (lf 25839664226315) (lf 3391821) (lf 7453178242589612261398) (lf 25839664226315)) (node (lf 11068532865974057410572) (lf 8043492068447412797464) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 58829174317131) (lf 9372062984415078187066) (lf 58829174317131) (lf 58829174317131)) (node (lf 136905372803241) (lf 5534662808028219293704) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1252047977422454807) (lf 3309947) (lf 9076707896060143026202) (lf 1252047977422454807)) (node (lf 4228309015) (lf 8043600157037493141532) (lf 4228309015) (lf 4228309015)) (node (lf 7583965263) (lf 1125988426656464904) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 639588114242846732) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981886983952621714) (lf 819741998096760862) (lf 9076843027138708570180) (lf 981886983952621714)) (node (lf 12685107357) (lf 7527172388865490616350) (lf 12685107357) (lf 12685107357)) (node (lf 8120901705) (lf 127554154201108) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 9224281840953506480140) (lf 2105599) (lf 2105599)))) (node (node (node (lf 92919001325701) (lf 3424553) (lf 1125982378402168852) (lf 92919001325701)) (node (lf 819750800968704134) (lf 6641539514444890226704) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211393167559) (lf 9371864822732938641460) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 1157533969039278148) (lf 1827033) (lf 1827033))) (node (node (lf 113811198713999) (lf 3539287) (lf 747680008763654166) (lf 113811198713999)) (node (lf 12819226791) (lf 7379535382582227583000) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 9372062995410194464846) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 1044909887320129544) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 6715326495144419672198) (lf 702640711203520528) (lf 8560172045895129923620) (lf 6715326495144419672198)) (node (lf 1107986675685179542) (lf 9371864809538799108124) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14027399313) (lf 909815644810723340) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445145505848) (lf 909804095509004300) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615939724) (lf 1134999473396146216) (lf 9076843030437243453514) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 9298275992726942973982) (lf 4228243487) (lf 4228243487)) (node (lf 52232909840411) (lf 1157533965952270358) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 1107963581577723918) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1812062219) (lf 3391797) (lf 882796790993436692) (lf 1812062219)) (node (lf 89464347826477860678582280) (lf 7379517363785671557136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 40136939708425) (lf 8855364996966898057270) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 1157536168196784198) (lf 1892581) (lf 1892581))) (node (node (lf 26939175837705) (lf 3211625) (lf 9224416954439885979670) (lf 26939175837705)) (node (lf 7583703085) (lf 6420178592157042720796) (lf 7583703085) (lf 7583703085)) (node (lf 121509793800333) (lf 88519813898248) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114456239) (lf 7231862342004387381256) (lf 17114456239) (lf 17114456239))) (node (node (lf 972865490711134344) (lf 702645109250031640) (lf 1107975676206350372) (lf 972865490711134344)) (node (lf 12416622761) (lf 6862963501421172195358) (lf 12416622761) (lf 12416622761)) (node (lf 14564368581) (lf 738678859104550926) (lf 14564368581) (lf 14564368581)) (node (lf 140204713140411) (lf 8559982881516640485388) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 86441664369572614550765582) (lf 981880382318731310) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499769) (lf 7379535391378320605224) (lf 499769) (lf 499769)) (node (lf 1810525) (lf 891801247240732698) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 7453178238191565750286) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 882795696314450053) (lf 3490073) (lf 7305793436785970806798) (lf 882795696314450053)) (node (lf 1315079681447624741) (lf 1144026463994478659) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 565315) (lf 9372080988917983051816) (lf 565315) (lf 565315)) (node (lf 6376087639) (lf 909817295487451172) (lf 6376087639) (lf 6376087639))) (node (node (lf 95118293049477) (lf 3227975) (lf 1107996566926999572) (lf 95118293049477)) (node (lf 8560118009301034107016) (lf 6862891440528599253016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906181) (lf 9371864826031473524794) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 141303753916524) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801155093) (lf 3342711) (lf 7453367395972985421850) (lf 46732801155093)) (node (lf 3825639461) (lf 9371720694350722990108) (lf 3825639461) (lf 3825639461)) (node (lf 113813078204559) (lf 882794046778015752) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980287669) (lf 9076689871766028861448) (lf 16980287669) (lf 16980287669))) (node (node (lf 102815008792731) (lf 900805692213452828) (lf 1125991174495895590) (lf 102815008792731)) (node (lf 1548349) (lf 9297978755151535980574) (lf 1548349) (lf 1548349)) (node (lf 14430036119) (lf 141297310679060) (lf 14430036119) (lf 14430036119)) (node (lf 14093889002893577470014) (lf 8560172032700990390284) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 40134926082057) (lf 3178789) (lf 9076842997451894620174) (lf 40134926082057)) (node (lf 30239724216359) (lf 7822104113566684741648) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311429) (lf 7600959373956556062766) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 1157536166049300518) (lf 14967038111) (lf 14967038111))) (node (node (lf 43433863553039) (lf 3359055) (lf 9224065673668950442006) (lf 43433863553039)) (node (lf 11879686285) (lf 7379454317788934766616) (lf 11879686285) (lf 11879686285)) (node (lf 58829979639883) (lf 9150512912042392404040) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150666052579048063144) (lf 7305550239107557474312) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 100615582834835) (lf 3416479) (lf 1107970178648211482) (lf 100615582834835)) (node (lf 7986405399) (lf 7822257242551085383708) (lf 7986405399) (lf 7986405399)) (node (lf 5436448785) (lf 141296639574028) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672183) (lf 6124958620587021942796) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 51129237069845) (lf 963857187447791646) (lf 9224480030123436720196) (lf 51129237069845)) (node (lf 16980091061) (lf 8043699237328807100446) (lf 16980091061) (lf 16980091061)) (node (lf 14564384969) (lf 135250735710228) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 1107962482066817036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110511187435657) (lf 3457325) (lf 891797393312530452) (lf 110511187435657)) (node (lf 1035927981531652230) (lf 7526983229984559317008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023109831) (lf 7896044233139708969014) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810649) (lf 1157536168062566468) (lf 1810649) (lf 1810649))) (node (node (lf 113811198828687) (lf 3440993) (lf 8560172038198548529174) (lf 113811198828687)) (node (lf 1564847) (lf 7822320290746845429784) (lf 1564847) (lf 1564847)) (node (lf 59928551710733) (lf 9372026971011221946454) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 6124994647185017716744) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026205551489900678) (lf 810727102260609040) (lf 7453376408669798318116) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 9298122869240100470812) (lf 3825655833) (lf 3825655833)) (node (lf 14698586259) (lf 88520082161676) (lf 14698586259) (lf 14698586259)) (node (lf 136905775456473) (lf 6051207673089068548108) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 34636696870935) (lf 900814488306475052) (lf 9224480033421971603530) (lf 34636696870935)) (node (lf 12819325103) (lf 7379481348182792060968) (lf 12819325103) (lf 12819325103)) (node (lf 16846135515) (lf 1157552657650221078) (lf 16846135515) (lf 16846135515)) (node (lf 3547567) (lf 6124994650483552600078) (lf 3547567) (lf 3547567)))) (node (node (node (lf 15944059559947) (lf 3506491) (lf 91266713174036) (lf 15944059559947)) (node (lf 92919941079177) (lf 8043618164838932889616) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745221) (lf 9371900852629469298742) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 141300532609094) (lf 15638241445) (lf 15638241445))) (node (node (lf 82209907429036952849072140) (lf 3195245) (lf 6125057707475405668378) (lf 82209907429036952849072140)) (node (lf 11879702701) (lf 7379409283991684235292) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769868) (lf 88521021857818) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654084542638) (lf 9076536749378697986056) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1269787) (lf 783709902542848024) (lf 7453367402570055188518) (lf 1269787)) (node (lf 16711622825) (lf 7379481342685233922078) (lf 16711622825) (lf 16711622825)) (node (lf 1745093) (lf 882794047180668942) (lf 1745093) (lf 1745093)) (node (lf 139654890217658) (lf 6125057699778824273932) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 122606218043535) (lf 837769590745808950) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564861) (lf 9297996775047603634216) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1157536165243994138) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 9224065669270903930894) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 17314627594) (lf 3293461) (lf 8560027918612425900046) (lf 17314627594)) (node (lf 1318945) (lf 1135007169977540662) (lf 1318945) (lf 1318945)) (node (lf 1548473) (lf 9371846801737359360040) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 1107970178647597082) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217805837) (lf 3473729) (lf 1044942872669356052) (lf 42334217805837)) (node (lf 128105521160359) (lf 8043681215233716191248) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 9371927874227233570870) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1157552661139882058) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059465) (lf 3375473) (lf 738675008532152346) (lf 114908697059465)) (node (lf 11879686289) (lf 8043492070646436053020) (lf 11879686289) (lf 11879686289)) (node (lf 12322848423588720623686) (lf 725157614459142152) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 13577380161131920359472) (lf 8560036922513145774088) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 50029725442059) (lf 927825091357073432) (lf 8560181054193896308774) (lf 50029725442059)) (node (lf 67624059232283) (lf 6862999530218191224862) (lf 67624059232283) (lf 67624059232283)) (node (lf 12617996333166656798742) (lf 1157536164438687758) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 68727732019293) (lf 738667311950757900) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 10134610055) (lf 3293467) (lf 9224254820455253835790) (lf 10134610055)) (node (lf 95119098552453) (lf 1144030862041055299) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953868503918762827842) (lf 8043699245025388494892) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 8523604055) (lf 141298250907684) (lf 8523604055) (lf 8523604055))) (node (node (lf 918820095555379332) (lf 3424585) (lf 135247849947156) (lf 918820095555379332)) (node (lf 1523884) (lf 6198817661073102192664) (lf 1523884) (lf 1523884)) (node (lf 7969930299079227113608) (lf 9150566947541339553850) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 6124949611188743929864) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1243039680132513813) (lf 3473785) (lf 7453376403172240179226) (lf 1243039680132513813)) (node (lf 11363464596172608667668) (lf 6862999529118679597084) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 122609439662223) (lf 1157536164036034568) (lf 122609439662223) (lf 122609439662223)) (node (lf 136354744402100) (lf 9224281838754483224584) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 120407194820755) (lf 981870486714081308) (lf 9076689904751377694788) (lf 120407194820755)) (node (lf 4094074909) (lf 7822257243650597011486) (lf 4094074909) (lf 4094074909)) (node (lf 5973401685) (lf 91270269943828) (lf 5973401685) (lf 5973401685)) (node (lf 17114783935) (lf 8560181039900245147660) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 92918464454791) (lf 3326245) (lf 738672804676943892) (lf 92918464454791)) (node (lf 100617059377319) (lf 6862891436130552741904) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276964839556) (lf 9372080992216517935150) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 778329) (lf 1107976778603741222) (lf 778329) (lf 778329))) (node (node (lf 9961448981879765196810) (lf 3424597) (lf 8560027923010472411158) (lf 9961448981879765196810)) (node (lf 1433647) (lf 6715425574329711493144) (lf 1433647) (lf 1433647)) (node (lf 99740291233316286277107722) (lf 9372081006510169096264) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255283307) (lf 9224011622776840503304) (lf 8255283307) (lf 8255283307))) (node (node (lf 118209782161559) (lf 3359103) (lf 7453232293481722200100) (lf 118209782161559)) (node (lf 135802102669479) (lf 9297996768450533867548) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448521) (lf 738678858970333196) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371723990) (lf 639588120148426764) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 85837127663781805736280084) (lf 774711499381112872) (lf 1044943972449714246) (lf 85837127663781805736280084)) (node (lf 4228341815) (lf 8043744273325080887326) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 738678859641421846) (lf 14564368537) (lf 14564368537)) (node (lf 3252619) (lf 738668406630416398) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7379454313395251101828) (lf 3506479) (lf 1125984577425457172) (lf 7379454313395251101828)) (node (lf 57727112241189) (lf 6641584550441164013584) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035941177416278150) (lf 7600959378354602573878) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2105561) (lf 1107993271278157892) (lf 2105561) (lf 2105561))) (node (node (lf 927837191354310790) (lf 3162467) (lf 9224263832052555104278) (lf 927837191354310790)) (node (lf 12819226767) (lf 9298077831044803428376) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114897932) (lf 9298276025712291807322) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175128751) (lf 6125012661583527231496) (lf 16175128751) (lf 16175128751))) (node (node (lf 48929945346057) (lf 954842291477438480) (lf 8560199067492894195748) (lf 48929945346057)) (node (lf 3825541145) (lf 9371927859933582409756) (lf 3825541145) (lf 3825541145)) (node (lf 14631469202) (lf 88520215658510) (lf 14631469202) (lf 14631469202)) (node (lf 69827377979483) (lf 8559964867118130970636) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696838159) (lf 1080958476085649452) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325175) (lf 8043591156435308150824) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 1125988427595989014) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293449) (lf 675618016679084046) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 9798992004) (lf 3227927) (lf 7231871352502177021966) (lf 9798992004)) (node (lf 270353) (lf 963880277192015939) (lf 270353) (lf 270353)) (node (lf 1515697) (lf 8855419032465845207080) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 1125988427864424474) (lf 14832853149) (lf 14832853149))) (node (node (lf 9887797121271134789642) (lf 3178821) (lf 909835981346619412) (lf 9887797121271134789642)) (node (lf 128105521160357) (lf 9371864802941729341456) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 9372062982216054931510) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892551) (lf 1157560357721391178) (lf 1892551) (lf 1892551))) (node (node (lf 7674638256168252850312) (lf 3482023) (lf 7305658335394219212826) (lf 7674638256168252850312)) (node (lf 16174686353) (lf 9371657643955939688476) (lf 16174686353) (lf 16174686353)) (node (lf 14027448523) (lf 141296371138568) (lf 14027448523) (lf 14027448523)) (node (lf 16980582613) (lf 7453367386077380771848) (lf 16980582613) (lf 16980582613))) (node (node (lf 50031738740763) (lf 1143997876692082712) (lf 8560199068592405823526) (lf 50031738740763)) (node (lf 11585104751533025091610) (lf 8043591150937750011934) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384919) (lf 78073983500302) (lf 14564384919) (lf 14564384919)) (node (lf 14020102025499227422780) (lf 7453232280287582666764) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 13355901063) (lf 3473693) (lf 9076689875064563744782) (lf 13355901063)) (node (lf 99517413499013) (lf 1135039055815114819) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 9371864818334892130348) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 882796790993436705) (lf 8523603999) (lf 8523603999))) (node (node (lf 7527046286980976582788) (lf 3244363) (lf 6125012669280108625942) (lf 7527046286980976582788)) (node (lf 59927477723173) (lf 7379409281792660979736) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443753096) (lf 9298239979323086733370) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388457) (lf 630578721870413832) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 47832447000599) (lf 3219847) (lf 9224263834251578359834) (lf 47832447000599)) (node (lf 1499191) (lf 6863008536317934354460) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 141296371859464) (lf 1712209) (lf 1712209)) (node (lf 69827109511255) (lf 1107960283043561480) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 981871590655615122) (lf 756691603313459230) (lf 9076707919149887209540) (lf 981871590655615122)) (node (lf 8389107741) (lf 9150422816960100646942) (lf 8389107741) (lf 8389107741)) (node (lf 5973385289) (lf 108862456250388) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 8560199054298754662412) (lf 1056893) (lf 1056893)))) (node (node (node (lf 84122371432581) (lf 3260711) (lf 1044917583901540372) (lf 84122371432581)) (node (lf 127004935774343) (lf 8043483056850111528976) (lf 127004935774343) (lf 127004935774343)) (node (lf 1468216364308684866) (lf 9297978767246163886132) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1056857) (lf 891820483057057825) (lf 1056857) (lf 1056857))) (node (node (lf 96216999387271) (lf 3359063) (lf 7231871356900223533078) (lf 96216999387271)) (node (lf 11879702671) (lf 7600878297068635340824) (lf 11879702671) (lf 11879702671)) (node (lf 13826097355) (lf 9372081008709192351820) (lf 13826097355) (lf 13826097355)) (node (lf 62129722712141) (lf 747672307484491784) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 118208171532423) (lf 3506559) (lf 9224119724561060380708) (lf 118208171532423)) (node (lf 855785096552431766) (lf 9371846795140289593372) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16174948557) (lf 882794047046451212) (lf 16174948557) (lf 16174948557)) (node (lf 1144050110474928310) (lf 747674506507747340) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 846764701413228684) (lf 954855485616971816) (lf 1126008766681940038) (lf 846764701413228684)) (node (lf 4228309039) (lf 9371927861033094037534) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 882794047717539862) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 909805195020632078) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006739467) (lf 3277107) (lf 1044925280483049492) (lf 1006739467)) (node (lf 57727649128485) (lf 7379481334988652527632) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120453701) (lf 9150503894947532996662) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445732885817342951584) (lf 909835981346619425) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 44531361898509) (lf 3309923) (lf 9224281846451064619030) (lf 44531361898509)) (node (lf 7583703087) (lf 9372080980121890029592) (lf 7583703087) (lf 7583703087)) (node (lf 112713566560397) (lf 9372063014101892137072) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114652879) (lf 8559982879317617229832) (lf 17114652879) (lf 17114652879))) (node (node (lf 119307280507017) (lf 1116971880478695440) (lf 1044925280752042020) (lf 119307280507017)) (node (lf 12416639145) (lf 6862945487022662680606) (lf 12416639145) (lf 12416639145)) (node (lf 12544200349672429617172) (lf 725164211931660302) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 69827243499579) (lf 7231817308207136849932) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664234464075638292494) (lf 819750794189783086) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516157) (lf 8855256902879259574312) (lf 516157) (lf 516157)) (node (lf 16846119067) (lf 1157516374034399258) (lf 16846119067) (lf 16846119067)) (node (lf 3293453) (lf 6125012664882062114830) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 11074117765) (lf 3408153) (lf 747675610717143054) (lf 11074117765)) (node (lf 1319057) (lf 1144024264971190339) (lf 1319057) (lf 1319057)) (node (lf 2105521) (lf 9298239969427482083368) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 882795697723179044) (lf 16980353229) (lf 16980353229))) (node (node (lf 95118293082253) (lf 3342661) (lf 1126008766681628692) (lf 95118293082253)) (node (lf 8560081976655523119240) (lf 6198808653873847435288) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 9150485882748046737466) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1157560359734657128) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269907) (lf 3252619) (lf 9076545766473557393434) (lf 1269907)) (node (lf 20535787572) (lf 9371702679952213475356) (lf 20535787572) (lf 20535787572)) (node (lf 14027448463) (lf 1157509775756574728) (lf 14027448463) (lf 14027448463)) (node (lf 16711852213) (lf 7453376393276635529224) (lf 16711852213) (lf 16711852213))) (node (node (lf 10404369013426366930954) (lf 810733699330375708) (lf 1044926380263669798) (lf 10404369013426366930954)) (node (lf 16845889723) (lf 7896026205547059920926) (lf 16845889723) (lf 16845889723)) (node (lf 16577716439) (lf 1125988427059118094) (lf 16577716439) (lf 16577716439)) (node (lf 1153060609606779068) (lf 9224119711366920847372) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 22541666230281) (lf 3408159) (lf 9076707889463073259534) (lf 22541666230281)) (node (lf 1026919682362613892) (lf 6641512492847125954576) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111478853765) (lf 8043618181331607306286) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070879) (lf 891803996489564198) (lf 14967070879) (lf 14967070879))) (node (node (lf 43431850270731) (lf 3457357) (lf 8559982887014198624278) (lf 43431850270731)) (node (lf 11068532865973856010252) (lf 8855148807692109463576) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 43435877294091) (lf 7600977402648716738632) (lf 43435877294091) (lf 43435877294091)) (node (lf 132506789159081) (lf 6051171642093026263048) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1252047979033067543) (lf 3342715) (lf 1044919783193903130) (lf 1252047979033067543)) (node (lf 7986470967) (lf 9371765730346996776988) (lf 7986470967) (lf 7986470967)) (node (lf 5436465169) (lf 725157614727577612) (lf 5436465169) (lf 5436465169)) (node (lf 1684412239320891446) (lf 5534662810227242549260) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1286173) (lf 837756396606275614) (lf 9224416979728653418564) (lf 1286173)) (node (lf 16980091067) (lf 7600959365160463040542) (lf 16980091067) (lf 16980091067)) (node (lf 5973286937) (lf 141302814277652) (lf 5973286937) (lf 5973286937)) (node (lf 2105597) (lf 1044912086612508684) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110511187370117) (lf 3457321) (lf 738675003700232212) (lf 110511187370117)) (node (lf 1035927981531660455) (lf 6715326490739862650896) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 113812943986823) (lf 9372026952319524274228) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827025) (lf 909834881834975265) (lf 1827025) (lf 1827025))) (node (node (lf 96217938911367) (lf 3318163) (lf 9224119716864478986262) (lf 96217938911367)) (node (lf 11745419407) (lf 7527109335172172431384) (lf 11745419407) (lf 11745419407)) (node (lf 51132458688581) (lf 9372081009808703979598) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930637) (lf 74774038609928) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7895918115861830975622) (lf 711647910458277904) (lf 882795694166409252) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 8043708243428550230044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16174948497) (lf 1157536164304470028) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070709319761976) (lf 1044912086343385100) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 990895282853224588) (lf 1144006672785104936) (lf 9224416983027188301898) (lf 990895282853224588)) (node (lf 8523341871) (lf 9372080983420424912926) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195803) (lf 909815645481811990) (lf 67626341195803) (lf 67626341195803)) (node (lf 3449251) (lf 1125977980355641358) (lf 3449251) (lf 3449251)))) (node (node (node (lf 5033287691) (lf 3424565) (lf 891803990382395412) (lf 5033287691)) (node (lf 89464347826477860678565896) (lf 7896026197850478526480) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729796874311) (lf 9150512902146787754038) (lf 57729796874311) (lf 57729796874311)) (node (lf 1884388) (lf 1044943976006484038) (lf 1884388) (lf 1884388))) (node (node (lf 44533509398537) (lf 3309929) (lf 1107967979624955926) (lf 44533509398537)) (node (lf 3288670225) (lf 6641539521041959993372) (lf 3288670225) (lf 3288670225)) (node (lf 990906280989769924) (lf 88520082333708) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139654084739278) (lf 7305649318299359805448) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 972878685320454294) (lf 711652308504789016) (lf 1125990074984267812) (lf 972878685320454294)) (node (lf 12416622745) (lf 7527046288075924013086) (lf 12416622745) (lf 12416622745)) (node (lf 1777877) (lf 738668412871671822) (lf 1777877) (lf 1777877)) (node (lf 139105067032763) (lf 693631315676971020) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 87421577519247) (lf 1144009971319988270) (lf 87421577519247) (lf 87421577519247)) (node (lf 499761) (lf 8043618178033072422952) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 1157533966220705818) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 8559982882616152113166) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 9597689991) (lf 3522841) (lf 7453367389375915655182) (lf 9597689991)) (node (lf 160531650773029) (lf 963883575726948419) (lf 160531650773029) (lf 160531650773029)) (node (lf 581699) (lf 9371765739143089799212) (lf 581699) (lf 581699)) (node (lf 6376087631) (lf 1157536165915082788) (lf 6376087631) (lf 6376087631))) (node (node (lf 112710479093893) (lf 3260743) (lf 1126010965704917012) (lf 112710479093893)) (node (lf 12550791341) (lf 7379400274593406222360) (lf 12550791341) (lf 12550791341)) (node (lf 119310502109321) (lf 8043708259921224646714) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 137449758998636) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801187861) (lf 3375481) (lf 8560172040397571784730) (lf 46732801187861)) (node (lf 3825639445) (lf 6862972507520915324956) (lf 3825639445) (lf 3825639445)) (node (lf 14966972619) (lf 1157532865501102088) (lf 14966972619) (lf 14966972619)) (node (lf 15369674933) (lf 9224263824355973709832) (lf 15369674933) (lf 15369674933))) (node (node (lf 102814874558611) (lf 918820090991370268) (lf 9224480013630762303526) (lf 102814874558611)) (node (lf 4094124085) (lf 9371765731446508404766) (lf 4094124085) (lf 4094124085)) (node (lf 16577650839) (lf 88521021014036) (lf 16577650839) (lf 16577650839)) (node (lf 115457138711704186634616894) (lf 882782500026875916) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1188972293469110281) (lf 3195173) (lf 9224416950041839468558) (lf 1188972293469110281)) (node (lf 1324087980348211239) (lf 7895891089861657165840) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1026937276964864197) (lf 8855337970971087274030) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 17114587343) (lf 1044926383820439590) (lf 17114587343) (lf 17114587343))) (node (node (lf 25840603750411) (lf 3440975) (lf 6125057705276382412822) (lf 25840603750411)) (node (lf 12684992677) (lf 7895963151853741735960) (lf 12684992677) (lf 12684992677)) (node (lf 58829174300683) (lf 8855419050058031251528) (lf 58829174300683) (lf 58829174300683)) (node (lf 8855486620552901755048) (lf 7453124191697502322696) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118207768879251) (lf 3441021) (lf 1125984577426128922) (lf 118207768879251)) (node (lf 34638307581975) (lf 7896044218846057807900) (lf 34638307581975) (lf 34638307581975)) (node (lf 7583965257) (lf 725162012774154252) (lf 7583965257) (lf 7583965257)) (node (lf 136905775308983) (lf 7231763265011608305676) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 33537051025421) (lf 981871586225709086) (lf 8560199086184591867974) (lf 33537051025421)) (node (lf 12684992669) (lf 9371864810638310735902) (lf 12684992669) (lf 12684992669)) (node (lf 16711885015) (lf 141303753916436) (lf 16711885015) (lf 16711885015)) (node (lf 3187075) (lf 1125976880844734476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110512261177481) (lf 3506477) (lf 909811792090447892) (lf 110512261177481)) (node (lf 1384489) (lf 7895918111459421437968) (lf 1384489) (lf 1384489)) (node (lf 118211393151111) (lf 8043618185729653817398) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810641) (lf 1044942876494856260) (lf 1810641) (lf 1810641))) (node (node (lf 783713206245908614) (lf 3473761) (lf 882787997585014806) (lf 783713206245908614)) (node (lf 1433743) (lf 7896107267041817853976) (lf 1433743) (lf 1433743)) (node (lf 59928551661581) (lf 9372081014206750490710) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314407980) (lf 7305586267904576503816) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7896026205551422750854) (lf 819734301515366416) (lf 8560181053094384680996) (lf 7896026205551422750854)) (node (lf 8120639543) (lf 9371909845535072895004) (lf 8120639543) (lf 8120639543)) (node (lf 14698602643) (lf 141296640294924) (lf 14698602643) (lf 14698602643)) (node (lf 16712016057) (lf 6124994649384040972300) (lf 16712016057) (lf 16712016057))) (node (node (lf 52228882915351) (lf 918828887084392492) (lf 1108013059601694824) (lf 52228882915351)) (node (lf 12819325087) (lf 8855220874082240544808) (lf 12819325087) (lf 12819325087)) (node (lf 14832853147) (lf 88520753250326) (lf 14832853147) (lf 14832853147)) (node (lf 3383707) (lf 7231799294908138962958) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42334217674763) (lf 3350935) (lf 1107976775717404692) (lf 42334217674763)) (node (lf 128104447402149) (lf 7527172381168909221904) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 8855401025763917086774) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876165) (lf 1107994370789785670) (lf 1876165) (lf 1876165))) (node (node (lf 82209907429036952849072136) (lf 3244397) (lf 7231862351899992031258) (lf 82209907429036952849072136)) (node (lf 11879702697) (lf 7526983236581629083676) (lf 11879702697) (lf 11879702697)) (node (lf 990904631520952460) (lf 17247862817) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139653413453998) (lf 9224110701968642834440) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 17044376608779) (lf 810731500307120152) (lf 8560172046994641551398) (lf 17044376608779)) (node (lf 16711622809) (lf 7527055295275178770462) (lf 16711622809) (lf 16711622809)) (node (lf 14564368581) (lf 1157532865903755278) (lf 14564368581) (lf 14564368581)) (node (lf 1144052860663316666) (lf 7231862344203410636812) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8191075032088930599054) (lf 900819985864613942) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564857) (lf 9371783751342576058408) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 1044923634571608090) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 6125057700878335901710) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1106053) (lf 3326229) (lf 738668411462385678) (lf 1106053)) (node (lf 270367) (lf 1144014369366499382) (lf 270367) (lf 270367)) (node (lf 1548465) (lf 9371864816135868874792) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 1107974029354909722) (lf 14832853205) (lf 14832853205))) (node (node (lf 9887652997286160605194) (lf 3506497) (lf 107759387836436) (lf 9887652997286160605194)) (node (lf 128104447402121) (lf 9150485859658302554128) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125765) (lf 9150666024534118629430) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 111061479817290) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697043081) (lf 3408241) (lf 9076536759274302636058) (lf 114908697043081)) (node (lf 16174686381) (lf 8855148809891132719132) (lf 16174686381) (lf 16174686381)) (node (lf 12322785372643846045710) (lf 639585922534457352) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 111225898279994892218925104) (lf 747672312182259720) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50031738724379) (lf 963853888912908312) (lf 891803992932794406) (lf 50031738724379)) (node (lf 8254906427) (lf 7379508364282998194206) (lf 8254906427) (lf 8254906427)) (node (lf 12618104422856315822102) (lf 1044923633766301710) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 68727732019261) (lf 9224110704167666089996) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11208351879) (lf 3375389) (lf 7453376396575170412558) (lf 11208351879)) (node (lf 125905692598437) (lf 1080981565829988419) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459208065542299714) (lf 8855355984270085161004) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 6376054815) (lf 1157560355171254308) (lf 6376054815) (lf 6376054815))) (node (node (lf 918828891648401540) (lf 3457353) (lf 137447141638164) (lf 918828891648401540)) (node (lf 1523886) (lf 6641539518842936737816) (lf 1523886) (lf 1523886)) (node (lf 8560226109437932765320) (lf 9298140900131284402234) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 7305541231908302716936) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 3506553) (lf 8560181047596826542106) (lf 1237015)) (node (lf 12416622757) (lf 7379508363183486566428) (lf 12416622757) (lf 12416622757)) (node (lf 13893165199) (lf 1044923633363648520) (lf 13893165199) (lf 13893165199)) (node (lf 138553767657652) (lf 1044909887589253128) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 120409073901723) (lf 1116978477548462108) (lf 9224263857341322543172) (lf 120409073901723)) (node (lf 8389107765) (lf 7896044219945569435678) (lf 8389107765) (lf 8389107765)) (node (lf 5973401673) (lf 91268122460180) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099733975230) (lf 891789699281633292) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110510650499207) (lf 3162407) (lf 882787994900283412) (lf 110510650499207)) (node (lf 96218610196615) (lf 7379400270195359711248) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 7527091336166825705524) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 1157560355305472038) (lf 778321) (lf 778321))) (node (node (lf 9961593097067841052682) (lf 3473749) (lf 738672809508896790) (lf 9961593097067841052682)) (node (lf 1360121175547961358) (lf 7379508360984463310872) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 99740291233317385788735498) (lf 9371927886321861476428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 675614712372822024) (lf 7315742795) (lf 7315742795))) (node (node (lf 100615985488019) (lf 3383707) (lf 8560036937906308562980) (lf 100615985488019)) (node (lf 105015642742935) (lf 9371783744745506291740) (lf 105015642742935) (lf 105015642742935)) (node (lf 16174948559) (lf 1157515273583230988) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371723958) (lf 9224011624975863758860) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 85837127663781805736280076) (lf 819747495654899752) (lf 9076843028238220197958) (lf 85837127663781805736280076)) (node (lf 4228341807) (lf 8855419026968287068190) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 1157515274254319638) (lf 16711885001) (lf 16711885001)) (node (lf 3260675) (lf 747675606019375118) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7379454317793297612932) (lf 3162419) (lf 747687700647411732) (lf 7379454317793297612932)) (node (lf 57727649128487) (lf 7379454313390888255504) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035945575462789254) (lf 8855337975369133785142) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1777825) (lf 1157560357318737988) (lf 1777825) (lf 1777825))) (node (node (lf 1187857) (lf 3195235) (lf 8560199059796312801302) (lf 1187857)) (node (lf 3288719405) (lf 9371864807339775852568) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 9372063002007264231514) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734799) (lf 7231817306008113594376) (lf 17114734799) (lf 17114734799))) (node (node (lf 84628054252200188107210772) (lf 963849490866397200) (lf 909817291930681380) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 9372026939125384740892) (lf 8120639529) (lf 8120639529)) (node (lf 14631485586) (lf 141296773791758) (lf 14631485586) (lf 14631485586)) (node (lf 69827377979451) (lf 675616917167456268) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882882575) (lf 1116987273641484332) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819226783) (lf 9297969753449839362088) (lf 12819226783) (lf 12819226783)) (node (lf 122610245001371) (lf 1157562553255018518) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 9076473702282449567758) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 9463472261) (lf 3277079) (lf 7305658328797149446158) (lf 9463472261)) (node (lf 1319071) (lf 1080973869248479299) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 9150566937645734903848) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 1157562553523453978) (lf 14832804045) (lf 14832804045))) (node (node (lf 86321394720901) (lf 3195205) (lf 1044943972181000212) (lf 86321394720901)) (node (lf 128104447385737) (lf 9372026932528314974224) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 9372080996614564446262) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892519) (lf 1126010968322555978) (lf 1892519) (lf 1892519))) (node (node (lf 7674638256168252833928) (lf 3506545) (lf 7453232287984164061210) (lf 7674638256168252833928)) (node (lf 3959873589) (lf 6862945485923151052828) (lf 3959873589) (lf 3959873589)) (node (lf 114912858300559) (lf 725162012505718792) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980582581) (lf 8560172030501967134728) (lf 16980582581) (lf 16980582581))) (node (node (lf 50031738707979) (lf 711654507528044572) (lf 909818391442309158) (lf 50031738707979)) (node (lf 12685107355) (lf 8855247890182446678046) (lf 12685107355) (lf 12685107355)) (node (lf 135804250415303) (lf 141296774512654) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025498287898684) (lf 8560036924712169029644) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 9224263827654508593166) (lf 13356032135)) (node (lf 125906229502117) (lf 1144046255204073539) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 9372026947921477763116) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070935) (lf 882796797234806822) (lf 14967070935) (lf 14967070935))) (node (node (lf 1171471) (lf 3293515) (lf 7231817313704694988822) (lf 1171471)) (node (lf 59926403915789) (lf 7526983234382605828120) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 9372026955618059157562) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 9224002615577585745928) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 47832447049751) (lf 3244411) (lf 8560199061995336056858) (lf 47832447049751)) (node (lf 3825655831) (lf 7379517370382741323804) (lf 3825655831) (lf 3825655831)) (node (lf 5436465229) (lf 1107974028146950152) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 1125974681821478920) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981886983952629915) (lf 783713201077731358) (lf 9224281871739832057924) (lf 981886983952629915)) (node (lf 12685107381) (lf 9297996769550045495326) (lf 12685107381) (lf 12685107381)) (node (lf 8120901717) (lf 111061479538708) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 909804097791148044) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92918464454789) (lf 3309863) (lf 82470620020756) (lf 92918464454789)) (node (lf 100617059360903) (lf 9371648630159615164432) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468220762355195970) (lf 9371765743541136310324) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 106390194915959185433296928) (lf 891820489163980868) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113809185431687) (lf 3424599) (lf 7305658333195195957270) (lf 113809185431687)) (node (lf 1450159) (lf 7896026202248525037592) (lf 1450159) (lf 1450159)) (node (lf 14631403723) (lf 9150666037728258162766) (lf 14631403723) (lf 14631403723)) (node (lf 62129722712109) (lf 891787497707831304) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 118209782210711) (lf 3539327) (lf 7305793448880598712356) (lf 118209782210711)) (node (lf 1107989974287311014) (lf 7896125283639350624284) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14027432081) (lf 1157532865769537548) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 882782497342128140) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084556) (lf 1080956277062393896) (lf 9224480031222948347974) (lf 990879889489084556)) (node (lf 4228309023) (lf 9298239963929923944478) (lf 4228309023) (lf 4228309023)) (node (lf 51133398212635) (lf 1157532866440626198) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 1044913185855012878) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1812045835) (lf 3309875) (lf 90167201529876) (lf 1812045835)) (node (lf 57728185999397) (lf 7379508356586416799760) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 9371864823832450269238) (lf 48933166964805) (lf 48933166964805)) (node (lf 876611) (lf 909835987185123398) (lf 876611) (lf 876611))) (node (node (lf 26939175854089) (lf 3342691) (lf 1044917584170647574) (lf 26939175854089)) (node (lf 3288703017) (lf 6198817663272125448220) (lf 3288703017) (lf 3288703017)) (node (lf 121509793849485) (lf 9372081028500401651824) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114652847) (lf 9076491713382424199176) (lf 17114652847) (lf 17114652847))) (node (node (lf 119309428007049) (lf 1134986279256612880) (lf 9076843009546522525732) (lf 119309428007049)) (node (lf 12416639129) (lf 7379454321087469649950) (lf 12416639129) (lf 12416639129)) (node (lf 1531274456747122708) (lf 1157509776159227918) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 13946297033705294348346) (lf 7305604284502109274124) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 86441664369572614550798358) (lf 927837185984978990) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516153) (lf 9150404808059149271080) (lf 516153) (lf 516153)) (node (lf 138003407790235) (lf 882794047985975322) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326221) (lf 7231817309306648477710) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 13221601413) (lf 3424537) (lf 9076545759876487626766) (lf 13221601413)) (node (lf 1351717) (lf 1080976068271767619) (lf 1351717) (lf 1351717)) (node (lf 2105505) (lf 9372026945722454507560) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 891802890870751265) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479126669) (lf 3162439) (lf 1044946171204288532) (lf 112710479126669)) (node (lf 8560118005452542083208) (lf 6641530511643681980440) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 9371846811632964010042) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1157562558757945448) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 3277175) (lf 9224119719063502241818) (lf 29139004497941)) (node (lf 20535787574) (lf 7379472334386467536924) (lf 20535787574) (lf 20535787574)) (node (lf 122609439695047) (lf 738678858701897736) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980418773) (lf 8560181037701221892104) (lf 16980418773) (lf 16980418773))) (node (node (lf 10404369013426501148682) (lf 819740898585133084) (lf 9224416963235979001894) (lf 10404369013426501148682)) (node (lf 16845856923) (lf 8043600158137004769310) (lf 16845856923) (lf 16845856923)) (node (lf 14967038103) (lf 1157562552718147598) (lf 14967038103) (lf 14967038103)) (node (lf 2089087) (lf 7305793435686459179020) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40133852274697) (lf 3440927) (lf 9224281842053018107918) (lf 40133852274697)) (node (lf 1026919682631049348) (lf 7379382255796850196496) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377247941) (lf 9297996778346138517550) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038159) (lf 1157533967026012198) (lf 14967038159) (lf 14967038159))) (node (node (lf 25840603766799) (lf 3490125) (lf 693636813235109910) (lf 25840603766799)) (node (lf 90673421238059478307602444) (lf 9297870665461944008728) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 58829979623499) (lf 9371864833728054919240) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835670185) (lf 6124958618387998687240) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1252047979033116695) (lf 3375485) (lf 9076843004048964386842) (lf 1252047979033116695)) (node (lf 3691307031) (lf 7379535384781250838556) (lf 3691307031) (lf 3691307031)) (node (lf 5436448841) (lf 1157503178955145228) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537855774774) (lf 5682236762817187397644) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 15944730714125) (lf 900806791725080606) (lf 1107993268392394820) (lf 15944730714125)) (node (lf 12685058221) (lf 8043681222930297585694) (lf 12685058221) (lf 12685058221)) (node (lf 8120901657) (lf 10805411860) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 9076842996352382992396) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261111941) (lf 3375405) (lf 747682203089190932) (lf 110512261111941)) (node (lf 1035923583082487942) (lf 6862900443329807499280) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023060679) (lf 9372080995515052818484) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105567) (lf 909834887673495620) (lf 2105567) (lf 2105567))) (node (node (lf 113810124955783) (lf 3375457) (lf 7305793441184017317910) (lf 113810124955783)) (node (lf 1433767) (lf 8043618169236979400728) (lf 1433767) (lf 1433767)) (node (lf 59928551710789) (lf 9372026969911710318676) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 1107960283042840584) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7896026205551489900690) (lf 774698305241579536) (lf 9076680879959936892964) (lf 7896026205551489900690)) (node (lf 1107989974220062870) (lf 8043735265026314502172) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14698602709) (lf 1044923633632083980) (lf 14698602709) (lf 14698602709)) (node (lf 16712130793) (lf 76973061865484) (lf 16712130793) (lf 16712130793))) (node (node (lf 1302559) (lf 819749694678155308) (lf 1107996566927278154) (lf 1302559)) (node (lf 8523341855) (lf 7379472340983537303592) (lf 8523341855) (lf 8523341855)) (node (lf 67626072629275) (lf 1157536164975558678) (lf 67626072629275) (lf 67626072629275)) (node (lf 3482023) (lf 5682272792713718054926) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033385995) (lf 3359031) (lf 909818389160312852) (lf 5033385995)) (node (lf 97318121824421) (lf 9150404794865009737744) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964745) (lf 9371873831031705026614) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908965) (lf 1157552660871446598) (lf 1908965) (lf 1908965))) (node (node (lf 82208726765350394861289480) (lf 3342697) (lf 1125982378402873366) (lf 82208726765350394861289480)) (node (lf 7583703081) (lf 6715326497336932417564) (lf 7583703081) (lf 7583703081)) (node (lf 8117504253868195217548) (lf 88520216551438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654084739246) (lf 7453223270889304653832) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 7969822190145161576584) (lf 756688304778575896) (lf 9224480012531250675748) (lf 7969822190145161576584)) (node (lf 16711622837) (lf 8043555122140730982430) (lf 16711622837) (lf 16711622837)) (node (lf 14832804037) (lf 747686058359308302) (lf 14832804037) (lf 14832804037)) (node (lf 140204578660539) (lf 9076491715581447454732) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218076303) (lf 900818886352986164) (lf 122606218076303) (lf 122606218076303)) (node (lf 466993) (lf 8855274917277769089064) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 909811792090505242) (lf 8389369947) (lf 8389369947)) (node (lf 3293455) (lf 693632415188598798) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 10134560903) (lf 3195163) (lf 8560172033800502018062) (lf 10134560903)) (node (lf 160532187643941) (lf 1080977167783411779) (lf 160532187643941) (lf 160532187643941)) (node (lf 614467) (lf 7527109346167288709164) (lf 614467) (lf 614467)) (node (lf 8523604059) (lf 1044925284308811812) (lf 8523604059) (lf 8523604059))) (node (node (lf 112711552835717) (lf 3293511) (lf 127550597431316) (lf 112711552835717)) (node (lf 12483674284) (lf 7526974227183351070744) (lf 12483674284) (lf 12483674284)) (node (lf 128106595131529) (lf 8043735281518988918842) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 141304022384748) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1243022086335823893) (lf 3408249) (lf 882790196608270362) (lf 1243022086335823893)) (node (lf 4094074917) (lf 7379481341585722294300) (lf 4094074917) (lf 4094074917)) (node (lf 122609439694991) (lf 891801246032773128) (lf 122609439694991) (lf 122609439694991)) (node (lf 138555109966036) (lf 8560199052099731406856) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 120407060603027) (lf 927827290380328988) (lf 7453376426261984362564) (lf 120407060603027)) (node (lf 4094124061) (lf 7379535385880762466334) (lf 4094124061) (lf 4094124061)) (node (lf 135804116066455) (lf 141297579147284) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093889002893577273406) (lf 9076680866765797359628) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1188989885655154697) (lf 3227941) (lf 1125977980356362254) (lf 1188989885655154697)) (node (lf 161631296618535) (lf 5829873768000938803216) (lf 161631296618535) (lf 161631296618535)) (node (lf 954875284611965060) (lf 9150485876150976970798) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14966972575) (lf 1157552658723962918) (lf 14966972575) (lf 14966972575))) (node (node (lf 43432789794827) (lf 3457359) (lf 7231862349700968775702) (lf 43432789794827)) (node (lf 11611185293) (lf 7527046284777389129752) (lf 11611185293) (lf 11611185293)) (node (lf 99740291233317385855918146) (lf 9298239987019668127816) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9150634525732254580904) (lf 8559928836122088685576) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 100615985504407) (lf 3473789) (lf 9224480007033692536858) (lf 100615985504407)) (node (lf 65424633159703) (lf 8043618171436002656284) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436416017) (lf 1157507577001721868) (lf 5436416017) (lf 5436416017)) (node (lf 140204310323415) (lf 7305550241306580729868) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 51129237069837) (lf 1080950779504255006) (lf 909835983628353606) (lf 51129237069837)) (node (lf 16980091053) (lf 8043708244528061857822) (lf 16980091053) (lf 16980091053)) (node (lf 14564384921) (lf 137449758998548) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 9224479999337111142412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261243017) (lf 3522861) (lf 1044919782924828692) (lf 110512261243017)) (node (lf 26940786663461) (lf 8043492064049366286352) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023044231) (lf 9150422830154240180278) (lf 127008023044231) (lf 127008023044231)) (node (lf 2105565) (lf 1157552660737228868) (lf 2105565) (lf 2105565))) (node (node (lf 927828394321764486) (lf 3490145) (lf 7453376400973216923670) (lf 927828394321764486)) (node (lf 105015105872015) (lf 8043681219631762702360) (lf 105015105872015) (lf 105015105872015)) (node (lf 59929625468941) (lf 9150666044325327929434) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429734148749316948012) (lf 7453160220494521352200) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1253401) (lf 900799095143686160) (lf 891802893421166628) (lf 1253401)) (node (lf 3825639465) (lf 8855419025868775440412) (lf 3825639465) (lf 3825639465)) (node (lf 14631485652) (lf 1107974028415385612) (lf 14631485652) (lf 14631485652)) (node (lf 16711884985) (lf 7231799293808627335180) (lf 16711884985) (lf 16711884985))) (node (node (lf 34636696870927) (lf 927836086473351212) (lf 1126027458379612264) (lf 34636696870927)) (node (lf 17114325179) (lf 9150368779262130241576) (lf 17114325179) (lf 17114325179)) (node (lf 14967070923) (lf 141297311383574) (lf 14967070923) (lf 14967070923)) (node (lf 3178761) (lf 7305586271203111387150) (lf 3178761) (lf 3178761)))) (node (node (node (lf 24740957921293) (lf 3375425) (lf 1125991174495322132) (lf 24740957921293)) (node (lf 97318121824393) (lf 7600959357463881646096) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 9150548930943806783542) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876133) (lf 1157560357452955718) (lf 1876133) (lf 1876133))) (node (node (lf 82209907429036952849055752) (lf 3309933) (lf 7305649328194964455450) (lf 82209907429036952849055752)) (node (lf 11879702673) (lf 7600770212876601507868) (lf 11879702673) (lf 11879702673)) (node (lf 990906280989720716) (lf 725156514947497992) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974385) (lf 7231871349203642138632) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 819738699561877528) (lf 882796793678037030) (lf 32437673631771)) (node (lf 1531963) (lf 8043564129339985739806) (lf 1531963) (lf 1531963)) (node (lf 14832804037) (lf 891801246435426318) (lf 14832804037) (lf 14832804037)) (node (lf 138555311210682) (lf 7305649320498383061004) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 8191210140627843104918) (lf 927841584031490102) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564849) (lf 7600959370658021179432) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 1157552657918656538) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 7231862345302922264590) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1204357) (lf 3162391) (lf 9076536752677232869390) (lf 1204357)) (node (lf 270365) (lf 963872580610580538) (lf 270365) (lf 270365)) (node (lf 1548449) (lf 8855364989270316662824) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 1107970179386490906) (lf 14832853197) (lf 14832853197))) (node (node (lf 9887797112474236461066) (lf 3522881) (lf 1107993268392067092) (lf 9887797112474236461066)) (node (lf 97318121808009) (lf 9298059812248247402512) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 9372026953419035902006) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 141300801044554) (lf 15638257831) (lf 15638257831))) (node (node (lf 6493974569610265067656) (lf 3441009) (lf 9224110711864247484442) (lf 6493974569610265067656)) (node (lf 11879653521) (lf 9150296715071022415900) (lf 11879653521) (lf 11879653521)) (node (lf 12322848423588720590862) (lf 1157503178686709768) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175145169) (lf 9224119709167897591816) (lf 16175145169) (lf 16175145169))) (node (node (lf 32437673615371) (lf 981868287690825752) (lf 9076689888258703278118) (lf 32437673615371)) (node (lf 67624193450011) (lf 7527082316872943042590) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384967) (lf 1157552657113350158) (lf 14564384967) (lf 14564384967)) (node (lf 14020102025499227553884) (lf 7231871351402665394188) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 8560181040999756775438) (lf 13355835527)) (node (lf 99517145063557) (lf 1135024762163740739) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463588810818) (lf 9150503889449974857772) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 8523604047) (lf 1125990077601628196) (lf 8523604047) (lf 8523604047))) (node (node (lf 918828892453732493) (lf 3539273) (lf 1126035154961088532) (lf 918828892453732493)) (node (lf 1417261) (lf 6715326495137909162008) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 9371927876426256826426) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803301) (lf 7453115184498247565320) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 30238650343447) (lf 3539321) (lf 891797395863027738) (lf 30238650343447)) (node (lf 12685058213) (lf 7527082315773431414812) (lf 12685058213) (lf 12685058213)) (node (lf 14966972559) (lf 1157552656710696968) (lf 14966972559) (lf 14966972559)) (node (lf 1135043460841767092) (lf 9076842994153359736840) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 120409073868947) (lf 1134992876326379548) (lf 8560199085085080240196) (lf 120409073868947)) (node (lf 4094009373) (lf 8043618172535514284062) (lf 4094009373) (lf 4094009373)) (node (lf 8120901719) (lf 141298384551956) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 9076689873965052117004) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001325703) (lf 3211559) (lf 891795194289242132) (lf 92919001325703)) (node (lf 127005338443943) (lf 7526974222785304559632) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 7896026217641687826484) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 1125991177113255974) (lf 761945) (lf 761945))) (node (node (lf 9961593105863934074890) (lf 3490133) (lf 9076536757075279380502) (lf 9961593105863934074890)) (node (lf 11142112670088899641358) (lf 7896017195049270280216) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 120410416455883) (lf 9372026965513663807564) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255266891) (lf 693629111150739464) (lf 8255266891) (lf 8255266891))) (node (node (lf 118208171532435) (lf 3408255) (lf 747687705345048612) (lf 118208171532435)) (node (lf 135802505322663) (lf 7527172387765978988572) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027448465) (lf 747686058225090572) (lf 14027448465) (lf 14027448465)) (node (lf 1144050661371592886) (lf 675616911396077580) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 85837127663781805736230924) (lf 900812289283219496) (lf 9224416980828165046342) (lf 85837127663781805736230924)) (node (lf 4228341791) (lf 9150566932148176764958) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 747686058896179222) (lf 14564270233) (lf 14564270233)) (node (lf 3285391) (lf 882783596853755918) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7379454317793767399558) (lf 3195187) (lf 891802890870751252) (lf 7379454317793767399558)) (node (lf 57727112241161) (lf 7379472327789397770256) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575865442438) (lf 9150485880549023481910) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2105553) (lf 1126007669787672644) (lf 2105553) (lf 2105553))) (node (node (lf 9346855575561) (lf 3228003) (lf 909809595349286934) (lf 9346855575561)) (node (lf 3288719401) (lf 7896134288639582126104) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082829) (lf 9372081016405773746266) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734767) (lf 7305604282303086018568) (lf 17114734767) (lf 17114734767))) (node (node (lf 84628054252200188107210760) (lf 981863889644314640) (lf 9076707901557701165092) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 9372062967922403770396) (lf 8120639513) (lf 8120639513)) (node (lf 1744981) (lf 725162012908371982) (lf 1744981) (lf 1744981)) (node (lf 68727731871803) (lf 6051225687487578062860) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52231030431767) (lf 1135001672419401772) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325167) (lf 7379517376979811090472) (lf 17114325167) (lf 17114325167)) (node (lf 16846119115) (lf 738678859909857306) (lf 16846119115) (lf 16846119115)) (node (lf 3178765) (lf 9224047654872394416142) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 11074084997) (lf 3293463) (lf 7453232281387094294542) (lf 11074084997)) (node (lf 1319069) (lf 1117002666804314179) (lf 1319069) (lf 1319069)) (node (lf 2105529) (lf 9298140890235679752232) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 747687708901818404) (lf 16980353237) (lf 16980353237))) (node (node (lf 95117487743109) (lf 3227973) (lf 108858899480596) (lf 95117487743109)) (node (lf 6789194545579406164104) (lf 9372080975723843518480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906183) (lf 8043681238323460374586) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 1157562556744679498) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403111059) (lf 3539313) (lf 8560036932408750424090) (lf 10403111059)) (node (lf 168229171806260) (lf 7379454319987958022172) (lf 168229171806260) (lf 168229171806260)) (node (lf 14027448519) (lf 1157507576733286408) (lf 14027448519) (lf 14027448519)) (node (lf 16711983317) (lf 882780301003620360) (lf 16711983317) (lf 16711983317))) (node (node (lf 10404224882845128286218) (lf 774704902311346204) (lf 9076707902657212792870) (lf 10404224882845128286218)) (node (lf 16845873339) (lf 6863008537417445982238) (lf 16845873339) (lf 16845873339)) (node (lf 119311441649815) (lf 1107974028549603342) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599005) (lf 747674511205515276) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 7305658333200028598407) (lf 3522845) (lf 8560199055398266290190) (lf 7305658333200028598407)) (node (lf 1026919682631073957) (lf 1144052852273938499) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 112713432342661) (lf 9372080991117006307372) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070927) (lf 882796795087323174) (lf 14967070927) (lf 14967070927))) (node (node (lf 17043571204107) (lf 3342667) (lf 7305604289999667413014) (lf 17043571204107)) (node (lf 11068316686594672459788) (lf 7895918115857467949080) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 50033081294923) (lf 9298276008120105762874) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803273) (lf 639585915219591176) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1252030385236410391) (lf 3277179) (lf 909811794372542490) (lf 1252030385236410391)) (node (lf 4228309031) (lf 7527091322972686172188) (lf 4228309031) (lf 4228309031)) (node (lf 5436465225) (lf 1157560353292206088) (lf 5436465225) (lf 5436465225)) (node (lf 66528440148023) (lf 9224479997138087886856) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983818403986) (lf 810734798842003486) (lf 1044942872938086468) (lf 981886983818403986)) (node (lf 12685107373) (lf 9371783745845017919518) (lf 12685107373) (lf 12685107373)) (node (lf 5973385241) (lf 141300800765972) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 9076707888363561631756) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110510650499205) (lf 3326247) (lf 1107967979624251412) (lf 110510650499205)) (node (lf 127005875364007) (lf 6420178585559972954128) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468220762757849154) (lf 8043618184630142189620) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827037) (lf 891820487016497220) (lf 1827037) (lf 1827037))) (node (node (lf 96217938927759) (lf 3473751) (lf 7453232285785140805654) (lf 96217938927759)) (node (lf 11879702695) (lf 9371765728147973521432) (lf 11879702695) (lf 11879702695)) (node (lf 14631420107) (lf 9372026966613175435342) (lf 14631420107) (lf 14631420107)) (node (lf 68726792478765) (lf 909801896485748744) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118209782145159) (lf 684626312694005776) (lf 7453367401470543560740) (lf 118209782145159)) (node (lf 1107989974287310998) (lf 8043699236229295472668) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16174948553) (lf 891801246301208588) (lf 16174948553) (lf 16174948553)) (node (lf 13872528070710259286072) (lf 891789696731086860) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 990895282853224602) (lf 1116985074618228776) (lf 1044946171472969802) (lf 990895282853224602)) (node (lf 8523341879) (lf 9372026940224896368670) (lf 8523341879) (lf 8523341879)) (node (lf 67626206978075) (lf 891801246972297238) (lf 67626206978075) (lf 67626206978075)) (node (lf 3350935) (lf 78072573493262) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033271307) (lf 3326259) (lf 1125990074983677972) (lf 5033271307)) (node (lf 57727112224777) (lf 7822230214356251344912) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 7896134305132256542774) (lf 57729259987013) (lf 57729259987013)) (node (lf 23757406274) (lf 909835985037639750) (lf 23757406274) (lf 23757406274))) (node (node (lf 44531361898505) (lf 3178857) (lf 9076843001849941131286) (lf 44531361898505)) (node (lf 3288702993) (lf 6346391615862070296604) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 9372081032898448162936) (lf 114912724033677) (lf 114912724033677)) (node (lf 15503843503) (lf 6125057697579801018376) (lf 15503843503) (lf 15503843503))) (node (node (lf 828750302635278472) (lf 1143993478645571600) (lf 9224416962136467374116) (lf 828750302635278472)) (node (lf 16711622839) (lf 8043537107742221467678) (lf 16711622839) (lf 16711622839)) (node (lf 12544200349672429617172) (lf 738668406630522894) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 13946306040904549089338) (lf 7453178237092054122508) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 86441664369572614550798350) (lf 963865983540813870) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516145) (lf 9371765736944066543656) (lf 516145) (lf 516145)) (node (lf 9224371956933029609626) (lf 1157532866709061658) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 7305604285601620901902) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 13221798021) (lf 3473689) (lf 9224119712466432475150) (lf 13221798021)) (node (lf 29140078370853) (lf 1135019264605519939) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445588753034933305504) (lf 9372062974519473537064) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353181) (lf 891802896977936420) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552868493) (lf 3211591) (lf 111057922768916) (lf 112711552868493)) (node (lf 8560118009301034123400) (lf 6715317487938654404632) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 8043699252721969889338) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 135250735710316) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46731190542357) (lf 3309943) (lf 7305793443383040573466) (lf 46731190542357)) (node (lf 1482805) (lf 8043555121041219354652) (lf 1482805) (lf 1482805)) (node (lf 13893198023) (lf 747686057956655112) (lf 13893198023) (lf 13893198023)) (node (lf 16980418741) (lf 891787500258377736) (lf 16980418741) (lf 16980418741))) (node (node (lf 87421711769747) (lf 837755297094647836) (lf 1107976775717978150) (lf 87421711769747)) (node (lf 1126004373065261210) (lf 9150404802561591132190) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16577650887) (lf 88520752545812) (lf 16577650887) (lf 16577650887)) (node (lf 69827243728991) (lf 7453367388276404027404) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 40134926016521) (lf 3490079) (lf 1044913186124136462) (lf 40134926016521)) (node (lf 1368103) (lf 7526956208386795044880) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 9371783754641110941742) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587351) (lf 909818394999078950) (lf 17114587351) (lf 17114587351))) (node (node (lf 43432789811215) (lf 3539277) (lf 9076491721079005593622) (lf 43432789811215)) (node (lf 11879686309) (lf 6641584554839210524696) (lf 11879686309) (lf 11879686309)) (node (lf 58829040082955) (lf 8855365006862502707272) (lf 58829040082955) (lf 58829040082955)) (node (lf 9150666052579048063176) (lf 7231763262812585050120) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 87421443301523) (lf 3391869) (lf 9224416956638909235226) (lf 87421443301523)) (node (lf 7986405415) (lf 7600896313666168111132) (lf 7986405415) (lf 7986405415)) (node (lf 7583965261) (lf 88520081440780) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672215) (lf 6051171644292049518604) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 33537051025429) (lf 927828389891956766) (lf 1126007667170312260) (lf 33537051025429)) (node (lf 12685058205) (lf 7600977379558972555294) (lf 12685058205) (lf 12685058205)) (node (lf 14564384981) (lf 17247862804) (lf 14564384981) (lf 14564384981)) (node (lf 2105585) (lf 9224416948942327840780) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92919001391241) (lf 3391789) (lf 882790193923571732) (lf 92919001391241)) (node (lf 1035927981128999046) (lf 7379409277394614468624) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118210990497927) (lf 7379535399074901999670) (lf 118210990497927) (lf 118210990497927)) (node (lf 1826977) (lf 909834885526011972) (lf 1826977) (lf 1826977))) (node (node (lf 113811198697607) (lf 3408225) (lf 7453367393773962166294) (lf 113811198697607)) (node (lf 12819226767) (lf 7527172385566955733016) (lf 12819226767) (lf 12819226767)) (node (lf 42336231399437) (lf 9372081013107238862932) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 1125974681820758024) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7896026202252887867526) (lf 783705504496336912) (lf 9224254832549881741348) (lf 7896026202252887867526)) (node (lf 3825655849) (lf 8043744272225569259548) (lf 3825655849) (lf 3825655849)) (node (lf 14430150803) (lf 1157552656979132428) (lf 14430150803) (lf 14430150803)) (node (lf 16712130777) (lf 5682272791614206427148) (lf 16712130777) (lf 16712130777))) (node (node (lf 17044242358287) (lf 837764093187670060) (lf 1126010965705195594) (lf 17044242358287)) (node (lf 12819325111) (lf 7527046293573482151976) (lf 12819325111) (lf 12819325111)) (node (lf 14832853195) (lf 1044923634303172630) (lf 14832853195) (lf 14832853195)) (node (lf 3514795) (lf 6051207674188580175886) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 3522871) (lf 1044926379994693652) (lf 1155085)) (node (lf 101716168335525) (lf 9371765723749927010320) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 7896161326730020814902) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 108862456561734) (lf 15638241477) (lf 15638241477))) (node (node (lf 82209907356971112272592904) (lf 3178861) (lf 9224480004834669281302) (lf 82209907356971112272592904)) (node (lf 7583703057) (lf 6862900449926877265948) (lf 7583703057) (lf 7583703057)) (node (lf 936861435992506508) (lf 10805583892) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131956832059566) (lf 8560027915313891016712) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 972878685320454280) (lf 774702703288090648) (lf 7305793449980110340134) (lf 972878685320454280)) (node (lf 12416524441) (lf 6862972508620426952734) (lf 12416524441) (lf 12416524441)) (node (lf 1810645) (lf 1157516373229092878) (lf 1810645) (lf 1810645)) (node (lf 139654890217690) (lf 9224065668171392303116) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 105014031999119) (lf 954862082686738484) (lf 105014031999119) (lf 105014031999119)) (node (lf 96718788214909369626001440) (lf 9150422822457658785832) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 909815645750247450) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 9076491716680959082510) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 11208302727) (lf 3244315) (lf 882783599538503694) (lf 11208302727)) (node (lf 160532187676709) (lf 1117005965339246659) (lf 160532187676709) (lf 160532187676709)) (node (lf 1613893) (lf 8043618180232095678508) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 1157552658589745188) (lf 6376087583) (lf 6376087583))) (node (node (lf 112711552966797) (lf 3342663) (lf 1108013059601661972) (lf 112711552966797)) (node (lf 12483674284) (lf 7895909108658213191704) (lf 12483674284) (lf 12483674284)) (node (lf 128107668906121) (lf 8043744288718243676218) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621357445551554600) (lf 1157562559697469558) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1243039678521868309) (lf 3424633) (lf 9076680874462378754074) (lf 1243039678521868309)) (node (lf 4094074901) (lf 8043564128240474112028) (lf 4094074901) (lf 4094074901)) (node (lf 13893197967) (lf 1157533965012746248) (lf 13893197967) (lf 13893197967)) (node (lf 138555109966004) (lf 909801898767892488) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 120409073885339) (lf 954848888547205148) (lf 8560181070686570725444) (lf 120409073885339)) (node (lf 8389107771) (lf 7527109338470707314718) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061472918) (lf 90170758299668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889002893308837950) (lf 9224254819355742208012) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1188989886728896521) (lf 3260709) (lf 9224480000436622770190) (lf 1188989886728896521)) (node (lf 161631833489447) (lf 6641530507245635469328) (lf 161631833489447) (lf 161631833489447)) (node (lf 1026932878649892996) (lf 9150666020136072118318) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 17114587295) (lf 91270270517286) (lf 17114587295) (lf 17114587295))) (node (node (lf 43433863536651) (lf 3539279) (lf 7305649325995941199894) (lf 43433863536651)) (node (lf 12684992653) (lf 7379481339386699038744) (lf 12684992653) (lf 12684992653)) (node (lf 99739700883462732043010058) (lf 9372026963314640552008) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9150666052579047833768) (lf 639585921125171208) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 118208171548823) (lf 3506557) (lf 7231871364596804927524) (lf 118208171548823)) (node (lf 93696104730989123407757334) (lf 8855274910680699322396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7583965201) (lf 725164211797442572) (lf 7583965201) (lf 7583965201)) (node (lf 140204310192311) (lf 7453124193896525578252) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51129237020685) (lf 1116979577060089886) (lf 9076707920249398837318) (lf 51129237020685)) (node (lf 16980091037) (lf 8855364983772758523934) (lf 16980091037) (lf 16980091037)) (node (lf 14564368585) (lf 725164212468531222) (lf 14564368585) (lf 14564368585)) (node (lf 3219847) (lf 675618010907705358) (lf 3219847) (lf 3219847)))) (node (node (node (lf 6198790635083801870468) (lf 3359023) (lf 84669643309076) (lf 6198790635083801870468)) (node (lf 31338833174565) (lf 8855148803294062952464) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575865450695) (lf 9297996782744185028662) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1810593) (lf 107762944933956) (lf 1810593) (lf 1810593))) (node (node (lf 927837190414786694) (lf 3514795) (lf 8560181045397803286550) (lf 927837190414786694)) (node (lf 12819226791) (lf 7896125281440327368728) (lf 12819226791) (lf 12819226791)) (node (lf 100344237589254090412032012) (lf 9298239996915272777818) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845393964) (lf 9224047651573859532808) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 13745439023113) (lf 918813493921603600) (lf 9076689887159191650340) (lf 13745439023113)) (node (lf 3825639449) (lf 9150566931048665137180) (lf 3825639449) (lf 3825639449)) (node (lf 119861130461330) (lf 1125988426924900364) (lf 119861130461330) (lf 119861130461330)) (node (lf 9445854497302006923448) (lf 7305586270103599759372) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 52228882915343) (lf 954857684640227372) (lf 9224480049914646020200) (lf 52228882915343)) (node (lf 12819292335) (lf 7379508369780556333096) (lf 12819292335) (lf 12819292335)) (node (lf 16846151899) (lf 1107974029086474262) (lf 16846151899) (lf 16846151899)) (node (lf 3211529) (lf 7453160223793056235534) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42333143965709) (lf 3408193) (lf 891820483057057812) (lf 42333143965709)) (node (lf 128104984289447) (lf 7822320286348798918672) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135164195684672269221896) (lf 9371909859828724056118) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 1126008769299300422) (lf 15369543845) (lf 15369543845))) (node (node (lf 79724190736521) (lf 3342701) (lf 7453223280784909303834) (lf 79724190736521)) (node (lf 16174686383) (lf 7822131141761518780444) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 1157502079175065608) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188991536) (lf 7305658325498614562824) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 50029859676187) (lf 837753098071392280) (lf 9224254833649393369126) (lf 50029859676187)) (node (lf 4094124059) (lf 8855220868584682405918) (lf 4094124059) (lf 4094124059)) (node (lf 1761367) (lf 1157533965415399438) (lf 1761367) (lf 1761367)) (node (lf 139654822838458) (lf 7453223273088327909388) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 8191210140627843104910) (lf 954863182198366262) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 7822320299542938452008) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 88521021685786) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 7305649321597894688782) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p43240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180c3a9878d123a4c5e49c8936a62b4c4453b8033262705dc56753118cce1054209809702191f3e4499259043d086670f8e5d0f9e0862448c8411087234c44847cf90861f3c214530f88561282986c7d910354c2e110832898eb31d43148b9aa6134a3448e5307884a4c16337888b260724a447153018cc610542078173003a05da97fc65d082a10240e952fd881210043e18396a5f7107403984c0a5f3098c60a52f78d121bca97ac68b08cd4bce0f981aa97af1a645eb52f18cce198c00a800d09554bbe01f92ed908a1f7649487dca5d7493c12052e98f661ec4933c7770bd61f0a427c84f24ce1132973c33518954b962cc8466a5c7044c0054d8d8f6e1ec474386f30df21a2c16d8e790a023632970c6710de54b7e1808221051d4b3e2a492cea5bb1ec437a4c618e5e1cac5998c61030a320a96dc4010caa07fa0cdc19b00154b6610781cea5af0edc107819d039d4b5610783b107ae105a967c42b09454b0e2a1862f259e4b0c33584c70b7e110a384c7b70a9e1c22969c245051d35366a58d4d082d4b463db8708a59f181430384429b4336846cf8416a59b131c29452cb90fe0fda961c543258619aa964c4c709f130e661c80b9016e2de261ccbb3016a30e2963c28f05324b163438258a5734ae41fb52c3890a14a2960c4530015492e3ec88e09013492c40452bf8fa6247a95ec20f0c2a027c0e852bb9272230246ec7d711ba193245ac6510a5100be229802e90b717fc36c82b509c6216c46f88b4a57321f495bc9451285207640e92b592562022959c93910e14ac614b802d0951207e489881e9a8b19dc2204d439a8a350c20b4e299c4e38a420b52af84224a7c3318416a55b1ad438e52ab838e0c8c4148873924221ca954c6870ce54a9e33f84f282df08440b752a59b46369c20b52a3841a084455152a18d1a19ca94fc21102e91fbe26087ef125622a244cc0c9252e226294ec68b0ce54a6e1d5928ea5331a2433948498192212494bc9130fe14a563d092938d121d2a3cfc7a90c4e1e7a948c7a90f3d4a3e3d5860307ee071c43f928d9272209a945c7af0e060fdc484890b11051b6e3d587af0db54a2649c8904925b244c4965287857a0282942c67d0ce5232e4a288ca9173251445c48f7925223da941d24f04794a06472866ea4ff212c406c901101949f6333865d003a002c008927b801a13f25fbc4130812005c00a82c097eb199c20a8413012e04225f8c7b70f6a2fdc5f8869717e9211e423844aa4f3234c44e52778036037293ad22f108949ce3e0881ea4e313fc90e47cf8f9e224a937c7cf109d49b6427844f24cf1f3c44f47c3846e1f0c930c68924851efe3df841b249b225c227524183ae0654064881d247724ac3f747c388021ec43db87c30ce21bd416d8237081e0d3432a8401082a07fc3d987b10ef20df43bb87b70ce21bd416186f318964934689c6670caa179c08885290b3200ac0ad47c38f6e1ecc3d887c30de61be434582c30eee1de42e5837d05b6344c62583371c12364474c80711bde179c7454d2f84b6099c1318d2f1c4a003c1184def883614049304c4b98960902689ce7d1cf2179c19b8e7123ce1b1491247c38f661ec43e1877691570cdc91d923290d7106c3db87b50d6e1ae4234825b089608f4423c89d11a621323e1c5e70f851f1e43587c70f8b1f1400147c38b9613fc11b8401081e0d343d987b10cce19543bc837d0ce61a2c340852923ce211c73e8df31ce201d491988690f8622ac26286c51cf1211e4238e091bfa0cdc624844f0896160423784771b8237bc9338d129ccb00440054c499892225a423c5cb108e3a2c74980751cca112c44b87bf115213143628e989ccb11a423784771cca34bc008801b24821102423d233066e219c43487bf0f86211c44b881f047e113c225857f0b0249a47418dd900ea0444011819524d707540ad52698f6e1ed434d869d1909499e00892658036498e088800aa4c31b1490e525f922622aa92ec42924b7222c3dd87b98f72000a92cc7cf1085495e00a84eb088549560369202a40f000c903821ea4a701b40da8192a4a30074005524f8cde211c49588e4a49b0cdc91a524b9256219a924c263047d491e19b92258cde489418a5245802a002a921c7b50f62103c20087430e8a166c1a552418ab2002a625c84718931efc4338314988b1edc3d98c4518921b4c625523f8ce21edc3da86670cc61a1425186c0a47b06d4091523b848247b443352398622219c91bc7bf108e08fa91ac3351bc148ce19b831491d323a4337523190ca48be4948838a45b1ed43d9840f081248ae194871e8fcf24a43f35229883a1b1490c51efa3de22aa913c66f062648964749223920221aa3e0c9130f814886022810aa43f03fc00d80de99a31cbc668521da3ea1312456c8d31159486e013800aa433130c45587c3242f1f0400151f5a3ea22aa90ad1f71151484e494888aa4231ed43d885970e85483e20e866ea41b09048fdd1fb108d1f2e33788eb0f931f2c3e48002a417008c00552098006481e41c89290f71481603a82ad09b2480e0da808aa403006c00551ff889e47f644b91fb8f7e1ef63de8002a3f323948fbc92b112d47d63e191f391ce19ba8f8c5990ac947be48988e6a3db24ac42351eb8f6e1ec48f4c2d50de9479e20d841d1ce1479629d82f50d361c0a8f1c4510941) (q (ReplayFast.packedGroup 6 0x13025f7c89104352e6e4138939102524263ea8908966705dc5724acf99321d9c6624a7788261024005822b0d83003416040ab83660a9c36a807d0156356a35fc6c10ce21afa452cd1f1a3611bc693472792162292271c013001510ce209840f05220a5c1f9c00f240108b63db87b5045a08843604219851a08c20f3c7b10f6e321c3da8c8b03ce31a434b85b10a761ecc64687a70cc6197420a840f043219d438f83f318360bc436a83a90e0a241448387d10fa624dc48f878d0ea6180c2fa85ff06ce2ccc6418c6d159e4b5c99143f3843219d43da87b30f6e079c38f86c1081e1024985421987e6159c3d887b7190e1ed464581e718d21a5c2d887b3191a2814333865d1d221b543698c1b18da10cc27e8077012e027c53b8b33263a0d941b08bef189a088410c44338af20fce3d887b7190e1ed464581e718d21a5c3d98c8d07e610845fb8c1b264a1b5474844218cf611021f9c7b118f24c9432e86670f621ecc64687b7190e079c63483f318da13f403b87b519161a5c20784091d221b5460d8097013e29dc599932106ca0d845f7930b18990fce36984211cc1079e3da87b30cce198c0f38031247e0fcc2199327095510ce3da87b3081e102433d87270886005c19443f38cce079c0188663086612a434a9311083e1ec43db8c87247e31b429b87b3191a1b4c2ff87a71cf201dc27188b111661f443ea8905127a1c141f9878c88674c44219841f0f621edc64387b3191a48fc63686d319f614dc2ff81e700621ed464587a70826103c2438b9b1d221a645f78299052e1a4c12c8e7900ee138c98988b10fa2235c3268c75262b0af40524c758f62199c20a8413021603440678c749cf31ec491f8c6d03ce00c433384150826043473c8a76a623079c01886630cce128c5cd87b10f6e321c3d98c8d247e31b43698415081e36dc0bb8acf02be37740888c7f8b32055a5cdc7b10f6e321c3d98c8d247e31b436981e70062195420a8413081e102420080270056115c10092af1bba31fc5cd8129159d48fe0f380310f6e1ed4333866326224c5421584ab247e4ca633a86b8a62b1ec43db8c8726222fbc0f380310f6632343318415081e4ca436a931518354ca63d887b519161edc643931117de1a6474893258cea4ca2988c1e700621ec433386630cba1054209840f08124c449928695095612a414b842b085e00b463c8db702ee2b3c08b815f166637740e7932d821e002a994c7b50f661c72992d3111d224c6e35686a50ce54c460f380310f621edc64387b3191a199c331865d0daa4cb460d931114ee4c6c27e84ab00ee027c34a8b33263a4c4e0f380310f621ed46458663082a103c2da9312a63b1ecc3d88c8d0756180c3db8c870a7e0bdc10587b519161e9c20a931ca6431ecc3d88c8d0756180c3db8c870a7e0bdc10587b519161e9c20a85ad263b1d4c48e891f0fa21f4c41387f911b2071407c864d02f2077c05692db17354c6e3d887b7190e1ecc64686d518364cb40f380310f6a322c3d386630cba10542078409083e10ac63c85ad0bf64c7434a8753123a1f44460856f02ee2b3c08b931aa63b079c01886670cc6104c20784a9052e4c6601686930dff0b5412c41e78f621ed464587b7190e1ecc64686670cc6104c20786ff0d2a1a645f781e71a5612ac14c86d50da619fc60d8c6d044210ac39341e78f621edc64387b519161bfc34c8bef0f6632343d3932500ba016c5678a77041214fc0f38c6d0da639e403b80fd0ffa1f5c48687009cf31ec43db8c870f6632343698d5b00fe4c720f3c7b10f6e321c3da8c8b0dfe1a645f7805b14ee01745679329264a199c32e81e709fa10ac2168e792632306c03e931da5fe2cca98cc7b10f6e321c3da8c8b0d322fbc3d9841308120b0411087269cf31ecc3d88c8d0f6a1edc64384130812356c36a87271836088416041e78f621edc643853f0f6a322c2da82090f66323403b80fd0fee1fe43fd87d10fa61f544138857102a220c46d816703ce2ccc04f8c1b0daa0ea415841e7824a1ecc3d88c8d0f4e195420a84010c060eac32681c507ee079c0bc81fd17351bfe3d887b519161edc64387b3191a199c331865d082a103c37f86d50da6306c636932d263a4c8427e8077012e027c53b8b3304160bdc30183ab1cf21fdc3e88827038a071c98c85a70b6a31fc567855726474c8c93e8172a65b1ec43da8c8b0cc61054207836726524c4a98ec7b50f664c7469393278cea1c7298ec7b10f6a322c63c85ad0f6632343d3875312461f54429891f0fa61fe43db8c870dfe1b4c63686d51836199c32e841308124c9473c84fd058210b410a82730e4e08845f74e7980ee025c53b820b26391bfe3d887b519161edc64387a71a564c9437f89070fa6247c9948e7918f216b43a94e798f621ed46458d2b26523a44249849d1cc239e42348a050ace4c9c2d3844d084e4cae9098894a6530d941b38bef00ba2b3a993cd2b0f621edc64393250dfe241c3e9891f0f6a322c3d387528dff1ec43db8c870f4e1bfa992c2f505ee2fbc02d8a76a647198c20a840f02ed4c863d887b7190e1ecc646842b18da1b4c695849d1d214c660bc87b10f6a322c3db8c870f6632343d386670cba105420481cf16661d4c98c81b5123e1b5436987d3183631b43fc84fd012e29dc98fc2f7263b14fc07e531b9666027c0e953198756) (ReplayFast.packedGroup 6 0x16d410487a70cce198c32a8c05267614e4299853d0156333c65f92c1267e305401981691a16206400d801d003e1f5c2948d99124a13ac999933d09414cfe00287b70f62002496080491a364c9435280d70de930163d887b50f6e33ac43b8ae906ce16d410487a70826103c17482f305de310460a8c2d048a30140b48d0b1032007401087d71b32249415e933305224cf639486950ea14cee3d887b7151a1ed4675887715d20d9c2da80770826103c99c8031006a00cc65f8c151a361a5499e828f180a30b43d987b10f6e33b41d482150f6a33ac43b8ae906ce16d403b87a70ea624743e88857055d3016018840f08261ec43db8033182a4cf41478215006a32fc68d86950f6a33ac1b385b50f4e4cec96f8c53180a0c8a99ec7b70f62195420a8401004a00a41228d650402310405a8bcea6771ecc3d887b719da197420a840f08120eac1d2839f16ca314c65681cf25be06640128245179e359405a8c40a67308240b480fd266f205449087f8a66b199c3318413081e0a5c2548cc8a6671edc3d886630caa103c200859f06a6336409581e6a663175467048c78fae231a997c7b70f62199c20a841308b6008422b8ccf021632fc5468035016e341a992c7b10f6e199c209841502162a3433186550a6614f429c8ccf197e02ac29484eb094521de9809323265e1f6609287b70f621ed467587a7026e4c9409d8139021e2f3c5b28cd903ce1d1c2d3872f06b60f34704817d195a1d3c97e8927067e1f6443b532f80164c9e3318415081e00340bb53258cba10542049323021e073a991c415081e198c0b953218cce19744138cfb00ee13f298ec3670e9e05a4492931591be206273cc69b1cf14c4e3db87b10d1a0b8437a51f9804a002a728c143253d33ee1d581c6914b33ec4528e5108ee3972601c7b70f62300c34b91f898071edc3d88c03197d1b2634c86c8a6234b5c46a47fb902a248446c47d58faa1fea97fc83103dd4b5e4a28830a56705a45cd81c6a5631cd4955c867122324ac488528987124892933c27923dd34ae3da87b11a5548fe33e871ea46b1ed43d8840f08020d2c1a6868f1a5716743a14cfb914a11ec67d4c998f6e1ecc3d88c991a5633b28fcc69d182947be33e8232998f306434b8cc698071a646014e79806e349a711c7b30f621ed467787b719da199c33184ab19861a5c01a8d2688db1ed43d987b119de1cbc66d41e58f661ec432a8401082a08045e987b519de1e9c33386630942361c72e8e751bb2330c0f2846d0c9a1d4c95f88d89a571b5c6174d1f8196033437c4c998f6e1ec464c4cfb88e239d2664c7b70f6a1afc3d88ceb15d2305465f869d198f00e46934cb5a46a391264cc6d30db230b2645c7b70f6a199c3318413081e0a3c25186870d6d314617b8ae58a7e1c0a055c0ab0cea2b92615c397054930163a98871127224725ddc02900152d46207840906512cce21488919122087242cc7b70f6a1a1c14286b8856b1ec43db8cc70f66332c2048413056a0b0461586d51c46103c42c8db68fff1f643ff4ae590aa102415a840f06512a2e3e9891f0ea51b260198d2681571ed43d88cc90f6e331c0558c050d320ad470f840f151502ae15a87b50f6233243db8cc70156104c20782990522007c3648cb50d2e387c545c4091b662166194832118a11b262048413056a0b0400687b100ee00c43da8cc90f6e331c3d3865d082a103c200805b00ba2a2c0518ae504160bdc29f80fd0b6a0d9c3fc87d3102a247c0b3874f024a1ca40e7819b06520d3c64c8c51061a079a055c2b50f621ed466487b319961edc6638413081e30ac36a8e910d2e1a6465a8c050532016c02a8a8b01562d4405292fe856b1ec43da8cc90f66332c3db8cc70d92004c15a8c050d32216461582310daa19e47484859857a1b22320d1f90cdd0ad63648077042a1ec43da8cc90f66332c3db8cc70f4e190465a853b0d2e0ad46158221044a21563da87b30e3d0ad617886d507520ad4382928910ad19063d8864100b6322c54546418d92004c03b82150f6a1ec466487b31996198c20a840f19162a2c3208b510152180c1d5822118a20d8442a81151665215610392aa8c83199c2098415021602b43648077042a1ec43d98ccb0f6e331c3d386630cba103c204809318560bc436a83a919f634ac15a885510b21f6c3ea8831127a05dc6db81cf0f1a2b940af81790c8237740f581f31775322e07286c900264c52364c2150f6a1ec466487b319961edc66386670cc6197420a8413081e102436486950d2e1a6465a8c05198a2a2c1058c8b044231441d281d316a2347c25482970d2647aa68fc3610062017457285b5022a05a419192b31025346e33386630826103c02492b099171ec43da8cc90f6e331c3648697196a1a646028cc515161ecc665865d082a102461586d51ab601f46454cc58cce1054209805b0219322e0e98b5094331ecc3d8833724ce3a7a364c6c90f6219e43da87b70cba105420481d316a22864643c6810d7128663d88a1918a21b243d98ccb0f6e331c333841508260884113828d185604340558a8a990719e43db87b50d0e09ec35c4c798f6a1ecc63ac3170e3d28663da87b3062e1b2433c871e8d9319f43d887b7198e1ecc6658e910d9228643da871d0ace15e472e8c6da60a10a2634c8e30cdd31362d38752983701bc5fbc66f23de))) (q (ReplayFast.packedGroup 6 0x92c1a481fd02f21ca43da8ceb10ee2ba41b385b5041201dc3d98ced0f4e065c5b2860307560714984874e8333092c3d887b503321a443a2419983ce092c06b87b10f6a1edc675887715d20d9c2da820900ee1ecc676865d082a103c204833f0016004c00686a506521cbc6298cd90d5a04940cc81cf06672d94301811519f62e6c0b24199824a1ecc3d887b719da102406b833f0016103c009832918a60e94352800d0f6a33ac43b8ae906ce16d410487a70cce105420981f302162a340cc81651aca342c40a833301da1f4c3fbc88107ed06663db87b101ae0cfc0058409081e004c1948c5310ee2ba408a8b6503320c3465646ad8cc6195420a8413081e1004100859f0d26095c12c829901b2118c3568854867f1ec43da87b719d6195420a8401067e1cbc66c8147022607f219fc1130caa1054200833f03f9065e32e84150812065c0e746a58f6e1ec4207840900260ca47128dbb0642314a19fc125049608dc3d887b50f6e33ac43b8ae906ce16d43d98ced0f4e197420a84090802073c5b2874f0c060eac48d891d0fb61f4443a8937067e1e2c1e1876104cb0e5c656424b84961a9406b926284971a9406b87b10f6e21dc574824b001609943f7c7b70f6a1ecc3d8840f080219f41a5871d03ce04ac2ab8cd884cb21dc3d887b704ca035c352800b16a21fbc3da8ceb0f66197420a8413081e102420087210e3e19c433a829100be15640898557248603fc3bb81cf072e33641a58d6d18c236423f7c7b30f6a199c3318413081e0a3c66487210e3e19d421884aa8d4b1edc43b87b50cce198c209840f0026003400a828f0567332497884a30d0a4ca2132c24b0f621edc43b8ae90caa10542078401015a080499f8bce84971ec43db887715d21ed4675826515160b0c3fb8d690d161bcc27f85171baa1a94125886b0566215c49c8c048d4b2a2c20984010fee09943db87b10d161bcc28b8dd509fe37246b48655082a08045e782c30f6a33ac43b8ae906ce16d410487a7081e00c40b38813102a1f443e9885711020acc6e287ef199e0fdc12e8c1505221a9424986770d6d333e3d987b10f6e33b42078409074a0ca462947ef881e10041e6933c856701cc03b87b70f6228b43d98ced042a0af461683a9055e0acc17786cf19321fbc0634c05923a3012435cd0f1b921edc3d88413081e376414b886a980b0d9c2da87a708e52a2e13287b70f621a2c37a486b84ce3052352cdd51bba199c32e8dcd09e6135405542658f621ed43db8ceb10ee2ba41b385b504121e9c352803102ce20643eb892504ca11ce34a875284cb1ec43da87b719d621dc57483670b6a0824352803102ce20543e988d910261f4442b88270caa100420a87f704022f3c6b48dd11b92104c2078dd904ca0a4497c8dc484cb1ec43da87b719d621dc57485b5041201dc3d98ced0f4e085415e8c2d07520abc15982ef04ca32645468c150156016c04a8cbf16ca11cc30181c503be1932352c7b10f6e195420084150fee08045e78d691ba2372443b86670826042c99a824b0d4a2a3433c82c3016e1a0443547f785b61ec43db8c410d4a02b43d887b50f6e33ac43b8ae906ce16d41048077006203fc0b38a8d102a0ba43e987f901e91a9612582bd0541092e6878dc90f6e1ec4209840f051e37141308c1481af1ec43db887715d2035c68f87b10f6a1edc67586670caa1054209840f0802042c00e801f008a010c1008c030d7e2f3c99f8dd881af1edc3da8d0701ae012412586810cea1ada125c7b10f6e2a3468380d7009232fc29e801f0062104c2078291042a1ec43db887715d2082403b87b319da0af461683a905de0abc07e885712721fda06bcd070f6e104c20780d70d4a0a5c122824b25b91a963db87b50f62104c20786810d6e19e496986f481af341c60287b10f6e2a343da8ceb10ee2ba41b385b504121e9c32e8415081e102468d86950d4a02b401280d7199e14cc9608c4101a62f3c3148a8b07de0bbc61692df18a604543a98b651236073c3ed817925fd2a2e3d887b710ee2ba4104807715154b063d887b710ee2ba4104807705d22a2e54580f881af1a940568d071a361a543d887b710ee2ba45468c050f6a33ac1b385b5041201dc3d380d501ae2f3c62083d105d22a2c07c80f50c8a057c0f888310fb6246c3a94a8b8f621ed43db8ceb06ce16d43d38a8b0ff11a963d887b710ee2ba45468d072582198c33384a31a361a9400286550826103c992852925ba13ac12280a5057a0a3a992c7b70f621bca960c009000a1edc3d887b50caa1054209840f080200ac013802d04020a5c1478bcf0d0a19e499786b719b24b040948ccf016e35a2683c7b10f6e2a34004800510ee2ba41048077182a00cc179933b1992341c3e987f901fa03d429980ad199e4b049924d0785e600cc3d887b50f6e33ac1b385b504121e9c3338663102a214448f8167024a341c254869504e21d4411b87292665341e00480050f6e1ec432a841508024b040138ccf1a0e080405b8bcea6771ec43db8a8d182a0bcc43b8ae9006600143da8ceb06ce16d410480770caa1054207840100360074010801f00d208045e7933b01fa1fe43e9881502ce4cfe093933d8696079a99dc7b10f6e1ed433386630caa14e429980ab199e14a427584a10d024ca2602c7b10f6e2a3400480050f6a33ac43b8ae906ce) (q (ReplayFast.packedGroup 6 0x2a0a0c51f099504fe33f844081a303ac00787b10f6e04fc0a080d118a6045457493010016065e20a840f0cc61f640b9414181d6003c06b87b70f621ed46758c030d7e37646ab801d036a4cb46fe40d181d6003c10a80e90fa224dc42b87b30f621edc67683ab0c06035c3d386670cc6197420a840f081210041108c2d0282006c3c5878d0ec2326415a84f900160a841518397021e069c0b984cf01a201820a0c7b30f621edc67683ab01ae199c20a841302122a3403e82ef055d04fe3d887b70f6633b407487d10f6a33ac1d58871042a04fc6298141045a08846018db282831ecc3d887b719da0eac07487d1126e180c3d3878d01d6081c41381c302f2003c06b8c99056a4c8433f823104f2369c97e82a2827f0d8419140eb8f6e1ec407487d101da33543338413082a035c0868a8d126e209c3d98ced0756180c3d38663081e1e3409f817715d20454629814101d612ac21580ab00fe326467f8221006630520a0c7b10f6e1054207866302ee2ba408a8c530cce104c06b810d151a32fc664813b044201f4616413f8f621edc3338413082a035c0868a8d0f6633b430182070cba33ec03f82b509fa10ac65f813d8f621edc3338413082a035c0868a8d0cc6103c0bb8d0b006a2ba2076c7b10f6e199c209841501ae043454688c1104e1ecc6768603040e1ed4675865d0b5a04dc67d856f00fe107c07641378f6e1ec43318415081e045c09b413b8f621edc3338413082a035c0868a8d0cc6103c67f8035026f05dc57440eb99061ec43db86670826105406b810d151a03a43e888b1104e1ecc67683ab0c06081c32e865501d6107c21580ab00fe14e40e28d4909be05e43e184ad1ac217bc99840eb99061ec43db86670826105406b810d151a198c32e84a301d601fc076c4fd056903ae3318415081e34f401581770222166491a815681d31ecc3d887b719da0eac10380d70f6a33ac3d386670cc610542098813123a03a462980eb15d216d41b3816702ca00c408b810d19aa2a340198035182a32fc0768215044230b403e813708e612aa09bc2ef083e10ac055853910b503b63d38413081e11cc14c40eb8cc610542078173123a035c3d887b50f6e33ac3d38667082a104c0768cd90b4e04dc546810d027a015c02c8c150d7e0d946ab8db30ea206d407541378f621ed43db8ceb01da336409d8365026e305209dc7b10f6e03b466c87b10f6e1e9c48e87b519d6169c3318415081e05dc09d81990ea504ee98087b10f6a1edc67585a70f4e002c199874e826f1054207866302ee4c043d887b50f6e33ac2d388d70f6633b430182070f4e01740288cbf0a7a19343128bcf026e002a076c7b10f6e21fc3d98ced0756081c3da8ceb0f4e04fc09d814302822f3c0f3835b079a0fdc3d887b71066081c06b87b519d6199c33184150826103c0bb80ed032e2a3402b8109027a1afc0568db31aae06d40f441978f6e1ec41798c150293014400540ed8f6e1ec402c805d151a0bcc60a40e990fe20cc40987b30f621edc67683ab040e035c3da8ceb0f4e199c20a841306c2052457481970c86169c2d88cd9197e4c8c09f8143179e079c1e683f703e202b40848a8d01da1edc3d88663081e0fbc17980e9182a07c402e8bcf027e4a7a076c7b10f6e1ed467581970b6232fc2d38cd90c86204c0a48ae906c221fc41987b319da0eac10380d70f4e34f409f8143179e079c1e683f703e20bcc0768c1500ba33fa09ec05700b2300a075c8d710661ecc3d887b719da180c10380d70f6a33ac3d38667082a104c39781e7027a2f3c312864d03d602b4075810915190cce3d887b50f6e0ccc67541978f621ed43db8ceb06c21e9c48e874f0ea6204c0a48ae90cc61054207817702e606640cb8333827604e466c872f03cd066602980511805065e980800a82930d8410385b5022a059206bc7b30f621edc67687b519d601dc43b8ae9041216d41b3814918a61ab419986ad03321ec43db8197179e035c43b8ae90412197420a8409039e05e40cd886b001632b449a819d078e1f6c67088310c3e07b2435c7b30f621edc676814918a60e940cc80d70f4e066c0058cad033a33842fa87670f151ab63d987b10f6e33b43da8ceb0292314c0cc8197179e035c43b8ae906ce16d403b87a7081e1004092812703ce0d3c394874f123a1f44413881516ca4b8c35648158412180c08a8cfa8d5b197420a8409039d1a964858852829305240cc840f08120ca433e82bd0461092e10492b28293092c20784090652320c33e827904420524172c7b50f6615e438e41498f661ec43db8ced185a0ea40cc8197179e092c06b87b519d621dc57483670b6a08243d386670cc6103c20084ab197e2294349846308ca1a941218c4107a20b941fb88810fa6247c3a78729069e052400546a58f661ec43db8ced0752065c5e7824b01ae1ed4675887715d20d9c2da82090f4e079c12c8127079a0acc54682ef006a0fdc0b38881067f248440a42b38cce105420980d102150666209840f0812004c0068199053219d419488548333005400688770f6e1ed433386630565065e06b88770826103c20484010332065c1a781450016004c006832910aa19d497882991991065e12580d70f621edc43b86670cc61a440cb800b248a004c0069211094632fc66488a50cea322a0cbc7b10f6e100432a84150332) (ReplayFast.packedGroup 6 0x44c00580d705df17a426640578f621ecc157871b18aa19f433a81370b5a19ec3da8cef082a199c331865d0826103c204846d00ae073c089800b0042007c250829105dd11b63d987b10f6a33bc33386630826103c14c84ab05df306460182ee80af04dc33e86750b5a0a9c05087b30f622da4157871b18aa1ed467780d108da330c34b8e1f1b66085c08a8c1900ae2baa236c67d0cea1ecc3d887b519de034402d82af18321c6c34c8c5505df085c70f41378cf61ecc3d884150cba1024177846d03a630bc665813701062da22d6c7b30f621ed467780d10826103c9789327001a330c5758299198d0abe204840f0cfa1ecc3da85ac84570d6c64640ed8cea03aa06bc7b30f621ed467780d1082a199c32a8413081e100406b80ed003e007400d82910a52080460c8cd317a61a6405b8d8681db03443d987b10cce198c209840f053212a460c8e791985035e3d987b10f6a33bc06884150cc6104c207802d00560084148817518321b2457540ab8456035c3d886670cba1054209840903a60abc08785ff015604dc0768109021a07cc00587b101da012c356c59902a517fe2ff846c826f04dc05545ff8f6a1ecc2078409001610dc00b85ad86521c82157c4090cba10540e9822b01ae195420a8401022603a423680ab1932356c73084d71d0e17a40d582af040111b6333865d09f90d6e3d987b108da0d6c66d453991be20b2199c685095508ae17780d706664b8c115885486b704ac6f0433385de48b20f4c6930ce5035e204840106b60e5c06b868b0a71035e3b0833301a202ac29b865d081210540e887b50f661ec43d38c9903d2356c5b38b691632035c2ff878705e2293449b87d1120a1c1434c8697162633145a545a7881210041cb45398cce197427e84df8cf619ca0ccc19916c62d140c58b0a88e710bc00543618a2e133a0ccc199175e05fc653435b85460cce94e82ef8826102433e82c085cb355c6fe81b51b650ad628b84ca855f1464267422d885613f20f5c11123e107a67008d5b036a36da0e1c0d10f6a1ec4658869917f506660c2817d179504f634586f281db035c526808314d1035e03f80811631035671e83371d2503463db87b10cba105420480d701a2074c5b240d181ae1ec43db8667082a104c20784090802034409280ed021a4abc5468ae901aa02ac03f8cff02be34e209bcc991ab5035633380d701aa197427c40ed81aa1ec43db80d70cce1974018813d19aa03b415a857909e903b610387b30f621edc6768603075600c409e8cd5038606640e2822d15d21ed467585b506ce03b408a8c5301a2049406b8667082a104c204807f01062a34616810900360b04007822100161fbc1698255026e09420ccc82d0fae24fc41387d1123a1ec43db8031027a33541168ae90f6633b430183ab03861ed467585b506ce03b408a8c5301aa035c51687a70cce1974209840f081210043a9878b0f1a1b0c33784f911c602ac3dd8c9911160b041108c1518061a7421381990af235320ccc0d701aa1edc3d88031027a33540e1865d0cce13e405581e90812104c64c82c1001e044c0cc41e99bf213646a040ed840e03b20e1c0d1024a1edc3d886630caa1054207840102f207f45e7817f03d6338209ec0d501a204943d987b10f6e33b41d586030f6a33ac3d386630cba195420a840f080216b409e817903fa2f3c0bf8ce10bde1d843c5893b0fa6230c2b6811703d104f63d887b50f6e33ac3d98ced01a204941d586030cc6105420781e90b5a081c1b3811701db05a45cd81c281ab03b43db87b101aa17a467040d581da172c089865501a20494200841501da06cc0d5820101ae199c32e84cd099e13f406a813d001509962bc84fc826f103c200834b0d220d3a076c0d1024a1edc3d987b10caa105420081fd179e03b4670817f026e1ddc70641378f661ec43db8ced081210043b0876704c903b606881250f621edc3318415081e07a43d887b701da04dc66a81171b3908b60688125264507ae09b81e982e62ba209bc7b10f6e100432a80d1024a10540fe8137179d065e2f3839681db1ec43db84010caa0344092841503fa2f3c0ec82070f6a33ac3d38663081e065c66a85ad02e603b45748031024e045c98e81e70e520d3a0cbc7b10f6e100432a8125082a07f45e78663081e05cc57481378252155466c40ed8f621ed43db8ceb082a103c06881250cc605cc57483670cce104c06b810d151a1ecc67683ab040e1e9c07681370fa234e4685887f01e20fda09ec7b70f6200442178437197e335409b813c827719e4075c6830ce503a633d82e481a303ac07487d101ae1edc3d886670cba13f40cb8d3d01a249f4076813b19aa10ac65f40d18f661ec43db8ced01d21f4441380d71a7a034420784090fb22ba4194881518a5065e0cb87b10f6e035c204841301a20b04616866701d6105403e82ad151a3714084810d24fa0a84151810f05a64bf470841978f621edc07487d1126e1ecc67683ab0c061e9c3c640eb81a2035c3db87b10826102405582c1185a32640418d5a81a3034407580e90fa223043d987b10f6e33b430180d70f6a33ac33386630cba105420781e909fa107c2158cd50b5a15bc08b8ae902e6065c93e41e981a203ac00780ab03d2066408881131b3206d46e041e981d6003c06b8d3d034f007493141998f6e1ec403f8a8d008a)))) (q (q (ReplayFast.packedGroup 6 0x160463e8c7b0d321a5c0e7484fa49e08fa418c00b082a198c2078151009605da416cc7b17d21a6463e4827980e302434b8bfc90371ed43d88c03182d206601181f301c520562078401069a03540f34813866e4baa3fec8ed0cdd1fee007800a8fe315fc22747ef99d2304c34e8cbc8fb7199c33184a109521f6600d8e648faf390419b8e988fa71ecc0f38c5b0ec6317a3e8c76b0ece01123e0c8e7241d1eee36192828f0f02dc05c8b7c8e0b30e453e406983ae032400187c10fe1019e034800500cd1c0e103811706c605a2046c1690902023440d46c98e2a19ca35bc3bb03a505d61818108808f011c0ba44a78aa60c2c08544a5894a19842534601877e1e4a2ffc541259916b62a486070cd514ee3d7870288db154408441d3841e074a0a1c14306da08aa235c64f0ca613e21adc5b90c6a150c33542f58046036a175c64d262207c2172c20b00fe18040e342af800649cc0c7427386ce16d432687fb02c908ae2de817283cb008c99641cf909e08fa0dfc4f90879052616982a4819b1a3c90840cb86ca09ca049c4eb0145023644488a680b3045c2fe824a80a7237c3fe4051882a199c2099220808b1ecc3d887b519de03443d380590d2a01449808aeb06ce16d43a9891f1242241c029804518a22a3a022c7b70f6a105433384130216011402186be80a7014c03b87b30f621ed4677805126022bac1b380590d2a1e9c2da8753123e248448387f9041203440568057151e032c0668c4319a60bac298870280af0bdc29f80f880a703443d887b300a2014c54782f70f4e1ed4677930115d60d9c02c86950b6a1d4c48f8921120e2b92029c4150cce104c086801b0211014602c869500ae1ecc3d887b519de1edc3d384150cc6197432a840f08121004046803110b2014402984930292074c5b48207037e2bac1b385b50ea6247c492892111be1fe440c8167024a024c66286b90d06167c1a9822a8127081c01880d10f661ec42098409151e017c17b853f051a024a0dfc41500a2198c20781be829301443d987b1082a198c207814915d606fe9318172829301dc046803100b21a543d987b10f6a33bc06887a704120d9c2da8753123e24843fc8149263e2a3a0a4c7b30f621ed467785b506ce0234018820900b21a543d38753124a237c40c8167024a014c24980570f6e10543318655080203fc02d82010d722f4c34181290b3e336a029c409081e016404687b70f6a1afc14680570f6648aa028c08d0062016434a80570f661ec43da8cef01a21edc3d384150cba1024003800d10aa074c5b4820700a6330c35f853b0b6201440268aeb151e0d9c17b8753123e24843fc80fd00fa29dc61740538f661ec4204865d082a00340e98b69040e003c01880590d2a1ed467780d10f4e104c029804f15d62a3c1b385b505ee14fc3a9891f12421fe4049c0fd00fa0b04617408d80b202343428092826f155c005409380ae19ca046c08d0cc6199c07484a2811b1ecc3d887b5082a103c331817715d6016402b87b70caa104c20086bf0d6e1a0c34286870e3e0a3c113834d191a498c2cf835a80b31ecc3d887b519de034420a86630cba103c2048059039e074c049813702ee2bac0a48cc30d2e36cc693803502be2a3c6ec808d2659052633181370cce03a425541378126102432e841500b2074c0e780ab801a4b8a049c4150f661ec43da8cef01a21954207840126022bac049801f003a006c1008bd30156330c34b8dd9024e0d2c64640ab8126008409b40938f621ecc049405981561ecc3d887b519de01649808aeb00122da406884150caa1004010801d003608045e9813719861a5c6d98dd91b0e045c09481d719ae336c6fe8555035504de333866301d21282055c7b10f660164049d30115d603a43d987b1082a199c33184130956388c6618a8f114a009c08540598f621ecc0498c550f6a33bc06884150cce198c209840f01d201640bb84ab15d6330c34b8db31a4e00e40af8c191bb20a6408882270015016607487b10f66024c62a87b519de0344333866300b21a5c34c8cc31832128402a805b0156103c204930b014101663d987b10f6a33bc02c85b506ce00c45b482070f4e105432a84011b661d4c08b892519ae237c40c8167024a04dc006800b022615640fe8dfd19ce05fc5e94137826e1ecc3d887b519de01642da836700622da410387a70ea6249446f881902ce04940748e5d1b66024c62a86670cc6103c20480ab05ca355c2508e75022606fc661846b03ca10cc13c8328826f1ecc3d887b519de01641b385b50f4e1d4c491890b10a600c40498c5501a2103c2048c1905ea09cc10a832881af00340054059806203a43d987b116d2081c3da8cef01a21e9c20a86670cc6103c575817301ae128402c805d01562a3c60c807705ee14fc34c836501fa1ff42cc88df19b6249462640d7882a103c33187b10f662bac0b9809318aa1ed467780d10f4e330c29d86970b62044406b8c1905ea0d943a9891f1242241c3828a77193249f466540d78f621ecc0a48aea812731e402bc7b30f621ed420a8663081e1004338867b0cfa19d409b85ad055e1c6c62a8057185e024c5b480d7001604442ab81730e862bac1a7822a81af1ecc3d887b519de0344333866326022bac08a8db30d2e1a646618c19009212aa049c5ad0f661ec420a865d0812024c04f81cf151e) (q (ReplayFast.packedGroup 6 0x3a646987f480a3160422740438d161a3402140478802103c1a687b50cc6195442c859f03ce31643958c5c8087014407487b50cc61954209840f08021a043448291052e0d34007879f065e011c0cb811315d2293400588590b3e010c0f388770f4e1cac4168e7c8f4f2e4c05b8a72832f1a04344879f065e011c2098051081e0a4433887b50f66198c32a87bb149a167c2b287db032e1e9c15147db81d2197432a87db25d217ba3ddc79f0ce21ed43d987bb120a133a3ddc6890d021e7c1978047081e104c028829101d21f6c97e87bb05451f6e71a85011c711eee02886710f6a1ecc3d3c2210e3d0cbe02880e9015a105432a8401040229f45264047882601442078291052e003c200834d0f6e1ed420a86630caa0cbc526800b10b2167c023804918e631c45c88acb18de318c09486971bb10cbe200840f069a10543318655022221642cf817317222b2c6378129065e37823cfc6890d02014407480ad0cce198c32a8409080214a43778ae5054a0e5c0898871149a167a3b4c0210ff501a60388068865f1ed43d8832f19a2079a197c72b0e6231ca06ac4150cce104c085800d0211014634680e9081210043b486ef0d021a2c06a8e351c7a01443ed85011c722b945748e49072e37ac3f7838917e21a6c445405181d21a2406a8e450d0238f43458e350f661ec402887790eee0e5457285cb1bd638e40388def1c81035607484010ed21a2c34486810dde0b0c3d3840f25d203547498e7d1d3e0d3440a881b0fb61eec42a850105360cbc74587ef0f3e2ba44a18e09128a0e244818bf123ca222a40ad2e91cfa2054074846912762164418884715d220b62808e8a902b0444089885910611eee20d92e91d3e19c469787bb1d31035697480e908021da434586890d021bbc16187b5081e0d344168e751d2a205406a88750a023a0c574889d10ad21d654688e6905b1004344840f069a4ba4534805181d202b420087690d12103c1a6868b0d021bbc3da84150cce198c32a84a10952004443a893b0016167c42c820100a220b40f3872b18e621de5cb80b714e921d633180e9015a10043b4868b0d02199c25084a900221a24207834d0dde1edc3da87b3082a195420480090222044c2cf885902e60e5c41681e700be0a8c3958bf518e6321464484cb1b1a1b4c63548278b0622f448588ce8fb71edc41387db0d3a1a6465b47db8f6e1ed4666869b19711da634587db10ee1da43ed82a525fa044c07480ad0f6e1ec433386630caa1a0434486f91d2614a443a81971276167a3b4c7db0ed221de3448e448ed31f6c15292fd022603a434092e9015a1edc3d886670cc6195420784010d121be47498e7d1d3e0d3427f85290836065c2f4857f0b3e113c49d889710362154495823911ca1da443b4aeb88961b0c3204ae98bd2133a3edc6810fb52a363958c728fb71a2c3ed47f18222056a3edc2a501d202b43db87b10cce195420484010df213fc2948a8d1c6a106c57283970fb6044c3f888708fb70a9444b892b10ce1f6a572c7b30f622a3e2f38776832f1024200856510e2065a546c7290802103c1a6837d0cc6195497e811310e215fc2cf893b14d239d420d844f112e24ac4339232922b240448a4a8b8eda24be480892e94fb105432a840103fe043c1004a778bda1f0a534c33710a921d63da8874904f1edc3da8826905b1edc3da882c91171ed44458bf0949b104c2078291052e003c928493b8cce198c25084a9114b004492848778f6a229243ac87510ee2f7434b8bd8914b22946068697180124e60aa930102b503a634680e8926f24ac44b89358836112a48fc21f107319bc981883881d31a2c07447db86fa19c43da87b30fb524763da87b101a2339434c8c109163197432a81130bdd1f4e3e987d10f66079c3e98765190110ce3db87b301a2337c3b28ca081d31ecc3d880e90ef20e543e18d770d1210ca3edcc75062510ce3d887b30ef20e543e18deb123a1a047228401081e0d3471a87b70f6238f421987db05b61be440d885509fe147c39888b11c7124763d887b30eee19c43da87b3120b156438e48ed8d8619ba473c41b24da0902423c41b108e0902471d1ed1119230607280dc8ed31da433748b180ea216a074c68901d122963db87b51976337434e8c0a90eb1edc3da8874913b0e246fe488b8d32324a418ce9f1c8a20c47044853866e20c61c48c4a81d3100407487b70f62102434082db0df20a9427f851f06fa0e5c8f381130802103c1a684330fb620c442c88551c7a3a4c6ec923310ce24ac73a8581249903a63448d951aee103c200834d1b220cdc44586811afe106c3db87b10cce195407485291b061be436382c325d503a66c38853021e35fc333866310e217a42bf84cd0ac603a411f825b261e2152074c84d11a622746c3841b089a11bc074488b9b2a102420083971ada0a941c4887f8586312a42cc8591b920ce465a481b903620523f7c81b0f6e1ed43f7876517e232a434e8c908fdf1edc3da87b30fdd206e3da87b101a2300c40d869b198121de34c869b187921d661f8bdb0d3a30ea438c5e90ac920c60f9802310620bd2435c10f03e606c242dc41b23fd21563db87b510aa49a4632869918cd216619b8cb490af38f406a8c4a81d303a46bd48558f6e1ed45f58bed0d2e2f9a429cd7f083636443db87b50cc619546b4859f067a) (ReplayFast.packedGroup 6 0x130c2e58c6298cb1a743994c638ac6159c2144c6184ce08fa62fc67b0af2110a478c46911e11e7e2e5879e98bb1c9c44e4c439886158a62cc5b90b3d315e2ec85df0cd5315647b8c6898a748bc6084c518af231362b08c43800e110a620d213084930fe92d8424987b49e42274c3b862e0c423e0c4c124be1f02617d279089930b63ca8734839306ac10781c90cd530663f68892982f00442448440982b120c2314c138d0a121c2314c1184c2086a606c0111a89302e2a0843e97fb1a145fe4c09883a1f22603c02700563f6a602c33d048120de41b83f6980748542624879906e21e245ec8bd11392ff6243846497f719042264bf7883a13545fb4bf58cee00546a2843f0b6e18343354bf18cee19ca5f6c26125052fae237844c97d311dc2264bdd86562f6e12d825697b311ec7734bcf8a02130490a844e972f057c5c9c133101a1f125c8c7c910da0c425b4c1f305e92d9e1b5834e96cb0c9413b91ee91df19fc4774b638a9a042a5a8d3170f152d2e2788442968b039c0444b198a02216a589c44108d21132572c3110ace2b2e18b8722951f11c42264a8d8a8a2a32478c8f108c52a3618492d094fb09bc10d4a7784b6086a53ac57f09fe119a534c2e104a92936234842494330c8449549458586250e37e86f69277039c49cd2170fd20222495c311125348c410f49218642481a489d28112221cca485c68b2509241646e894a90c3218435b49038dfa1bca480c67f002e110a47dc4d5085123c627f84c091df005c11a48ed8f7a23ae8fb844c91cf1224010806091cb136426048e189aa109246fc501089d236e38089091139234e186821e811b16cc0464273841209ca444c207251d01662d7805890f7081c94d47038b5e1c0a214c41908511d4e3d687528ea31eb43a841c5840e07120e0c2070381071e10381c68f371ea43cd479d8f521e723ccc7a90f3103d610580f481ef082c07b44238832108a213c419084d109620c84248e9f1eb43a747898f561e22224c41b0891113620d844c81fb082c07e40f9841603e20b4c20902d10596104816482cf08240b3478b8f561e2a3c6c7ab0f19130620e84c08987107426144bf883a12fa25ec41d0979131620e84c48e031ebc380485d91122172417c889105d20de46f8836800721ec001486f90f621ba408c87b1021201643d88048fdb21ec3f647e590f61f92411c8d31045203e469880e9007234c40147eb91a61faa3f1c8d30fc522f648588bc9167242c459486192162182466c9211199230e49088c291472484451482192022082400c9011001236648988fa8fd3244c3f448d7925623c23efc92b0fbd235649488ee8cdf23ac337464d91c2193244ec8db0c99221646c864c9107235c32647cd91aa19321fbc88507ed1ade44183f680071f3400141ed840a07b20f7c20503dd03ee10580fa889f106c22741f1840a07c204cc0990d6d17fe31785fe8c031ecc3004175842605d2236c21308d9024e00a809284570844115413f802e04fa02bc20b00ad22660079266912f00ac972488b808634aa443c5bf259d22061b892de90fb004c943410d84260432083c213020d042e109810a8213084c08441cd841e07320e5c20f0395074610781d08403083410041fd841a07f20bbc21102ed05c6108817082e708440b9475f8f6a1d7a0fdc20d03f507fe10681fe8f4b1ec43d247938f661e4a253c213094d050e108814290ef0eec95e48518d1a47aa138c27107ee2204490885090eb0fdc326924b110d21c643e83f690bf0fdc444888690af07cc06e48538d1614940138466909303fc052484781fe0372418c0731bdd20b616182a49037106c0e74815928a217a3fdd1f710751fd619583148fdf0df43edc2a705451f5e169802501c51eee26781a501c51e9e169802504b11cb61ca82a4808f010c8f59261008d112e8fb8866808f010c3d887b70dea0b6c8f5844b1c6a011c33386f30caa14a427f87b3022617a43d3872d0eee39223d3c41b089e1e7e2bf85648e5b106c44b892b11ca23b4720444b8cce1ec402187b70de6195437a82db0a52011c22591eb0802103c1a682c30e5a39f474083370bd21f4c1be8c4a8e5b199c3d880430f6e1bcc32a86f505b614a4023872d0afe044c438472d8836010c3d887b70dea0b0c37984ff11ce113c3cf8a188cc7010c339444b8f661ec41ca8a770ef510568fe844a808f010c023832f8cea19ca023c04323d6490c023419780861ed43d887450e860cac2bf88e6808f199c3d880430f6e1bcc32a86f505b614a48f5840f08020d340238e4500861ecc3d88673151e37ac71e8e350f6a1ec43338663081210041cb8e490cf60e242508e3108de315c64a872d1925011e02187b10f6e1bd416187c3008e39f474088531be5011e02191eb0f621edc37a82c30f86106c37984ff05b6011c200840f069a105496d81971d3e20c43cf832f089d1e7e02191eb112e24ac472866f0d861f5a0cbc0430f621edc37986f505b647ac16184ff008e1004207834d082a4b6c0cb832f8afe044449c419780861ec43db86f505861bcc27f833711cd011e97e87c310b2065c1978e7d1d0237cc1c48046865f1004207834d10b2079c97e87c30f6a1ecc41880470e56160464487651bc9065e0cb8d771c6a37246f5841b089e01c40eb8898832f239c6bf8df31ba201c40eb88490481))) (q (ReplayFast.packedGroup 6 0x27e2022c7c30cf6366402387b70f62010c37a804505b6360a022c0471b323964333865d09e63a3c74387b70f62010c37a87b30826103c2048401015a033402284db1aa6214414d8e3901aa0294053800d00260e5c6d78d23051e386c194819f064209845f1876317c903563db87b100861bd414d86670de6366432a852901aa066a066c6670f62010c3db86f31b3219540568529008e396420c8e871d1e1b0c37a82c30f6a214471c80cd03860acc3a188131d150ace3d880430f6e1bcc22d92e28387011c6cc85a71d1d03366cc804710a2199c72c84190cba13cc747837d019a354c0358d99008e38e474386c3008e366402187b50f621f24923886d1d160c541958744819b366402388511c72104c2078409001a004c6d78d23051e386c194826106422f82023c7b70f62010c37a8d9917ae011c16d80cd03861f0c1598e9d1b2a001400a86c500e6309465d8e68838703343d887b30ef237bc0668e9d0d8a1edc3d880430dea214472481c30826103c20484011c5210741618c1a8567070c06687b70f62010c37a8851083a0b0c6cc86670cba104c207840908020acc27986770f86392474e8e951c52098c362928283872f5c6cc86670cba070a066cbd71b32199c32e80cd03874a9c00982bd05660a8a066c6c70f6e1ec402186f505b6011c37984ff0f6a309c33d80cd000a114c22d8d4905661afc3a181c31b0e3a4472e807317ed0336428804717ae103c20080cd000e4c9c3e9888b069a31fa3e9c41310a2103c5eb80cd001a0a3c61387b100861ed420087d31c7a1ec402187b70de6011c2288851081e10041a987b70f6a1afc2048859065221547488e1f1b660c8462247d397ae0334023804308ca19d497840cd80161d844588c27056621442078401019a0d343e9811110b132ae91d80c683871d8442880470f62010c3db86f3038632ac45842b397ae011c3db87b100861bd4379829b014a066e05482b3033635b2613c6671b3219742798e25086a10e42104c259b4e3a72458cd991162002a5ebc7b10f662f5c3bc87c3872a1ec43d987770caa1f0c3bc837d0b961edc02186f505861bcc27f840f0802214416d80cd1bd635dc0ff834d1bb2344c6e44bd797ae19ec6ad4c1b84c64a0a5ebc41d0f6e1ec402186f309fe2f5c6f786c70cea306c6ab4bd78812104c33e82c11b32199c32e84f90f6e1ed420784010d2a34d474e8e291ac20ab44288c25184e0a445eb4d358d8e1edc3d880430dea391416d8e4100e634d2722c06f1c831ec402187b70de613fc3e04d5b8826103c20484011ab613646a684d51ab7398426b8d5a9c7b0d2c3a24849801a212271ac8ad108138c6917821c9c4b3664333865d1c4710b42794e11a3ea12f2706c02d04ad38264748e01a4460c426fec843084d3526209840f004235226fcc69b04352fbe5f7842681a30b0c150404581a21b4c0224df3805209526f7c6751d2920760eb8071032a207409a4de588361f2a6f0c01b25c530f62bf8c3c9bbb007c0054dd980e249026eacba5171e04ac5544dd18016156c2334dcd89d6132a6e2c6c50f8124de280893725f537062bf84489b7700b42324c0980e630226dbc2bd002608c2489c339122532be0078cae9b4f3a3c26a8e6898ab315436f4ce384c608f2657c2790461033606680469957103c200834d08a600ac42c88549953098c10d8c0fa4ea08f248ed26f11e91f4620e92188867096c65441c38866070c3e8891c97f3008406b45a78ec2169a0cdc009000e1974204819b25b110ce3db87b50f6610cc3e88763195632bc34c8bf888671ecc2198ce30d32303c3b28bf299c71ed43d98ce30eca328a6ced213084d36666cc80468f9f1f3c2124d9980861edc3d885170de5364643683149b1b24bc3b74d7f80e21f226bdd305084d05160a281fc9adb00840054d69a62e220a6b2c33524492d160358b44927701ac49d4d49805a0a3a6a0c21b1a7b48dc41d4d39a3f608fa49bc937115134be13c8d269a5711bc5894d27803e095268fc46f1881346e9958934988324d462088949a1f11bc98343f58416227444287d5067e03ec1fa81689a1718142f74d07802e10fa67fc02d04b133ee1f281fe99df16fc2db845e99db35e46bd866a99d704442b04ce98bd6044c2b14ce781c6037417e810c99cb1d34399444b88960c42670c369069d337e6ec8dd7082d1fb63f688ae99bb16f40bb4c6389aa318a66dc56719b3172c2b14cd78656095a66ac337047d334e19e823e99a315fc667c5670ac133363408672949b293465e4ccb8afe159c2ae4cc98222158a663c5eb02261592662c54525a1330e19c831499831f144108190997f0ed417c8416997b1a2c2314cbb883a31e265cc337047532d62a592d09963197c334820f042613cc0514cad89b213547c34ca9862e08ca64cc23f04b63262653c9151095326661d8232991b1a1c6464c95a57e1d4a649c4711dd532462a28462991b09ec12a4c8ba5721e72644c47b11c10a2e1458c85864a47ba0bac54d02e9320e1a68150990315fc2274251a58e094263ec3fd0531303624e8c0c98f7166444b84650a8611942b2848f18ad31e690b8c3f24be23c263ac5630ac2161c62b4c738a1e3052638c50f0916118a637c11120952c4e5f7842486ab158c2ae80070afe2c4a1a8c35507f60d42635c46f0849319e161824098c7) (q (ReplayFast.packedGroup 6 0x834203841104224cbc0af81151a7605441948a6d170a2f7c147824305ea30c4998c0b51a654cbe008801519fa005c002840d042608342088211130228d455c8aab051e01043ef87bd015e37ac6994d4d802a005c6a6932f1a6e0ffc208840d080e350c108832906422b12997cd37081a084c203811500660ca45364d4d9a6e103420382111a992ffe206820f080e10441ff821117fe005c00a8d43051e34dc67e8d4704c22c3c6a6cab9022a0ca45ef4bff800e0014206820d041e101c20883ff042235347168d190026384c1478da904c22c3c5b68ab902f6057c08b8ded1b962ffc0d5855502a54cb623d846f1a390da61b8836904ad3f0e20c87c894b73f0c0eb90529477296c0938a3aa653019402f85b90aa219aa993c2f70a7e14ea992c3670b6a059c99b80faa64702d41e881f0a6430dac17d8243052d4c7e1b3874ea63b106420e919c992316fc2db84648e131c2464892d0a6271a44339403f8fba00fa1a2c029068a0962988c80511254c3e13c800f003e19e43438c8d046632bc985c25707be0da402153098cfe08ca981c2bd05454c062558464a5ff18243c94c4188e23102546c68d15194bf63c98724a5e30adc97852f985460a9415d82b705a30b4420b52f185761a1c13d867905363234129800507ae08cc1b48416a4db0af493652eb8a8a1ba415082b725a14ba61b78416a4db49b415052438c26490a972c54b25ed4b7e15e84fca5bb18c43ba87a4a5b70f9c1ee82a4a5ab17142e0813e9c830f7c72052d38de21dfa959c0170cfe4aca921cc2524861e4a967c63b07c61e92966c3dd0f4949a693484caa58f1bcc961c6fb05ff0bfc96852c18c5a19ac2dc85b7027d49a600b867f24d14abe26584cf08c6119c74cc62d1d3149b616c82a300260af46db926d255e08d26b4cd690f154af600292b385460a841188235251e0eb495952af875a4aba95cc68b0ded4ace1ec92af85f6105a953c61503a54a6e4468426a51f08d41b88230a50f003c1448230a4fb003c1448232a4e711ec212526d857a004c6db8371046949a6683851f10b21332933c009004615942b185b70b3d36be0168daea4b7003c13c925aa4c7009434682e104b14986306866aa4b708c41da8232a49b00b4233524b85760a8a921c3b30545490616a91f489f70eb415144f789f6196c27b523787620a8a3f2c7e5112548d62388424a45b0ddc0a84cff8d2633fa915c15f0081488647986a0a42b1ad414c52118c5e18d42b24e8b85a600943468e8b0291483e343832ea3ff179c2b251f5854a0ebc15051f185920c1415051eb85aa0a828f3c38d035247961dd82a29d3f360c0994e9d8d1a1bea74cc5b90b593a5616a82549d270b543964e918a42119a747c38f05453a0e349802d1d053a2e12a8e8785420f5c1b58e609d0709541b582a507ae39a673482a4829b0f840a68e818c72080273ec2c3019139e616a868d1cea369c1ed8201054200a412c82550682398273ac63d0c7e1bea738c2bf054539a61508e6186020ebc20b4e5d85a6009472cc68d04a9392613d8e458d0e1af2720c3d7054938f615b82a09c7300946f54e1b8426084400f8e1a9c4b365c0da8dbe9c3f37a40da8da29c37003c13c805e9bdf084c1068deb85a6036a5f0c68f17c1314e130823d18a621126e4c261154620ec6084aa3841a08448fb91ed089e08fc095812d15452b9e109820d04222b9c51d80b7155d033620d80cc9b6711bc34f893511e749e44794daf8d26118a6d3c2d50549366633687bc9b2b18e40fd4d87826a113c6c1c811113d35de00e932c9ac316dc6adc6350cd5355e34487a10e852a3637a86fb151a09526a9c15d0656055a6a4c3db0c6606940fe4d358d8e17542624d23883a4872689d1ed23ee1134397823e997f0cd469c484981fe00344248c7f814631ee1dd92d898eb043417e82a0986b1b5461a4c578b761d7a622c681065d30de088859b0ac130d61788700984f18dc1f1873f0f4930961de8792962b17241bd817694cf2c5403f808314cd2c5658a80811489306e185810c97eb099c350891d047d2f962e4817297c71aa496846a3a5a21a8c1974be1805616742334b9b973605920acc4990d7905560aa800902b12f5e2f384cc96eb181c306856296e302a40518303021529d691d92b5019229d409a4043808632fa5a7c04318f52a7e0218bf48393010c0e448b1808631d2445c04318ad16b602185ac86b7010c1ad485980864b0a42ac04325a919ae021866a882f010c20b4851a4b6109a409c4d10fa713fc26547c386fa0a923dbc5cb099d1ed60228bc88f6705fc5a147b180d61f22333cc35186e1d8c619466390de0c4a32ec891084d195627f89348b4f10643e5445389f2005427944139602049c54f440f95ea04a454b4409969e2ee40be8c968803044c2f581aa85672bbc5ba818516e1079e07f8060839f0e5415141c386fa0c4a0cfc6c5033710743e541978a76242449140d584ce08f2066c581067a073a023d2091821010e0218662808b32940be8b608087010c3da87b1081e10046cc8047008a3a2c3a280cd111621441a540cd9b32011c0228e8b0f6e1ec402186f505861bcc27f86670caa14a47389313032e38e2022c8511b32011c3d880430f6e1ecc02287791d1e1ca474386c30dea0b0c20784011c720d3419b81e7048247b49408a030eca) (ReplayFast.packedGroup 6 0x10441ff8427111a484c3ef87b9008202bc1308d631bde4a9207cc0f50422083c54d81c110561f5441488c3104a4b5c6cd820d155635346d48419000e15b43218649067607bc1f780f88677083410781ab0bd636f42f48dad0d8e172c1088aab015e02dc90e424f8536131c053422787561e2a07ac187001a353400286650cae084c10686690cbe084407a8aab044e02bc1278bff1bd633b2127c211041a03d4555820f153635340c3822702f602bc0098007000a1034203824f1bce35c40d58ab913ea370c106820f03560844555840d07fe155456d812d159237bc1a5424f81ea061c009824f084e224c40283210241093e108820f15361034203833a844f00140038013001a089c108820f15362604127811b10a1093e20684070422093a592cac504ad2b763dc922f0426083c61f821f09a22b6615380a6958b199432b86910d26167a113c21113023464709822706fa1f2443687b90fba010412d826104de38b472d868704ae0cac190830e957308441078a9b081a083420381530aaa27d656c833b8236093e1948ac4844f08441068aab041e2a6c0d48ad102fa37b207ac187001a004c6a68007000a089c07a8d1902be372c1278321042208340a8832b081a101c19489f51721093e00280070422083407a8d4d030e003468c815f1b9605440198013044e199432b840d0426101c334865f17fe0ca41908b8517be02bc12180db19d903d60028007030e004c0068227041a084455c8033049e045c08a8427111a47b407a8d0d02a20cac56e8c310676090468b40f5830e00140038013001a089c1278115157200cc07a8d1715ba0cee109820d164a10341068407067503d61278005000e061c009800d044e045408b84271126496410f83a7111a47b455c82f300660d8c206820d080e2b7461880f5067702bc1948b8481eb33c410180f500a60fdc19d82409863084c10682c30162036c681424f800a001c0c38013001a093a592cdeb1a052b7620c8213041e000c3dc8c3f112648bc2688427014e0464153821e9573089c99e824f841e089c206840706520c845924227881a084c106820f0822084468a815f0066370c0a8822715f22c3c147824301b6093c58e42278422083468a815f1b860544019840d0426104408a822717be2e14147824301b630c4127c0b51ae1089e20684070651061e6a6840d04260834107840708220ffc6a5824f030e295c57c8c4916da34dc08a933d170a089c6a14187849e35346a58419000e1034109820d041e101c20883ff1a6e2ae41be8add035229149998d3f189233f40c3800f266e1ee255ccd37049e35346a58213041e4bb45228ab9022e4a6c6fe886ca5db34dc1278d4d1a961034203841107fe4cd4624932f1a8e4bb49989333065633f411d800f108a4cde99b8d42a65f093c6248d371a9a352c2068213080e10441ff8211267e33f470d80671a864cf4997824326614cfe69b824f1a9a352c20c933315724a6c99f886ca6831f1c18a5337a42648bc213811904394a6e08a830e9893084c108825b0066019c67e424f9a9a352c20c8007000a084c106820f042228d454d8aab25da2ae499a8ac9157e093c62483491a764a6c2bf84651a9e15842b393371b3b367444a5337926a0014109820d09fe02dc06e8d32a5374cdc5c94c498422083c54d820d15562b7455c8ac9000e001420683ff069e054c2bf85991a9e31242264add800e0834107837d02fa06a469f4ab9a5da001c00286650cae084c10682110656054469d8ab904b6019c12b8cfd0d221a4c6ae859f1a9e160451d803315b52ae600280070422083419581511a762ae49768d4d1a962b7413c822719fa34dc0af8041158a1f7c08d929a95bb00140038211041a0cac0a88d3b25da35346a58419081a084c203841107fe350c69b933d146a2aac56e812d15b6155456c811b043a210499fc7c9266f02bc99b8d32a67b045c08a865ca66f00146f74ab9841a08445b6812715714bb69768d36a66b0014109820d266d4bb6109821125da019c67e8d471a9a10341ff8019266a2f9c99e8ab904ce355433c933f06a61a0c3aa86bca67f4cf456e92ed042608440338cfd1a8e4cd45f38007000a103410683ff02a6155461b834c95bb08441068aab000e083c0d58add02fe34fa99ed2ed042608440338cfd1a8e4cd45f38007000a08340af8d3b02a610341ff933b8b360d325f3c21304222f9c564803314e14cd60038005041a084499a52ed9a8e001c002820d042234dc97693358656054419a8d3aa5db096c0028213041a084499a8a3515564bb499bc2c3016a036c69952ed9a9a352c206840708220ffc9768cfd001e350c11d884d108a210c917842702360872976c04125da08ea99ac25b1a9a352c0038005081a0834203841107fe084408b81150cba350c0078cfd02be34ec0a9857f0b32206c6a75333806235346a5840d0426083c2088211148a2a6c0198b0f265e0b0c998832b04860a3c6a38227047634dc592884d023237f2998c211041e2a6c1068af9000e00140a88b2d024e34ea997c20f041a2be41098a45000a036c9974d4d800e00142068213041a083c2088211002e004400a8d3719fa35345228af91536057c0198d3b161e0544147824305ea4cbe9988b1c9a9b004400a8cfd265e096c6a6532f8022005467e8d37002e001c002840d0426))))) (q (q (q (ReplayFast.packedGroup 6 0x131c04e8dd0906705840e08213041e024c33286570cd2197c67680710bd237b239fc161106619940e08213041e024c33484a310fa01dc2f3873f00e235c46c48d031b2611c436180b10146028426882a7084a20a4589888f1aea096c13788d9106a361239fc5e90bce1994109820f012619a425180771bce37fc705873f1a221b0c05880a301421344153842510522c4c4478de904b609bc46c8dfb106b1b7434386fd0cea1aea419c1c11afa01c4415c5e91be105860e082db02c120a61308b12904b17a469f473f8bd21c6e6f884711a2107b619081e392520c4a0e0c1c1041a083c39f81e300de01d40398d6b1a6610040898d9303521b1c1be871b03da35d238dc213041e21f46b882d519fe0a8419582a71432358a0f1c73f0382084c1078d8100d601c46a88df710fa38640f18e3705aa33fc150832b054e28646d641e3841a083c08981a906fa078c106820f08021c6c746473f8382195c106820f0cd214a44128d8100e237dc20081131d1a06a41be873f1c6e1c6c0f1c20d0422000492392251d120cac19a81e31ba51cfe334841107fe1cfa412c20d041e19a420883ff00ea01cc6b584010226364c0d486c706fa07b46ba873f8d1a0b5437d86f725ba03b496841ed841a08440009247244a363c19583351ace078e2cd81548383084c106820f0002172c0e082db054a036c17a837d000a009405181e300de01d469d8d471a7e1cb46af86c71ac9078e109820d01b6009c00d8025000a0a941be82f503c61cb474681ed0e371b0c74246ad88e202c20e0c213041a0704324c2db01b512f61908312867734341308dc2849f083410881110d59070626885cb000a009400d802700460704127826985b60a92127c40d04260834107841103c601bc03a8dbf1a7e37a46888df1014221f414d828f1bce37fc07082610d8a13fc55188a90979078e109820d041e37dc0368d51014221f4153829b01c213fc0f141ed87fe103401280230696009c109820d000238dc7368dd31d1a0cd462583150586219c43480e123ee24b427f844f00a21dbc2bf8e890f2a4a4a0e0c1c10cd2197c27c41e3881a10441478e371a4239b46e98e1903c6061a0e0c025004e0024107820d0352001400d821301420a9c1be802309a2172c43e83950536038427f81c11cfe39b470b8e331a3a1b1c6088e350979070600081c11c6e374c7428e8d066a1b0c91241c1881a104414781ed0382391a0f6c1c11bc6389c6e48d3083c70984551883a838300043638e10830f38dc6908c111c310586109820d041e036c0708005098e028a07cc40d08220a6400f829081eb0834107800b035636fc00e8d108163084c106820f042200140038d4d030e004c00680b1148a28d452b80f5022e045453f8a6d0e261c6438d8a85150e0d9c2da83ab0c0603e42aa81ab150605fc0e28ded1a22379c414933d257e09bc3a940f98426083452b8211146a083c522840d080e10441ff8153150204a46e18d0d1b964cf412d826f04c2337c7228dc681eb084c10680b114ae084451a820f148a061c00680131a9a001c002840d080e10441ff8d0919ee36a46d080f502c2155407c8a7f1b2e17f42d781510382093c13481ed1b3618ac0d481e3151109a6109895d041a295c1088a35041e2914101817b06762b741b18269074605941f8c33f0fed093e4198835251a0cfc0e383f102c9078e39f92dc83830fac1f68b9b038d0586109820d14ae083c52281ab150605fc6cd40f9800a10340c3840707fe10440098da1001a34240588d4d1b5203e413092a504d2084c1068a57042228d40b0800701ea33dc4ae820f148a080c2aa8a7f0bfa070456e83a3038e14e41fb81e3104907060588d4d030e0014206840707fe10440098da1001a34246d480f904c24a9412d826f1b621a1c12a81c105c2358a0e0c007041e08340c382130162295c522817b1b3606a40068d09080e1034009841107fe36840028d4d1b5203e41348211146a058432f81e310f60e543c98a8681f3084c1068a57042228d40938a71080e103420883ff1b42299419d828f0486036c53580bb1ac503d6109820d14ae084451a8153150204a46cb40b1800a001c0c38013001a03d407c81c11a1200cc203840d08220ffc6d08d4d1b520834107824f016206ac5da8d9b03060cea127c005000e061c009800d01ea03e40e08d09006635346d48407081a10441ff8da1041a083c05881ab067605ec6cd41c19a1200cc206820d041e10441088af9161e0a3c0e0824302a22cb40938d968383083c1068af90426036c0e08b1c8163061c00680f51a1203e40198407081a004c20883ff1b4235346d48007000a08343248b6d051e0cec109820d0162093c412cdeb1ac5093e109820d041e01c403980b31b3636b45d9824f035102c6109820d01b62de40588d628c9336a4203840d08220ffc6d08213041a083c334865f067602bc0bd8d631b36037406d81a90c922c4c15380a7098e13ca324c213041e134414d80a686771064109820f0f7230fc91784d115b2086a07cc18701ea35346d48211041e2a6c1068aab01f205ec0be8ad1000a0cec20c82130536029c2688c3e867708441068aab0426036c55f81c1816a358a07cc211041e2a6c2038187081a004c20883ff01ea36840068d091a9a00140e085fd01f10706108820d155636a420c840d080e) (q (ReplayFast.packedGroup 6 0x2d2435a8b1087eb084c334865f04220fd42c286b5093a49ec02f45858426101c208821100ce018414686c087eb006c00e8d9303ae378a1c1c20f0426292c10888370d5e2c4403380331a6103de3c0865707fe03dc3be87a481ef1e04106820f1606199c07982110e721cdc5988155024e1df46f140f38cae0ffc3b080f70f4a0e0c39c873701e60e2410682110cbe101c3b087930426080c107866908222e9c53c8ca5167a2b5464f8c5b0f56180c1d585a90c4a0d641e6875525a2328417b853f10e903ce3b0865707fe1e94394865f080e1e4c10682030422173c2e983f50e9e1ecc3d580f302fe1ed46ea8ba50b522214466858481e71eac106821102aa084c101820f15ee290c5958b3b024e0d641e685a90b0a376c46888cb0f0a4c3443887cd01e6059a1fac20d041e2aa21c1c0f70cbe101c3b08793041a083c1c183f51553062c0c2876716110fd63b0865707fe1e943948213041e2a641fa87b502fe290c29f8533167e1b9459b43f58e9e16d41b3865f080e1d843c987b30f56174c2e7820307e92a86109820d14aa0bdc5d44a99841a083c5d5817f16811ece106820f0f651ed6109820d14aa14fc2998ba90dca2e823a7c20d041e084454c817f15510fd646e89250e9d0e0e3b0865707fe03dc3d287290cbe101c3c98213041a080c334841104220fd49688aa107062e9c53c8ca515aa328c65087ab07560d9c2da82f70f6a1ffc986885f03ba07641c3c057036a05921c1c213041a080c1c183870cce05f45e38bc914ba323c5e24aa18426080c1078211167a2d845af8a4b15422d741c18387191f1eac1b385b515630bdc487c85f0f6b249c3a743f58ec2195c1ff80f70f4a1ca432f84070f261a541c483f48d6305f43018bc88ccf08341078211156205f455043f584260834101820f04222e9c53c8ca5167a2b5465187ab0c060d9c2da875112462494484932719421b9464d86290a66237207bc65f080e1d843c98213041a080c1078669082208440cc87a90f6a4bdc5d38a79194a2cf456a862b0c06243c17b82f305d232845f9866725a21ac435986e91946323c64d85b5006a14f405b889d07ea1f540da80f6921f083c59e865f080e1d843c98ca50c060eac1068ba70c560f541088ad5042629e43d482030cd21044980885f129a249c9488729121e32849688695265e328c3578c8f0a7a16cc43a532f84222b542da8752921f080c42f890f04222b541098a790cca103429f932710ea1a542da875f19454c061068ba70c560f541088ad5042629e43d48665081a080c1b1835906ce0d7c5f98c5b1946313c41b8ca10a7e4c043af87130e521cec64e9291193e168c48253018d2a1ad429d8c8f121a16cc46e48378cd2104435892d08d6f03ec3ea86b683e3049c1ac883703e11ed6106820f0ed61d943da52f7841a083c3b187b38f662eb2979c213041e101c20882c1002a028a976cdf71a7e13646ff52c18bce4b4c26752bf992219aa949c11b085149de17c82c094b7296c8214c7b8c1631ea746cdd126012fee20d846f17f539162e1817683a3182c0e84e358c7207f2713c09f254d3846181810c9bfb01c4001457d8af615f43354deba5ea3a6465e4dd188ca150c2334dc9876a0ca26b0c4cd0a82133a6a6c011087933f630384f899e3235c41d4ced915e1312624c00725e518fe31f87a49863181c09f854925812ffe16b82cb082d2d2e00a8b4a97db13ac26443338ca2194c233833308c12ece1908b9b843e2e163f7831296f30df41514b2d8a822dd42b28d610ac52c7621284b112692b762b88d4495b7200441f4ad9801a4802568c41918d92b263418bf090f30e4c96d877e8717009c06e41ef878e0e2c43c81ee957f0b6c39646bb8d0a121c33b86ba9573001c0514aab955601ac0398d50955736040378d3295470ab410d4a9b843e49d41204a8986fa07b2543c213041e004c0514a858426083471c4a838a2e35f2540ca8100d601c469f4a819a6601b46b54a7f8f424bda538c24114db0c54532c2c30f8529160338061001e0a4251ac65f0cd2195c3328ced00ee00342558d0308f602c24fac68d05aa1bda496c68b08bd24a61098211001a03e403049038d8619ba15ac40d07fe0d320e0c213041a49da0b0c1610382240c412806b111e0ad2481c161038201c4036888f1a6522a633282130cd2084402f806700221282447c213041a0b6c28f80e09067084c10680270a32037215ac5e91ad503e60108665042619a410884a101f2019a0b0c1c10bce083c10982b5001a0284153816110fa20cc0388d711b260e240f183211ac520ce0e084070bce17a41ff8397054a0b0c1078213056a003405082a710fa379c419821f10f70c846cd4833906607042f48213041e0ad400680a309a2084441d884123da210c212846900c2019c00f825b10a308f46f4473f88d24c1a15ac8330e7e05840e08213041e21f432b83ff0002179c15a80711ae236246818d930d86145c34584cb09a221442cb87a50df60b0c16a8bed1ae921463458213041e4bd422f8005005a11a40508d75054e20a241ac5610e1e1d0a15ac1c10bd2179c419873f1bfe0ad428b8de90426083c43e8e0b0d8634446f3840707fe132c2688835054e0e5c15148358d16195c1ff8829182211a441e845f11b2165c36e87a512050ad60e088330e7e0ad48f58693005a) (ReplayFast.packedGroup 6 0xbaa07bc5b501ed059610785f50be62d0c3648b3881ef084c1078a430a7e0bdc3d78665040619a446e87cd0c9a243445c87ff0a76141c07d86950d2e111401884a91669032e109820f008a05fc521899703121d3c079820d07de0f540ee81d907a20f340cc8b1b16561b9c1748b3f153214fc99280330f922c3442682430476391c3d082b4808b032c3348411008a328402bcc4525a1011610880cb15aa03dc65185b506ce06041078b3d042629e41068ba7081a080c20882f70a7e0784022816500ae0e8c1d381b70376313c60f93390e2e00c40198bf304422204954829882cb084456a821314f208345d381dd03b20f441e693251866316c622803100664c845f9405783b614fc17b887507ee06e40de8053262a015c0eb816483b70bdc0ed41e185ee16d41b383ab04e6076e0f081df03b60fdc0299315070d09ce1d586030a7e0bdc2da836710ea19340ee81d90ffe015c0da827281ef0604065821115aa083c1098a79041a2e9c079837f01ee0d8c1ac835f17e6316c627883705d232840cc853f0c56084456a820f167a08345d382030e261c3464e80450bfa16bc6b4418181960834107866908221ebc3d48ca103324b44370832e81ef032c1c1837f01ee084456a820f167a084c53c820d174e03cc10183f725964c5498b832317e600cc381818119390c8e065838306fe03dc1098a7901e620dc191853f19410e0e1068ba7041e0f541e6819905d2316a1bfc20f01962cf41068ba707460eac627870d00890c8e1088ad5041e2cf41068ba704060fdc9659315262e060464e85fd0b5e045c43a81db02c9060638580450c061e2a07bc21314f20bcc17b8bf3106e3282065c0f304260834101866701ee05f41ce8a5d0196192c32385af0b6616d45e08bb5178e0604191837f10be0bcc17b8b6f08122f121bfc20d06be1c4c5c54323841a2504385856a85671994206873703e10606106820f07860f245ca82e90331032e10680f702fa084c52e839d0cce03cc101820f03022dbc01982f306c60c8c0cc83ed178a1ebc29f837f07862e541748bc70d32032c07e8c950ff1032e1b182f3006608341078407082201dc03e81b5056605a41608817042a1a94065437f86c60bcc01983f706fe014c1c143ed8426083452e82030dca1b9c5de80e116fa14cc3c383c519ea1ada191c66706c6084c106817d14ba0bcc019839d04061ea41e4837f10be0fdc0da894d00a603f4322879c8303083407b817d0426297433380f30406083c191818107da0d641b3835f172a2f1c5c58837178a14fc17481990ade1ca439d8bc30c461e6c4a588dd0e1a1ac22b7c20d02fa084c52e839d0cca1034386875f0d622f2434a878b127a242499342e98cca103439c81f1988a1d7a0c0c0f702fa08341078181078a0f0c1e48b7d172a06646228584830303dc0be83230426083452e80f30406083c203865f03020ba417b8b7d178a102437486e7176a2ef40cc877f0a7a189c3c9879d0d6224120c0c0f702fa08340f88b8b0cce084c52e820306460e743fb833f07ee014c1f8853910be23244a089bb0302174c38c8bc10bfa0b920f8c20301ee05f4191839d0fee0cfc333811503e205a2172c11705ca30fc2b745d381ee0e740be80f3041a1ac42b5c78b1791102633484110d664b421f8c0350a7a0f1e0b48383836a03f2191c20d0f5e1eb45e28837178d07c610680f702fa084c52e86670cd2104401a8bb503e21ebc3518bc483e303dc106817d0cce084c52e8035176a00c408a839d0cca080c107866910be0fdc464853905ca10240f88bc108564c6c25541f18cd2197c2fe81c700ee13f420f856a81ef199c2068213041a080c10784111606292c1e380f716c207c4386870b16522d541cd835f023216bc67b837f162220dc5ae82f70fee0cfc4398169064600c401a8215242a2d221bfc03305e60fc40b441f1841e083458183c70cce19a42088b5f188a4b445ae838306fe083c1098a4b0a7e0bdc2da83670f5a0834581820310be21c41fb8927102a014c3a986970d322d2458885d303e202d405b8b1f0de22d4a0f8c20d041e2c0c10181f1058a2cc42c28b1e8ba7083c1098a4b041a2c0c33286690c5218940ef8b5316ae03ec22880310951161620684110dda090c94282908707083c07b8b610cbe101c3bf879281ef08341078b03078e084c52586670f020e7c07b8b5f06ce16d41c1877b0ba61a542c282e905ee2c7c3738b5c8b0b16d41b387ab040616122e9c3670f56083c1098a4b040619a420892d116ba0bdc29f885f251625040798789041e104433492d116ba1a5c5a48941041a03cc36984090f16199410786690cbe17ec5aa842b09e60fd61b084a087071eac10782131496083458180f30cae080c334841107fe0e0c3d281990c560fd434a92d116ba0bdc645458590be249c3a943f5841a083c581862b0f3a32544a443838f56083c1098a4b01e60834101872907061a543a8891b124e4adc42f82e905ee2c7c5ae86e70f3206621c1c7290f56083c1098a4b040619a420892d115622d7207bc39f0f561e04106820f16060f1c1098a4b0cce03cc332840d040619a420880f70ef606641c192d10ebe2d7439482f70f32251c4a6931710be1e2c1af85fb16521c4c5aa438381e63a6c107821314960834581838316ba1b4c36a8409162e0fd469880350066))) (q (ReplayFast.packedGroup 6 0x5946f684250436087c234825b00ce34446cd80372526291a0b2d2f3054503f632f80570cd213cc10784f9002a084c05082a7041a06b40228dff10fa379c6fb86c5083a21ec48f4057899a134415182a7054a133c106820f035a0114377851705aa37c46f486730cfa19ec33a8de71bda37ec1318d2a80a7015c02981bb099d014e106820f035a011407b87db00a503de6fb8dff0426083c26892ed09aa029c43e92f31bd9014e106820f035a01140298dff1bee1b1420e878118a903ce3328213041e19a404983f480a71df402940578efe014e106820f035a01147058dff00a6015c36986690cbe20b407b8ba7173e2ddc3b180f3175d03de10686690cbe1d9c3b28bb916fa2f2c079c6ed0de219cc33d84cf09e5014e106820f035a01146ff8e0b0d86197c203879300ae014c67c8bc9175a17dc3b5839d17a603cc1c2820d0426298417b89c104060fdc29c81c500fa01fc62a40f38422083455a835906ce2e641748bd081970b0c109820d09fe03ca02bc045041a083c0d684070cbe015c3c98e0b02ca2ea45e287671799015e3bf805700a60114106820f035a0844065816515662efc5e686eb01ed015e0298045041a083c0d680cb0efe19a4208805709fe084c1068a5f01fa2dfc079c0e101e503f61068bcd04222acc37680f781ee2e3408a8d9a81971e043be4053841e084c1068a3d008a06b4203865f00a62c243c9877f01961bb43758af101c22bf4079c0b91ad5032e107820d04222a4407b86c915e62bfc08c8d9a80a708341078b0315ee06b402287810ece1df47054045841a083c203865f01e60114029818b030a032c07e81990efe0f243c9879d1612251c2fa839f16a103f6065820f008a014c0c58213041a061451e8165160a14fc3d7818d040607640ed80fd264e243411688dc81fb0114029818b030a0764065820f0426083451e8165160a14fc3d7818d01e6080c203865f01fa1e843c98b090bea0e7c6b440fd8d2a076c107820d04222a44332840d0ebe2c1c1b3869715f2078407e822d8bea17cc58486c915fd03f60ed81d9041e084c1068a3d0a7e0bdc3d78211152226341018885113a0cfc3ea890902d203f438092170fd208b458480f70d922bcc08c8afe845b30d4369808a83c31994334803109be12aa0edc20f0426083451e898d0cca1034340868b0d1a1a2437686eb0ebe2bc40708afd160e02e46c78d7d1b0a35d434b86991a261ef20ecc20f041a084454885a90b6a2c041598b068197083c0228053030a062c106861b15fa18740cc86eb01960e7c1cd8b0915e603de38b86728197014c022818b030a0834107861d0332186c57e86f115e20f1437582111522186458082b3160e0d9c1098a3d02ca2c1429f82f7131a0634079820325161a5c57c845101ee39fc8fe844880a7084c10686690822032c52a80530a7e14f45d486a31739014e022874f00a62a642da8203041a083c0658af70bee07640ed81990c3a237449f894b01e6101c32f877f0f3a1e4c1f5878b0f65076e0ec80450e9e014c54c85b5041a083c0658af70bee080c0ed88dd124a0d9c334841103c2089e96886950ea5078610680cb03c22e840ec80450e9e014c54c85b5041e2bdc2fb820303b6193498687ff0f9a22e446e890d06ce060c1098a55136619943348ba91542311438083f103ba2e7401884a9088a140c0f8c6c50f9507860ec80450e9e014c54c85b5041a083c0658af70bee080c0ed864d261a1ffc46e890d06ce060c1098a5513661994206866908221b943788ba91542311429d83f10d322e745b581dd006212a414b87c919fe21b43fa41dda61a1ffc1e341db808a0834065861b174206ee37882a481ef1e8433286570b3e04443be86c90ac5014e0ec820d0196011410781bb00a603dc30c861d174a0acc0cc41d9841a032c33484110f5e015c5d44053841a032c1078af7008a1d3c332840d0b5e16a42d98ba3174a2e74159819903022a840ec80530ebe1c4c39d870b17062e3c3d983a5022a0d7c1e7888880a70604550820d175206ec1098a550d2a1ad45b5803301fa014c486853a83b308341098a55041e2bdc334865f00ee01fc1168b9e830319a42088180837708341098a550cd2104429f853d17522e740c0c6af25a103de022820d041e032c57b85f7042629543a782030cd2104446e88830c9a24fc94692bb0ffe4c3407b8ba925a220dc3578b6b173a0bcc1b183f081ef0114106820f01962bdc0c185f7042629543a780f305ee08341098a55041e2bdc4d98227175a1c2c3868ba317060d7c1d183f105c9032e109820f008a05fc5218165167e14fc10680f703321ea4065861f0e9e03cc10184070cbe1e744a5877f0f261ecc2fa88dd0b6a2a644a393171296080c10785f50f1623741d285af16461c4c59c41658cd2104402b40f7841e01140bf8669082203dc02b8b3e81ef032c107804502fe1d3c0798665081a083410880f702ca2a6417482b3165605540938de30f4207c20b2c213041e05fc5218b1b016a14fc17b87af132e062430f874f040616d40b288dd0f9a218c48692d7058e14ec9918699024e34e20b2c20f0cca084c10686690be62ce462281650d161bac0708d850d2e15e42508b3481ef032c0228213041e05fc521853f0f5e187c3a782030dda1bc459b80b702ca03dc54c82e905662cac59d81270b52) (q (ReplayFast.packedGroup 6 0x1ece2c4866a8f5f08743d5ce01107d1c1e38385490d7d1e762388d028f370b541e147999126496443787868f1b0a9c8f5478b8f421d123c4c84110da1e1e10e825b19ae0c423c2cbdb04391dee4378bb28ed70a1403247678a2e133c6f584ca81eb0b5407a475380ea1f2a3a8c7fd24b2098460880d125051d3e63f80a48e7711c4213458f8056123c2c784648e37210410e47198c0a1834266471786fa21fa388c07500051aa6338848f0d5219ac31886f28e1b172c266470b8a16139c2654703912a11321e9c58b0ac1097e19e884d122e301411f87330e6a097412f875307a6246c40a82c48e03346c21346e1884e4cac22646c1801a494235bc261182208f4068c2a701a11ac61be82c311551abe2f38bd70d4b2cb426746a38c0a19aa333c74d1aad193694a853b25d2355a325c02109261192323c075243119161538b79061d18fe18882611c622192315c59d00561192313d27910862c72312c07511d9188e2378ce30c3f238c213461d866a29c230cc3cd0ff9183e03a87c88c07106436284d518d9180630086c70d8640c2300d0350d8a40f22fdd02d0d8640a22fbc26308de19722fac7fd066a17ce93792250ba7299412045a9a45e488c5cd458586561e543a5456f88e2098432e456b8de21d2a29dc2bf1d1d14e6276866a8a0f0ae416682a08813106461f43f580e62c621f8c02724cd0fbe3628bf687db1a145a7408d841202321f5d2c105490fa600a8a3487ab01cc5e743d188322cca1e6c41b00050f2e0358d98879300346bb43c79c2231d21e1ce8319fd056633b815887570b2471e41e7801a079a1d4c67b18a1014620d8050831b1a0c0c64295804a29a2149c29508160a4a1d3c49915b90e9674592628747083473c439f80ea34d21cec6791c910e1e2a78be287070b5474e437f8d1631c207ac02901e90d9e1dd8e26849f00ac12743638d2649321afc3e90c7d0d663498dba867f106c98e43279c364c3a191c55318350bce1bd8be485d70f7496e42e98c263092172c67f1a0d0266308809885a3185c30042c79a261a8215ac4d109950ace23d842684e7095c12c827704ea0b4211dc37702e508be2a38108845b0ef43078792844f19f4193822e840715e42b08007088107662fc84e0832f0b3c12c41678b02113207ac69106920962079c67109ca10fc065c543099500ce022820d041e2c0c065820d0422083c54881d903de2c243d585f5042628f457e85330406186c326930d01e62c1c1b388dd124a19a4208803301ea089c58240f5841a083c0ec81ef16121eac1098a3d15fa14cc101864d0ffe237449f82f701f602e4578829b15de0ea436a878c80670834108820f1522084c51e8031006600d45768af90cca1034334841126360a6414b84ab0cfe4a82079c1d9041a08441078a91042628f4332840d0cd2104417482b315ea2c041ac812b02ce00c4019803515da2be435a84a90ebe0a5c347924c819708341078b03008a07bc58485f503b208445488213147a080c3728b050f5e0bdc29f86f10dd62bc433980cb160e0ba41598af516020d641e5861910ea0e943888af281970834107821115220d9c1098a3d0dca2c1429f82f703b2032c29d8c95120d032e106820f160601140f78b090dd619cc07a87290dca2c143d781d9042628f410184070cd2197c20886950d2e1a6457c8aed032e2c0430c80cb0daa1b4c5778afb044a0b0421680f309e5065e33286570cd21144250859f0862332207ac20f0426083451e86e5160a14fc17b81d904222a4407a819683df101c32f87710f25065e0cb81ee81eb083c109820d147a1b94582853f0f5e076433282030cd21a5434b8af9045a248c492890911ba03d430c86d316022bec21691e2845b0834108820f263e2a420f7c3670ea103d61078213041a28f437280f516090786436831283bb00d429e81dd0c99076e16d80e0838b4a643d241bb841a0844002800702a506b6250806083331a045f841658b2e159207ec51f099d03d617b870081970bdc29f88da80af37b433286690e36014e25180b0808b1f6c106820f035a01146ff80571bee1b1407b8053042605946f3887d1a7e01bc07a80fd1c161df43c086df11f223f48f687eb115a130404484ff041a02dc0658d6b0fae214207ec20d041e06b4022805701ee05946f38dff1bee1b1420e8c550ec203f4106820f035a011402b80f70cae0ffc0dd87a5031719f494c40f5808a083410781ad00ae37dc109887d1a7e01bc07e8dff0d8a107407b8053042224e407a8ad315c22a7430f818b073a382c0f7877f016a2b04376928481eb03d4019800f1a21062e203865f04221d843b3879315c503d612d8213042200cc688805f0012006c01080f51ad637c40948bce82cb085407e820d041e06b4022805701ee05943be8e0b031637b49798c2318521d9c60e418b808a083410781ad02ca1df470580fd1bfe015c6fb86c501ee062c0cc86df03772b3c3b18765192d0666106820f035a01146ff80571bee1b1407b816503161b7437e877d083a195c1ff87a510721a2410d825b031a37ec53e82631a2237a416a8d26831b19d43aa86b88317084c10888fd11fe210c92c88fb084a086c10f856708d2096c18b80670e4a344433a847b1bf5059610a80fd041a083c0d680451bfe015c6fb86c501ee084c10887810dbe23f447f884324b2) (ReplayFast.packedGroup 6 0x98c4268b33101e2aa409a8581210d2cde33a8b5d166e097e5eb85e709a2097a59bcb5702222cdc82f8b5320f12cde59b8b2d04c62d045259041108a2c0a59bc41b20fa2cdc82a4b5da0ba36c40888b41110a412c426886d0c3a41da5abc88505aa49041ff8c2a95ff17b457f4b559606098c525884496a72d045964b518e9a1a825a7c2eb0f420e5a5a4c83b107e47b49118ce314ca0c4a5a1c00915ed2d0620d8d7e967f19c459ec51f04d20b6c26787750df52cee36187ca96731f245964b378d862c343fe4b3587261932554d2d10ce22aa43d084ff0dea0b0c16c8ce30c9a30f44264b338ce24224361928305860a948fa8b190de92cc633a91ae965b098c420884d1657086c0688ce296530c8433880090f112c7e7098885227d2c6e436884117652c6696d83969607098c58148858ce2002444282d5162f09641b582549107002428f8883099d2c4633a867b21052c3620d8dfc960f1e8437a4b0584b63352581c335047d2c061a1825895ff1cb41ca92d295fb19c49634af9a0be043c8264a7982ba04820cec19d14f205b257bcdef0ce20b4c3d382951d0e052253cc4e714f12bd633a909c95e7346c91a4a798a3e29e256ec46f1ded220e13482db1a92038a3a7c25504b20dac14c419d828205b60b68fff033a40a4275901908323f2419081111fba044c7f78d7d15d640b42f384cf0a362b7429c8a190ae60ce42ae8883205506760b68fff1f920c840898fef1afa06745eb874f205a4064814841915d52bc623d826f16252b7615382a105460b0c16a837d25ce403241ec06100be11a412d8b128ef719bc8f98c69108623649178ab308491b3641e86dc8c1749643bd416d8cf619d40b6819d09a2139c30586cd203a3f1c75b832104de044410e8fdb15432a8441d46cd82da067426884e70c1613b433a8af315ba106c2378c6b111a224c42188d724b221bc3378b9b06423f3c757826f0d992b7675e85e708e22b7491a46558caa2232305c67b15e23ff21ddc3392561067600384cd09960eec2a3810b16e210140ce860a95bb22342678655a3ee19520b6cadd09ce13b420d867b0012001c0b68ffd1af23f1c80f811306423fb457590230bce133c28d84ff0cd615cc2ae857f0b7a4ca4227825b1c6222520b6cadd09ce13b42688af115e605b42f3825f899e13fc68f416d8cea00240038d850222179c7f084cf09fe146c43c853b0a0e19ac20b85a10ae605b42ae857f11064ca42279039050249e412f901095e7134420d8af308de31ac4468893108647dc92c886f0cde04449218a351a3e000c0b384ff099e17742ac81610cd62e6c18b83210e421d5c7e84a35946a3f8a579c41b0cea00240038fcd25c640dc81d832115d63fca578c41b0cea4014801811108de3f5c212888d108647dc3378167126a1b0c80384ff15624022577c8e918d248bc9118bb295bb106c33d8add1ffa3f1c80f811317ae0c847f6902315d70e24361922695bb132c27f867515de132c26683bb0426151c5788659000e2b7433a84cb09fe133420d811117ae156c5798fcd1f9e3f4c2378aea95e719c41908a19043e0cac41f922f244631a4189837d054a369c378894d0e960cd419b8fe495e318bc2eb866a95df106c802900317ae11bc575900895bb0a9c054819d10fe0a8a1ddc00715ba05ce05280a3077605ca576c3211c112b6e56d812095bb001c266819d01451d3e6e684eb099a18bc00385d70ab21d3c335849b1a991c6e13787c90e352b3e5678adc948729f4521842495c71b143fe46cd94fa1b3434f4ae18b7a05c256eca5f0c9e194c32888491c462b4e07f8009000e2b4a56ac47112692b3e567863d03fa0f6c06c82a495a7079c11dc23b00c52b3e00480ff0c912b1e988842882df05bc02f4aa18fbe2a82561c2db01c52ad607f8a5f0c6603723f2c26f02be11ec15987e50081297e0048a5e956737e436e4ab18cea2aa633887a1258629fa550c477153309bc9154a798cea19c416d850725a21bda534c2a714c30b6c1504a5f81fe487c52ec0dd07ca07f252ac51f1b990ad627f82b50811292e237922f2426235410d8c6b14871b5c34f462388de098c31180d117dd28d63618fe6929b404c361901682e74b6404f81728c174b6404a81738c1613320b7c16f02e6171c031494b8142029430a92d89293159c32e49478c5e342a4a0c26304c23af249fc6c5260924f60508b63015124e623d826f0cb924ae10782130141249e16a8252924b0f7412986ab0de91f8e3f1884092470a0c12943b5876a13ea48dc7fb089924362a684f2907b236441e4909866a2372483c46f120b10646bd48f98ff624d246ec3111256219c15391ed18ce0a823c5c6710f15236e03a84190e2223463e5889f11262c72466c89f11262c743fe48ab88e210223a9c6c50ea522262a186be910b0024338924105aa141c12c82a507ae105a29cc4e70a711d3e27384cb0a8e1d3a441c55b0b121334276887291030f5c440487b8ce221ea440c3d919fd21fe1d892d890f7161c648856090eb0bec14c4873899e35846ad434180520d04916825690c719c416f825907c61bea428c7a10eed20de00f8256905b311c5c081291585205e31981fa8157007c05547db8fb62e240938ac68ff30db40b947db825a04ac55247d787ca08023eac2fd0215123e2c3848f06b11ed612d832b04a5)))) (q (q (ReplayFast.packedGroup 6 0x41244428b5520e924265bb806317ca0444872909516ae0c84038902f168624248c54b778cfa2dda5d0c6c321352dde031841b17b62ddc08990ff1ece1b1403787ca96ef2f6c0898ba117922e845bb806f0cea3dc25d0c0631ede2dac26d82ad08de2c4c1318ba117892f6e0318bdb022643fc36284d50cea106c687910097cb19d48b14bdb82262f6c5e48063022242c45aa80631bee22148864645908221b4322821e97b7018c5b586c508361ff43058bd38cea417254dc2c315352f2620d86c509aa343a5e2cff1168644325bbc063033a2dae33a912c96af018c20d87c916c20c840ce81f18cea42520cec41b03e1018e5b5811300c606745ab8b77178a01b47c1867f1f352f1661a910296ef2d5c5b58063033a2ddc036867d17912dde5ab8b6b0222044c031819d185601ac5bb867f215a3fb45f18be517152dde5ab811300c62dac0ce8c2b00d604448548bcd1fd20cd45e98b76977b19f433d90fa96af19f45ab41c3838609a25abcb6b0222018c0ce8bdb00da01c47ac8bc516ae2ef25edcb6b0222044c031819d21523d9c33a8bdb22022d5e19a8b57179d29c6937886f14e12dae33e8b6a983f19ec8a94b6b96d604440318c3f0cf6307c20d87c916d6044c031819d1ef643ec0da8b9517a22f2a60fc41b0f920444031819d20862fbc60f4c1986fa09a25b5c67d1832018c5b58c518cea45aa5b5c67516d5307e5e8906496d7106c0018893113e30640318b6b167645ba52eca5d01bd2e560eb87c5055e20841be8191054a172c5ca4b8983ae2e2260cc3cd16b92c7e60c808a95d719ec7cd40638222044c58f8aeb00c6307c5d78c3d8cf6411260fc67b2159018e0888113163e2bac20d806316ae2d74001806d00d63f545968c1e80c704440898b1f15d6067420d8c3d00da1f2458d8062987b19d48594baf80da2eba5dac4db08112ebe190841b175d2e9e0888f46963f06745758ba7022604447ab8c3d163e2ed4623cb5716592e9e08886751ec52cfe31e81fc95d719ec6238aeb167e044c10a819d08362e9c03687c916c22cb41908bef20e12e9e20d90570642182c88e8b61174e1ff2623caeb0836067459f8113188d313e27f8c80988f19ec7b58f4d06422e3c79d8b431f0e308e5818263108a48bc5b14aeb82262cfc20d8aeb16220c8433d8b31055a481c036867522352ea67fa8b4322212e8e33a913296d72f5c2f384d1099e10a427f856716d6113a59fc41b167e2ea45ab8b5d000601b4035884d1606182c5d18c1b9f822d0c82a4ba3833a308c5d14ba9967e067420d811300c60c845d4806d175f1f245b04ba9864219d40ce841b0c162d843fe8ba90f91018e33a841b0012001c82e909d175e01b426d82ad1082485c204821b0fd211a42388062967f2cfc575c67515d52cfe5ab884d16ba0674581860b042a306a575c19d0836044c7b88f531f660c845c78f4115d62cfc7db4c3f8cf619f485e4c3d8cf63d7261ac67f223930ce0358fe898573dac33f8f6698530ab45594c238cfa1df60e783950e5a17b493b83bd0ef9307e5a190aa983b01b40014c1b97de3d2a5fbc4db18d92fce0e583b123c92efe3388009177d2fbe3388009173d2f963618b3f22412f8e8848b431fd92f6e036806b17992f4e3618b3f220d1eee13482db0a3e1eea5e8c335179f21344368a70979b43e45a18fe8979744fc5a18ffc979319ec7bd4bc789b601b420442b5856a10525e2cf3716863de25e1c67d1f052f0618292d0977f0b54150822504a92ef633e86751f012ee69188312976b3ccc5a18f5a9767136c6354baf88363d4c5d6c06d0f912eae19586fe80c7096c768806301112ea67b8913300d61b0c7f98b3f226d2e9e3619121167e1ec47f64ba59ac213f25d1c41b165a19bc5d186c31f9e2d0c83c4ba39fa62d0c83e4ba180d610225cfc2d524820a8412a8b9d86020b020cec67b03392e6e0ca882310d92e662f384ce96af11bc93c884316ad2e5626782c309fe01a25c7ca5b00e2075c27f9217240e133c40f82a70b960a8c1be8194971b34f45b14b8b866a2dda5c4c58102692e0e190821f24620c3a5bfc32100e2481a5bed23b01852dde20d85f38be61ff25b7c5ed099d296e0388a5a96c70c8410e4b5f86420cd431f4b539a7a087252dd20701a201a230ec0710f95067633e84450c3a067232ac46f081106b628386750cfa19c40048007110a0b5410882130cca06b43a7406381ca018a30ec11314b6195430e4b1f88de2d7a32ac67d0836195487d8b1f1c26454c08890bd03ae0cd45998b5322ad195633e846f16be440c6f38111110a42a487c833516c61b0c8838bd70bce1344267865508492d8e20d866f0ffa1f2c93c926f126a02fc1204b5f80e22c34204889f0fa713443e989348c3b19d433e91011c3a04445a0888521862134436861d2289296e52d811316be0c845b08b411bda044444290ad121244225afc67516be2d8a5b5c57f0ab92d8e1908b61168237ec0888885216624248874b61908221b45cd4b5f8c162d76237889f11262d5e49a881318d52aa619a88dd8642237252dc113015a19f420d8aa91b3e414c8368885022241948218a5b066a2ccc8378b5397ae179c26784ff0a36361c29c857f166f15cc2ae4b338d864a22554c1130e1619d428392d108362cdc588908520ae36a40888885208a41c40eb83351606) (q (ReplayFast.packedGroup 6 0x32248168424986b2f4c19084191c11307e0318c1b0832307c5818c2323da40c49404c1f80c6306c61a8675001248c260dd0590cea308c8924ba98f9209bc4208b6291e3210c45688f108492d5e20c8c1f16ae343c0898d0722212d5e60f811316ae306c6388ba9183e044c5ab8d35183531c620c8c70a49b1f245944c1ba0be37ac60d4b578832018c89386c520b20c845ab4d358642106469a4deb8d8a13547434c1f983e018c0048113221637a43b3910c983f19d492681131bd6085460f9267842a39e26f5c2151bd549360318009186a044c89292319bf61d9a916c63901b9489e20c88b297372e6c18a4b2b84c62caa90ac0d1043547f64418ffe9e7f01b479f51e5854e0b0c654506d80c640945a19180963f01b426d81b5163e10a2821c41900e2075c3e2925d1042134426684cb0b9613fc0ca904194ca01a281ac67100121462818cd9b00121b143b3905a9567484c21288f7245e2aca816cec715a711a46b48ad29fab2fbc83a4f7b80e22ce27b0c07108113d6e20c925c9eb313543628671001232ea7abc82103293d1e1618a749def107c5f741a1801209a416d85250342038a74ec67521193a2e33a8fcc9d0f19c4004807319751c5e38b82a08b1b163424884648a33146441992ae9963002428b87670996197c334820f042621f427e4bef800e22146588bee917b22f42814e83801238d46ba87669cf319c400488850a2e104438489f49c93049471e888300c637548064e3d883e06b271ac0090a4a09a442982db01c638c61ed8e3494db0cd4338800900e2075c3e487bd10da29b453a4e278cea46ea711c67522b538060318df9168619d48134df98cea460a0d6c88517de19a40d64c1f9baa307a6ccc671001236626f5c0631be23754442910a9bab098c19a8b03108a212c917922304361fbc18a4d7b8cea35ea6ddc2ad1275366638c92be9af7018c004908d1b621d9a6b4c6590cc213cc42441fd81c639d40fe4d5b89b248143f684c299db01d42808b0d19d933e607f8009243e036c152863d07b607f2601c5011806237a60fccf92219018e33e806291670cd40cec7c9179d018e0ce88b300c6307a69ec113022242a2662c113220121561828cc480c719ec0ce88550226335c031841b02221d4c86b4bcb822242f25c5c3930549215633e8063116606748a786c51166067408990fb00c6453c20d8b8b0cde44fc5e580e9115a215269cc67d183d338e442914698eb42f408790fa987b4c0c7cb4be38cfa453a459c8b3021e30f458d867b19c60674598911d1682338c0ce80632352407c03a8b4318ea45f2459cce317c6067469c489d9166227269cc67b21b534d63628b578ce200243fe8e0924b22d5a695c2a706fa078a67ac1112089338e33d8ce28387488c0e14ce3833a30f41908be300c6106c58d860b0ffa1b146528ce321ae098c0878b63223220fc5a092230386406a61ec19d17c630f266bc111215930f60888c3c97c719ec0ce8cd71a562f8c5988c2322f92f8e11b8d2b19ea106c59487c900ea044c5f14d2b99ae067433d90849a3719ec8054b318cf62cc2689c37d1b4d33d667a806319ae425a687c11320a9341e3628aee90ab01d43388009000e14040eb84c1018a032426880e505860a8415291f504b2095418082c106d621540514cf99bee221267bc41b1a0d335e66b8cf70d8a33e2683c50100d12f8e0ce841b221231c45f14cf988362bba67bccd719eb06740318ca51846338e33d8215033a018c72a888522f1335e66b8ce30d8a085420d87fd24de2c0c33d819d1b5222148384ce38cf606740319080910b22145f74cd7833a2c42664c7271189329633a867b234d328e33e8ca18222430264fc67d0cea430a64ec113022219f48544c9b8cfa19d48804c978cfa41a264ac11320b92f9633e8be4991f044c08890b29917044c08890b09903044c5d14c7f832a172c2ae4c3582262daa5e2c11120912ebe089905a91b70444826419d833a2ebc61a846f178a236c62a4c5b8cfa316a62ac67d18a931d620d8b3898db044c08890b4978b2f1461a846f18da2eba638cb2900e61f22636c41b0c16233261ac19d186a314262dc11121893156089910298a319f46284c35975e2f140ce83210836044c0888ba300ea1f24594864517ba0cd4615c67521d92f7633a9192975f2f745e2819d00c6044c088912f21ce30ac6118063175e46345a08b28985719f48b24bdd833a018c5bb4bdb822604448204bc5833a2bd42378bc50226236c82f4bc5833a2f12468c41b000623425e2c063212d2ebe8c68b4320612dde33a91ce9213416c0879048833b2ddc484807503392d5620d8dfd0a0222bc97d4ac78836343a538cac72479242633e867514e22ddc031890908de2f145ed806317ba2d540888063175e3d825aac46f178e2d547c54bdd80c62d0c594884316822ecc79f4bdb978e3dfa5e2c46f16ee018c5e38f5097071fac4204a718cea29c25abcbdd16c52cd613482db06fa0a841538b8294e324245bb8b5708de018c5e28e19022243045ed86c322d2141c4429143066a29c45e7889f1682059c226900122ce15fc59a826897b7018c20d866f168240045a18b8b22852f162378063083619c400483210c162d8444988f50ffa2d0463586d10d96286410f869f065620fc12d826304ae488c0e1900e96af018c8348dad0222) (ReplayFast.packedGroup 6 0x1c7454cc37518ad29b685b8335222506b63c081ac94b70cd42e9490999ca1c8a0d6c3170e49067619a920c811306b4031819d011223160889046835b018c044819d035a22160888113215d1dee33e8e22835b04440ce808900c606b433a90de835b1dec0ce808900c6107c20c867d217e06b40318f7b11063f723bdc19d0112018c87080630112067420f867d0ef606b60d690cc8ef7018c044819d21ba19f485f81790832098c7bd8b631fba21043f58843240a32247af8acf1db506760ce877b110a043c82f877b110a0674087808900122314484814714b63f02442c089033a1dec57c8089033a1dec0048885121206847df8a5b80e6306a3bdc19d011231b40ce8089118a322c36282070ef523160888885833a022400485170ece133c2f48dbe8ef706740448c9c828f00240a342ab84c62d8a103c41915dd06760888207055608540ce84ad0112107c20c8c2b0ef62fbc868477b82f23dec71a8fe28557022462d82078012067403a8c1a833b081c0ce8d7b0556081c0ce841f19621a540048e79118915b620c84db055a1dea155c19d0556022433a8c6e8557081c0ce841f196240d400484190ece358c7bd8d9e840f06741038215192d081e0ce841f20d23f540448009083219d484a8f7b040e3f2c0a3c52505b6214c0a380e2840f06847ef419d833a107c658819d022205e40448419040e0c845b082ab0f91081e0048206833b19f40ce80890222433c6e9888483870c841318b63038620fa0cec089083e10640ce82151962328a0cec67502f20674155c0710ada044471a8fde833b04443e4819d05562c6c86142ab8f92002459682079b861d9a0cec11119422cb487240898cfa02240ce80630556081c8a042ab833a018c044811321fa0aac03a92268557018c0ce82ab011204948ac9067066a044c87e8ab323f906760ce8a5b0cfa02247108ce2833b296c0448c55066a29b420c819c94b72a6415586c509aa022433e81131d0e296c5e64a99953229b633e8113011200245368de70ece43fa536c089022619f4092800914da38d48008d710ecd29b620c8a6c833b01d40ce4b29866a2e42559c41900e2075c82187c5172a203408b812e95331064538c6c50be9296e03a8f5891f70cd49a0464588f61022155c67d0556044c044841900c619c40049141228643e48328e0f206a4abc7fd84ff0a2a1424821807103ae01a46cc92170f7a2e54161881f256a045c152813106fa15fc63f42ab977e0aac20f86751cf22fba155cbbf0112018c103ce17110906860d08e34838f135c538416d82be04820b4c47b245502260b48dd516ae05a40b6808900e201d40bc81251c6a15b433a902e81130cd420c867100121f24596864506422bd40448e8b206a30d40f8408995ea37ac044416d866a10640e387c900ea01c4036821502da0cd459a821500c6422c7248e9c82db018c812816d1e79071e0318b2d0c8a0c8474e4169838e2d5c155816902f204941038e35202517f633a9036897319ac44585770ab9071e5ab82ab02d204940e383210972081c2fe48f188f62a62463c26f16c520be07f894a8bfb05e40928671001238d4807807509aa1b144788b60840f12e410345af8652372427d43f78ace0fda25cc12516ae0aac0b481791d060aac0928b5702d2071c25c856d80121d9c28b8161099d12e67e18b28895f0ed41b4832887ef165c2ae41c782f219d40e382071c6a3f12103c2151ded071e10a90351cf23f120b4c82f00e210643e48671001205a41908b29171e481c52d8645054e13fc19c81c711f505a603884190f7248bc3de81d70ce22bd40b49097038e0a9c10d825b156641e20e3c07108321f1441081d705460a841be82c3032a01a425784b91d0d05a620c8071242e4a5c3e2880d0f7248bc3de81d70ce22e3c8218b95038e0c6418e85af040e17f42b688c9118e4c345a18a7d043605a412d826b025e2acc1988da507ed2d0e153807d05420b0c0614ab38012095c12a832b1e8d20be6f5807108321f243388009105e0c845948b8f14b6191427f833911f7119c2cb918e905f37ac004882f20ea23166d18766905f085420f8bef1bd6022434a92668903165c23341c780e210643e2880d03ae2e3c8218b95063a16bc2fe856d038e20bc464408980e210643e2880d0f721f9c0eb806303e22e3c8218b95063a17f42d7856d119223144178727038e136c1568dbb178e022429e84808b5f168c2d7813085572d5c63882ab00ea05e410a8419024a018c7008b43175223ec8068eff05b6002400382a123ea33e4160840b06020c0c0b748fb842a38f2155cb5718e201d420c80630f920aac8478b2923090aae5ab8c7100ea10643e2880d1bfa23fc44988af03ae135436288fb1ec2130c2b385cb0aba15fc09a8131065a23ec36284d500ea10643dc922f042a107c6408c89156630a415382ab05460164683c37d055d320603181ad1bf131c610a841918e23204724906c9687018c8398b431f91320620c8215083e018c64083211a0e2e3c8c04d0780e24932640c063035a41ca638c0631d3a389c6388e0098f319d48e14c7186422e3a61ac4d50d8a32ea60fc5230a2219aa60dc6c509aa10643388c7896af2d5c0898c1b1902308c82f4c1b80c6306c19a841f024a19c40048c1f095a13543628deb197601bc61a8b03184621347e08f491086))) (q (ReplayFast.packedGroup 6 0x2c0168419180248246088ae91bd130065748de68bdb1044206828f02c2172c20c85ed169e35c46e18c3503ae0df42049217054a4a5c16180c3006a00dc9514b4f8832084c106821108121ee49178c11043635d46e380370072075c51845ed82c210645a740478bda05841538c011a4a10640234d259156385a600c16108320a9c5a7cd15240e0c84684430d8f92481c426830d048117b62f68d1715d22d3a2f6c161180217b42048161083211c459dce77167639fa600c16118022d3e16a8b4e980322ac7194b4f880e19a420883ff054a2d3c9334b0f883e2146334865f09e507be022829b083e19a432f92df054e134426784ff180202740f78517188a34920f7c4d1041a083c0d5800b099e145c022840d0cd210441ff8c4525a20a6458780290d1a1bd412981ef1b3221441a74d99880e3662600c41f0cd2197c96f8b6d880e10441604b0f882210341478669083e1994251820d041e29ac70e92c716262db45878c0102fe379a70ece1d105238ea963c26f04ce383a692cd251a3e3472382c213041a1c1261cc8331b5529ae9968d2508e239ca382cc390e0a29ac0608a568e0b084c1068704a587172c1be8044907b084c108883c9c9319e472452c186020a5a115c37704554afe96a875e91e711dc35088f308991b8623786e09b07360c226525b84a6096400f8298a3c716f42e185608ff3170c3fc4e518b72478a112c3070219088611082250e49086633c82189b670f840ab81fa8ee31dc43d248b7803a054242ec54d012a185427c470186960d3c34882548aef154c92d4287856e0a1c11845378d260be2270c5e70efd0e862bb856285630db4728407b8836098c2378d1f1b664afc49a8701112a47dc2fc922f043a0e8466b807b056212dc94042b18a6e0bc427088b710ba0ac295fcd1f0dae36ca95dc1d713554ade133847701994ac616f8344a5570d240148256a553051c005482d8d0a19ca3edc7db1059303e30286310cd50b661308c0f04390b3e167827f04a50b3616c82cca5231a348f886f4a51b00a40a8528b802e4c2290ac71924294a260da9078a507181c2f7527b8d121bda93ac00d1bb949b626582db01c6038437c82a10036025c19152678df61be434092d0a4c319642cf4b3f81b62cfc06f487187360d74438525b86160422927c0090ac2001433d9042a4730c4443391f702cd48c6392871d0b8a0dd43af52278af21582352c6a5099948562db8872882b11dc20a426b84d608728fec6050b6e18b43355043a0861102870c15707c20d32836c3ad065141a674c84e906b6133a821c4431d32158a81ac62f0cd540c612d87aea05b110421f85b724c124fe2378b1c91c324fc4704891912210925b7c4eb087d2bfe57f8b6e9fab3f240358f4e8137026c9534c0380e6300a72cc41b0f911c4620e871099af106c20a43ed80560fb217cc01f05f130c60898cd68ed7007c3b543e98d2a0fa2473cc3112011db633a876c8b1b1a3c2c646ff8d1a1bfa101c67b0405079e00d81e68c970044473458f8d0a163a315c6850c950e96347862a84172a141d241dd84160772631c6c518c53396361910696cf08d4672823084130b5472c41498f4e0a540a4820907ae2d9a7bdc51b099d397697586f4859b0b3420b43c3805a1a4c1e18e5d1eb30c243844f57984e2a327a4c2c3033937be63088e30565047e400811e83fb0094170851f03f92c0615e91ea8f6b0b5415282a106fa0a9c169c3150f6a086a104c691004a0b4c6f78b0104113d1e1318d409e7b19c416d851f05421bdc265830519693bde46a869e9d3b145c97a4e8b9f16450c59ac01316692bde0128af69d0f153c2dc84a2853b0df414e4e8390261092497c679125d068601681a0906f1a1c14288369cf330145328cc29c930a34007823284130a5416982091cd138f61a5836b0d7d38d60388e2383ae0cd45cd4519804e14623e9d2790fa5380619180de856b106415a4df9a44649bc60e4deb8e4a1c7418b874d062236ee95587329b4b1a0435e4c9988de098c40d4c1d866a326216ec5b70e9108261a382dd04b108161028209025d2d5e20c8c1c925f1a1c5ab476d8eaa1c720d6d223125e0c4c0d6876c9b330ffc1cb4bab8d1a2eaa595d1ed245e2caa1c6c38d0545212632d88489af70cdc46e4d35854e1c5e38b82a299f310645d64ce5862e096c91c4ce384c632e22e9c5d3246532e6671923306fa0a8c15282a70586086c93a8cb899c7219c43291ed245e485465c4b95a48e2e543fe4a7583ae29d2658c15f0265328e26b8f8e994320241884b51862e2d443914c9da0fa1b1c83a4c9790860aca366c6cd04352b6e56d821c991b49bc92c8b2a99171a2c044867294db0ce453647ab8f562d8a614cc290ff93206089906298ff044c8304c718222413a60dc07103ae306c3e24c5b8f4a0e0a62ac68f0ce5234e4698240986b01c40eb8f570f8930a6437925900121e1a565c74d1595306e406813497df01bc7b44bcd872e011217cce1b05f12efe3aa872297530af411a4b95a4de174a5c7c7550e852d862ea84c2845b1c8c116871e85f3496c6978279195e095c11982f907be0da420b4b57991a09ec119930b04612be69278af89687184c27e4b35a4da0af449543c38a4a0b8495c41a19bde0b4c1e14147828e068257cc3351c1210cc11f4aef866e2f3a567c7251567) (q (ReplayFast.packedGroup 6 0x19cc2518679051e2f9a454c0b1049e1f1c7198229022210341ff814f069a47fc73f856510560e2418a87db90ce47b463080ed1ce51f1e088840d041a0ffc1088e0f02a5011e12780b11c2604443328669008e38a4251422981620834108832b066e2c840aa40479c66347420684070822011c61c8dab1c2e0a3c194832104c22f7a023c20f0cd210447268229127a011c5b842299c9a195c33485291afa39b432f8d4f09ea135c55b41bb94ee38da058c40d0cd2199455c824f188a12840588705037600a4531822902c2106c10683ff04221f1c2bf815506560d3461b85670f92000c4268893084e38b472d8c611a311f1e33486651572093c62284a101621c14531822902c236620ddc6690cca2ae41278c45094202c43828a630452058408881ba8e0b084c10887da837708341088d9b02a502c61068211022200140a8832b045206ec2bf8ab9049e31140b0841b016217a43828a6311d91c1620d87048163093c1068211022200140a88e13188a2ae40588a631152003c006824316da0a82058ce130d1a093c334866515723114250865f016201dc27a87c716da088c16a8df28f8f084c1078a67168e29ec03e8c208e0b003c3e3444982221034109820d07fe084400e88b700be054c142933a8453311408884071572093c3328213041a19a42088211094208a445b8a4500ce386c494824305820a82114c045022215942cd87f50afe0df455c824f0822298c38284cf099a13fc224889b244608a47098aab18020a82555c0af1cc648cc7164229822200a434682d5001619cc12a82290e9d1c1608885650b361c143fac111081a084c10683ff0422008c71c8c828e0b093c55c8a630cd2044402285630ace15942bf837d0836195c10784110a52113444a889b113e484c91187f51c261c1414d893d1556000a382ca630cd219942508705084e35e23fac111041a08443fa928c95730444206820d07fe084455c801d116e00440a9859b1bba0d32218c6730862158a475c8eb10cd1eae19087aa9c77083410781aa957319941278669157238a60cc84a89b3715fc6ccc41b11d91efe18a87bf10cd2ae6088820d04222ae46cc8e131b36055470e85550841366e55c8d99022210341ff834d0b36489a3e3c7c71b3538762bc85629c270444206820d07fe084400281bb1c1f4cec0a84d99822208341088029251a054c005832b0afe005c00a8d991b3621b470784cd086f10dc2b14e0f8836379e0b087c89b370c4418a837d008a179c6f383211b7a0e246cd4de7881a101c20883ff1c520e246f34d9988362a1454080030f92227c43683111b32383c19088df1c31383e46f8dac9b33358c1908d7099671a1c5f84ab9841a083c08881ab0bd210041278657081a084c33483ff04222ae400281bb02a2166c613834d1c722bf62948382957308341078111035617a40b085cb035210041278657042619a420883ff042207940058529005232cc338867725a21bdc57e829b0f4a02842cd8155065636644188ab91a6520c628088309b331c5c71b48319062348c692c6c71d3532ce106820f022206ac206800b00520ffc10884410aaa055494c834c987315e409f4a45881a084c2088211003a2912600c20f0cd2197c20884fd0bfe24f414d804497631f0c1894b818cf64a625bfcda90642384a558c24f0222195c106866904222c8473d8e7f23fe054c011852915624a62590c24f0b3639ea589c419083a3952587c6650cd201242514ab99b02362426c9228956f084c1068a7b176202dc6594a959a42057c6d64a6394c629ac7264a938a02363a53bc5011ae9298e5358e5b08ee346241ec0f90f9120a62348cd68fb70074030438b84260834292838a8677084c1078ab884a3140449a41ef881a104412840f98836107473640af89a219a432f841f25be2c3c07c8111054e20f420f8665081a19a420883ff152a0a3c1a580af1a2a370c53b8e0f066a20cc2518e1708e22f9a057c411081a0a3c1098407065202bc6868dc70676365c4148a93064200d453140af881a101c20883ff065207bc68492a51052044c0578471187107be20683ff06961064106820f03de345c0898321066a34449038b8102f62c820f7c40d07fe0d2c208828f0cca195c106821103de057c0898a931c7602bc19080ed1066167c3ed4a93841e08441308c1115262adc420884325252a56109820d1c7210641538a77152a359c0898d9716fe36fa54ac213041a38e41538113015f1064206820d041e101c10880af1a0635ac1948d6302be0c849038aa502f62a52057c419081a084c106840704220ca45488d111b36057c1908a33240e02bc5524a918832084c106821100e2075c7b087c9240e2104190821b1a1200e401b8a3094ef1064206820d041e101c1088d151b8635c40898d9f0652379c0af8dfd03ae2a944499293152120f6004800704260834108806100be20f423481131bce29dc71c8f611ae129de206841126360a422f6c4190426084420487b908d248bc53b806681f303e4589867281f3107c334865f25be17b4203841105820274005867501f12c4e20f86690cbe4b7c2f6840708220b0404e800b0d0203e22f6c41f0cd2197c96f84070822011c16041ef88f64b1c5894047961e07bc2638161083e19a432f92df054e134404e800b008e00b4013802b0bda30045748d109803) (ReplayFast.packedGroup 6 0x20a40e0883d855a376a414c0470cf6370c00b929903820a9c382d2a1008e371c41e8b668383011c33d92990382359c2098d3b0426084495087051a1a192c6e7841b079a1ee444f87e70116011c33d84131a76191c6e9857906aa17a47124705881a0ffc0238353082634ec10980e7127620f44ad41c18426083471c80470c8e374c4198dcf1482084c10887050036070441480608e0b28fc3e4884d008e371c109820d1a1a299c27f80e105861c1412082671bae03b441e4a67808e335c42d846908e215fc1018dca9483011c3238dd31482291e4478d669483011c3238dd3000e104c69d840d080e291c686800f0022370c6cb83290642299c5208dbe94cf083c334865f036a13f45934a47808e291c5538047082634ec206840708220ffc20d893b054e0a84161868d0d02371c66f82670e09291e0238d97008e104c69d80e7000e011c2098d3b0c8e374c109820f0cd2197c5208dbf0ce606d433d84fd148d104e02386471ba6084c10780770126372c4768a6314a6373c00388331ace299c20488e50825299e023816100e238ec6df4a638426083c53348ed801a298c356482b8426083406e80051255191e53b80470c8e359c4158dcf0a024bec45784ad11da1074001482b808e29dc20e84ad081a083410784070cd2197c41585cb152e01146f1837d072a36fc6cb8aab0cfa19ec6e1832909e60c84593817f170d2aae023867303d21a3c6e392471bbd20ae256864711da2aaa323c04701b6378c54b8a77083a20ac32381612431191e53b841d008e002471d86471b7d2aae53b87d0954f1a2c6e74a97808e172c2ea8dbf14f7044c71d4a77808e1b146ed4a7389aa376a537c4ff15d1299e0518a63815e24aa529c0471a76372c00682291a192926023820f008a2c8c2f383891bc529160898a418bd238ea51fc047083610746e78a399066374a519c20f042621f24e2c213041e08445198117147d20a627f8828927b084c107821114de292408a8a38925321f469d48ed808e359c0398dd291cb1a1419748b7808e37b46bc8c351b951e2e4be8b928c9301ac5da4413808e1034203841107fe343466f847b1b950a5e20682130822084414b82910042003c03040db8426083406d801b0c91036e1c580da87e31a145f8417b80de1b1447240db81b605ec334841105b61e8434492d10de905ee06d868302f619cc16d87a10f161a9c37a417b8426083471c8047081a0ffc1a540db81b6084c1068e39008e199432b859f02f6213443683f108261efe19a83391c85104e60c831487e3084c1068e39008e377c6e385d30426083471c883c82f7084c1068e390f7e49e41f888b7089e113427f80dd001220f420d840d042608341078411042228ec2098035006e2abc55d828f0f9221f40b0807902f638ec69f48b7907a160419a8e42907b011c6ef83371b8d0fc693c8213041a38e420683ff008e0d4c1f88213042229cc566803508990fc693c8213041a38e420683ff008e0d4c20d8657041e1004454883d126a13fc06e8de707e122a60238dbf0b02381241ec41b041a083c108883d152e2a9c0bd87c8907b106c109820d041e00d43e48a4102f6294a06dc7bf0426083471c80470cae10341ff8e331b9e0d2c19a883d008a0df41ca8df11152312c16183f101b522a60238dcf1c660cd445b88a91b2122de0238dcf1c660cd4109820f00ea01b47368d4f012603b45318928915338cc20684111f86393456482971ce6099c4e287c8907b1efc454884d02c2179c41e48a982c2011c6e78213041a38e471983350cca195c6308e7301da167c73d8c051cf20b0c43680db0f9200248ff80f88f7f011c686820d042638e468b840d07fe0d2c19a838b1a3a0b6c15280e106fa13fc3df80471a1a15fc2c092951a5920ae109820d0c91200e109820f0836106407c80931c991fd63ee87b88fb74bbc11f405380ee1994334801500a51f1e27f8dc081a3031c06880848e0b106c8fd823c8d5b084c107800d014511266f884319b5606d46a7434d816a02e45db42298cca19a42228228849f494c40f92168453128c35640b18afe11a46cc4047808e00743e38da70162093c108820d0222011c00e81530b361fd46be88b706561f1c32b84070cd20ffc1be87db02f20e5c18a886d100608a42f382eb15f908a6058824f008e00743e38e1b1c2e04442b18567045200346d58d4f04930c8491e4229808e00743e381110422083445b824f0cca084c33484490e0a017c25082490861011e058824f02220834108804700524a341a4815304520cac2bf834d0fb737c405686570cd20ffc71d882b0bd614a462d434d9cf601c41a680ad0cae19a41be8389008a39fc2f380f90a5237f41c1891918590d36109820f062a21b441187c9083203e47268e1d012636ac2e592531a9d08a6109820d1c7235f2023c24f0162347420683ff1c6608a4023834d0fb610341ff8047069a1ca412780b11c6608a4088820d041e0c541be81a91be20e245584047808e11a4058824f0f8e008c6be8e3304523474088820d0422055447681610aaa36ac45483110642385c09f8c4514c523b6106820f042201140d5837d1be201c418a88a990ce21b48f6823f007225f43e440478f8e008c12780b11c6608a468e8047115223b4494c665081a19a420884a9052e2f9a476c665081a19a4208868117e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c6bc80a71a960704106820f1bda075c0ee8afb03df06d46d441dd80b239540538d4b09b2397a0dbc1c10f8a20840db40a780b204540e0840d042608341078211014e061c009800d01b606046d48dc916fe34646bc8ded02be075c55241878426083c0514059822a2f5c02c40f7a08230d202cc11500b2061c0ee8d3f1bee036c6b58a630d5a37fc07b8073000a015c362868b197507760c08114830f01640ee8115030e135c0c08df683bb05840378a7b1bed061e0e0811500b210643e4886d000622bc0c08187008a0df46618e050832000c44980ed1bf631ac92e83f71be1061e6fb85cb09861b146ff4181841a049e107840080b3106408a81c1008e1034106820f07fe084402c806d242e207c06d81dd09ae061c0c08d63036a2bec54e8129024e4a145a68b2f158a0d4a0c0c4d703822d5c44988af00da1064109820d041e08440eb818115f624ec0da8db51a122f1c007846900c2002463141dd80da07046d68d81036a06de0eb818f2586104a0c3c41900da1ee43f381871ae2358c6c092051b11061e03681c10832083410781d703022bec49d81b51a1217b46cf418184260834107818115f601f452c4181842608341078083010228f202cc181038205e420c81150426083c06d805910fa354454087110f9222bc449886d19863574344867301121d0202cc11501b606040e0817908321034109820d080e10441ff8211030e33cc6a88d331a862a0438881d7186a1ee43e48893055e17442e6922f10da330c6ae80ed1a6e0ca46aa81b706422d8c137826b04da2a94528805903ba109a0c3c11501b60604531818703de0fa49078d8483df298c0028213041e029c35681c10832011c206841107fe30d42e5804503de0a6c1a78701262619d414c41878426083c05386ad054e036c0e08419081a0834203841107fe08440c3807103ae1ee491789c50676386468a8da109aa057c556433b80e2070419d8d2109aa2a4219dc04718222d3c26a8e36830f011c6c08d711b12340c03a84d5169d060620c81150426083c1be804502c21ee491780db1a2606046998d75014e21f415386ad0f39060620c804502c21ee49178003112622bc109820f127a060419d80a7054e1ab44e28c63030d27166948e21182238fa0c0c93d083201140b087bd23da101c2088d511a8e060416182c1053d06060e08c0519ee01a46ae8d4f09fe165c53f86890f42117c0c08742927b0704109820f10fa354415282c319ee242c6a7474198c635620edc4ff03b50d4e3a0835283bb16cc0ee479d9ae23044681470583820834108880312e620cc0eb8d788c8f11c466b441383ae330208ac413022a0df441e41158c8e104c106820f022a29ec0b08705035229140e08419042608346d688fb1c6e38e46c087c910da0c54189832b064207bc70c8e851aa2386c26d8a9512791c160898412822b104c106820f022a0d360b08704822b104c1a686470832045426a9341082620f432381c1065635640f783351c7d045641e8419042608344948e390f3a0cac3e4886d062607bc69981c1041a083c49e812715f6045469b41ef8426083c0538a3311da028c14d800503dd24f61088213146e083455680b505aa2b021a6c647069a0cac3cec41926810d36109820d0826191c20c84d7125238e4256883d0382195c107866926821f2443683130f3a049c52c8afb00fa04545b9829b19fe2dec294834d1ac51e76109820d1c720704023820f04222a745568a3700fa04b455e8adf05362b1467f8ac104a6096405a8b0f003e35f43ce8ad69253070447d8e470d8e4864414c20d041e172c382c1130355191e20981c10c8e2c4c72a87051c5a20a441e892186fa23ea41ec20d041e044c0d44829841a083c0b0806f03560cec6a5470585aa191c72a8213041a38e46bc8e670d8e104c5898047081a0ffc3828693005a33fc1a780730226165c71d84670b9649c2382c213041a38e46bc86471caa01cc73386c708262c4c7268501022638ec2e5921c8c8f13342f484138382195c109820d080e197c1ff8397008a172c2f784cb054a13fc16184131bda399c1c48dd91af238e49738e2c88270ffc20383970cae197c02285ef054a058416a84190586132c27f888f082607046ba80691bd1104e7a481c183821344023840d0e0a19ec3238d67082620f448084431b8600540088d971a76343407389211b9220a2490c0470e0a191c6b381c109a219ec41e8443002a34ec0088d0d01ce365c4808413081a372449e483d8af21c12414c3211389104e02384131ba60704109820f09a2029c69d84d91bb51c1602384131ba607045398dca8c8f011c2098dd303821344109820f14c2376c97984d91251104e3238047082634ec0e084d1081a101c1ff8579148a2f5c6cb89011b7e0e5c6e18329036a0c845244647808e104c69d81c11b96136c6ed44138826070426880470426083c54380a70126370c1538dcb1b2e106449044138382134402386650cae084c106820f0cd20584209807701460cec00a81c914a636fc6e7807100ea28e46b3441382c2070426880471a7601bc2668dd28383011c3238dd3082634ec0e0806b148d070602384131a7607046e584190e0a191c6e987b91b2e1f9c04581b5148a36fa382c047054e20a46e1867d253219f452087049053011c209883d1a75070602384131a76) (q (ReplayFast.packedGroup 6 0x1a3c3a14047808a2914023409d948a0112023c045041a049c023405990da330a029c597198d011e32b866900b2011c07c8e6d0a5235f40398003126639b473f86c701f201140e0883d06fa1dbc47d8795070638ca023c045022600cc0e08047081a084c1ff82110c9638ec0b08053083a2a544c285971d120d3c19c878a80a707040198045022638ec0b080a7107a0df43e4886d00a6330c7448597244d014e0198045022638ec0b082110426192c90b925f0382014c6988b9706560cd498c8e4680a7084401982130c9605840e087c910da1b1c26284c309fe134404e8cc311f634b40298d16813b05840e0815f172e0cac04e81c1066a02bc6ba859715cd029e022883d06fa07046d6841d0f9223ec4368da3062a00b45d5409d842200cc109864b008e1034208802d06c62c94609855512020a6202cc045022601641c58033038236ac0af87d91a39016602281131c7605840e0838b01f22a1471983351725011632b84070cbe0ffc05380450bde2f32022c0590066083c1098093013a3574702806d031239ec20d8229041a38e4022409d8066083c109809301b6027402c8665008e195c0c4859f038208341078211089225c44c681291341027604e81890066083c109809301b6353c03680a71675036e0e0809d0b02036c42d84ff08361f24019820f0426024c05384cf0996172c2688185014e197c2038793242e1fa43e480590cca011c32b81890b3e083c0c38dbd1d3606d40458b590d9e19ba0c3c0a70cbe101c3c987c9030e240c6da41878cae0ffc02c80a70f4a199402381890b3e083c0da824f16b61d945ac41859abe240c6ac40db814e101c1ff816117990276019820f0426024c04e81891be2106c0538e0b0f92240c6ff40a780b206240198213041e061404980a701b637c4454818681b7036c019820f042606140498189038208340db81d7037608640ee8431131907760c28033041e084c04980a7036e06ec0ee82198382106c2c08339183506ee019820f0426061404980a700b2062473d841b045106de0e08033041e084c0c28093014e01640c48d7d1b1e16040c3c85b09fe2e620c2c189006603e410c8015030e134406d826b030a36043a98d88830b09ac0c480f900b237f445781851d1239ec74b85010d8a4bea0c2c1c1031203e413580710f7a4ad43e4886d036e37f4457889f0cae19a429480590cca011c2cf81bb1cda39dc36284c3030a330a0ddc1c1042608341088b890b02059c028833d14760fd45738469037600d4690801f00c109ae0c48059038238146f88df71bfe35ac2c086c507a908a66ae8d8f1b7206d40db4219806615e40c480590cca011c32b859f0aba062407c80590cca011c32b859f00660704334865f02c2158400381bf08d2036c0ee87bd23ee059c49a8a931d1107760c48df1089206dc6be41898066045634584de815f1efc0e040a781b62a0202ccb810065011620d8033041e084c04981c1080e0ffc06d8397008a0a8c15285cb02c20a9c16180a700b206746f440a7838206746a340598836011c20683ff0696070402c819d1c3d016620d9217103e1fa40e0820d041e08440c8808b09a2132c27f885b025a103a02bc007086d014e2cb836280670454522805300ae016401984d10cd2197c27e88ed014e344432288e51bf5029e01981150cbe19a402c84fd015e014c419805709a2102423484190f7a4ad490b929724ba24ac00380050382029c32281891b62358c34281d708c6077427f81ef806a03120c4c4690382057c0ee81d70311077623481c1042608341088131146215fc01b846506b24a8c34282968313159c08a883300b236142b18685098e118a053c05909a2015c08a8033015e19a432f84fd083223b4029883324ba159c3de92b51256001c0e08d091a06075c0db8117026215fc2b0405380ae016401980af0cd2197c27e88ed1256014c53580070066106402c84d1008e199432b80a724b9060e0af87c5100204720c0c00f0431029e2b380ed0b3e158202bc11502c2015c07e8a8080af029c0b0811500b200cc057807711da24ac1b08056814f058408a8059006602bc0368071014e23b449581811a06133c1148a82830300cc08a80a700b202bc0c040a7822a02764478a808067029c08a8033148a37b2019c09d0b96083410784070cbe01c40c481831af200cc58580db0f26399c3b18b08814f016442880a709fe1edc04e40a78cbe19a402c84fd014e39540ee81c1041a200c4198a451af237b40eb8517136d077604e85cb008a0df4109820f0f9221b4189887d16fd060628f882a814f0164334865f095a13ca04ec05910a202744478d78813b029c6a58115013a24ac0e08a451bda075c02c8213041a06044dd8953098e179c4db8e67017226b414d83891365060608a8a451bda02b445b837d008a179c1c48e66813b04545228ded0382029c6a58059015a02740068da91a32057c3828b79116d04564288058814f045472681c10cbe19a402c807709ea29146f688331af2075c106820f014e07bc4c640a78cbe19a402c807709ea29146f68833014e35e208ac65f0cd2016403b84f508360454522840707fe0a8c1be839701b622da08ac65f0cd2016403b84f5148a37b4036841b0f721f9c26882a703de022a053c071014d016602c8bd70229029e0f781b680b304540c08059022a) (ReplayFast.packedGroup 6 0x1dcc3344a919b3a2faa054c007014224340544a8d8ce21c8a2a8c5430aa20372543c089150b11bc4488bea950700ac6488e8d02223a741074a818c0a06ea02bc67b0af210ec02b844094ff04442c5816b02ad21ae3c5886b0762074a08ec317023929ee01192448bdb14842f64a778f7a4ad409849198fba201a408c811123129ce2e58c0294d718b42f742df85be2a341f182588c3311bc30c4a67867248e2531c69104ee0d0c129487389aa21ca52cc33d0af922d633088b494a701cc72c4a518c6633ea525c06d0836093a524c007000a291e3478597148b15942b08a4188ce37443178605192206ea3e6c7cd147f232c2c14a3d8c5e15040dd4a3b856e4b6c0db4a3985f6102c1fe826c8b8319fc17c42dd8b820b7251bc683171d28ce190878694630d6c21585e3099904e624e8011181a04e46ee49c58d122c1a4ddc5630ac2175c2c481ba8c7b17a427584e509d215c40dd89490c7a2ba24a4c1b103560ec4953494789b648d249ec6931c1924be183810692570cdc6304929a51e23e616682a091db11dc47c8a7c91cf073c8f2872c82130c1c084422585ea089407148b7916e11bc64948b797b2449202fc06500be154425041af83561e6c0d748b1992e2cb209ec6f707ce04f2454c47b04de087467886a0912f11ec1378948912315fc66784268297052c0d8409999d217ac0e78395013206ba094c2ad0251223e23d826f1121222e93c884310fb3a0c49a48378bd220dc2b241878b36061c61b48338b3220ca439c5011b8906260c4856490b321448748599237d21462cb859b21b920f616a8f570dfd20de2f484370ac51c0e23d826f14961c0a419c565005606222ffc5e70ac514a63178009000a17fc21e85430a5215842eb81c8906308046bb81fe8d5f16e422886ae87bb18dc1ee42fd85fa04221ecc39707b20a821f3c3e70f4920ae2ba88298cf6310a412c07500da3d422eac0750baa1b1c691480384c21fe619b8b8c8fef416485790fd224a308c88547bf887a001c2b1426b87ae09aa3dbc379036d1ece1d787a9872606da291c4991a890cce251852306651e7631981fe86f70dec2e4929e8f370f6c100478b989207923b8c60d0ed715240dd47678a9a02721eec3dd0ee103ee29f80fa8ea719ec21d47438a824b223a0c3ad07b206da247c02d06fe123c0dd85910a420cca382c0f30e0315c40dd46cfa4ae10345f646af8a8612a2356c4cb03821332354c33d0b0204ca20bc579082d08962a382248d4b01b461940d983ee07cc06c86a3854a47d41cb43bb8776330a335cd8d11d119a62aa87248ccb4194133906a8cbf0c8419b8ed48caf098c765464d9de62b747784641a1aa437c23d8eda8c33190449a4617883a4a048fb8619096624d22f6c50f03750bde6d981fe81f70bdc07d45d18d260d8c6e8862f0375173631786050ae20fb40dd81c1181501160a9815b0b8601122c7c0630ce5083e342802b112e07ac2cc820f0b1e18bc2628dd10bb606ea2d6c3350afb090429cd27f0269136613e8281036d0efe30b83bf25b113162b089470ac912e62bc8032841b19dc21f84ef0419108e2378422806715840199042859b00cc1664449806640b221bc033242910c60198872882f00cc927441180661a92207c033181d103601991fc880f00cc8344401806624ba1ffc0330f350fde01984b887db00cc60f43e980661aba1eac0330a710f3e01986a8871700cc326436d80661d9a1adc0330af909ce019827286a700cc97c434d80664ca21a4c03317fd0cee0198e98853300cc473429780664bc2136c0331cd109ae0198e60845300cc95e421980664aca109c033255d08460199268808700cc021420f80660fb2106c033153d07d601988b083bb00cc44541db806616b20e4c03306b507060198858837700cc33541b78066105a0c4c0330ce2119c3178dd10ac221ec35141878ce20d243878748830b00cc2678d610aca146c3d9416189ca132a09cc8370ed604e43fc40af8f520f3c3fb409d812e3842049c1f519cd011e019868f0c0a165c6e8903508cd01161b68176806719a4107820d0426195c3328033008a02bc04e80150146134408984010392172c023841b000622bc04984c302c23492049c09d008a084c1078033002a024c050820d015e19a432b8665022607242e5804708361f2443681a906fa0af46d684bd1c3105860228033041e084c04e8015015e19a432b8665041a044c0e485cb008e106c00188af0146134436284c28253087c06dcb831689027632f80db0cd2027427c41278a024bea06dc04502f2036c0b088250252011c20d804501b602bc0e08213041a083c6a881850352049c1be8d331c7223ec6a34185822601120b0ca7b008904a6414804481f319ec98940db808a02bc019820d041e29140898e3b0352172c1be804708361f2407c886d01b6049c6d68313064215e44808e18824f01140898e3b0b96011c057820d041e100441840f98426083471c81c1008a044c71d85cb008e106c10781a906fa291405780f911f638da07cc0af008a044c71d85cb008e106c90b925f041a083c20082131c7206a41be892909b203e469284c481f3083410981da81b701140898e3b0b96011c20d820d041e100452280af1b02364c3638003115e130c26c8d88815f0114106820f0699011e023857f008a044c9138032814f))) (q (ReplayFast.packedGroup 6 0x41ac8b78f810712292a382c0070e0a15647bd474f80c61bc692b84eb0ab213322e9c3370ba517d62fa860f8d0233122fac68108322e1c8ad811121861a34344914522da0cdc2c08c1b1106400a278c5730b121572242c4850b0e1192270c1d700e2057c53b44af8a3606ea1b6c7f500810abe32c85bd03ce06fa0c7cfeb00ea403a0a3c259162e1d3c1fe834e81d313c421e40c3865640c2031c67b00c502266ca8e9103f5018e04480630012044407480c3083a2e5453a818f1846051c8bb836d22f1051e08880c3083a2e540a385f50002063c0748a7518462edc0eb8321042a044c33880090de22e4c5c1851503f612ba0c7c0c3083a19f430740c3822602240c780c316424422061c0e9031e2ce419081470bea138404486710012001c03881d70f92485c903884110da4a5c1538b6305460a8412d837d05860c3c15780c3065606cc0da80e504ae02847c34b3981122c8433e913e831f138453a81470bea03a4089808918462ef403881d7066a1f2490b87c5033a21b440f880d058604bc152837d2536063a270c111028e17d40448c31164230fc03890cb0cea2ce427046f18112018c3784bb781d2044c04480630012445c884836d249a107488c460f8112018c307914c8a73075c29c4bb584c6198a5cac08900c6002486a836d21ad20264048cc2972702243388b12935f0c845dc8b62895f12bc4d74a718e820a8a331d20916c5070e1908662828f051c0448063000e2bdc5b79176828f03a453a81c30112051c20e8111187e29c469c483990722d8a0a3c1470112018c8ce86751e7917d604485f5172a406a2fac08917262c842fa900a972b018c0448b8720312e4e0318089203200245c9836d20352e4e04486c5203d17d620e80890bea04447ed460f8012183a0cdc07503352e1e004836c81d30224031907f00120db4840800716de3f1c0398b2120e22e1c843841d0ce233d419a81130b2e17cc38b905708ce11945e886c7070e075c27f80e9211239f44e24b87970e0224031907f00120db4840841d164241c45c7c33717292e1e044806320fe00241b690810d8a4212571c41d15c529d633a84e08de32c848bb460f86da453a270c089000e018c8cf84e116de4074590917b00120db48d380730c1e0df415282c30ce2044c419911b21b20cd453a44e18c1e0df4152808900c6467c20e91a702262e0c88d86f1071213848d94a7594ea1ef2307c08900c6467c08890d90226446c8418b87164245ec19a830f10da00241b691a7083a183a5c3c3210cfa4542139c34304e52e0e338800908c619c40048467099e0cec2654b7f8012119c9168a5c8817102c20182c116f70f641514b798bae06ea163c47704ce235c163414587c205125b9c60708d617ba443c4470b4a11fa3b8c2fb04860a3a199c7710856221c01383328ba3181464885d096e3161c51e8e1c884711bc2118cd1089929b6137821c844b008c11243338ca60cca382c5750e09104e038841291c31074470453f94da14fa069c5eb01a52a7628b8a9c90e701cc43942df8d1a0b7a51dc2bb1475024e329809296df009c9544a6d824a29b21c5c50707152db620d88e8956f188455b4b6180ea2d8231ec1130c79083e088820e8ba300b42e84b5b8a3e49b253fc01d14fd02660038098905315e441445c18022170229bc00f0a6d1d0e303874296b30f5c6704b4f8d1631ca164c2c925212d362a18e50968f00545b742cf8d0e0b3a143c00f050d0be600782f8968b19d45df426b86d609aa562c52515892ab61d98aac947b181c51e4b3b822620da419c11110651dc62df87708c4b1a34958458d804216321d1c20b07450e1e18283868917107431243cf89160f3a597c7550cea1c741dc8bbe964f043c0a94b13962645e2587d1f7161e1132561c00915852c9619a910e964716ec0dd4b218d1a2c4e00486ff05aa47ac12a8b1704d60a92587d1ed256a04cc01c823e96170ab46084b0998ba11f2583c5450df514ce06e85270a652bf63fd821a8a7f42ac19b90b68a67144c0dd41ff8a7a14fc2998cb6834b18cc1ed81a503fd2ae600d80e28bc7178c2674665867237aa32bc6571572199257dc6070c5a06ea573cab11e1a098c77e4adf8d1e165c22f4add985e0eb256bc2cd05490d1e0158dd086870d1c1a181b693e3003490d4481804e1a3c240496793e2259c2a682fc94eb01c453a47d3883211bc56387d30cdd2b3616d82a10ece037a562c02719792b0600d80ff167d2af62c0815f08ee3a7c0b34abb805a1a4c12a44b98f1e13e220ac41b08290f9633d84b881a702641ca872d001606c406983e51d012ae6130826f20ed2ade223852f0a052ac6778915104ce44fa557c41b0832453232bced10cae3b22556c77325fd026e1db809a95570cec316801509de11223b6c5b90a92164c3b6861303752a9e00b8400954b01bc3e84a8380de066a106c01504191446288802709061182518c4e503752206184874e90c737345b792570a8628c22e6c599150516765f0859d0d1e292461b8111106607ac2e68a82875b106c33741618a1205821b4c46f02cd065e1d6802d0d2622040cb836883fb19c40fe851f004a218a54fc591049f15d40dd40a580da093a051c0a318f6029254ec68b08be1dc4265436986d206da54bc901027e2a562a484f8952719f42bc8901027e1c742e281da8cd3) (q (ReplayFast.packedGroup 6 0x25143db44ab8ca218b4255845e86c3238c939413d86c204f228bc911099d0d8628b868b19de133c2ee8555153904f646085170d160d8432988cd15be04f426548cd8a2e15242654361919a0d82488c5dd16f123365c385dd0bae2332224c67b089123ce57d84ce919b06ec2c38560827b152c09e48c1970e0fa243ec33d10fa301244ec33d19a621f66538734880b32d45e0840512951fee20c93068feb098455847b784ce1a7a3c4c68906bd09d613a8277036d1ade31485028cc70c043db42d7906619ca165c0632421010e16582d7008629c2323c0711e7118ee03a80731e6917f633886f50dee18ec3d245d180420312080c1b70692006c0808b3e8b4700b42e8452d94da1fec5f444e180c649e44218891089912fe13788f283b3224c44f846f126a11346358b1d084e188429681d90bf2168c44e444b80e6140466b44478ce21e220fac1f515d50c36031800f1bb9031603180c483eb07d4755844709c22f0a0facf5503ea112c7d2806917860c842fe830d1f1e098c61183370cba3d947dc846907490c362fe844b097e0c322fecbc3064207d42258fa5004201a403187af0622219c43681891222210c2bf8597084e31947dc44bf97860c840fa844b1f4a0084338832b0672095c7dc825b0cba11a42cb846483eb112c7d28021178601a433a80630ace3d54186818918463e3c25f81f5107912fe246850f1b5d112e5e1806900c611bc225857f0ac2159c7aa8427111a224c8fb925910de12fc5198f8e889701a4237844b0ace2a42225cbc3089613861908f54889713847c7801f0bfa01a45e18671043a096c12b832b08962faa2fec06908de246a270c0691786326419a83371eca30dc7dc44bf978601a41318a87112649645b18f5488c7098c19e8b52888f2f0c7aa806914da20ec3ef91f704de018c49c81690ace15842bf8be9061b3d944198fa48427309c96784668387009c9714191a44e38742bf8a72818b165c0c4406980c62cc420c806916ee03142fe8073032229dc0e18b17001a1b046ee8c2b11662f720e1cb31018a17f40e18c7900d22ddc03985010c8d070e0c88a7700d22ddc06285fd00e63144598841900c62fe458b87c9108221341ff87f4832301a45bb8b3109ae084c0c8806916ee03142fe807316621064010802d00562c5c5ee8c2b0f6221040e1419180d22ddc59884d7018a17f4039841900c619c40c88c7908123d6c00184690ace22bc23184ff19b212fa0c8c06916ee2cc426b8190842731e40c8c06916ee03142fe8b3101a301cc03183f519a23d6a062c0c515ee2f72062c06916ee3144598841900c6031458b8ad914ee01bc068886d15ea0c845c2920681a301a45bb806315b229dc0378190818b031463c802701a1070e6288b31083230441538921054503460688af483233f0c59840d198a209840318189106615fc6158b63066a20ec95a8cb0818b29d4598847100d22ddc20c88cc80d32cec56a8b310832018c3388ba309c2031463c851900422fe42fe821314ee2bd427f81b50f721ef43f3923b01a21adc0348833185503165d184e115aa070c44f8b310832018c06285fd15b2006c53b8af5036a1f143dc88210fce064427f844f0afe0c3452585cb0ac90c3657b8bdd15aa3144598841906fa0a9415182c3054e0c320c8c4cf0996172c2688191010e075446040c597462e0c57a8b310386224c44f887d08d2138456a841900c6198c3dc87bd0fce48ec8f68447089e15fc0628c2b003a1b0453b81b501a21adc12080c9065649aa062c7bd24761f14406825b03ae01a4062823901ca04bc0ae8066888f2cc420c8ad50f721f9c3e28821101a13840e1889300c613fc22384cf0996172c2688429172629dc3608c2b03ae104c08b8130972706d40c880b7010d2e0e598841915aa31442708bdd15ea1ee491787c5244628ce00f87c78ce228ca35bc2c3016a341c15244e1962e1adc5ee8af70bfa2b540e18893113e2cc4270806308e222ac21384d10ace132c3e385608d6f2c5c6288ad5166210643dc87bd245e47b435b4b399082213435b466395aa314459884190cc52b560e18893113e2cc4031867116762e8c038806d0bfa29dc28c8ad918f22c5c238842510262b52270cc7915ea00b4598841900c62cec4198189174630ac2bf84e0962f19d479241c398a249640e182a7043e0c8457a41c398a20a8c1be81c315e929de33a8fb294eb49bc92c8c5115ee1fd635b8bdc8f9b018c90b800324be1dc64498c628ecf0054277843c8de316f457d41758046038a04bc09702e9183e31084470b4a1f3228ed27b05d50dae1b587708a1b3734286851c8beb03f40a0851f04d20b6c6a482a10ece038226cc4d91a4d15f615091f5060a2f0438582c08177106c05d857d026a361c40680bf0f8902ee20d80bb113e113c06080bd241902ee93783cd017609022b5ccff0d1e15ac1b1451d80c6495c5a38dcd0e3216fc28e81ba81e717d4079860f22a21a1c89f460f80c61bc45c380f30fea183c53a868d228929d60888063000e1a0c343914921763de42c0806d1b3211a42bc84408feb456c343914081e7183c0bc85f5170e08dc079915b229a1a0c088915f20ce0d4419b874f179e3df45f98bad0e0b06d44ca40f38bea03cc340915081e7183c031800701e61c14221844124ae13a4203855d0b96179c2ee81bb0932) (ReplayFast.packedGroup 6 0x107420d85970b26162420c81ef8156467209bc0150b62154c22040ab802a19ec2bc8c5f0b621dac2204049883a106c0f78137001a0124055810522b2125413ec41b083a46fc12d90dd041b107420d908b06721eaa082c5870b32164424480e903760414115864a815707bc09b800d04b6107420c857f067e46ac80d85990042435c10691790d260a04055828504fa0ce462b8d952232469c38481d7137a26fc4d88697048626d45a692b8841b107420c820c809307bc09b800d04b6107420c857f04f2012419f91ab203645e42cc802121ae0836971833d19a614e488c404983de04dc13c800d083a106c2bf867f0b6230e42dc8489092e016c02481c9204a46fc8c081bb25c618e42ca912321ba075c41782c314b104de20e841908363c4c78585870b2223dc0748137037613bc17241378b220834149802d01d204da0f7c03104fe1cd42c385910a7a07bc07481bb09de0b94149802d026d03a600a857501d104de00a85870b2206ec09b876683df14f413f87350b3200c420e84190afe46ac86b91a703de00140098293210208ac349815f06722604408897d0d2e090c440898883df09fc39a803103de00b422e9285052507be20e827f0832406c39a859921ae46ac29e858725c6365488c81d703de45e419e8351136107be4da8031000215fc6d7833909fe26c409a82b1101625cc94b81ee8a7b09fc39a859904b6107420c857f08d223dc8d5853d21ad23de22b85910b0e005424181bb11ee16c239ac031083a106420d919d002a11242dc84a909de317a224c41b083a10648ce8449092b04441f24449883a106c20c919d092a167c3308448892b18b402b427f84b6107420c841b04fe46748df80150cee16c424a85791a89125620c841b083a46741d3857f08d212540dd859521ba107420d837f86720dfc84545b18aea2d2a13fc25b083a10642bf85990b2208348d590d704fe11a429ec339091f42041bfccb1123248aa13fc419083a1644106807d235a166486b91ab0b0e096c2bf87350f2e09fc8bc833d19a62134407892084ff106420e90d71ca6395c34a8031083600b413f8283091e0ce41bf810b253e17c4840815f1302253c408853d0b622c2239ac419083a435c19c87352102245c4078cb0841b121c106491d86a225f203fc22b00fd23de031800a90c724743db46998d3228a4507869b139d1a6634c89c70d2e273234cc69d0d322832417c1d7136e254c05c89ac8f23120c220843b000a1e423e3c4830042305c6a686710f23150460a47158c5a10c2364c443067611022a9c49703750f76003806308810f0e20d841d2246422c7d081cd015306d44c6407d81520f0c20d841d083246742bc867b00fa15fc26f873d237e1a343769181066e37ac1ee82a487871a2c19780a90d16107420c83c309be469a1e1c07d01521a2c2cb85990f2a107420c857f09be19cc8d590d700c6154c1e1833920361cd448b880f026a075c06991188aa7107420c867b17c646ac86b917904c62272054c0a9077f018c1f440a98ce601f42f386eb099d01f620c841b00fa154c05485e707d213343bb877f00c604440898557099e13b41df8673086211642dd85bd09e241fc8d190d50e460ce45ac897d13fe045c4ca40a981521b2467485eb0e2a1dda364c0a90cea19f420c8553083a0cfc2cc90d722321b240168021004e0a4c3fa8d952576406a364c41d0832154c88c80a917c63294031833f0b2e46ac2cc90d700fa15fc19c86c9203627c4785826f0f1f1eac84046c983ae04d4403880d256a48bc4258867249245e43e390808153154c20c841d067e165c8d5859921ae161c03e857f210202a419c877925c600b4010817106a23c2c0af897c8153154c19f85990d9202a420e84190aa60cfc2cb91ab0b32435c2bf86650aaa1dda364c41d0832446484090d7067e00840138f0b15c2365480d815f03ae25ca054c3bf0f1e107420c855321020cfc2cb91ab0b32435c03e857f06721b2415380a900161de620e8419001a004c785914f19620c8465046c9883a106450c8b35229d154e03e841d083615fc20b867b0af2005497188631696317c019844109a213bc55581110b7206ec2c98591119a46f486e866506721e043c8855319860df43bf455388361074891908b0cda219c43292b511ee32c409a86df1e26075c153882f204901f6518807d0aa61ddc03e85790cf628c42a9871d0e4a0dd43168a9320da1de22a9c5790f1e1e440cb8299155a0a8c231d2770549065e4148a9500ad01f620c841d14620cfc2cb91ab0b32435c2bf88e5234e1b242aa807d0ef20df42a98be3032e1c843a683391b76330a0cbc419083a46ac86b833f062e2d640cb846322f1154e2aa8ab30cd101f6518833f0d92161c0ee85eb0f22074427b8419083a3e5c19f91a90d16143c48586fb0de6453c93b8553055a01f44aa46c9867e1ddc34586730d92018c2b14a318bce13342f384070eee1e3c5d244079052101c02b4863802a218a4cdc4e91461251613187f8924332c4840491b82be4202040c1b520e901fe0af894e80fb020403e807f13b502064cd8081131d238e31686350991032e065843a902304cc4088732919b16448df48c1837607742ca85648ee322bc3b845a38d2205942cb85a30ac11fd63fa8ae68d7b19d435e47f595621fd4137917a8d671acc7ac40d581aa)))) (q (q (ReplayFast.packedGroup 6 0x17a409f807d0d921b3c008867302620a4c123840b18fa09b2098c055023616dc02486610b72133c36485e90d9e004409f807d1966102c14783fd05f609b208dc0550092046c27288f28237132c02441098da6278a054c5870b22266c05485910b0e266c2848451153e24443df40a982c22444264405d80fa20f202ac05d00aa106420d90d50b36468c0548aaf021245dc6d384190836015486a859b234602a4557810922ee47ac20c841b00aa43542cd91a301522abc0849177005209ac37f410984b632e2054c4190836015486a859b2346044405491770212088c15e800b1f2a053c00e80231e124064497833701ce256a084c2a30d620a82054c4190836015486a807d005209ec41e4055809201f420c841b00ba469402a91770832106c12d8335047e212c911831507122cec88b4055815201542c4859300921a4402d850b020b06ec38c89ba8153015420c841b00ba049402480a922ee1a445748673222e07f480c8d9523d60b542658097105d02a612d804900ba106c20c807d234a01542c484cb0cda1a245749117099e172c48883890a961bcc37b879505861dbc11e926f1265015602484190836015409e91a2813702dc52c4055824a012402e80550b3e01fe327871480ab0154184866125a21a04355867280bb04f4024405b80c619ca02ac07d00aa18dc96d87a480ab106c20c8049027a049412d857f00aa18d428f850b0b3e406432c805b22ee1a348f4405b827a334c19e884d101e04d40ea81d7222e0bbc08985e9035613f404f871680ab04f420c841b15d21bcc37c91170d1a0b0c8bb8a5903aa075c5ad90188093017419f8049158a012402e8419083a0cfc2cb85990afe11a422a845100fe3c2c02d805503862dfc900407f883210748d590d70672096c247405d80ba196433085b90b6e01fc229875280ff01742c385890b72112202ec04900ba2b1404d857500ba165c243828080bb026c2ba865b0c9e017403f825b083a106c8de8f1321ba167c0748fa101524564551883b0fbe19ec2ba841d0836422c915846907ba2dd421d40a9827e24043b684a88137017403f804904b6107420d857f0af2026c78990dd020a02a409f890108d213bc074859306fe2332054c1050092107402e841b00fe15e404d90dd04b6456420e841b015202aa082c41d00ba106c024807f0af2026c86e8f13237a096c2bf8fa1152e4564551883b0fbe4ad408281bb082e19ec845815f245600ec098846901ca075421d854101b9041620e841b0153164c10688cc8137164401383ed0376304c60a84830d2604fc149405d8af2012401181110136196c92280490046166c08885950b3201fc02e807d0152387400b85ef03e605441b582248137166c0888595037619ec1408e1d16ea1824956843a80ff017402480110212026c932807e813700442dc85b7055d01fe024805d021201fc2ba8a9f0376164c04d407f80fe107420d811b020a4372084c0110036125c0818060820b107420d807f1f4246f4008825b020a456455182ad10821fac20e8001083619ec62f803309a2422c08992032245041620e841b00fe004413c867f230207bc3c0833504422d9a04dc41d083601fc13e859f0af24564235890080ff012400d805d03ce09fc08280ff0b72026c2cf8635245901762de805d00fe08ac04dc595015501fe1bb85bd02ee08ac2cd805d00fe00442bc80a880ff1664115405d86ee16f4024833f0b324a7c02e8ac48093096c20e84190afe012403f833f23523e5c2c385990b2e435c8d5809b02ba0ddc94f83390266201c406922f10962a8c669914f04f245e204dc04902c6042403f833f083210742cb91ab0b32435c0248f972036096c04d845b08a20ce40df8f0b00c2003c3c7914e837f107420c80e71236253a04dc07f067e16442c38163037617c420c841d0b2e46ac2cc90d700923e5c27b901b00fa46b47298e5704b615fc0df87970486026c6d7802122f23c2c19e80e70fb6253c4af89610b6614d415842438afe01f403f833f0b22165c20c841d0b32435c0df87950d16115c35986f2837f0cfc3458419083a46ac12d889d22f200b46d786b306724ae41f382431409058e03f8419083a0cfc2cb91ab0b32435c0248f9709ee406c03e91ad2352394c72b852b037e3c2c49780e7129e257c0b184dd0a1e258415887970c5225bc1af89528563107420d88bc837f0cfc010848d0a1e026e65e833e80ff15e404d85910b0e01fc0df848709060a160dd82818cf62b3c3098609105106fe024809b023604fc1ee81bf000a19ec21d8b71182636bc14941bf87ba04fc08d8d45087a0a4c5ba8daf0a8206fa08dc01109121f1c1ee843d16ea06fa04dc07f009215e404d8011015319ec62f8033088211ac0888c58813715e420e841b00923e84812807f1e2624bc0738963015219ec392871d21162a6458a86b5129e110421d811701362542054c96300fa107420d82d112a2422c08d811712b2253c1b88cdc80ff15e4024807f002202a20f7c41d08363e8422184410066422c2a484f90226184c30a9123036a269a054c41d0836165c7d0902510a2166c33d8c5f088200cc2a484f92116044c30a91231b2a075c054407f883a106c02485971f424094428859b1e2624bc073807f2115012620e8419083601242cb85930b1207ba074c1bb0b6203a433b84a884ff) (q (ReplayFast.packedGroup 6 0xcac80c8cfb14fe43540eb812b12e5033e04a854902c2145c20c841b015e058402e8b99234a2ba488b80950a92127c2678389140e468417f8aad144a289c14d86d513c10256018805d02c22ba420e84190836093c06785170b42025450d8a0b0a5e11fc45088b90a0a1adc0568cfb1371025602e8161049e091420c841b015e145c5cc91a515d2445c04a86e70dc60e2407d832b14fe435419c874b234503ee16184190836312c0994095849e033c16d8094819f1944115409580ba05845748031015e106420d8245222e03ec06780e5049e2e648d282c3000219b480c82fd012e0f5404a91a1099e16842e581ff143a26dc06389dd133a1fcc36a817d151507fe20e841904fa188420e841b141a26d429886b703ae209a067c0cf19f503ee20e841908360a3c0ff82470c42140c45d88bf11461ffc1218a0d01f602b467d827e851f107420c895d12c209f6297827d156d09fe20e8419083607fc1238621016e140c4da827d9176228c443424f8832106c057805d02c209145cc91a515d2445c7278e4b0062107429586530a9615343858f952342091c12786430a0622fc3ff827d0b4a28344ae80fb015a02dc67d89b484fb28944b2827d01f5093e20e84190836093c505847f114222e4282827d815a33ec0f3424f883a106420d86210562140c3c181bd1176228c1218a1105a22662123c4190836286c5048a1d12c2169423f88a1114e232c3ff80fb015a33ec4db81df03ae160a122c02108c1090e29788868457058428b42278922145a112c6070bba13f456c811114bd02be09e80ae844715c448841ef85d21e4c1dc88ee83cf259450d80b7137102be27284eb02c22ba45cc80af099e490c2ee89110ae207bc1be81e7054508361f386ed00b626ea0f7c57117322ba40f789d707b20ed40fec67b0e4907be2b884cf0bba2e6457481e78cf62a4c392840b1b91045e1dc8792815f0a9c0b0805d17322ba427284eb0836133c10c82a32486172c488837d0b4215c41ec839907620ed40578f4f1efa0c844fb8993022e25ec2e38202815f106c057908f224e45740da8321132502be20c841b0cda0aa4156916121fa385483381b524a6269c4cf8993103e208c3c18569063621a449888c3062a02bc3b741c58af215720b0c51b02c1041620c841b20fe468c8d28f95222e07340da8389020a4b344cb416180ba131c2a0855d0c1a15cc0dd4159996a0c2c20241378c2a21fa098c96912ba1a5c4b54105934226a439589a480bb04f402e407f8a92128202ec1310832106c0b08795009201f49218105026e1a048cf807f0cb219842dc85bb09fa017434c407f8ce201fc2cf811108221554567413782b201fc09b41598262106420d80490cb219842dc85bb09fa141c0ac81858d321afc8cf415980921af465a41378262106420d81610f2a04148d18159026e0124268866d0b3e061437e854b0dba2bec47f84cf10de1ba41528df306fa48cc8bb418580b605843ca86f30a82131c1d081ba820b1a242c9858900b62dd40c28105098e4b920b0c131009201f420c841b02c218dc0e286fd027a4b6c3d286890e6e162402d8b75030a041419d87070d32467a0e2c13d026201f46138159026e012426881c50832106c33686710cfa19d4557919f0d9a098c4939176838b01f431b92db0389058609b89e902c228b42a581bf988a2f020b0c07d026e27a417481310832106c09e816120fe0d9c4d484371446158c08b80630222262c0b1c2f30e39058603e813713d20ba451781590262106420d813d234a1e0c02489d3098e0cec2aa8a211426288c298869b0b5611f4664856882b31064098841b027a468209bc13d026d053e3b189c0826f04c4153813700fa053c15382a30c5a04c420c841b0bd2468402483d51f2a0ab48a6822707b1053e0988419083646841538049099e10dc31a813707aa3e54156914d0ac6001c0318230826f0a8420c841b0b16162486a91a306721c5c099c2d522ed04c627284e90072072419d84ce823713ac054c1131291023601c833b011a13a40e484ce811b00e42dc808d095210ac19d842d085e01f420e841b238202a42c981bb026e2dd484586150c263e840f78113224606d438e89a30e6e1d8c4d440a988361074215833b00fa470421691bf1c3a0a04567811102261e4c86e912307f2100c1d9833907120d3c4fc408d807210ac2dc85910b2e0a1202ec507196900e601c840d00ad00e601c83dd00ba0054210405d89f233f41d040398842015426789110b760f7431689bb0de217a427584e900ba02a409f804900fa10e40e6803905d22b3a01cc41b00720a8417f869922b63e8c15691c28073106c4ee89c313be27644f28977131e14bc1b2869d0072045c046405d80ba2444218405d8b760124340815880ab0f745ba805508a6108202ac4c7080d01260248055023618d4098813300ba13a426381c907ba158a02ec055023618d40988133009201742dc81c9122220aa099c5b7049d017602a82e5087a10ec6a680050cee0a4c02a867700b904c608d804900aa01f42a1854105ca04c43df843b0ece35342f48677081621d409941318236150402485550999046e03e804900aa046c2dc85b7099e04c46e686770bd20f7409f84cb0872002c205813305f60914148413384da0a848fa83fd058104c60248055023619842dc85b7099e) (ReplayFast.packedGroup 6 0x15342a086530cb6448c02a9025211607340da899d12a202dc05c83c319f62642057c03500ba01f405780390cb6194c27785ef032d02be02e833b015e3872070c05d01c203ec2a48487011903ee01a805d01c2164403e80390cb617bc02b40e181c2015402e80fb085a10bc0e081c481f7038402e85410d161484232809100121582077c055130625cc0de80c1129e03bc4bc40e18112002497a4089a44e017601a80890a82017427986070c1a1572044c08900ba00d420c841d0836467497a800901f613ca04dc7d704020f844f54089883a106401a805d083646742a4892c80bb00d420e8419083646742cc90d70b2e46ac024857f00aa406c840805d0a8215242a68daf22f202240a6814300ce3c2c0af81bd129d022619e89fd12b602e404d405d806a107420c841b233a166486b8597235601f48d684f70b0e15fc02a901b09e62bec2f886130c1a0ce43bc808901c2115c22a805c81c3107420c841b233a165c8d5859921ae0ce47298e571b5e0d444fd89fd13fe280429785ab0c360ac2044c41d083200d420d919d0b2e46ac2cc90d7067201f48d6857f00aa406c22c845b00bb4b8c88c80890712075c1dd814f1039015601a841d0832106c02e80550a4a467202ac57900a9037608880230089015602e854101ba015405780e081bb214c06e9227006a107420d805d0a82149c048806302220f7484590dd0936171c94c8f13237e19cc0af83390d1a247206ec05d147a0712048c60d0e01017602e857901220174101803502c202442a4805d02b2126424e842d08d204cc0e281db082e107420d85e122463c4c86e908b02be03720bfc1dd0ab9037620e841b0cda07142e581dd0c66470406e838901ca06b43f0803c82b301742178549026600d420d841d02c243747378e6b0122071491384172116044c8918cfd02b22ad42548f130ca216842e3815f14ba26144c1898910ba1884298897103720ac20b0c09110a504de08b875f08060dd497e4117951a045c38e413380ba0244098c111244d04b6011885681f7181c306855e812301740578091004603ec239803881f70244011859500ba02bc03e80350cb6153470e88570bdd024602e8035083a106c04880fb21b9024602e809101f7009c6098b4f0119024602e857901f604b42bc8049006a107420d865b0ca61984277854b0b3e2a5c0c69159211602448dd8f1302e209bc0af8974825b017405780e1007103ee057807d006a038401c876716e6158a070c33b0ac502be03e8035083a106c2ad855702220f7408985490b720234243849d22463c4c8e0908b21ba05c41c4815f130e25fc09b897102fe38c44b9405d806a107420c841b233a120401391ab00ba15fc2c8859909ee435c19c80e10016070c2ab80af14ba184c48640e1883a10643bc9080815f107420c841b233a166486b857f090246ac031866480bb107420c80350836467424091ab004e01741b1846722f21a1419b91a7015e044484090d71846453c38b82bd09ed02be2a48b750ac213d42df8ad9066502460088de0809b0c1c2a68091009a043204ec4190836061202ec02708c100d601a816100ba2e6457480af0832106c04e80e1054a47d41508397012e4b6c1eb80fb13da27bc4f989ad13d6255c398812d016e40847ed8be1203103ee02e8161015e00d404e80e108322ba45cc82a523ea0e5c1eb82a1012e106c07d8a1b12c226dc4fe80b5025a40647ed8c070fe103ee0578035013a038420c82a1012e106c07d813d203103ee06080b912a5038604e803502c20a940d284ce813b00d40b0809d01be038401180fa813b00d40b08b9915d202bc20c841b0a9a04c40ba80e3000a009c00d8025222e469478490d5013a45dc1c48335062a219c8f6823f18c2096c130919f229a19e41184131806a05845cc8ae901f607dc35140fb812a0a9201ac2db006902566a484ce806b02bc0b0805d1732106420d813d234a2ba488b80950586406407780350a92128c26785c714a20e240f380fb12a6253c0eb813121aa312c4ad811102a609348bb40fb80ba058404a80ef015e106409e841b20322ba401a84cf14a2079c88b8b99234a0e242a484a30b8e06f407d81318832106c195812b019f055486a403582c200d42ee84ce806b0254077816115d233ec01a83d5026100d6067816115d233ec04a80ef015e106409e841b20323c242e48133037a00d450480b7136906f64b980b7130503be2a687d4819f05845748cfb015e106409e841b2032025406787d500ba05840578419027a106c80c8ae919f6033c28b85a1012a3c245cc91a5222e00040f3813301de06f44da89bf006a25cc2e184cf0b960e245cd832b0e5e08343a391a2837b106420d81df016e075c2c18a09143e233c393847d0d2a1a5c17f8a1c826704f420c80af083605848d0805d2032079c5cc91a515d2445c7278e4b12ba25844a9852f03ae183c3c1924312d904c602e8161015e106409e841b2032079c04a8f091732469457491171c9e392c1618f9501ce25744b089530a5e075c30785cf037a259c4a881d110ee48da067c095015e106c20c813d1e1201740b08ae9222e14ac2a5854d09ce079c7ca80e712ba25844a981310b4a11f431081d7147e228204ac161012a152411380950a9205845cc8ae9015e106420d9117234a033c11586510b8e133c1c480fb044a))) (q (ReplayFast.packedGroup 6 0x48bc42687eb046e106c8ce8351062a29241be81052232044c0e181650016406c2f0802101363c2c0d48c110366453c61e800101ce0212082c419016a00d420e8055006e09044259223062a0df411b812506a201f41c491ad054a0f7c1a5836f1aad01f620c80b5006a107411b841b233a165c2cc8351083a106405a841b006a467402a807d235a15fc01b859723561a2c02d859921ae29640ea887d0f2a27ac4ea82db0536406c0eb9119020a0b440d44055883a106405a841b006a467402a85970b3246ac19e90d680ab107420c80b5006a015419b91aa80ab107420c80b5006a050c02a812a829b18c46854143883a106405a841b006a46741d2812b866a435a02ac111083a106405a841b006a4674347859d186e2f840b28347092218bc5404039883a106405a841b006a467401b835922f232a460891a70c563c2a01ac579007202d420e841b006a24048ac8055237e19b441483a90cf6317c20b85cb00fa012421d8015237a470484585b91f420c84156821f143220fc1958337035a46041c4825722461a1c2ed813680ab00e405a8037083a106c02a857f00fa21448e0812b230216b419a81d50482312c425837d0712488c8918311022606a40d8831705a215540fe412b8d2200e405a841d083601548de85890b26012401a8579082e02ac48082571f42422c8ac832b02530ab450c41098aea0a02082c037189628143b28a02816b04f405a40ef937617742b140cf8992030628584ae816b00d426685d70996106420d80c1019e468407782a3155a02d2077c03505de106420d84cb099a175c067911701de469406085cb09fe00dc15381050cea19f41c4919f155e32a48bb8af72032376486a8029030e0b5416f85fc820b00d4082857301190416339803505de106420d84cb099a175c067911701de46942e584ff006e045c0828561022243541c48dd902824062082c0350b760232067c67b0af20ea40e4843a8183151437481bf054102d601a80b501821b5436c8a14818300d450b86d7145502de1c48312816b00d44f3810913b502760888595004607e4022408980c6062201bc41d0832022420d8037233a1a2c161809d2036009c29288530902038c37d807d06bd027620c8089083a00dc20d919d0d160b0c05682a506fa02742bf80490b22165c2cc805b157646ac1a890d70f3645e419b89b10776030405a879513fa256c37a845b0aee035c253409d883a106420d919d0d160a941be83ff22f2027408986731066062486b8021066a3c2c18a886723da3184652409d883a106420d919d0d16016c20c841d2232106c8ce868b054a0ffc8bc837d0ce6159441985cb0252435a02ec653095500de04480350e1a106409e841b01de00d417782c30f8600dc88b8141203201748bb812921aa0a948fa808d072e0f5c53f405d8832106c346801f1a5e349c12c8aaf04b60cac3d5907e806f00dc20c813d08363c2401a82ef222e050480c82c300021f0c04e91770d1a02dc0888df300520d1412d825906560c54433886d0fbe208c02e85cb0f3a06540a980b502ba00ea05bc13d006a0bbc0a084cd0832106c80c911721aa075c00085cb102e02dc5cd89b923460cac095874906f625ca04ec419027a106c077803505de0b0c3e1809d006e445c0a09019099a0a948fa808d0b9606941cb85c302520f5c067409d806e106409e841b006a0bbc88b80ef0282406416187c309961334317850b0b96175c15291f5034a0e5c1fe83d7021602748bb812921aa044461b815502b62c5400280a3020904a60008e22813b106409e841b006a0bbc88b814120322c8431289bb21aa02dc8d14037806a04f4177814111c60234024841b08323c2488b90190b7216ec2c5809d03f6435425381d7136a254c01b89aa811300d404481290cf610ec06584cd075216e4488413387fa0e5a094c03509961334317850b06b503ee0038063087d03be01a8bd681c31ab421f40af8bae20aa046c4cb099a142c4884089806a02240088c5e811300d404485790ea5022601c82c3006a11a404483a9083a106c7898579083610748de80490d0219dc01a8901088645648458005002a09547d0918104c22c2c4e5883b107e1f7c91182a500820df408c8312811300e420e841b1e26022401a84a92376196c2a7805500fa01248de85791202456413789cd13921b4c36b89d1184a270a044c035011216e41d440898ae200d43a9405d806a133202ac035075100e601c84170d1612145a7805d00aa119202ec0350912017435783a880bb1a2c2428b4f25ea01562c88597153e0a1201cc0350cee121c342843b087e00146098bfd1922012435d8545153d00d601a805d00aa01f402485970b0e00e42a586bb0cb619ec2bc81370f2101560578113011100e602e808d090e00e201ac05d015e044c70e8035083a015420d9025015e044c02e84d10cf6489c2bc8aab00660a647d0908b002246f48ac832102523c4a05bc00103ae0ce45cd40af806a107420d80e1015e017407d842b085a448c02a90250002422c05b91c10712071491385cb0c0e17bc088863321ba075c5cd89b3137204ac556816312e502de02e80fb085602dc0578035083a015420d80e1204a05fc2ae85df0ac222d424d85c702223c4c86e81fb02be03ba07dc0af0406017205cc55907b902de070841d006a106c02e84ef1f42) (q (ReplayFast.packedGroup 6 0x17dc237910d084e1a4400f879882ef03b402f40f9a1fe04a48918ee901f244b41378177175e04445b18aa1216105de77480f9225a43fc02085610ace416c190893902db489c88c40f980be04a489186830b1e03e2090c1c504060ea451b863103b503e602f86831dd243fc0208129224615842b3905b0642048407c413f8002098441c412188e21cec2b7865d1126443412d8805255605b207ccac92231017e87f913100be446402081292246489c101905b022211a41908a672161017e898805f21fe04a489180f9003e04fc896846f008204a4891905b0642299c85881110ac2159c2138893100a21bc0908d53062104fe907805e81f3017c89890ff1dd204a4891905b0642483c896826f0a5a22a439787aa80bf44c487f81852219010609491230afe061c02080f9027e166c3488589216206a489681771dd2003c13c801f0b82017c88c815d1d3e2faa0bbc1a9225a04a4891813f0b3642c4020857f17d205460d0889a827f44c407c8041030e04a4891867d02a2446400b84170af22d94553813f00664afc23481110e4642c418b923882a303e433e818702a21a3417c4151883e03e433e8129224644c402081870afe3ba454788951136484c91189150e661d340a8912d15ca0aca0a8c68704f61ae4743839c81f305dc0c3815101f244620bbc151223244c40d4912d21fe01040c3857f0252448c2bc867b20b6065477480111bba11040888469064205da0cac4bf159614b20bbd239216105460c3857f21fe06a489681511dd2007c0ca4151825206e4891413980023822020c041030e015634692848083010488c90ff0656061c2bf81292246105c33d857920b60c8402a912d0a5a3ba400880330882044423490b10672113489888950d2206c202ac32b008244642bc8417030e04e434392c504ae0a0c02a90b1067244c459783291689015620b81110b2a162c0bb81510f4e33ea020d0ff035244b40de8129224611bc19581870afe37d4394859b0d2242c45f58331065a22543ee922f11aa0104774801f04ae096c5b1905a808309bc25f852d008229f434f85b505e201520dec18722620ce48588029032b06540949123225a11bc0c381bd09c2111a0ded2a1030d06e6381912e836348bc3c241a9a41e061e0dc91190afe4434622912d0352061c87f867f0252448c0d88579053200cc1aa81111136227c6fc90b0830f098c0c341b9835231148968129224644342bf846f17d6326440d889b21fe096c91181b1036730ec8f741b1801e005c774911908f6099c40d41a9a21a0cdc19a91310b3642c20c2c33711ba416a094c68b030a04a488c81898312065e20b81c50752121451e846683131a2c2cb85910b0e19ec2bc82810f2206ea094c68b250a061489690ff02521a4c347910d2262098c0c44129a1fe06148968129035200b404481e8825315fc2cc85972262016c87f90b1067244bc0cb8ee917f2416c0948f6e832f43fc0cb912c835344340d4826320b61eac3fc8c23065644c485887490e9630dc1a381eb0eae103a0d4d10d0b32165c29f81a59a6a3d1a0cbc1970fc20686406818c832f09bc0b4905a832b0c8482d418d9962416a0c4c337030f2e3482d41858d2a2dac41641718cf615e470e92270e4a18b433486090bdd05b60b690b082c719f459a415b95b23d9a0a7c16321fe053c0ad90fc82c7440c64d8bbd029e2f2487e415b8cea056c79e8fe882b7440c0ad85e7220e1b0c2eb85dd19362ef4237806302c23d9c38581bb0ae615842bf8adc82c311bc324415b99362ef403185650ac615fc2b386e082b317641d04155804206ec2f6848d1979053e0a7800122062ef426a86c502aa3fa40398c9b0cde0fbc42184ff19123b840108a4c82ab00048818bbd0ce2146487f84d50d8a1cfc562414f827a43fa06ac4ff01a9052624d855282870cdc2bf803308821b2469e846906aa48e444d8317122a2422095c4cd1ac22d0a083c32115b5018611d8060820b11bc22540b5866e0cd4874409b8c5a2c8a03ec3351db501563d6831d121d012617b8152806b1f2c000c41d083200d405a800122f2107420c80b5083600d41ff919c8003015469a8000806f0c848404001883200d420e80b5006e453c20d919d000245e401690811756286201bc41d083202d420d8035233a00048bc802d0092138c01b4049883a106405a841b006a467400091790d262c4a01bc41d083202d420d8035233a00048bc8693006e00e618682f8806f106420e80b5006a00048bc841b233a1a4c016803700923a5201bc419083a02d401a8f0b1f2e01f400091790756106c8ce8693005a00dc6e8810d029200e480d407d883a106401a80b5000245e41d5841b233a00dc2cc88330a6e3c2c0d08b35203604147cb803981ce0b544ab4001883a106405a80350002435c01c914f00fa0444083407d883a106405a80350002435c03e8419016a107401a8111083646742b0868b0b99000620c8035083a02d401c914f00aa00044ea82bb057a026c0838419083a02d401a8f0b024a42040af897d23c605c2083c41d083202d420d80350ed24672082c10708da08bc122409b8832107405a80351f2e044c84081cb0e0a446201cc07d006e106405a8035083a01541208845245e106c8ce8039195230448d384931e1500060928037083202d401a841d00aa09044259223108a) (ReplayFast.packedGroup 6 0x4147fa41478ce6018c0ac802d05ae21ec0448591005a0b540aa814686f70dec7f943c380e6169a061c0c30dfd0ee62c088df04163fb21dad27900a10ea61909056874b06f4436439d99160d9a1ccc06306ff3fbc1bdc07306cd0dde52983ac86eb0ce419f40d181a22e0411dc05d008208ec87c9109222a1b1c10390548477137c02e90f906ea034402091090ce6018c88884d50476442c2378c6b111a47dc226857f049d08ee11d80630ba2165c77188970ac10dd602e832f221d0dbe5b1905e847b47b48fb87a1047e08f419582c3252a313c37d405d89be01721b6c335215108ae775813f20b90536859905d164a05320d9c6590ca217bc2784187845601020a7c1bd03c10536190813880bb06cc068804100ba43ec89086c701da446c13180bb06560cd48568c31186e166c2b2814d0e9501761b6804103660744068814f06de01740c381110fee010426a8283179237944218c0900de48d42128ff31ee22b4c7754187830e077e26a8283034e2f2442188ad1ee248d409381df1dd5061e892818725310dbe02081d1226607f4140912723da0b5c58190b4829f053c94c405d991601721b6c0ed01a10dae909828e86cf000c3b8405d8b2e059426285611482342c010805c86cb0ab4178436385022cac1474001800218621afc00106d90d3e0008d7e869700045da434780021c6a052c0010149060e0008182868b0004335433f80022e4207bc00101ed0cee000890286670004209433180022eb2196c0010f610c9e0008c34861b0004459419d80020672185c00116510c2600085f2860f00046b242ff800223ea17ec00115f10bee0008c1a85f3000430e42f780022cca178c001240d0b960008dfc85bf000465f42d18002244a158c001172d0abe00087bc855300043dc429f8002485a14dc0010f890a6600087fc85230004474428f800231a2142c00123e50a0e000866e8503000494040038002000a13fc001127509f6000891e84f7000491241b380020cbc0688041031a06cc88d827b176a415a13dc7a100e601bc7f6827b1ed5096616189c483670104068832f031a0964339827d04fe06cc0c3c00100c61f34039806f165a061c4218c8884ff06cc893427d8f4244cc123807300de3fcc7b8827b85b6141c37d89c50a264b4212cc0d104af19cc2cb8063049f1584126c70f1aad091e00087cc848b0cac121c59b252908ee1909054845f444c33d8041222a1b1c1d6927900ae11a456e81670afe04c4855422b80020044337920118123fca113cc95191e0c8491c42258ff2417a02bc57900ae080c21d862d250508362bc92271c3a0a0453540d189be03420ffc0010ea107f62378617158d07ee000811118fe14fc57641f980022bb468741e995b2069c7b441e788de189a0efcad91fe506fe89381bf030d076e26a812683a31b1c362913a839b1fe483141cb88e223820e1c06f1cb106fe0398c62837b00043e441b989ae31aa0d4c2a723da319c14f41a789ae2a9466d8ad0830f3fbc7738ad91ed9034602081a901a244a488f832f226a2f2489c40d18352010406891092216000488886c509aa31a43379213115a48d40938ee30b1e3fac6318ad917dd0346020832f01a2446c87d8263223a1b140c340d180820cbc0c68673034e03440d9c46f09c22cb2068c00100c601a436284d50f9619bc068806f09c23fcc7b88ad9116d069e89281a7224d06c60008b8e83530cbc0d49105222644d416b90b7184641820d4c32f0352446c87d910904c60cdc3d59056835300041978041031a06a4887911119161b14634856d24263da46448bf91dc506a60208673066e0694000806300d21b1433787cd0176302403782611fe63dc456c8eea834f0cdc36281a184c602ea0c6c14f0ce5061e19b80ba830b098405d41778d1a137a0a8c0010ffa31a4482925911aa159c5a8821c82532d245b140f985b220fc161922317610336000833717221f2418b884d160a47ba05dc001109d017e0008bf68083017c33e929900be01040949123226203e405d80cd04f24a2c18b81312162299c2348202819b017c05d867f01f2003c898812922460104886833702a242c42c08b670af2080c1d486650936125c0bf82e8817703e4898805f0252448c88c8151216202ec8868327225a11bc5338317113102ee89881292246054485885810672446402f80f9001e02ec7f8801b02ee44b42378beb019a226c12d9223036505de19c800f1c920a3418b8a67062211a44338065256a0574354415180be03e400781a681f344c402f812922463ba407c8151221a05dc85883390b02416c55e8cb1225a4ad413d886718764a2a0bbc05f002e04445dd415180be03e400b867f1dd244c40949123066e05448588581161e219c60e884d101e06320a8c0f9008204c207cc0f900aa017a07cd1191dd244c402081292246443419b80f9225a37bc95b856719d642c207cd131221a0cdc77481292246446423880f9216216040a8816681f30444898910d1dd204a4891911908e201042b0856701f2096c30f8cd481f3010408885610ae6017c33c812901f205dc251854f190d05de02f86791b4903e63ad8713162a47bc00290e10089017e094912321fe017c07c8baf022242c4622912d18464434348858e82db000461440f9808204a489190ff00be03e42b0856702ee44b482d832102da))))) (q (q (q (ReplayFast.packedGroup 6 0x106e23b87b6882b147c5668140882704f48a6435180da01c479b41e988e2222a079c0f30b1d061e1a881e9030d0e2e23888ab1026335a0c3c351030e0fa403181110e9e08bc1c58413188e3f346bd929920710e2e2f38879099e13fc1f4874f00e2079c0a8832910b646c42bf838a882740747ed8c231f8d101693c8b3883d310140f44407866e2bbc38b9279054e179c1f484cf09fe014450c8ba68253098c09444058d022cf21a8c3510807179c07e43f78bce06821f7c321077f0cdc19f43ad846e195c113909e86a3061c1a883bf188a0eb47a08b2d24f20dfa1d6cb0d07590f7e33386a0877f01b41d9c3cd075b227c1bfc3e900c6179c5eb826506a90d461a8837f1e7601b409a81d5203a03b4810437f86a201c4117837f1f320d2c7a6437f865a2cb40f391b103a20fa2132c4e50c1a09921a8c187188a311c16383298bce2f5c26784d109fe3d6c665885a858f01b40388f4082b716040ad422f87d2018c666422b837a2c6a113c689047905ae0b58048841b005427586ad168d070600a84eb1b9a133433b81c1087d07e619a830883d31c2c283851f01fa09a416d92d10a3a1be20f3c07103a9040608083491715077e03681d5837a2bba0c3c14d0d16061a0e6c5e7039a133c6b084590a2a0fda0e6c587166d061e34085e70342061c26684ed09a2133c1f481110012001c07e86eb0a361bbc3bf877707aa0ecc2b9855d0b7a16ec546831706520dc41a682a1054e07348cf81512031073610f87cf05e220ec320807123da2c0c81341a1880e07120c3c5e70257133c375812b0eed056e19e82fa82a301c409a40cf886a15d4067414d877e19ca09fc68b21f904d60de8b2c823301bc7ba405780ae1a2406840578082034409a814d00ae046409f868d080a08bc884413f8d16054409f81110d1a07e20a8c6c70d1a445209fc67103d2442c09f814388f609bc0a8413f834e079c7b64119829a015c09a8041046e061c08c8143227a44a483086c7027d050e0208135029a015c13181430d8e07320a1c04107ae04d40a68057030e0464131823703be14fc05d4119823244f4894911f0d8e07f208cc2630ff20cdc1bf81a080af034420980d10ce201041eb814d026a441c882868b21fa056c87d9053066e08dc0ef820d0af2015c8548351000e050c234858102ce299c63b889b02322034354415b8d8e056c5fd85811a79056e3638001075a0a04280927910860b1c7f483ef02b63b820c3c68b01a1053609a83d701a2010488091370d8e089c348814d07ae03441138691221e075488d8041026a44dc3639101030e08aa1d4c4171cc9089e1eb80d1082a04d41eb913501a219c40ea911b22021a2c8928337041a015c234822683ab010409a83d7226e1b1c88080d10d121a343459135221e075419b8402829b04440a6413587ae03440208135037e1a3482a832104fa1b14888427d85220ea413e4225897612dc68f41e7a4ea3b9a0dfc0d10d1206fa0ecd057184630c20dfc3df008203441eb813503b2098c0f3911f20c22d8c611834b108242dc604806f022206fc7fb41e7866e02ec362822483b3034402083d707be04d434581d904c61eac0d0823f083621340f391288837098c66a884d24f2210c49f905883b3098c19b8e031c0e44a40fe8bc920c22d8c1a5925900de076220cc15d020d0f7e06883d707be1056346910e87bf010406883d7026a1a241ef91348807237464a43df866e237482e41d587be44ca09ac4130d121a2c87e8671080643ec8828337082a34f45e7858124f2203c02888df026a13fc7f481d51585105619b92271c3a15e42bf86c90e2e37ac00a83bd0ee6118a201c68922021a2c87e840308271a3487c4403a20a100c362910288070a3c00082830502484c2809279058e3fa477082db0805103e0888a7a881b044446041f98a7e07e2202c68d0d16442a0f4c46f0506241c93c856704a215842bf8be90d1a3b8c0f48fea880711bc000816709fe34f490f8f6707df135c21143d78d0203421dcc28f064216a414843a9a4462e120fdc1110d8104fe09f81fb05063bb4529801124023fda1bfc6c720c50dee36383e086df140420a435988ee112a1a0c78d05e10ac6039850104250a5619c813881a3137c068426d8b9607120efc111041906fe53d8f7482db16041584147871e1362068c0d1028e01040df816d03be446a109c85b0f3e348a0efd0fb03a2168c88b931315ee3fb403983a921f60d1c772801f1cb2111a0e8c063253105b60b68146837f05b402080d126262bdc03185a3037e0f5c5e4837a837f018c1bf9126831b11bc468416d81a219d4989414781a201040a3816d223e0634894913910e6082c7fb418d81a2010489e86c7220a063401682910532488c92c8786831b0c84830416d828e0cbc068804103a205b41419279031a445c1dc90ad186200a41d18e950c4a0b541a0826c831b084c068416d8082051c0e8832f01a206341ac816d16420a0c456884303be15b46448bc9037d077e14c9259050649e4893846f04a23fd414a825b06dd05b6892913302da077a1acc0d1065e051c109c02d107a3a5437f82d506b21acc10986f482db05b464a43998ac215fc5f4416d864205b20a3c32f01a201043398af7028e0e6488e8fed0d8a0f86039803487330f5c36283d700c6077c1cc43df83be44921ebd133224e) (q (ReplayFast.packedGroup 6 0x11a403a82af256a06f403d815b066a075c16f812f04b609840ae806525323c9a03dc86d109a174c94c90ee808b01ec022410780563114079811100c606a40228075020e098c16f929d1fb9041e8138fcd06420efc0839038835301ec0a882e500e206a403192990ce61a2c8e2410780c6315203dc06300e24a64203402b81e601ec0158107188a08e403a822f04c206f4420823d0cf6489c2bc857f032a2d8c7e6423d9f8e231c80e4239a05e08e480d823d027e093600a83e4847b0ca48174239991a188c44f8567073108be03a820f88e2000c6cc8893038f15fc667873a820f01ec08380f3188a011403a81bd109a083c0e38b81045d071e0e38fda845f06f4426823d075208e2083c07b01e631140838075045e09340de884d0472229411e42498ae2103211ecec11282335211ccfc707de4082117c07500f6083e1b3841f206e0d2c11c41079f963aec817801d0696035c09f402b80f603cc0158106838f2c0c80e402b838e09840188179041e00ac0228075037a21044268b6300933efc5818fcc808b3f2c7ef8c23205d00ae01581eb0b32177c2b08049008a39141fd879c841f071c13083f1041e08bc03a81bd10822d8c11ccfc706ce3f3a117cfcb16be3f7a0e3d02500ea3f24622834b204d041e03d80f3020e3ae475d80751d5e071c4a08ebd18463ac42ce87f91d81071e75d83f11d6e0d9c75f410780f6041c00881991ada3f24813826318463f743fc824d2055041e11c807500f603cc08390191f8e011c1909021066e0c2c1888fdb10ca083c91782ab2039041e622807b047208bc01080d700ea08f41908107038e069c7a08c231e65071e362830b1fc5041e190817903d616642ef85610092159c0ae81c71e82098c083423d80f608e41d981a70d8a3f3a11cc07b01e6409403d80f3008e40cc7e58321066e1ebc131821391ca40ba0c3c3cf15bd0326022856080f7061c622807b00e208dc00182af037a227c8f68841042614040f388df04a215fc2b085670192195c1d6823f043a11dc19592950cbd084e03882af23da084c130823916060d2c01a86c5211e1a2c16b904c847306f442082390d1619cc5b18b1106ce2bd211ccb632119084e038800303520abc8f6821316060d2c7668ec50b3a3b52109cf151e4e1a3c2cb824f0ce5061e622807b00e203cc10982af080e061c1308226842701c415781bd080e47b4420818704c22d8c84590950b3a2c0c82441879e3a0d2c76740f78ace172c213846908be13fc07b417d8f421a2458389c4824749bc43785d280f7061c03882af23da311411e850107ea084c2bf86c50ac2159c0f38249049a032484e807b16062e0482240c980e206f442082af24760a6c911880106422d8c091833f062605f411c80c8849301c415791ed0492108484f90ef083b0c84185424980e208f41fa857f0ac2159c28082130d8a0a6c400801d01ae09241a590a28493427c1248fb4847b01c415791ed05ca06a411e841d008e1094581834b208d109686f825f0f421a2494c857f1069107603882af23da1074210cb030696413a20ed1c521de0084345825f082715fc522423d80e20b940d4824d047a0d2c2019090847b100c8e241a9855e47b419b8cd515c60cfc13183212139061e079807105360abc9118187188a101c1268689047a098c84a90e506420cd40d4830e880f0abc8f6840704c633541a59098880f42541f791d083530df40d4426586420cfa0c3c071055e47b4203818704ca011c86e8b032375099615791ed08260c2c5818264830f101c1268071055e47b420191bf030e46ea203c071080e107486e84130ba220b220ec69504be15fc3158e271999104e82483ef21d1101e038829b10020494107801d2116035c1908fa1247a159c2b083bf10b1093694c859b049a30da0d4c2af03520bc203dc2630a0211bc03d8afd04a1100e34582d6808f00840b285970b1a011c2b043b39e622fe47e4437f859a2e2c0db41db8d8a076a194c34b1f9509961909094845f01d409a9026830f098c66a413f80ea01c479f40f3830e179c09f813d07d2133408984eb080608bc2f3813f099a13ac1f4811100c6061c13280f31ffa42f40ad929922a909961f48111027a061c7ff90bf00e20c32117d0fd01e643ea09fc5e701fa08bc0c383e900c6044c0e4867321f603cc09f422f845e061c1a883cd113e0dfc117818707d207440798bcb22aa056c7fe422f845e0fa40e4c5e7039108be0c385e706a20aa490983e900c604445eb84cf0ce6134411784290ace15742bf84591ffe42fc12fc33505f508be0c3841283b30fa4079c25f01e5073600d8414807f039c23b8267007e0aa20c3c403039a0fa4031818702262f5c275822f20ae07646bd911b01d6447a117c13d04ca0fa40318673030e179c0898bd7099e13fc2688d1f045e10846bd8689226909961f48063030e044c088823720b21fdc6bd80eb225107363be81cc81b70ab406d8b0a839b0ca40c385e7039a09947f641cd830e0ca420383b30399101e2f38f6b04cb0fa40e4c4cf099a099427483dd039215721d9c06b07d20ecc0e881d5223d0ca63be8187039a0fa419481d1080e01ac7fb8d7b1f81101e2038f74839b061c1f48063083a073433944158bea008c20a4423a4b22d72094c32102511086623905c883b3db47f7806b03aa04d489480ed2249) (ReplayFast.packedGroup 6 0x41d478087e52315065e1909074831306f4436837519860c841c4909a820f00ac8c7810720e9061e807802b20010616860802b219d011e485804681ef302457740d384664b0411a40538d8a1b1c8db4047808e1a2c16b80530056034c7eb80f7022a401a07bc02b1ae635bc2568045037e01d40ce83bf05be0bfc17383c507360d7411740d380a6011c01580730d160b5c069819f2189034e03984ad008a06fc07b868b0ce6018c2b285cb064e0df406982a4822b1a2c12b40d7808a06fc06b80f78afe097a06bc2e511261a2c33980630aca03dc2b040bb82be0d7a02ec6c50d8e45ca023c115095a035c347860100a608dc0ac82d7008e02ec7eb4047822a12b406b868f0c02014c11b81590b2e065c16b804704c60b5c14c805d24b22d8c7df4047a03a3f847e6833519161eac023894082b31a3c16b80a681af1a2c0ac405d8532014c11b84ad066a00d43888185027201bc02e832102263abc01080d71e61056608a8053095a18040ac81658362401a0acc11505ae12b4300805302b2098c14091ed160633547f24159895a180402982850502236495a91ed02b20cd4102823f048209ec09c825d078a0b1410b881510e21b6c6c5415991ca3f8208ac05302b21a2c16b869500e604540aa803482b31a2c1f086c500d219ca05dc3350175055636286c721e904be36286c723c102ee0298237095a00d414c80bb00ea49bc02e8113148e00844a08eb318c2400a053d299005f165c3158063011205942b08605025e00bc2f6875905ba029c1f186e51c7904be03181650b2e15843028186822b01cc01a8c090d8a1b1c42681151606477208ac19f22e5040619c82fa8187030c104405387fe242c2568101025e014c02b8075022a2394347815904750456080812f11ca04540aa8227227d0556256805300ae01d40aa4115820204bc256805300ae302442080750d1e23940c48115073a41c45b186730ba21fd208ac8e5022a01d4347907906420d1c78285d10ce5045603a868f031204548bd412f820204bc124824b00690926256818f808a063a097c12f11ca01cc0018ae302ba45f2097c101025e0922125c6c5202509262568045031e05661ce9012825f04bc0398155873a451a097c24902020f0c3629197025e15fc2cc84ad04ca4342097c4ad198e015c201830b00e6000c44981590ac215942b385730b96177c7ad82b3084e134c26b847902aa0a6c406833906ea075c199812f06420c7418c824a82ab055476c4265808a0ce417d8056849301cc4728115873a464a080c8e502021a3c08a824904770624805411582021a3c16b8597022a107c1248fd91ff6405c11d8a470ac200842b38eb50fca3f1211dc68f0b2e12b4004811308ce08ec27f85d4849301cc01a823d8d8a1b1c8cc4101880608f4362810107c23f62080c23d0d8a04041f09014847b46641bd901282030a0c19c8c09027204047fd417189ae05c211cc7e7055100fe035803e819f15c406742278d1e062208bc671022d032e27280ca83df184c0f7411b8bd2046a057c4e9015d07ae037863a82e31b1c5b0415b80c61b02015c2150055045608a815a82bb1a2c0c4415b87fe1a2c472901122f601cc33982472325041e19c826482030c847e2407f86720bda027c113009d01ee0dd81130bb6157c30881ae809f176c1d040278d162dbc2928ac505b6009c37b80df0542153c027808f1c21012603f8849094100ae022802b02b63114079807b00ae040484a815d0642041c1958335066e43948e8802302ae200414d806d1f5608e49228049234d041e1908b8d020e0984036823882bb46ec0138a4723a235ec84a4101800e04448729095066a0c845c682611e3a041c0368fab0a7603fc080894b07f60a9c54d8ac080f701140ad8c45005603cc02b8075037a2134436807b02e205720abc59b186e055c2b38a78820f06f40834171862e0c842e98269213e05c494c9083048e2bd203dc075037a056c62280630222089c0f5807a844f01d40de815b188a0c845e88c6e83d70cd40834045822601120adc1eb047a056c1948dd5005603cc824804500ae04d44128a7b15b242040248ece83d700ac1138023047a056c19480f3211607ac2cc8a470bb2158484c856704920cdc8408def061e3b3a113c23d02b63754079904882b70ca46ea802b01e60c440ad802304c62d8c41d91f7128a0c845c6832b044e15fc42c859b0a5a2fac79087d92355089e2b081570ace10620adc26316c620ec4a2802b01e643a4113815b21b90c46079831111ce015a194cdd501e60ca411e8bc486533754079823d128a018c088929921d10c4603a834a8077057c01d424983d617642cc851104910c3e2b9840d07da1234230430b80c64a7207cc261064203e45b1423d81e608f2127d1a70252420211ec13511ce01d402b42399f562b6478e422f90c20b12083c841109a21b4083830e838f1e2c308886a835312ec25b8c4082bb29a417840499672012442181c682b72164429415196ae0a620a5c06d1f2d041e1be82a3054a0a9c16188d280931014547402b81e600ac02b81130091034e161819c813301cc0358f9680cb01ac20e404981e600ac02b80458bd6331c04c839501a6052c005402b81e600ac6228111020e018c0048007008a01d40de884d10da0194024813506423f8419a819d14ca0c3a032c1510896))) (q (ReplayFast.packedGroup 6 0xc84106409f83120ffc09b809f003e00341a2409f8146027c83f920f21263b34111908e813f028c907832105f609bc590920f013e0b843618347047601c413543479dce0cfe038823a85c33c5c89382e1238509be784919f04de344c4d742fba34a3c6c8e3888f068e1344038835084d70bec892420985aa47ac37f820904d60a92111c33f2119083616a91eb054e1f0c0f141ab89d60bba051c01509d637341069245099a0bbc29482230a8e028a04fc2ef0bd20e8c8f5809f035506260c483ff06be3e94361834907723f521a4c1bd16363d3a169c2ef0746046a0c4c18900d61a1c16a91eb054a0a9c0de837d108221b4169418987fe06247d1834b06923a920c4c3ff06960d74846835d00d647ac15381891d990d7e1ff813721263ea41aec06b04550d46177912a8697007c3468b9e86930b5413791eb054a0a9c1be8189135e3f521a2cb2100150cfe36182fb84de11ec1418299051e210c92c88d51485033e95085e7019e17fa124c4d709aa3e0a106c063041904de590813707fe05dc1f49159229a3ffc039836722b904de1ff817707d204da0a3c071045504de09b907f203209248ce4137828e0bec19081a3026e40947898071068e08be90791ba826f0c8409b822f1d72483c813888f09aa40a2117cc09045d0bee8458fc900e60d9c84741478d1a0b540a382a485c301c41a341a3808a0fa402b4137804201cc03a80451fdd0426084867281d347648e091d306d243aa026c021074e03a2012c025009904263388579021215842ae8c4d0226181c2f78651026d04262bc867102120bec09b414586d649ca071c42314f9009601282e10d1a498c07e851f01c6068c73a814481a31a34068414b80ea052a026c04d23f1024e3178092866702841db894a86530a449118389062a16141a241419b0632c2026c68d0a3e0b84026814084ab11bc2388f1c809b009406f804d04a90776008857918be0f7424b849b03ba05fc2c9873d015612e43bb42658222099218ec3e90a1a072218cc4710c990c4e1da8aee8617172c20841e187120cc40f042f183ee0e5a05cc0b905e10bfe088920a817315e433d81a10ce602bc06580ef061602e2178c2f105fd0c462a383c6861f0be402b42ff888a19ec2bc81a105fe02bc1ee80cb0b1e0c2e2ee81bb0b8a045a17fc67b0af2387491380af0ce617742cf82fb8b76045a178c1110cf615e470e9227015e032c2ee858b03750b9e1a886a51ecd0b46168803485bf0ce45c442dda4ee04ce160813305490b5e17290f884db01ac13642d19ff601ac7bc42c588de0a12159c471050b0a048fb844d19a2241213dc57307a5071e0e38562825b153451e812c84cb166c2b240a5814a09946cc426d81ce32ac15742658afe09b212ec1130bd2387206ac47701aa24d212bc86318c103be2bc867b019603ba125c47111160a0a124cc091635030e19080c2805f0df4017423b837a08be4368b8505e1089e1a482a4842719f48a3414787260b540a341f1928a3bea0ceccad194506260de884114f9060e0da81828043009c010415d80de067a0acc4e30233018c59a411586c23182083c075023104060098ba881af0ce409c8acb05a103163618308814f1b0c17c406587120192044d0eb0d86439a023cfb10d863eb2016c6c323510086345928500420fc40ae8021827a1a2c023802120020ffc16b813d008e403c09e80471fbe0cd40d28212804304f43458047004200b416b90c080b70cac017c3a5062900b634582d7008e008401683ff027a435c023813d219e044c345844500b6216487492990ac2174401785671dba22c4872405b827a35ec824402d804204f4345804700ae01c4016838905ae016a032c3a52465016e0de886d06260c84824402d8042011c016805b027a1a2c16b8184805b011c01686ff04120cac12d813d0d161eac16b904880b704f434582d721d5008609e804700b600845248065008a459c8b483ff018a450a032c04701120ffc5248113027a029c8c7810117f242640328fae814f04f419c80d7067241d419087ab06ea01ac7c5800d1e0209bc472918a8113011c524813d07fe0224015822e8113011c02291908043016c0898125027a1a2c0238089229e01148b483ff22860cd400580211dea03148b38597014e15848b185671bdd031609191650d860a62044c05b024a04f43458047011208dc19a80c525c6008406b8101014e4a640d28f1d04c21eac0f84101866a04f479082610f56426206bc13d0e2e048c153829911ca3d1c36191ce818b011c0898335005604f438b800b054e00846a082611e45022602d8113024a04f434580470112165c2d18a470ac245e401080a70ace0672044c047022604f41ff918f0672002c09e80211e0223948c5826f0f5641d202dc13d008e015c02d8089228603141139168818b011c09e805b00ae02248a180d7229d0226016813d0d1619cc04480c50afe04048b3405b827a015c02d8227005608dc038813d008e06f44268b0323a605640c491d880b7011c09e805700e2016c1c481bd10da0c54189832b04760c842cb856b20e9016e345805b00e204f40238249005a464408a81068493291c11d868b08260bea11dc071037a210409e832b0672463c49e825b16c64262117d1d9066e237484d422780e20e2417f4217864202da102d2230521053e1c4814e833b) (q (ReplayFast.packedGroup 6 0x2242cd915d0d860ca205fc02122820cdc8ae802101e603148b0409f804201448ac80bf22ba0084039809f229902fe010805122b2007c8a080a3a2be048c571915c813f091c94c4051803e014404f80f303b244fa04fc0bf0146453c0e9809e8147014405f86890b1e4a6400f80a3228604dc0f1807125320abc8f680d10afe166c12f8184814702fc051868900e61b14197818d22d5034694a8d5706561a9c12c8240817f028c00f8051008a015c05f91672286033e02281e700ad02fe03886c5017b451c0ea917081470144022830e80a3014434480bf00ba163c59d80bd0146033c586820101da45ba067c051017e01740518b3b017a01c4361868901f619ca05fc0510d12007c05f913f22ae163c0678b3b21f610442e5838906520c1c2cd90bc819f1a242c782b1229d02fe02880bf0d12163c3398b3b05660a0c00f803516820b9c87c8ee102b60db418440bf80a21a2400f858f013e450c1598ef5050247b414182f9065a015c7bf83c92182296c183409f8d12027a051d1570d86454a028c0a300a202fc8ba86c322e102fe02e81e7167602f6672910280cb01c403240a380a20f8414c81b122ce2cec172910480a3007c8a5914900a21b0c8a34051803e0a64028811305ad014600f8281227e028c8a18051217602f4360824b1ddd02f600f82d080a34ad48fb82df00a229bc87c40a3a27e14040008c452289027e2c782b08113008485f407b82aa022201bc06d1fd9007e04f80bd00f600dc104801f1d6600240519001017e402436382b2817f00dc03d80a32002027c346813700ea02f401b809f00f6028c800868d0b1e0d9c80240bd80f600dc10484171ff9028e04f807b006e082400f8eb301463ff423880291fae002416a82a506fa088c80383e916764a6433a826a8147027c22280cf014604ca03dc20f013e00dc16a83a3164205a40bb868d088a03a407a867301c6034410491e7003e47ac1528391034602f405f91f105920c0416788b505961ce4613888900f5068e0d1822f08962c8477a805d0565068e8a78073035d038e04f80370d1a03a4339820f05aa2c840b4817705ca22bc13882010346038c2839241054a02f41a189248347458c170916e81d3483c01b820f013e0b540bb80e904120014014801f054a0df40d1820d089608be2228318841b095411d41a3a2aa45441068ef108ee088a074c20f02d205dc04f8037045e0b944578271113e01c4074838905c2068a074c44522de06340744271a2ae0b848a7420f85aa05a434682a524822cec1cb920f041d08ee8b390c1044716044758cc2841f0fec1fe8e4124b5083663a8bbb217905a6907816883c701c417280fb04020d9c8b14169808a05dc04f803702d2078c346858f01a201c417288af112608048b18c6322d50806449889f1509078e04f80370d1a163c8a782b103a71b148a94169813e1a340b441afa2a23bc41b7914e81c7027c01b82d50d1a2d04586886d115e038c1c48315065649048f58b9d04a5038e7c2916901c645ca02ec05d22d21b0c8b2411b822617a457482ef0a36046c27481af04020fe40e9413385a604ca0d1d1672182202416f4189a4462db20bdc07100d63daa07dc0031126018c034846f11223662071c50102f5030e5aa8ced07ea112c26885cb0afe11a407d8564806f030c01b40bfa48202fc8f589f523e20b0205fc68d05aa490428382a5072202f61a18923036d00de05e803701c6027c0bb8045017e062423881a302260a120d1c4ad0c0106261069022817f011475b8ec30d8e0a6492c82912446340468282371d5e0c8425e8b630272087c1c2838105da0d5c1388bc91d7d02f60718113006e027c59d8ebb017a406c23881a30c020a1205ec09f022619ec91385790afe06540c440b3a0461b0c80f40378476038c04f830b02ee044c01b84ff1676078c05f80b3017a0e8c16a89f5094e293a0f1c0350d863c7c10791a8806f05dc59d82d5044647ac90782a524f20a9c1be893503c6095401b430b82ee01141a5835109fe02cc05e8b3b06161a348f589f5074619cc253838714ad0d460bb804516760c2c49a927904450d2e0898b3b235a083c79143499e5e1b0c795420d8d8e0a44911828f245e08320d1c11302f2068a1a3d2991f5d0d162388ae905de13fc2688af2868301ac1b2413385aa47ac920813281730fdc05c40cf8d1a163c067432780120fa2135c68d05aa49041a340e3841200a40bb832701c603441358fcb00ea06f4111426b86420d0403a8ebb1fbe406c1358189a41e40ba071c32702ee027c0c48eaf1f8e47ac15380e3241e3f32193c09f068a05dc04f832703123b1c82b91eb054e038c907905c868f0a941cb857d25b61bd21a2c0d1064f2d04111430b9e4611c48d642fb9e5211c48d942e18a020e7a0b4c58f07d104de2c781a2813f030c04f83ff1ffe3bcc09b9159041201cc60482af10da1f7c01490bf20ce1a3416a82a506fa0c541958253082e483c12d914d02d2456a09bcb3b013e0ffc7ff813722c243f41048009005242fc1c4830b064d09be58c82a4845f00a4104409f87fe027c0c48fc8813f027c061c01f0411027e04f837b013e01cc1ff813721260c841a0409f87fe027c789908b0642030c01490dd082e4674117826b94da1f8c47840c3813e0ffc061908a84773024111c84110da083634687b48313) (ReplayFast.packedGroup 6 0x8442728bc101320aec274867d0ce6034c19292bf147603dc1ad811681fb0b1c7b840f594761a0409b851b01820d6c29140d58cfa0352066c41501fa147c13482db050e0bac0e0409984320aec10884e5002e19f41448a3b01ee0d6c1134061806e3792005c90b001501360908593009901260bf86390a65010e1f28c5f0af216c408984ef04021102005c1630015004e00982411bc203fc00d8d6900920182005c1e3059a002c021919d237602647d091bd09b619f4022804100da1914789800f01990266021800b059a46747d091bb0cfa46f408784db050605141968f13204a003c17e83f302224372021c00b0086026426b806f0cfa03d4362929902d20cdc10691c3022a3c5a07aca8301333e9436281b10cfa4a647d34043859a002c7ca806f033e4682005c1e3001500fe26d8238801700fc04c800b008603d40368045008103d602187610cfa0f340de88af1126213443685d3029600c407a40438cfa3eb47d5815d02ee3a9c00782870512010c1bf81b7027d05de237826702fa3ebc19b81b104ae1b2c08a415d837a2bbc0ae40f582ee19f494c80f5176647520aec67d068d052e1e6889302b900fe04c82cd0016052c0f1803f008204fc0368a6104d2011c15d81b1072e3ebc1fd81a0807f19f40c5819d036e03a4192927d02f606c401f8600833b19f453082db04d20aec1be80e9064a49f412a817b044606c403d81f3035d05ee8ea8faf0236068c790414b8cfa06f4426886d0ba6052a0bbc67d001e057694c8f2123aa251c7d7414b9bca041e94c811a81330b34005809881ab003c0ce409981aa041c0a5809900822afc80d41078cfa06f4426886d0ba64a648d540d58cfa00b46f2814b0132010480d8a61057603a4192927d1e1631148d381b101aa1a248d5400b859a002c083806f037a21b4426815d09ae195433e9299199a174c8ed415d80de06f4436884d0cfa4a642e991b4820f19f47cd8ccd048e3ecc0c682250361002e0ae800a81eb19f494c8ccd03723c9c0ce8176801703d426a86c50cfa4a64666800b03623ed40838654801719f466681130016003c5e481cb1d5103d636282cd0cfa4a64142400b8cfa0114027800b04520aec07a8793064a05ec64241ef83de1c92166c0170cfa0b32066c0cd253246fa166d2990af200ca021c043056e28e4118419d850e0a24021c04305760672021c04304690a261448c848257179c09586728597236c928904c85930a1c00782a105464a1c3a0823481231394048822685631b145d0429d80c62cec1f483d8850b06c47ce42718d8606c20e6c1cd0f7508e6036823924a909ae20a800f0495097e2ee8f7a84b3044c2f4863d0abd092e17f80fa83cb18040f2807a848f4a647dc403380421104221803308d6152467e811109f249842ae42418222008c271422d82260102084d1ed0211034e33e801711de4a2c0698379045908fe83186c320bd08ee14c803516ae01bc02040d585320a3c140926f11aa0352117d299199a1d7a0b6c33d02d903568fb80d4837347640dc91de844f110c220849b1335083e94c91de841b003c0664203813615e41f28c5f0882044c088854908d613e45b98659038a12a43b6859e8403076c25441e78af20f9462f844102220724235854919fa13e425c81c50cb21c742cf87550951078e340928483b719442dc85ef0389076600b83e483a7001c1f440a38222028a0d1c36b128d061e20a802c82c31054087403f821e00b40d1844b030e011c01f8160838f4484361911c8383132c933854b0df1014e89586c3224d00b6029802d235904be7cf86c31f3503a616680e8823704bc08d41bfa39a1b0c8e441b785760e3209fc13f03d601020d7c17506220bd2074c0e90541068e12a846f0d8e0bea0d0c2cd0d121e8c09b88550de905ee1bc923e806f05ec01b8f3a833b1ecc11341619d4e058478f4187a39e3eac324902e82fb11bc34487a102fa0cac94a87450afe1d349108bea82fb08fc40d88450afe23541ef4177a072476c0ed91d082d3472436291be82cb0b6c1508157959205564e2817d178104de16686fa821f043c36286c72395010e02182a0826701bc7d3412d85860a7208dd1d90d864752087d1bd0d864702084c68901a903ee20a8883240103de28d82cd0df103d6166892901d30a9415b8391036d038e0d5811a809b005402640d1821e071a067c41f0339032e330812c818b03cc0df40c394aa070205fc20b003d027e088815680a301448028051013e00847ff8c452006007c7fd80f3030e01147f48075017e014404f801f1ff603cc0c386c51702059205fcffd09aa195204fc05100423ffc804801f1ff6401436180bf200202e40fc82831fae027c08886c1006a10442f482e6817f014480490050d8600847ff801f1ff612b405e8ffd03622f2480380ed200502f633d819917020422051cb570401027e0288ffd03d23aca028c01f0042014404f91410cf602f407992990146456205ec67b253200848a0809b0042457c07b9158813f014404f83f7013e014404dc67b0af2068433980cb015e244408b85c50136080a04fc051003e027c5c0914322ce033c8b3805d0361027e028801f1702027c0228057017a1b1406140bd80e602f204fc05d07c10146010801f00a2450404f80bf22be008459d90fd01e645841c486892532018c20885cb1c6a)))) (q (q (ReplayFast.packedGroup 6 0x405c7c9806b045641f2064c129012a014401b802f04be03f47c7901300d60322094c037005e097c07e8115004209ac094812f1f1e404c8c2917d00d60ad423781e3232504be017825f01fa00dc3618f93022a04a48bf84db04d6405c0358021231219540f191948253003c33f8091042104560178f050d863c1a07ec0bf0d1a47ac16a82a5052e03f496d8a3b14c61e9201bc12f0016025401b86c300a20454094822b11ba0cdc0b581f5048d05ae035806d16763fd2094c00b012a04f401b86c300a2423c623816a822b0454006819d0016025401b86c300a20b2c09486c303f63114876419d8016025401b86c300a20cd455481a502d7311484e412f801600dc361809500a205ac0978aa9210904be017800b012a02cc01b86c3022a014486d9085045601ac038812f18da1b020b5c16b0016025401b86c3022a030c0ce81a10016025401b86c300a200bc7b28a3506ba41320cec00b00a22f445548fcf065a3d520b5c00b012a00dc361805102d6067419a8aa9034a42720b5c00b012a00dc361811500a205ac0d0c111114906768768129209905ae8d7812921090456005809500a2045409e80370d8600bc78b8c471e1e019476989450691045601b86c3188a3c9201bc00b005e0254028813d006e3c6c0b58c45022905ae017800b006e0254028819d00ca3cbc0b589451e5105ae04a802f1d860144061835d1d5900de0ce800b012a00bc0288aa9045600dc7f38071167642e201bc00b012a097c0fd8111114a06840b5800b033a00bc20585af011a490c268809500a20c8462280370346159c7ad83d104c60b1c89b41a3986e1d7c390416b822200742c5816a8343044441b419d8016025409e802f00a2067476b9093022222948448c47188a42820cec02f20a2002c04a802f061a3f4c0388c81106e418a08acf11188e3ca204ac095005e01740178095022a01ec04a819d005e2aa40be419f805e0ac4554807a833b067453082a704d20df404a80bf005e450c0f68c9c833b02fc01786c7031b1b140169198822b298416d91f5012a04545b48303058203fc0c64115812a0634134802f05b647d41cb809907fa298407f82c0812b00bc20a81cd04d20b6c28f91f5022a0e5c0fb8094831b00bc0c686c70d8a3cb20c6c02f1e461b0c78f417d8562425c36390a4805f00bc05f8055005d05361d580d4805f00bc0a6816f8cfa2cd407a40fd9cba03f20a6c17d02de00bc3ba84cf0dd605320bec3eb005d05be017816f02f73a3c15182a10bce0a7426786ef0ce505be153802f02aa00841f485e7064e074c57f8bd701ea018c2678d610efe13b415c851f0a3606ec0bd857300a21d74391855d062e0dcc1b8821f069a21047718eff16823ad20aac00b01e500be0be8155005e003c144402f805e0554005816e82fb05540be924b15ad062e88886c5008105f60aa838f02f60adc47c402f82aa0eac01780d582f60d4a017c15501aa09dc34691eb05aa3a4c12982bd054a0cac09f802e82f70e3c3d440d58416055400580d502df3c043628f0482ab31140bd802b02de00ac02882db0e5a015c134839314c200b40aa9167066e2f3c1988f7f1582044456c417b817e05a4022805702ee463483c8075045505de362907506420cfc0a5900e82df00b477a4169a28e1b148a140cda0261b1480740c5a19e1b148684097812e05ba04ec02d0056002c02884ad05b61cb404e402d801600b401586c5008a031403a81d5061a06f48b890c5048a2f3a016c4ad004200b408780cd0d8a1b1c0c68c4523b9033636286c7095a002c0d4807300ea01bc796903d00ae03347dd402d804212b408786c50d8e12b40bb807300ea01bc25d802d02d23eec89d8313002a07920bbc4ad03aa00b40b4c4ad1702046a0aec26304c23ca20a8c80323b1052e1348d2b14c104de03a86c51ab504d628d85e5099d0486005915b0056471a08ac51f1571040e361917e81fb0a8437c8305038103de01090cc81eb0fa41fb80630255034e06984de81df02dc7c940dd82260b148c540d383ba0ea2068c00109662b1a066c11315b1032e1dc9074819308ac83c40a781463fac0358f68814701b43234037805646cc01b8134813b066c02b409985c60f6c17a404f809e03440f985e104f6006c0dd81030a65024e3ec802301a207cc04985db019215542c581bb0a66144c0658551064605d421d83e725c1019694c806301dd018661b859b04ca027406e81f31a15002e0b1800b027a002c33e80990256028c03280610316029c19b8aef019a33e48958271224d03367d28fa905ee3db2053d129037e05447d340a39676002a032c061013246848d286c3031606c48d1406180c2062c032800b167619f406681e30146029c8ed81df2265029e0538aef03620cb4361903a814f19f41079135014e40e2051c7d308de222c5778bd101a644e405190f281a71b0c324903e80cb002c59d867d0132062c066803703aa06f48da833b23710186005818b250a2cec030800b0cfa033434080fd03aa3ed2030c00b1676062c33e80cd00c23eec7dc8f7300ca3d0a030c67d0016062c0668b3b013201843e9846f0d86222c5778fbc80c304bc0304099801608dc0c5809904320aec15b821109d2139400b867d06fe0c9464283790e4615ec1ad80c10bc5026610c82bb042213a4272801701320a2c07a40998432) (q (ReplayFast.packedGroup 6 0x13840a18ccd231501ae8a18f0100d641d2040c027053101ae33e84712532463c03581110102433a035cc4500b6462a02cc00100d60164071c02701c6450a022c0270206009c0228107002e4644010918107ca044c0208189016d041e33f8017062e15e40f78c5e8197009c0654045804e01140838b350205041e013867f0207032c8a140459f16011402080fd80da00da073c0211bca4602069c0210af2079c069803281c7081c83a40db804e2b72067c0270361033601383e08193009c3fd40c7804e0a02062c0a7006d030e10d922f0183009c14740b3804e0a0a057c02703fd02660bc80990016000402a802c8133009c00f800103f2009c028801f000207fc6228de506c63f8475e81fb058d025601387d2810f01d402e4083804e09f2040c5810672050201ac02703f10006010900d006a02e48058c45000101760138de4806b017401a8feb02260084806900b1a3615e41d481d9244e3ad4028857f032a3334808405d806a3fac0898021201a016c6229010806b01748074001804e40440008ac7006a13fc26884b30996403a02ec0270335015602e8055003d01960138bfa80bb009c029805d02223f640318021201a019480a8581199a40445fd900b0af2035a032c1d100bb009c01a805307d2063a02dc0270589014e005802b00a100de0138034805f2cd405f402981320e5a013c027017e00dc0a68029000a2d92014c209004f00bc0138031082a00dc0138aff00a600dc014802707ee05bc838900b2212051c0284053806e009c0178031082a05bc0288027027a00dc014802f07d2179c5eb817b00c6133c66684d1054e13fc6208af1230500de0138029006e016c0978135027a04a40178031082a0bbc1a2805301c609642c5899a80b700b409a80fc806f05e401680370052009c0178031027a1054094894d00e20e2c029c029020645f201bc1790052009c09e802d017204a2016c2d5248209bc0644029804e00bc018800b01e600a459c805300b61b0c0168179006e1054023833116823d1201bc02d005e009c0148b3900a607a400580f3006200da016c02f004e00a459c805303d2002c079802d1676071a016c00b004e03cc0178031015e00b411f8ae905de105406082590b16038a016c02700b61b0c014800b01e600bc018841500ca017403d80c30456200c0168fbc80f7200c8ef405d80b61b0c029802f004e00a459c9279001603cc23b8c8d126a23d427f841b1b9a2ba43658f7701b63fe201bc187006d016e02d802f004e00a459c805303d2002c07980310136061c0598b412239014e010800b004e03cc02e8b3b00a501760138021001603cc017803102c217ec014834f1671016e59d8026808f1054385850709d600540858172806f2d04059402d8d8600bc0138029001603cc03582ad1fa6314c53281ec8053002c013802f006210540284027806e011c01380ad00523a4c34682d5160204fc15291f506fa0e4c13a805a8053011c02e802d005201660b18f8a805300b401b8029008a062a014c02f004e039c035802d00ba463415487e700b21b44014405980d60aa43f380e701020212014c081010d009e01b804700ba00b40178029231a033416d8a6104d2009c39682bd06fa46040c58f8b00da06f4154886d2426251c8bc801702ca463c66182ff219d00a601b804700ba3a4c10582d5160204fc152820901920df401487a1037a3f7c02c903280bb00dc023805d07563a4c105868d05aa2c040f59241054a0dfc1be827700b7016c129405d805a1b14023803700ba062c03a807b019a0b6c5308269004e0af41be91851cb221b418a808322fa005c0ab919706720bfc0624083805e033c455407b805a1b14023821500f6084c59a407b805e00b402e818b00ea1b147c780e705521f9c03d80832512021a041c2a700ea00bc14d8821079648ec07384b1096a020c063812d032501ee03a802f0d8a3e3c15487e701ce4a24042405d805a1b140238037005e073c39682a7057a0b0c16d8f8f019a09fc258826c808f00dc0228057017e00b40b4804700ea06f4420802f005a1b146229193118e41e2023c037008a015c01680bf02d205dc8c6402d806e08dc005802b005a011c1958335066e06141219166808f00ac005805104d20df4017831510ce47b4630916317ca333201bc047006e00bc005805d02fa01ec161832105b101ee0238037001601740be82a1054a0a9c5444047817e0b541ff810f041247ac06482a5005228ec3ca837d00f609dc53180470776046a01bc23d006d011e16a868d017e0eac1298df323ea0d0c03d8581023500de8c886c3231900be07d802f022a06340178037022a03ec791919123ae002c04a80510c0205f41908341008e23740cf833702b6041a08ac02f006e05f4363803701f61b0c8c6800b012a014401786011e3e08ac038806b1552015c02383c900f503ee02a80be819302fc8f582d5054a0a5c3468e5d070500de064803701432c0405f4037819200dc0178115014207ec0ce40a1805e00dc0648115001a049407d894d167604bc03881d702d60afc73891f507620b0c05082af01ca2df20b5c02f006e032408a800d024a03ec4a68b3b025e01c45bd82bd00a208ac0b5419da1a61b0c868416ba0f21b0c83e412fa22a1b0c8884129a3121b0c8c240c984be00dc01780fd0252025402880c90d86) (ReplayFast.packedGroup 6 0x12602e8075003e0534647811307ad010e00f8d3d00ea4302020c00b164203da01cc103016d007e008801e805f0c840854025857609ca00fc025003e30c2012c01f00c600844428025022642e40aa8bd70ce600b42688687021e323a012c01f004222140048007004a34f4005802d0802323c087846f01c21344097800b005a001c5b2856700c600bc386811a805f0df41a9402d822642aa012c13917b5007e017801f01ee008400580f3118a022401c90e2803f05e401280ad005a007a012c02f004200947ee402f8082010c865806301660cc40178f5c8087010400380b300862d0412580008087002400380bf080202cc67c8063012a2cd47b14041801603cc040886f0082432430590508083002c03183892466010494c90c680830e249198063042e31c40ab80eb18dd00e60818216806748ac3ef80c6805b05bc016400d9676442c03a807123024034019800d082900ce03a918100e2092c80640178042450200ac147000100460088761013602f2008c011002e004400a8579082e008400383dd18be00cc05f85490cf62a9c5b284a9007232bc34882e9257e1c72019c57907ba044c01980150cb2076a019c0150135005e0ec80be8023005402485790042462483e8011022230dc70e824d03b2172c7c9914b0136011409a80010126445409b91988023012400a80212312004405c80448023012400a80111e0e00848c4867b0af200cc00380170ac2452c2bf819503324652019c4ad0092005400880212312434c33d857907ca317c220811308d2152488a8711113e059c8cd82030366013402140118092005483e8021231219ec2bc80110752317c220811309a211a488a80771f2601b411c87ef01490056024867b082e0fdc00a80110752317c088803300a601040224053803e32bc13c8b65012d010602480150066015400883f70af233a433d80210082442c03b80d2808315e433d8015002211042348c5f09a2039a00ac041002a033402a4041802a01541fb857919d204540204015882e014c0ac85790cf6014c00a844118be134418e8ce900ae11a401080bf008a01d4388889f115e02442e5855d0afe1134571918481570c84839407ba17645242c0848a80a70c742bc8ce90cf600840f38007002e38742b080570b96014c05f804502b602c48c28f8920e604dc8a040538cf600840f380070af210ec70e8743082e2b32024c67b0af201ec0aa80531702333402480d3000e38742b080ab159d0126024867b004233340298b810af2005462f84410a9248c425485b90aba02ae3b982688093014c019c67b0af2105c008803318be11042d880ff09de126c024814880f70084005807b22c2424c2bc80ab0242303478d80ed10064732055c021001645844a28c23239a30dc871407b8af201ec055809b170202d48ec8f23213630344a291d2816b2e0404d80ab00f6002c0cc80b500220ea462f811309a2015c03a867b0af20abc00191f7115e0d542e58090816b3b5c0ae87f91e5d02ae03d800b0cf615e477d83a90222432494c800b22ea160406b407b801619ec2bc8417004200c403d805120de03742079257002a4b8c86491690086441c03a80ed02da45d203dc00b0cf615e420b826100f603b404d80ab002a4b8c1268c5f08820f5c08884d108d202d42bf81c50b96042403a81068213054484d40b59036366403a80b4815702ac040407b84c200c433d857900f630dc0988b8d066a43c409388c7113e23d4084883a826342848288477066a2fd4565863e80f701ec8538ce3214101ee2bc867b006205c444f826110062e3403d833517d243dc2bf813081bb00c42bc867b0156227c00580210406001c2b0857f17d233348b740ab833202ac92c80dd0cf615e40b8c00b02e242848ef916f10063ca20b8d26f0016049c08885610afe05c476b81f11e5d05c6005892b032a45d2055c0ed0af230dc00180ab24b203740938fb7226e01bc12e91d2824f002c0938ed71df6308c76f4127a4de49640058c61066a414446390c8815702ac0014033970200ca06ec00b0752044c2bc8c0d079a02ac8319107055644da055c06d00ea02e47d840338752004433d8579039200ca03bc67b0022110424b849b18be13441d48111082e495c055807700ea05c438888af01ba024409384ff0b9600042ae8639108d05c601090cd231205fc2bf859301ae461a0b5d1f7018d05a6037805c823f057c08f829a82cb01b40c1416389ae49543f6817082c31be43c486f682b701d45f74027804e2a0a0abc02706c5034601380d0829b009c0fe4145804e05120a3c02706ed050e01382948283009c194413d804e0aca06bc02701ad04e601383b8826b009c0c8405f804e017a097c027120904b601381a6824f009c0934129804e0c1a08dc0270359045601382f8821f009c563410b804e04e2083c0270fa1039e013893681c7009c3e040e1804e0a4206ec0270981024601384c280d7009c36f405984be0044125809101c1011602280270042460402c914300d601040f180dc80d7041c7c5807722f2038c0838f8b00ee45e401081e300d6004c000807101cd041e0838045808a45e2083c1790197009c11d40778cf601dc0658e8a81cf009c073405980b20202035c02100d6460202cc05914c249641538197043d016602c80028207009c102406b804e3c04238806b0506))) (q (q (ReplayFast.packedGroup 6 0x3df4037809d22c20c3404482ff14c20a9c83384ad083e058c00c804f0011004e16d8175004638040b040058002002c0128005002e0142002c011000a009402685e90b9600040aa8081006a04e40919089208a415c84386890b360502002c0250026007c0008c47016604e400b8c450009004e00f8001004a311c010804d0bd2005c622870b00b6004c08a813917a50096622801f004a00cc00380431e3a00ec0179094807700048e78033066a0cdc87291d1186e07ec2b3805f1f5500ce0008025188a0044127403182ae0002012c0110002002c8a7801f0002002c028826906fa04a402190c11dea07ec02780cb1efd007e00f80210002002c8ac81392115007e000800b002e01440108025003e07ec09c8027815e3b32012c017004200040058051006e04e47ea401f8002002c00b80510002008401a8139208d005e00081550016298413482db039a147c20a83af243e0b7200ac57f02d6113a006c0d9035d00167a9832d1f99000601b8001001a0824050820b248202fc002813f16ca03a2007c471019100060088021001e46148bb800d008a0054000807300a50056010800f22ee003c00a8017004202ac0a5401594c2003c01082bd230a3e24006804500de014a007c011002a00c40078021001a011400f86710cea19f48be917b094a44fc14987f508ee0094153821b11da20ec27f850111ae000434f82db12850096006804514c22f54000825101ce225436b8ef6803f004400a8031001e00340228ccd22f6007c89f87f501860a9c53083590001007e0078011001a011459a80271f0d00560068045002a003c00f80111df9007e0078041001a011401c81691f0d003e6228043001e00040068045003e00e47818bc91e09007e059800d008a0124059800d008a070c7c6400f801a0334022400d804a2cec00780fb0042311400f8f3d001a029c04180b31cb202aa006c0fb004a311479e80010042004459d80550ae600dc019808100e200342bf805700ca443a012cb3b001e00f40128055011a102c92185af045e1c7a007c047001e00ec33e8b3505920aec02c85e905de03a4054825f07f620c202dc04d004a244202cc0fb008e19f459a803b0189011e02c80fb0042105402a8001008e016c59d85730cea00cc2bf803700e2003488488b701b5016e02c802500a9011e0d58046804b4a6432c803d0ae600943398ccd00662a6408b405980b203ec0108011009a17a4884910b00863b8a02cc02101f6004405983311f123e1c0218ea280af0b94884405584be0f540464007800e016a029c00706cd013e003804e809b001c2084043800e04f2020c0070fb100fe003812c807b001c1f4403b800e0fca01cc00715b100ce0038560805b001c0a94025800e15cc39185bb0ac1007e79e80508027409c04c8ff28013002c02b4007800e00d400f4007964201340038d0f20ca046407e8f4a800f007c026800900c6001c0098ccd253245148a4858100ca004489f4013801200940208012804b00240098063004a2cd407e8ea2804b004c012806305920af402c8038804b004c0318025005a025416482a7057a00fc7c6402d812a464a012c0131c920c5c1468063004a36dc07a8f8f03c24662012ce49062e0604153828d004a04ec021803f1f2100960318db68027044c0318ee3002244240128013012a00b48874013804a044c0089109004201140198013221e04140004033804a018c016c28d1b6d009608980112212018c7b48025008a01bc26b8655199a443a012c113003e049401b8883014d001e008804d0012044c012802d006600ec7b4911108e2007c0af8063000e251c26d888d112622ac3ef8805245600f412d8079023a08ca01dc471007601d4051826b008900ee01d8f8f003e018c00381bd01761024436825b09aa08cc0228317025603ba01dc01f00c6001c0368165086602ea019c00908e200ca016c00908e200b4019c051022643e4004801f024a018c4419143253201ea016c471003e018c6db825b0065009600f804d0226018c003913f221238bc71580251f0e0af411a8317005a08c4072825b00761f843ef9223055e02dc03a917f02de0112016c113000e0cca012c01f009a0024031800700da05940da829f062e0c6c18f811f0fd208d41198567054e096c1108239010a02ec39183bd0bf203c423a86630ad20f0442f88c88013044c010801f001241cc82c9067004a423c848807f028600b4849400980420024590801122ed00b618b802c8013014c18b80090412044c0108063000e45048859185046a04041538f89036a01b458f84db0116159c3f5872511fa1e04035405380c62c8494c8021003e050c8c3404d9642008400f8063253204e4839907b0b0200448388ccd00ca41da021c143003d0096004800700c60eac012823509f60eac3488272804b1a440124041810e011200fc111003d00e607e8f86805b018c003823504660c0413b80d4803f004400f803900162c84865401f805a010c00f822c805b010c02080390012001c005802d08020534647404981a206f2021c0390016007c0408b210e220112020c0410073007c01c804300424372021c04300ea00e40108089118a0c8402480bf01ed0126015814f21c5010e01c8021110900e6008805d008600e409c90448073017402180bf003e01240c290eb178a044c190803900ad) (ReplayFast.packedGroup 4 0x24001800f05fe004c011800100560b6c134800d23ea006427f80d905ea012c00a802c8027002400782ff000200ac53082db04d20afc0478b690051003616d800d0025003e004800b006204e4622904a80070044001800b00020024002802120fe411c01f8f4f03f6009a001c00b00120014000802100060c8401b80c1005e01cc037922f1fba3d7c10e803904c201f2001c00100120014001803700e635ec07c8001001200ac00284ad00423c640308eb8800700241908001000a00840fd801d01c20204017880106560cdc001809f0265002e01a8000801300140008017013a003c005805104d20df416d91f514c212b40089157018e02cc09491f7115a42f401182ff003213fc28980d9089e0e7c17a857f0012023c181810d00962c9a00cc81905e205d2007c0010016014400b826906fa0014256800f0072006404e80cf1df24a6403080070252327a00cc043002d003e000800b002e0014124801b001e006200dc0010016014400b8a6105b647d4160830506060c040028249095a006c06f84ff1a3e038c064807500de11a40048f8100ce1afc5b482f2803300040058017000a05a47504017804200040058011229a014400b80391de600148ae84d5028a456c3bd8ccc802f00040058021002e00448a640178002002c02880050042)) (q (ReplayFast.packedGroup 1 0x24018800300d24a62001c00d001e004400481391f8e002400080050006003400781390016001c3018567019e3f4461b80ed1fc1003e0668004801b) (ReplayFast.packedGroup 0 0x5019a00340008009000604e40678fd08007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43240 : (runProg 6 (evenMask 217) (s43240,get4 s43240 0) p43240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 44] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h57 h69 h74 h85 h89 h105 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u121 := (R u122 (R u113 (R u105 Z2927 105) 113) 122)
  have u58 := (R u122 Z2946 122)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s43240 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3417,Z7087,(R u1 Z14 1)⟩,⟨Z775,Z4495,Z775,Z775⟩,⟨(R u96 Z1647 96),Z5377,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),(R Z6332 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z263,Z3616,(R Z7249 u74 74),Z263⟩,⟨Z1023,Z4862,Z1023,Z1023⟩,⟨Z1843,Z5700,Z1843,Z1843⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6600,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z385,Z3823,Z7405,Z385⟩,⟨(R u96 Z1238 96),Z5067,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1990,Z5957,Z1990,Z1990⟩,⟨(R Z2864 u55 55),Z6810,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z626,Z4083,Z7597,Z626⟩,⟨(R u25 Z1473 25),Z5235,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨Z2209,Z6138,Z2209,Z2209⟩,⟨Z3158,Z6953,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3446,Z7135,(R u65 Z118 65)⟩,⟨Z920,Z4647,Z920,Z920⟩,⟨Z1723,Z5464,Z1723,Z1723⟩,⟨(R u48 Z2406 48),(R Z6382 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3652,(R Z7282 u74 74),(R Z294 u69 69)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4916,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1865,Z5743,Z1865,Z1865⟩,⟨(R (R Z2652 u50 50) u51 51),Z6717,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3861,Z7452,(R (R Z483 u2 2) u9 9)⟩,⟨(R u25 Z1315 25),Z5115,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u119 Z2020 119),Z5998,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6861,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z656,Z4167,(R Z7736 u118 118),Z656⟩,⟨(R u32 Z1530 32),Z5260,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2242,(R Z6180 u74 74),Z2242,Z2242⟩,⟨(R u119 Z3248 119),Z7001,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3495,(R Z7173 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4756,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1762 u97 97),Z5583,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2456 48),(R Z6432 u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z320,Z3708,Z7312,Z320⟩,⟨(R Z1147 u118 118),Z4970,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1894,Z5787,Z1894,Z1894⟩,⟨Z2680,Z6746,Z2680,Z2680⟩⟩,⟨⟨Z547,Z3879,Z7492,Z547⟩,⟨Z1394,Z5145,Z1394,Z1394⟩,⟨(R u112 Z2058 112),Z6044,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3045,Z6895,Z3045,Z3045⟩⟩,⟨⟨Z693,Z4247,Z7775,Z693⟩,⟨Z1572,Z5293,Z1572,Z1572⟩,⟨(R u112 Z2280 112),Z6236,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3321,(R Z7038 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z189,Z3540,(R Z7200 u74 74),Z189⟩,⟨Z992,Z4782,Z992,Z992⟩,⟨(R Z1813 u97 97),Z5662,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2481 112),(R Z6552 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3764,(R Z7365 u118 118),(R Z350 u69 69)⟩,⟨(R u119 Z1193 119),Z5024,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1948,Z5865,Z1948,Z1948⟩,⟨(R u119 Z2818 119),Z6779,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z573,Z4019,Z7538,Z573⟩,⟨(R u32 Z1426 32),Z5185,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6100,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨Z3105,Z6924,Z3105,Z3105⟩⟩,⟨⟨Z740,Z4347,(R Z7848 u118 118),Z740⟩,⟨(R u96 Z1604 96),Z5343,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u105 Z2334 105),Z6288,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3355,Z7062,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,Z7094,(R u65 Z25 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4559,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z5394,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),Z6344,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3620,(R Z7256 u74 74),(R Z270 u2 2)⟩,⟨Z1029,Z4867,Z1029,Z1029⟩,⟨Z1848,Z5705,Z1848,Z1848⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6622,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z403,Z3829,Z7413,Z403⟩,⟨(R u96 Z1245 96),Z5071,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2004,(R Z5962 u74 74),Z2004,Z2004⟩,⟨(R Z2892 u118 118),Z6839,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z633,Z4107,Z7604,Z633⟩,⟨(R u25 Z1485 25),Z5241,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u105 Z2218 105),(R Z6150 u118 118),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z3180 u58 58),Z6962,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3454,(R Z7140 u118 118),(R u65 Z128 65)⟩,⟨Z925,Z4711,Z925,Z925⟩,⟨(R (R Z1737 u2 2) u50 50),Z5479,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2410 48),Z6400,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3663,Z7293,(R Z298 u69 69)⟩,⟨Z1111,Z4926,Z1111,Z1111⟩,⟨Z1869,Z5747,Z1869,Z1869⟩,⟨Z2666,Z6725,Z2666,Z2666⟩⟩,⟨⟨Z519,Z3866,Z7459,Z519⟩,⟨(R (R Z1354 u74 74) u89 89),Z5122,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2025,(R Z6010 u118 118),Z2025,Z2025⟩,⟨Z2999,Z6873,Z2999,Z2999⟩⟩,⟨⟨(R Z665 u69 69),Z4187,(R Z7743 u118 118),(R Z665 u69 69)⟩,⟨(R u32 Z1534 32),Z5264,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2249 48),(R Z6194 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7008,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z177,Z3501,(R Z7180 u74 74),Z177⟩,⟨Z971,Z4761,Z971,Z971⟩,⟨(R Z1787 u3 3),Z5594,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2465 48),Z6448,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z326 u3 3),Z3715,Z7319,(R Z326 u3 3)⟩,⟨(R u85 Z1175 85),Z4992,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5815,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2736,(R Z6750 u74 74),Z2736,Z2736⟩⟩,⟨⟨Z554,Z3883,Z7499,Z554⟩,⟨Z1406,Z5152,Z1406,Z1406⟩,⟨(R u112 Z2067 112),Z6052,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3049 u121 121),(R Z6902 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z706,Z4279,(R Z7789 u118 118),Z706⟩,⟨(R u32 Z1576 32),Z5305,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),Z6244,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3325,(R Z7044 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z193,Z3557,(R Z7207 u74 74),Z193⟩,⟨Z1001,Z4812,Z1001,Z1001⟩,⟨Z1818,Z5671,Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z6568,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z356,Z3771,Z7375,Z356⟩,⟨(R u32 Z1209 32),Z5053,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1955,Z5869,Z1955,Z1955⟩,⟨(R u119 Z2823 119),Z6785,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z591,Z4035,Z7545,Z591⟩,⟨(R u96 Z1440 96),Z5192,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2157 u41 41) u58 58),Z6108,(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨Z3119,Z6933,Z3119,Z3119⟩⟩,⟨⟨Z745,Z4367,Z745,Z745⟩,⟨(R u96 Z1608 96),Z5357,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u105 Z2339 105),Z6298,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3375,Z7068,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3430,Z7101,(R u65 Z65 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4583,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z5411,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),Z6352,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z286,Z3639,(R Z7263 u74 74),Z286⟩,⟨Z1037,Z4904,Z1037,Z1037⟩,⟨Z1853,Z5713,Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R Z6656 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z3852,(R Z7418 u118 118),(R u105 (R u65 Z447 65) 105)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5083,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2010,Z5970,Z2010,Z2010⟩,⟨(R u122 Z2987 122),Z6847,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R Z640 u9 9),Z4135,Z7611,(R Z640 u9 9)⟩,⟨(R u85 Z1506 85),Z5250,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u105 Z2226 105),Z6164,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u122 Z3191 122),Z6969,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨Z141,Z3460,(R Z7147 u118 118),Z141⟩,⟨(R Z932 u81 81),Z4734,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1752,Z5511,Z1752,Z1752⟩,⟨(R u112 Z2430 112),Z6412,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z303,Z3672,Z7299,Z303⟩,⟨(R Z1119 u21 21),Z4932,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1874,Z5751,Z1874,Z1874⟩,⟨Z2672,Z6732,Z2672,Z2672⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3871,Z7466,(R (R Z534 u3 3) u9 9)⟩,⟨(R u25 Z1372 25),Z5133,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨(R u48 Z2038 48),Z6026,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,(R Z6884 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R Z670 u69 69),Z4207,Z7757,(R Z670 u69 69)⟩,⟨(R u96 Z1548 96),Z5268,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2259 48),(R Z6210 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7015,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z181,Z3510,(R Z7187 u74 74),Z181⟩,⟨(R Z983 u81 81),Z4771,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1796,Z5624,Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z6536,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z336,Z3724,(R Z7327 u118 118),Z336⟩,⟨(R u85 Z1185 85),Z5002,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1924,Z5836,Z1924,Z1924⟩,⟨Z2744,(R Z6758 u74 74),Z2744,Z2744⟩⟩,⟨⟨Z559,Z3979,Z7525,Z559⟩,⟨(R Z1410 u89 89),Z5164,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2074 112),Z6070,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3077,(R Z6909 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z721,Z4307,Z7806,Z721⟩,⟨(R u32 Z1580 32),Z5310,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2310,Z6260,Z2310,Z2310⟩,⟨Z3331,(R Z7051 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3564,(R Z7217 u74 74),(R u1 Z205 1)⟩,⟨Z1014,Z4839,Z1014,Z1014⟩,⟨Z1822,Z5683,Z1822,Z1822⟩,⟨(R u113 Z2506 113),Z6572,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z365,Z3794,Z7387,Z365⟩,⟨(R u32 Z1216 32),Z5059,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1968,Z5875,Z1968,Z1968⟩,⟨(R u119 Z2833 119),Z6796,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z613 u74 74),Z4051,(R Z7559 u118 118),(R Z613 u74 74)⟩,⟨(R u96 Z1450 96),Z5211,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2164 105),Z6114,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3135,Z6940,Z3135,Z3135⟩⟩,⟨⟨Z749,Z4403,Z749,Z749⟩,⟨(R u32 Z1632 32),Z5363,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2348,Z6314,Z2348,Z2348⟩,⟨Z3385,Z7074,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3437,Z7128,(R Z87 u74 74)⟩,⟨(R (R Z904 u2 2) u17 17),Z4619,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5417,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2402 48),Z6370,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z290,Z3645,(R Z7270 u74 74),Z290⟩,⟨Z1041,Z4910,Z1041,Z1041⟩,⟨Z1858,Z5724,Z1858,Z1858⟩,⟨Z2646,(R Z6684 u118 118),Z2646,Z2646⟩⟩,⟨⟨Z475,Z3857,Z7445,Z475⟩,⟨(R u25 Z1309 25),Z5101,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2016,Z5990,Z2016,Z2016⟩,⟨(R u122 Z2991 122),Z6854,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z647,Z4151,(R Z7626 u118 118),Z647⟩,⟨Z1519,Z5256,Z1519,Z1519⟩,⟨(R u105 Z2230 105),(R Z6172 u74 74),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R Z3233 u55 55),Z6995,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z161,Z3488,Z7161,Z161⟩,⟨Z941,Z4744,Z941,Z941⟩,⟨Z1757,Z5543,Z1757,Z1757⟩,⟨(R u112 Z2434 112),Z6420,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z310,Z3680,Z7306,Z310⟩,⟨(R u85 Z1124 85),Z4942,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1885,Z5765,Z1885,Z1885⟩,⟨Z2676,Z6739,Z2676,Z2676⟩⟩,⟨⟨Z541,Z3875,(R Z7481 u118 118),Z541⟩,⟨(R u25 Z1376 25),Z5141,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u48 Z2045 48),(R Z6036 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3032,Z6888,Z3032,Z3032⟩⟩,⟨⟨Z678,Z4231,Z7768,Z678⟩,⟨(R u96 Z1558 96),Z5280,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2273 112),(R Z6226 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3317,(R Z7029 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z185,Z3531,(R Z7193 u74 74),Z185⟩,⟨(R Z988 u81 81),Z4775,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1808,Z5657,Z1808,Z1808⟩,⟨(R u112 Z2477 112),Z6540,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z346,Z3760,Z7356,Z346⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5014,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1934,Z5859,Z1934,Z1934⟩,⟨Z2754,Z6766,Z2754,Z2754⟩⟩,⟨⟨Z563,Z3999,Z7531,Z563⟩,⟨(R u32 Z1419 32),Z5181,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2116 105),(R Z6082 u118 118),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3086,Z6918,Z3086,Z3086⟩⟩,⟨⟨Z736,Z4331,Z7817,Z736⟩,⟨(R u96 Z1600 96),Z5330,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2327 105),Z6272,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3339,Z7055,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z249,Z3595,(R (R Z7222 u74 74) u118 118),Z249⟩,⟨Z1018,Z4854,Z1018,Z1018⟩,⟨Z1832,Z5692,Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R Z6584 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z377,Z3811,Z7398,Z377⟩,⟨(R u96 Z1229 96),Z5063,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1974 u118 118),Z5895,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6804,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z618,Z4067,Z7589,Z618⟩,⟨(R u96 Z1457 96),Z5225,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z6130,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6946,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z768,Z4471,Z768,Z768⟩,⟨(R u96 Z1643 96),Z5371,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),Z6320,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,Z7081,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3418,Z7089,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z777,Z4507,Z777,Z777⟩,⟨(R u96 Z1648 96),Z5381,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),Z6341,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z267,Z3617,(R Z7251 u74 74),Z267⟩,⟨Z1024,Z4863,Z1024,Z1024⟩,⟨Z1845,Z5701,Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z6608,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z386,Z3826,(R Z7406 u118 118),Z386⟩,⟨(R u96 Z1241 96),Z5068,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z1998 u55 55),Z5958,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z2865 u55 55),Z6812,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z627,Z4091,Z7599,Z627⟩,⟨Z1476,Z5236,Z1476,Z1476⟩,⟨(R Z2211 u41 41),Z6140,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3166,(R Z6954 u118 118),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3447,Z7136,(R u65 Z125 65)⟩,⟨Z921,Z4671,Z921,Z921⟩,⟨(R Z1734 u2 2),Z5476,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2407 48),(R Z6384 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3654,(R (R Z7285 u74 74) u118 118),(R Z295 u69 69)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4921,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1866,Z5744,Z1866,Z1866⟩,⟨Z2660,Z6718,Z2660,Z2660⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3862,Z7453,(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1333 u58 58),Z5116,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2021,Z6000,Z2021,Z2021⟩,⟨(R u122 (R Z2996 u121 121) 122),Z6862,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z657,Z4171,Z7739,Z657⟩,⟨(R u32 Z1531 32),Z5261,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2243 48),(R Z6182 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u119 Z3255 119),Z7003,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z173,Z3496,(R Z7174 u74 74),Z173⟩,⟨Z967,Z4757,Z967,Z967⟩,⟨(R Z1763 u97 97),Z5586,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2457 48),Z6442,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z321 u3 3),Z3710,Z7314,(R Z321 u3 3)⟩,⟨Z1148,Z4979,Z1148,Z1148⟩,⟨Z1896,Z5788,Z1896,Z1896⟩,⟨(R u49 Z2686 49),Z6747,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z548,Z3880,Z7493,Z548⟩,⟨Z1395,Z5146,Z1395,Z1395⟩,⟨(R u112 Z2061 112),Z6046,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3046 u121 121),(R Z6896 u118 118),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z694,Z4255,(R Z7782 u118 118),Z694⟩,⟨(R u32 Z1573 32),Z5298,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),Z6238,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3322,(R Z7039 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z190,Z3542,(R Z7201 u74 74),Z190⟩,⟨Z993,Z4786,Z993,Z993⟩,⟨(R Z1814 u97 97),Z5664,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2482 112),Z6562,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3765,Z7369,(R Z352 u69 69)⟩,⟨(R u119 Z1194 119),Z5027,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1950,Z5866,Z1950,Z1950⟩,⟨(R u119 Z2820 119),Z6780,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z574,Z4023,Z7540,Z574⟩,⟨(R u32 Z1430 32),Z5186,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R Z6102 u74 74),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨Z3108,Z6926,Z3108,Z3108⟩⟩,⟨⟨Z741,Z4355,Z741,Z741⟩,⟨(R u96 Z1605 96),Z5347,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,Z6290,Z2335,Z2335⟩,⟨Z3357,(R Z7063 u118 118),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3425,Z7097,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4567,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z5408,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),Z6346,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3632,(R Z7257 u74 74),(R Z272 u2 2)⟩,⟨Z1030,Z4875,Z1030,Z1030⟩,⟨Z1850,Z5706,Z1850,Z1850⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6624,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z404,Z3830,Z7414,Z404⟩,⟨(R u96 Z1247 96),Z5072,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2006 119),(R Z5964 u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u122 Z2984 122),Z6840,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z634,Z4119,Z7606,Z634⟩,⟨(R Z1490 u21 21),Z5242,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u105 Z2219 105),(R Z6151 u118 118),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R Z3181 u58 58),Z6963,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3455,Z7143,(R u65 Z129 65)⟩,⟨Z926,Z4715,Z926,Z926⟩,⟨Z1749,Z5480,Z1749,Z1749⟩,⟨(R u48 Z2411 48),Z6409,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z299,Z3665,Z7294,Z299⟩,⟨Z1113,Z4927,Z1113,Z1113⟩,⟨Z1870,Z5748,Z1870,Z1870⟩,⟨Z2667,(R Z6726 u118 118),Z2667,Z2667⟩⟩,⟨⟨Z522,Z3868,Z7460,Z522⟩,⟨Z1360,Z5127,Z1360,Z1360⟩,⟨Z2030,(R Z6012 u118 118),Z2030,Z2030⟩,⟨Z3005,(R Z6876 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R Z666 u69 69),Z4191,Z7746,(R Z666 u69 69)⟩,⟨(R u32 Z1535 32),Z5265,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2253 48),(R Z6198 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7010,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z178,Z3503,(R Z7182 u74 74),Z178⟩,⟨Z972,Z4763,Z972,Z972⟩,⟨(R (R Z1788 u3 3) u51 51),Z5596,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2466 48),Z6533,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z332,Z3716,Z7322,Z332⟩,⟨(R u85 Z1177 85),Z4994,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5816,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2737,(R Z6751 u74 74),Z2737,Z2737⟩⟩,⟨⟨Z556,Z3885,Z7500,Z556⟩,⟨(R Z1407 u89 89),Z5156,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2070 112),Z6062,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3051 u121 121),(R Z6904 u74 74),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4287,(R Z7790 u118 118),(R Z718 u74 74)⟩,⟨(R u32 Z1577 32),Z5306,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2295,Z6254,Z2295,Z2295⟩,⟨Z3326,(R Z7045 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3559,(R Z7209 u74 74),(R u1 Z195 1)⟩,⟨Z1002,Z4816,Z1002,Z1002⟩,⟨Z1819,Z5677,Z1819,Z1819⟩,⟨(R u112 Z2487 112),Z6569,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z357,Z3773,Z7376,Z357⟩,⟨(R u32 Z1210 32),Z5056,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1957,Z5870,Z1957,Z1957⟩,⟨(R u119 Z2830 119),Z6787,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z600,Z4039,(R Z7552 u118 118),Z600⟩,⟨(R u96 Z1444 96),Z5197,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2158 u41 41),Z6110,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3121,Z6936,Z3121,Z3121⟩⟩,⟨⟨Z746,Z4375,Z746,Z746⟩,⟨(R u32 Z1627 32),Z5359,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u105 Z2340 105),Z6300,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3378,Z7069,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3433,(R Z7102 u118 118),(R u65 Z67 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4587,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),Z5413,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),Z6362,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z287,Z3641,(R Z7264 u74 74),Z287⟩,⟨Z1038,Z4905,Z1038,Z1038⟩,⟨Z1854,Z5714,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z6668,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z3854,Z7421,(R u105 (R u65 Z450 65) 105)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5087,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u119 Z2013 119),Z5972,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u122 Z2988 122),Z6848,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R Z643 u9 9),Z4139,(R Z7618 u118 118),(R Z643 u9 9)⟩,⟨(R u85 Z1507 85),Z5252,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u105 Z2227 105),Z6166,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R Z3208 u118 118),Z6970,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z158,Z3462,Z7150,Z158⟩,⟨(R Z933 u81 81),Z4738,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1753,Z5537,Z1753,Z1753⟩,⟨(R u112 Z2431 112),Z6414,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z304,Z3675,Z7301,Z304⟩,⟨(R Z1120 u21 21),Z4933,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1875,Z5753,Z1875,Z1875⟩,⟨Z2673,Z6734,Z2673,Z2673⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3872,(R Z7474 u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨(R u25 Z1373 25),Z5137,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u48 Z2039 48),Z6030,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6885,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z671,Z4211,Z7758,Z671⟩,⟨(R u96 Z1549 96),Z5269,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2260 48),(R Z6212 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7022 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z182,Z3512,(R Z7188 u74 74),Z182⟩,⟨(R Z984 u81 81),Z4772,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1798,Z5649,Z1798,Z1798⟩,⟨(R u112 Z2474 112),Z6537,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z343,Z3756,Z7331,Z343⟩,⟨(R u85 Z1186 85),Z5003,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1929,Z5837,Z1929,Z1929⟩,⟨Z2748,(R (R Z6759 u74 74) u118 118),Z2748,Z2748⟩⟩,⟨⟨Z560,Z3983,(R Z7526 u118 118),Z560⟩,⟨Z1411,Z5167,Z1411,Z1411⟩,⟨(R u112 Z2076 112),Z6072,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3078 u58 58),(R Z6911 u74 74),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z723 u74 74),Z4311,Z7807,(R Z723 u74 74)⟩,⟨(R u32 Z1581 32),Z5312,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2311,Z6262,Z2311,Z2311⟩,⟨Z3333,(R Z7052 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3566,(R Z7218 u74 74),(R u1 Z207 1)⟩,⟨Z1015,Z4843,Z1015,Z1015⟩,⟨Z1824,Z5684,Z1824,Z1824⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z6578,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩⟩,⟨⟨Z372,Z3799,(R Z7390 u118 118),Z372⟩,⟨(R u32 Z1218 32),Z5060,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1971 u118 118),Z5879,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6797,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R Z614 u74 74),Z4055,(R Z7560 u118 118),(R Z614 u74 74)⟩,⟨(R u96 Z1451 96),Z5213,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u122 (R u105 Z2165 105) 122),Z6115,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨Z3141,(R Z6941 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z761,Z4419,Z761,Z761⟩,⟨(R u32 Z1633 32),Z5368,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),Z6316,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3386,Z7076,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3439,Z7129,(R u65 Z115 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4627,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5453,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2403 48),Z6372,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z291,Z3647,(R Z7271 u74 74),Z291⟩,⟨(R u85 Z1070 85),Z4911,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1859,Z5727,Z1859,Z1859⟩,⟨Z2647,(R Z6686 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z478,Z3858,Z7447,Z478⟩,⟨(R u25 Z1310 25),Z5104,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨(R u119 Z2017 119),Z5992,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u122 Z2992 122),Z6855,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z650,Z4155,Z7632,Z650⟩,⟨(R u32 Z1520 32),Z5257,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2231 105),(R Z6174 u74 74),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨Z3234,(R Z6996 u118 118),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3489,Z7162,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z958 u17 17) u51 51),Z4745,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1759 u97 97),Z5547,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2435 112),Z6426,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z314,Z3683,Z7307,Z314⟩,⟨(R u85 Z1126 85),Z4946,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1887,Z5779,Z1887,Z1887⟩,⟨Z2677,Z6740,Z2677,Z2677⟩⟩,⟨⟨Z542,Z3876,(R Z7482 u118 118),Z542⟩,⟨Z1377,Z5142,Z1377,Z1377⟩,⟨(R u48 Z2047 48),Z6038,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3035,Z6891,Z3035,Z3035⟩⟩,⟨⟨Z679,Z4235,Z7770,Z679⟩,⟨(R u96 Z1559 96),Z5284,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2274 112),(R Z6228 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3318,(R Z7030 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z186,Z3533,(R Z7194 u74 74),Z186⟩,⟨Z989,Z4778,Z989,Z989⟩,⟨Z1809,Z5658,Z1809,Z1809⟩,⟨(R u112 Z2478 112),Z6546,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3761,(R Z7357 u118 118),(R Z347 u69 69)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5015,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1943,Z5862,Z1943,Z1943⟩,⟨(R Z2756 u50 50),Z6770,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z564,Z4003,Z7533,Z564⟩,⟨(R u32 Z1420 32),Z5182,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2122 105),(R Z6084 u118 118),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R u122 Z3093 122),Z6919,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z737,Z4335,(R Z7835 u118 118),Z737⟩,⟨(R u96 Z1601 96),Z5336,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2328 105),(R Z6274 u118 118),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3341,Z7058,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z257,Z3613,(R Z7225 u74 74),Z257⟩,⟨Z1019,Z4859,Z1019,Z1019⟩,⟨Z1834,Z5694,Z1834,Z1834⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6594,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z378,Z3813,Z7401,Z378⟩,⟨(R u96 Z1232 96),Z5064,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1975 u118 118),(R Z5934 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6805,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z620,Z4071,Z7591,Z620⟩,⟨(R u96 Z1458 96),Z5226,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u122 Z2176 122),Z6132,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3155 u117 117),Z6949,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z772,Z4475,Z772,Z772⟩,⟨(R u96 Z1644 96),Z5372,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),Z6326,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,Z7082,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R Z7090 u118 118),(R u65 Z19 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4511,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z5389,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),Z6342,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R Z268 u2 2),Z3618,(R (R Z7252 u74 74) u118 118),(R Z268 u2 2)⟩,⟨Z1025,Z4865,Z1025,Z1025⟩,⟨Z1846,Z5702,Z1846,Z1846⟩,⟨(R u113 Z2604 113),(R Z6610 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z392,Z3827,Z7409,Z392⟩,⟨(R u96 Z1242 96),Z5069,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2000 u55 55),Z5959,(R Z2000 u55 55),(R Z2000 u55 55)⟩,⟨Z2866,(R Z6813 u118 118),Z2866,Z2866⟩⟩,⟨⟨Z628,Z4099,(R Z7600 u118 118),Z628⟩,⟨(R u25 Z1479 25),Z5237,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R Z2212 u41 41),Z6146,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3167,Z6958,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3451,Z7137,(R u65 Z126 65)⟩,⟨Z922,Z4679,Z922,Z922⟩,⟨(R (R Z1735 u2 2) u50 50),Z5477,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2408 48),Z6396,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3656,(R (R Z7286 u74 74) u118 118),(R Z296 u69 69)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4924,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1867,Z5745,Z1867,Z1867⟩,⟨Z2664,Z6722,Z2664,Z2664⟩⟩,⟨⟨Z512,Z3863,Z7455,Z512⟩,⟨(R u122 Z1348 122),Z5117,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u119 Z2022 119),Z6006,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z6869 u118 118),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z660,Z4179,Z7740,Z660⟩,⟨(R u32 Z1532 32),Z5262,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2247 48),(R Z6183 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3260,(R Z7004 u118 118),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z174,Z3498,(R Z7178 u74 74),Z174⟩,⟨Z968,Z4758,Z968,Z968⟩,⟨Z1765,Z5589,Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z6444,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z322 u3 3),Z3712,(R Z7315 u118 118),(R Z322 u3 3)⟩,⟨(R (R Z1172 u21 21) u55 55),Z4981,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1897,Z5810,Z1897,Z1897⟩,⟨(R u49 Z2687 49),(R Z6748 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z550,Z3881,Z7495,Z550⟩,⟨Z1403,Z5147,Z1403,Z1403⟩,⟨(R u112 Z2064 112),Z6048,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3047 u121 121),Z6900,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z695,Z4267,Z7785,Z695⟩,⟨(R u32 Z1574 32),Z5303,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),Z6240,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3323,(R Z7040 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z191,Z3553,(R Z7202 u74 74),Z191⟩,⟨Z996,Z4789,Z996,Z996⟩,⟨(R Z1815 u97 97),Z5668,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2483 112),Z6564,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z353,Z3767,Z7371,Z353⟩,⟨(R u32 Z1203 32),Z5028,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1951,Z5867,Z1951,Z1951⟩,⟨(R u119 Z2821 119),Z6783,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z588,Z4027,(R Z7541 u118 118),Z588⟩,⟨(R u32 Z1431 32),Z5189,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z6104 u74 74),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z3109,(R Z6927 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z742,Z4359,Z742,Z742⟩,⟨(R u96 Z1606 96),Z5350,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2336,Z6292,Z2336,Z2336⟩,⟨Z3359,Z7066,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3427,Z7098,(R u65 Z62 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4575,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z5409,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),Z6348,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z284,Z3633,(R Z7259 u74 74),Z284⟩,⟨Z1031,Z4900,Z1031,Z1031⟩,⟨Z1851,Z5707,Z1851,Z1851⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6626,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z405,Z3831,Z7415,Z405⟩,⟨(R u25 Z1255 25),Z5077,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2007,Z5966,Z2007,Z2007⟩,⟨(R u122 Z2985 122),Z6842,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z638,Z4123,(R Z7607 u118 118),Z638⟩,⟨(R u85 Z1500 85),Z5243,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2223,(R Z6152 u118 118),Z2223,Z2223⟩,⟨(R Z3184 u58 58),Z6965,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,Z7144,(R u65 Z130 65)⟩,⟨Z927,Z4719,Z927,Z927⟩,⟨Z1750,Z5505,Z1750,Z1750⟩,⟨(R u112 Z2428 112),Z6410,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z300,Z3668,Z7297,Z300⟩,⟨Z1114,Z4928,Z1114,Z1114⟩,⟨Z1871,Z5749,Z1871,Z1871⟩,⟨Z2670,Z6730,Z2670,Z2670⟩⟩,⟨⟨Z531,Z3869,Z7462,Z531⟩,⟨(R u25 Z1363 25),Z5128,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨(R u48 Z2032 48),Z6022,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3006,(R Z6877 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R Z668 u69 69),Z4199,Z7747,(R Z668 u69 69)⟩,⟨(R u96 Z1546 96),Z5266,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2254 48),(R Z6202 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7011 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z179,Z3505,(R (R Z7183 u74 74) u118 118),Z179⟩,⟨Z979,Z4767,Z979,Z979⟩,⟨(R (R Z1789 u3 3) u51 51),Z5597,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),Z6534,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z333,Z3719,Z7323,Z333⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4996,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5832,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2738,(R Z6755 u74 74),Z2738,Z2738⟩⟩,⟨⟨Z557,Z3886,Z7522,Z557⟩,⟨(R Z1408 u89 89),Z5159,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2071 112),Z6064,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,(R Z6907 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z719 u74 74),Z4299,Z7796,(R Z719 u74 74)⟩,⟨(R u32 Z1578 32),Z5308,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2304,Z6256,Z2304,Z2304⟩,⟨Z3327,(R Z7047 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3560,(R (R Z7210 u74 74) u118 118),(R u1 Z199 1)⟩,⟨Z1004,Z4828,Z1004,Z1004⟩,⟨Z1820,Z5679,Z1820,Z1820⟩,⟨(R u49 Z2500 49),Z6570,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z359,Z3774,(R Z7383 u118 118),Z359⟩,⟨(R u32 Z1212 32),Z5057,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1959,Z5871,Z1959,Z1959⟩,⟨(R u119 Z2831 119),Z6791,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z611,Z4043,Z7555,Z611⟩,⟨(R u96 Z1445 96),Z5198,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2159 u41 41) u58 58),Z6112,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R Z3130 u57 57),Z6937,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z747,Z4391,Z747,Z747⟩,⟨(R u32 Z1628 32),Z5360,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2341,Z6310,Z2341,Z2341⟩,⟨Z3380,Z7072,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3434,Z7105,(R u65 Z68 65)⟩,⟨Z883,Z4607,Z883,Z883⟩,⟨(R u96 Z1657 96),Z5414,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),Z6365,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z288,Z3642,(R Z7266 u74 74),Z288⟩,⟨Z1039,Z4908,Z1039,Z1039⟩,⟨Z1856,Z5716,Z1856,Z1856⟩,⟨Z2628,Z6672,Z2628,Z2628⟩⟩,⟨⟨Z471,Z3855,Z7422,Z471⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5092,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2014,Z5974,Z2014,Z2014⟩,⟨(R u122 Z2989 122),Z6850,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R Z644 u9 9),Z4143,Z7622,(R Z644 u9 9)⟩,⟨(R u85 Z1512 85),Z5253,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u105 Z2228 105),Z6168,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3211,Z6992,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z159,Z3463,Z7151,Z159⟩,⟨(R Z934 u81 81),Z4741,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1755,Z5540,Z1755,Z1755⟩,⟨(R u112 Z2432 112),Z6416,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z308,Z3677,(R Z7302 u118 118),Z308⟩,⟨Z1121,Z4935,Z1121,Z1121⟩,⟨Z1879,Z5760,Z1879,Z1879⟩,⟨Z2674,Z6735,Z2674,Z2674⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3873,Z7477,(R (R Z538 u3 3) u9 9)⟩,⟨(R u25 Z1374 25),Z5138,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u48 Z2041 48),Z6032,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6886,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z676,Z4215,(R Z7761 u118 118),Z676⟩,⟨(R u96 Z1556 96),Z5272,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2261 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7025,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z183,Z3527,(R Z7189 u74 74),Z183⟩,⟨(R Z985 u81 81),Z4773,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1799,Z5652,Z1799,Z1799⟩,⟨(R u112 Z2475 112),Z6538,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z344,Z3758,Z7353,Z344⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5007,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1930,Z5849,Z1930,Z1930⟩,⟨Z2749,(R Z6762 u74 74),Z2749,Z2749⟩⟩,⟨⟨Z561,Z3991,Z7529,Z561⟩,⟨(R Z1412 u89 89),Z5173,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u105 Z2110 105),Z6078,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u122 Z3080 122),(R (R Z6912 u74 74) u118 118),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z724,Z4323,(R Z7810 u118 118),Z724⟩,⟨(R u32 Z1582 32),Z5317,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2315,Z6264,Z2315,Z2315⟩,⟨Z3335,Z7053,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3572,(R Z7219 u74 74),(R u1 Z212 1)⟩,⟨Z1016,Z4846,Z1016,Z1016⟩,⟨Z1827,Z5686,Z1827,Z1827⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6580,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z374,Z3800,(R Z7391 u118 118),Z374⟩,⟨(R u32 Z1219 32),Z5061,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1972,Z5883,Z1972,Z1972⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6798,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z616,Z4059,Z7566,Z616⟩,⟨(R u96 Z1452 96),Z5217,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2167 105),Z6118,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3147,Z6944,Z3147,Z3147⟩⟩,⟨⟨Z765,Z4431,Z765,Z765⟩,⟨(R u32 Z1636 32),Z5369,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),Z6317,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3388,(R Z7077 u118 118),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3443,Z7131,(R u65 Z116 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4635,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5455,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2404 48),Z6378,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z292,Z3649,(R (R Z7278 u74 74) u118 118),Z292⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4912,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1860,Z5733,Z1860,Z1860⟩,⟨Z2648,(R Z6688 u118 118),Z2648,Z2648⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3859,(R Z7448 u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨(R u25 Z1312 25),Z5105,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2018,Z5994,Z2018,Z2018⟩,⟨(R u122 (R Z2993 u121 121) 122),Z6857,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z651,Z4159,Z7733,Z651⟩,⟨(R u32 Z1522 32),Z5258,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2235,(R Z6176 u74 74),Z2235,Z2235⟩,⟨(R Z3235 u55 55),Z6999,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3491,(R Z7166 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4751,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1760 u97 97),Z5548,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2436 112),Z6428,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z315,Z3684,Z7310,Z315⟩,⟨(R u85 Z1127 85),Z4957,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1892,Z5784,Z1892,Z1892⟩,⟨Z2678,Z6742,Z2678,Z2678⟩⟩,⟨⟨Z544,Z3877,Z7488,Z544⟩,⟨Z1380,Z5143,Z1380,Z1380⟩,⟨(R u48 Z2048 48),Z6040,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3042,Z6892,Z3042,Z3042⟩⟩,⟨⟨Z680,Z4239,(R Z7771 u118 118),Z680⟩,⟨(R u96 Z1560 96),Z5287,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2275 112),(R Z6230 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3319,Z7036,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z187,Z3534,(R Z7196 u74 74),Z187⟩,⟨Z990,Z4779,Z990,Z990⟩,⟨Z1811,Z5660,Z1811,Z1811⟩,⟨(R u112 Z2479 112),Z6548,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3762,Z7362,(R Z348 u69 69)⟩,⟨Z1191,Z5016,Z1191,Z1191⟩,⟨Z1944,Z5863,Z1944,Z1944⟩,⟨(R Z2757 u50 50),Z6771,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z565,Z4011,(R Z7534 u118 118),Z565⟩,⟨(R u32 Z1424 32),Z5183,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6094,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u122 Z3094 122),Z6922,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z738,Z4339,(R Z7836 u118 118),Z738⟩,⟨(R u96 Z1602 96),Z5337,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u105 Z2332 105),(R Z6276 u118 118),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3351,Z7059,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z261,Z3614,(R Z7226 u74 74),Z261⟩,⟨Z1021,Z4860,Z1021,Z1021⟩,⟨Z1839,Z5695,Z1839,Z1839⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6596,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z379,Z3816,Z7402,Z379⟩,⟨(R u96 Z1235 96),Z5065,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1976 u118 118),Z5954,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2840,Z6808,Z2840,Z2840⟩⟩,⟨⟨Z621,Z4075,(R Z7592 u118 118),Z621⟩,⟨Z1466,Z5230,Z1466,Z1466⟩,⟨(R u122 Z2179 122),Z6134,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R (R Z3156 u117 117) u121 121),Z6950,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z773,Z4483,Z773,Z773⟩,⟨(R u96 Z1645 96),Z5374,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),Z6328,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,Z7085,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3422,Z7093,(R u65 Z21 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4531,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z5393,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),Z6343,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R Z269 u2 2),Z3619,(R Z7255 u74 74),(R Z269 u2 2)⟩,⟨Z1027,Z4866,Z1027,Z1027⟩,⟨Z1847,Z5704,Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R Z6612 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z400,Z3828,Z7410,Z400⟩,⟨(R u96 Z1244 96),Z5070,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2002 u55 55),Z5960,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2872 119),Z6817,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z632,Z4103,Z7603,Z632⟩,⟨Z1482,Z5238,Z1482,Z1482⟩,⟨(R u105 Z2217 105),Z6148,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z3179 u58 58),Z6961,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,Z7139,(R u65 Z127 65)⟩,⟨Z923,Z4687,Z923,Z923⟩,⟨(R (R Z1736 u2 2) u50 50),Z5478,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2409 48),Z6398,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3660,(R Z7292 u74 74),(R Z297 u69 69)⟩,⟨Z1095,Z4925,Z1095,Z1095⟩,⟨Z1868,Z5746,Z1868,Z1868⟩,⟨Z2665,Z6723,Z2665,Z2665⟩⟩,⟨⟨Z518,Z3864,(R Z7456 u118 118),Z518⟩,⟨(R u122 Z1351 122),Z5118,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u119 Z2023 119),Z6008,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u122 Z2998 122),Z6872,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z663,Z4183,Z7742,Z663⟩,⟨(R u32 Z1533 32),Z5263,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2248 48),(R Z6184 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,Z7007,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z175,Z3500,(R Z7179 u74 74),Z175⟩,⟨Z969,Z4759,Z969,Z969⟩,⟨Z1770,Z5592,Z1770,Z1770⟩,⟨(R u48 Z2461 48),Z6446,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z323 u3 3),Z3713,Z7318,(R Z323 u3 3)⟩,⟨(R Z1173 u55 55),Z4985,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1899,Z5813,Z1899,Z1899⟩,⟨(R u49 Z2698 49),(R Z6749 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z551,Z3882,(R Z7496 u118 118),Z551⟩,⟨Z1404,Z5148,Z1404,Z1404⟩,⟨(R u112 Z2065 112),Z6050,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3048 u121 121),(R Z6901 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z697,Z4275,Z7786,Z697⟩,⟨(R u32 Z1575 32),Z5304,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z6242,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3324,(R Z7043 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z192,Z3555,(R Z7206 u74 74),Z192⟩,⟨Z999,Z4803,Z999,Z999⟩,⟨(R Z1817 u97 97),Z5669,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2484 112),Z6566,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z354,Z3769,(R Z7372 u118 118),Z354⟩,⟨(R u32 Z1206 32),Z5030,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1954,Z5868,Z1954,Z1954⟩,⟨(R u119 Z2822 119),Z6784,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z590,Z4031,Z7544,Z590⟩,⟨(R u32 Z1432 32),Z5191,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨Z3115,Z6932,Z3115,Z3115⟩⟩,⟨⟨Z743,Z4363,Z743,Z743⟩,⟨(R u96 Z1607 96),Z5353,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u105 Z2338 105),Z6294,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3372,Z7067,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3428,Z7099,(R u65 Z64 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4579,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z5410,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),Z6350,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z285,Z3635,(R (R Z7260 u74 74) u118 118),Z285⟩,⟨Z1036,Z4903,Z1036,Z1036⟩,⟨Z1852,Z5712,Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z6628,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3832,Z7417,(R u65 Z443 65)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5078,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u119 Z2009 119),Z5968,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u122 Z2986 122),(R Z6843 u118 118),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R Z639 u9 9),Z4131,Z7610,(R Z639 u9 9)⟩,⟨(R u85 Z1501 85),Z5247,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2224,Z6162,Z2224,Z2224⟩,⟨(R u122 Z3190 122),(R Z6966 u118 118),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩,⟨⟨⟨Z139,Z3458,Z7146,Z139⟩,⟨(R Z931 u81 81),Z4731,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1751,Z5508,Z1751,Z1751⟩,⟨(R u112 Z2429 112),Z6411,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z302,Z3670,Z7298,Z302⟩,⟨(R Z1116 u21 21),Z4931,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1873,Z5750,Z1873,Z1873⟩,⟨Z2671,(R Z6731 u74 74),Z2671,Z2671⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3870,(R Z7463 u118 118),(R (R Z533 u3 3) u9 9)⟩,⟨(R u25 Z1371 25),Z5129,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u48 Z2035 48),Z6024,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3009,Z6883,Z3009,Z3009⟩⟩,⟨⟨(R Z669 u69 69),Z4203,(R Z7754 u118 118),(R Z669 u69 69)⟩,⟨(R u96 Z1547 96),Z5267,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2255 48),(R Z6204 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7014,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z180,Z3506,(R Z7186 u74 74),Z180⟩,⟨Z980,Z4770,Z980,Z980⟩,⟨(R (R Z1791 u3 3) u51 51),Z5603,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),Z6535,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z334,Z3721,Z7324,Z334⟩,⟨(R u119 Z1181 119),Z5001,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5834,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2743,(R Z6756 u74 74),Z2743,Z2743⟩⟩,⟨⟨Z558,Z3975,Z7523,Z558⟩,⟨(R Z1409 u89 89),Z5160,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2073 112),Z6066,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3075 u58 58),(R Z6908 u74 74),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z720 u74 74),Z4303,(R Z7803 u118 118),(R Z720 u74 74)⟩,⟨(R u32 Z1579 32),Z5309,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2305,Z6258,Z2305,Z2305⟩,⟨Z3328,(R (R Z7048 u74 74) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3561,(R Z7214 u74 74),(R u1 Z201 1)⟩,⟨Z1005,Z4831,Z1005,Z1005⟩,⟨Z1821,Z5681,Z1821,Z1821⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6571,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z360,Z3793,Z7386,Z360⟩,⟨(R u32 Z1215 32),Z5058,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1963,Z5872,Z1963,Z1963⟩,⟨(R u119 Z2832 119),Z6793,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z612 u74 74),Z4047,Z7556,(R Z612 u74 74)⟩,⟨(R u96 Z1446 96),Z5203,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2162 u58 58),Z6113,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3131 u57 57),Z6938,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z748,Z4399,Z748,Z748⟩,⟨(R u32 Z1629 32),Z5362,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2345,Z6312,Z2345,Z2345⟩,⟨Z3384,Z7073,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3436,Z7106,(R u65 Z71 65)⟩,⟨Z894,Z4615,Z894,Z894⟩,⟨(R u96 Z1658 96),Z5416,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2390 112),Z6366,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z289,Z3644,(R (R Z7267 u74 74) u118 118),Z289⟩,⟨Z1040,Z4909,Z1040,Z1040⟩,⟨Z1857,Z5720,Z1857,Z1857⟩,⟨Z2645,(R Z6682 u118 118),Z2645,Z2645⟩⟩,⟨⟨Z472,Z3856,Z7444,Z472⟩,⟨Z1307,Z5097,Z1307,Z1307⟩,⟨(R u119 Z2015 119),Z5978,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u122 Z2990 122),(R Z6851 u118 118),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z645,Z4147,(R Z7625 u118 118),Z645⟩,⟨(R Z1515 u89 89),Z5255,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u105 Z2229 105),(R Z6170 u74 74),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3223,Z6993,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z160,Z3465,(R Z7158 u118 118),Z160⟩,⟨Z936,Z4742,Z936,Z936⟩,⟨Z1756,Z5541,Z1756,Z1756⟩,⟨(R u112 Z2433 112),Z6418,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z309,Z3679,Z7305,Z309⟩,⟨(R u85 Z1122 85),Z4939,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1881,Z5764,Z1881,Z1881⟩,⟨Z2675,Z6738,Z2675,Z2675⟩⟩,⟨⟨Z539,Z3874,Z7478,Z539⟩,⟨(R u25 Z1375 25),Z5140,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u48 Z2044 48),(R Z6034 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3031,Z6887,Z3031,Z3031⟩⟩,⟨⟨Z677,Z4223,(R Z7762 u118 118),Z677⟩,⟨(R u96 Z1557 96),Z5277,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2269 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7026,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3528,(R Z7192 u74 74),Z184⟩,⟨(R Z986 u81 81),Z4774,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1800,Z5653,Z1800,Z1800⟩,⟨(R u112 Z2476 112),Z6539,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z345,Z3759,Z7354,Z345⟩,⟨(R u85 Z1188 85),Z5012,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1931,Z5852,Z1931,Z1931⟩,⟨Z2750,(R Z6763 u74 74),Z2750,Z2750⟩⟩,⟨⟨Z562,Z3995,Z7530,Z562⟩,⟨(R u32 Z1418 32),Z5178,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2113 105),Z6080,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u122 Z3081 122),Z6917,(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z735,Z4327,(R Z7811 u118 118),Z735⟩,⟨(R u96 Z1599 96),Z5318,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2326 105),Z6270,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3337,Z7054,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z247,Z3579,(R Z7221 u74 74),Z247⟩,⟨Z1017,Z4848,Z1017,Z1017⟩,⟨Z1828,Z5687,Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R Z6582 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z375,Z3810,Z7397,Z375⟩,⟨(R u32 Z1221 32),Z5062,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1973 u118 118),(R Z5887 u74 74),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6800,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R Z617 u74 74),Z4063,Z7588,(R Z617 u74 74)⟩,⟨(R u96 Z1456 96),Z5224,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6120,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨(R (R Z3152 u117 117) u121 121),Z6945,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z767,Z4443,Z767,Z767⟩,⟨(R u32 Z1642 32),Z5370,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),Z6318,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,Z7080,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3445,(R Z7132 u118 118),(R u65 Z117 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4639,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z6380,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z293,Z3651,(R Z7281 u74 74),Z293⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4915,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1864,Z5738,Z1864,Z1864⟩,⟨(R (R Z2651 u50 50) u51 51),Z6712,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3860,Z7451,(R (R Z481 u2 2) u9 9)⟩,⟨(R u25 Z1313 25),Z5110,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨(R u119 Z2019 119),Z5996,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z6858 u118 118),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z654,Z4163,Z7735,Z654⟩,⟨(R u32 Z1523 32),Z5259,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2240,(R Z6178 u74 74),Z2240,Z2240⟩,⟨(R Z3236 u55 55),Z7000,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3493,Z7172,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4755,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1761 u97 97),Z5581,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2437 112),(R Z6430 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z316,Z3688,Z7311,Z316⟩,⟨(R u85 Z1129 85),Z4969,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1893,Z5785,Z1893,Z1893⟩,⟨Z2679,(R Z6743 u118 118),Z2679,Z2679⟩⟩,⟨⟨Z545,Z3878,Z7491,Z545⟩,⟨Z1385,Z5144,Z1385,Z1385⟩,⟨(R u48 Z2050 48),Z6042,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3044,Z6893,Z3044,Z3044⟩⟩,⟨⟨Z689,Z4243,Z7774,Z689⟩,⟨(R u96 Z1561 96),Z5288,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2279 112),Z6234,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3320,(R Z7037 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z188,Z3536,(R (R Z7197 u74 74) u118 118),Z188⟩,⟨Z991,Z4780,Z991,Z991⟩,⟨(R Z1812 u97 97),Z5661,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2480 112),(R Z6550 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3763,Z7364,(R Z349 u69 69)⟩,⟨(R u119 Z1192 119),Z5023,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1946,Z5864,Z1946,Z1946⟩,⟨(R Z2759 u50 50),Z6778,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z567,Z4015,Z7537,Z567⟩,⟨(R u32 Z1425 32),Z5184,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6098,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨Z3103,Z6923,Z3103,Z3103⟩⟩,⟨⟨Z739,Z4343,Z7842,Z739⟩,⟨(R u96 Z1603 96),Z5342,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u105 Z2333 105),Z6286,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3352,Z7060,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z262,Z3615,(R Z7248 u74 74),Z262⟩,⟨Z1022,Z4861,Z1022,Z1022⟩,⟨Z1840,Z5697,Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6598,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z380,Z3817,Z7403,Z380⟩,⟨(R u96 Z1236 96),Z5066,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1977,Z5956,Z1977,Z1977⟩,⟨(R Z2862 u55 55),Z6809,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z622,Z4079,Z7596,Z622⟩,⟨(R u25 Z1472 25),Z5231,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨(R (R Z3157 u117 117) u121 121),Z6951,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z774,Z4487,Z774,Z774⟩,⟨(R u96 Z1646 96),Z5375,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),(R Z6330 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,Z7086,Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43240 ok43240)
